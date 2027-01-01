// The engine's on-chain state (EngineProgram.lean) in LiteSVM, next to the real market program:
//   scripts/engine-test.sh, or
//   cargo run --release --manifest-path tests/Cargo.toml --bin engine -- build/engine.so build/soon.so
// After every instruction, accepted or refused, all 128 bytes of the engine's and the trader's account are compared
// with what they should be.
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const INIT: u64 = 0;
const ADD_USER: u64 = 1;
const ADD_LP: u64 = 2;

const SIZE: usize = 128;
const T0: u64 = 1_800_000_000;

fn put(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()); }

/// An account's bytes: the first word, two addresses, and zeros.
fn bytes(first: u64, a: &Address, b: &Address) -> Vec<u8> {
    let mut d = vec![0u8; SIZE];
    put(&mut d, 0, first);
    d[8..40].copy_from_slice(&a.to_bytes());
    d[40..72].copy_from_slice(&b.to_bytes());
    d
}
/// An engine of `market`, which `owner` owns, that has counted `n` traders and holds nothing.
fn engine_of(market: &Address, owner: &Address, n: u64) -> Vec<u8> {
    let mut d = bytes(1, market, owner);
    put(&mut d, 120, n);
    d
}
/// An empty trader's account: `kind` is 2 for a user, 3 for an LP.
fn trader_of(engine: &Address, who: &Address, kind: u64) -> Vec<u8> { bytes(kind, engine, who) }

struct World { svm: LiteSVM, engine: Address, market: Address, payer: Keypair }

impl World {
    fn set_time(&mut self, t: u64) {
        let mut c = self.svm.get_sysvar::<Clock>();
        c.unix_timestamp = t as i64;
        self.svm.set_sysvar::<Clock>(&c);
    }
    fn place(&mut self, owner: Address, data: Vec<u8>) -> Address {
        let a = Address::new_unique();
        self.svm.set_account(a, Account { lamports: 1_000_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
        a
    }
    fn data(&self, a: &Address) -> Vec<u8> { self.svm.get_account(a).unwrap().data }
    fn submit(&mut self, program: Address, accounts: Vec<AccountMeta>, signers: &[&Keypair], data: Vec<u8>) -> (bool, u64) {
        let ix = Instruction { program_id: program, data, accounts };
        let mut all = vec![&self.payer];
        all.extend_from_slice(signers);
        let tx = Transaction::new(&all, Message::new(&[ix], Some(&self.payer.pubkey())), self.svm.latest_blockhash());
        let r = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        match r { Ok(m) => (true, m.compute_units_consumed), Err(e) => (false, e.meta.compute_units_consumed) }
    }
    /// An instruction of the market program.
    fn market_ix(&mut self, m: Address, who: &Keypair, tag: u64, v: [u64; 3]) -> bool {
        let mut d = tag.to_le_bytes().to_vec();
        for x in v { d.extend_from_slice(&x.to_le_bytes()); }
        let accounts = vec![AccountMeta::new(m, false), AccountMeta::new_readonly(who.pubkey(), true)];
        self.submit(self.market, accounts, &[who], d).0
    }
    /// A live market opened through the market program at T0, by `authority`.
    fn open(&mut self, authority: &Keypair) -> Address {
        self.set_time(T0);
        let m = self.place(self.market, vec![0; 80]);
        assert!(self.market_ix(m, authority, 0, [15_000_000, 8_000, 86_400]), "the market did not open");
        m
    }
    /// `init` as it should be sent, or with another tag. Returns whether it was accepted and the engine's bytes after it.
    fn init(&mut self, e: Address, m: Address, who: &Keypair, tag: u64) -> (bool, Vec<u8>) {
        let accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(who.pubkey(), true)];
        let (ok, _) = self.submit(self.engine, accounts, &[who], tag.to_le_bytes().to_vec());
        (ok, self.data(&e))
    }
    /// Adding an account as it should be sent. Returns whether it was accepted, and the engine's and the trader's bytes.
    fn add(&mut self, e: Address, m: Address, t: Address, who: &Keypair, tag: u64) -> (bool, Vec<u8>, Vec<u8>) {
        let (ok, _) = self.submit(self.engine, add_accounts(e, m, t, who), &[who], tag.to_le_bytes().to_vec());
        (ok, self.data(&e), self.data(&t))
    }
}

fn add_accounts(e: Address, m: Address, t: Address, who: &Keypair) -> Vec<AccountMeta> {
    vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new(t, false), AccountMeta::new_readonly(who.pubkey(), true)]
}

fn main() {
    let mut args = std::env::args().skip(1);
    let (engine_so, market_so) = (args.next().expect("usage: engine <engine.so> <soon.so>"), args.next().expect("usage: engine <engine.so> <soon.so>"));
    let mut svm = LiteSVM::new();
    let (engine, market) = (Address::new_unique(), Address::new_unique());
    svm.add_program_from_file(engine, &engine_so).unwrap();
    svm.add_program_from_file(market, &market_so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
    let mut w = World { svm, engine, market, payer };
    let (authority, alice, bob) = (Keypair::new(), Keypair::new(), Keypair::new());

    let mut pass = true;
    let mut check = |name: &str, c: bool| { println!("{} {name}", if c { "ok  " } else { "FAIL" }); pass &= c; };

    // ---- init ----
    let zero = vec![0u8; SIZE];
    let m = w.open(&authority);
    let e = w.place(engine, zero.clone());
    check("refused: init by someone who is not the market's authority", w.init(e, m, &alice, INIT) == (false, zero.clone()));
    check("refused: init the authority did not sign", {
        let accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), false)];
        !w.submit(engine, accounts, &[], INIT.to_le_bytes().to_vec()).0 && w.data(&e) == zero
    });
    check("refused: init with the engine's account not writable", {
        let accounts = vec![AccountMeta::new_readonly(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
        !w.submit(engine, accounts, &[&authority], INIT.to_le_bytes().to_vec()).0 && w.data(&e) == zero
    });
    for len in [0usize, 7, 9, 16, 32] {
        check(&format!("refused: init with {len} bytes of instruction data"), {
            let accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
            !w.submit(engine, accounts, &[&authority], vec![0; len]).0 && w.data(&e) == zero
        });
    }
    for tag in [ADD_USER, ADD_LP, 3, 1 << 32, u64::MAX] {
        check(&format!("refused: instruction {tag} with the three accounts of init"), w.init(e, m, &authority, tag) == (false, zero.clone()));
    }
    for n in 0..3usize {
        check(&format!("refused: init with {n} accounts"), {
            let mut accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
            accounts.truncate(n);
            !w.submit(engine, accounts, &[], INIT.to_le_bytes().to_vec()).0 && w.data(&e) == zero
        });
    }
    let t = w.place(engine, zero.clone());
    check("refused: init with the four accounts of adding one", w.add(e, m, t, &authority, INIT) == (false, zero.clone(), zero.clone()));
    check("refused: init with the engine given as the market too", {
        let accounts = vec![AccountMeta::new(e, false), AccountMeta::new(e, false), AccountMeta::new_readonly(authority.pubkey(), true)];
        !w.submit(engine, accounts, &[&authority], INIT.to_le_bytes().to_vec()).0 && w.data(&e) == zero
    });
    for (owner, name) in [(Address::new_unique(), "another program"), (market, "the market program")] {
        let x = w.place(owner, zero.clone());
        check(&format!("refused: init an account owned by {name}"), w.init(x, m, &authority, INIT) == (false, zero.clone()));
    }
    for len in [0usize, 80, 120, 127, 129, 136, 6272] {
        let x = w.place(engine, vec![0; len]);
        check(&format!("refused: init an account of {len} bytes"), w.init(x, m, &authority, INIT) == (false, vec![0; len]));
    }
    for first in [1u64, 2, 3, 4, 256, 1 << 63, u64::MAX] {
        let mut d = zero.clone(); put(&mut d, 0, first);
        let x = w.place(engine, d.clone());
        check(&format!("refused: init an account whose first word is {first}"), w.init(x, m, &authority, INIT) == (false, d));
    }
    let blank_market = w.place(market, vec![0; 80]);
    check("refused: init for a market nobody opened", w.init(e, blank_market, &authority, INIT) == (false, zero.clone()));
    let live = w.data(&m);
    for len in [72usize, 79, 81, 88] {
        let mut d = live.clone(); d.resize(len, 0);
        let x = w.place(market, d);
        check(&format!("refused: init for a market of {len} bytes"), w.init(e, x, &authority, INIT) == (false, zero.clone()));
    }
    let ruled = w.open(&authority);
    assert!(w.market_ix(ruled, &authority, 1, [0; 3]));
    check("refused: init for a market ruled real", w.init(e, ruled, &authority, INIT) == (false, zero.clone()));
    let faded = w.open(&authority);
    w.set_time(T0 + 5_000_000);
    assert!(w.market_ix(faded, &authority, 2, [0; 3]));
    check("refused: init for a faded market", w.init(e, faded, &authority, INIT) == (false, zero.clone()));
    w.set_time(T0);

    for (tag, name) in [(ADD_USER, "a user"), (ADD_LP, "an LP")] {
        check(&format!("refused: add {name} to an engine nobody initialized"), w.add(e, m, t, &alice, tag) == (false, zero.clone(), zero.clone()));
    }
    let none = engine_of(&m, &market, 0);
    check("init: the market's authority makes an empty engine of it", w.init(e, m, &authority, INIT) == (true, none.clone()));
    check("init leaves the market as it was", w.data(&m) == live);
    check("refused: init twice", w.init(e, m, &authority, INIT) == (false, none.clone()));
    let mut dirty = vec![0xAAu8; SIZE]; put(&mut dirty, 0, 0);
    let x = w.place(engine, dirty.clone());
    check("init writes every byte, whatever was there", w.init(x, m, &authority, INIT) == (true, none.clone()));
    // A market of another program is accepted; its owner is stored, so anyone can tell.
    let other = Address::new_unique();
    let fake = w.place(other, live.clone());
    let x = w.place(engine, zero.clone());
    check("init stores the program that owns the market, whichever it is", w.init(x, fake, &authority, INIT) == (true, engine_of(&fake, &other, 0)));

    // ---- add ----
    let refused = (false, none.clone(), zero.clone());
    let m2 = w.open(&authority);
    check("refused: add with a market that is not the engine's", w.add(e, m2, t, &alice, ADD_USER) == refused);
    check("refused: add a user who did not sign", {
        let mut a = add_accounts(e, m, t, &alice); a[3].is_signer = false;
        !w.submit(engine, a, &[], ADD_USER.to_le_bytes().to_vec()).0 && w.data(&e) == none && w.data(&t) == zero
    });
    for (i, name) in [(0usize, "engine's"), (2, "trader's")] {
        check(&format!("refused: add with the {name} account not writable"), {
            let mut a = add_accounts(e, m, t, &alice); a[i].is_writable = false;
            !w.submit(engine, a, &[&alice], ADD_USER.to_le_bytes().to_vec()).0 && w.data(&e) == none && w.data(&t) == zero
        });
    }
    for tag in [3u64, 4, 1 << 32, (1 << 32) + 1, u64::MAX] {
        check(&format!("refused: unknown instruction {tag}"), w.add(e, m, t, &alice, tag) == refused);
    }
    for len in [0usize, 7, 9, 16] {
        check(&format!("refused: add with {len} bytes of instruction data"), {
            let mut d = ADD_USER.to_le_bytes().to_vec(); d.resize(len, 0);
            !w.submit(engine, add_accounts(e, m, t, &alice), &[&alice], d).0 && w.data(&e) == none && w.data(&t) == zero
        });
    }
    check("refused: add with the engine given as the trader's account too", w.add(e, m, e, &alice, ADD_USER) == (false, none.clone(), none.clone()));
    check("refused: add with the market given as the trader's account too", w.add(e, m, m, &alice, ADD_USER) == (false, none.clone(), live.clone()));
    let x = w.place(Address::new_unique(), none.clone());
    check("refused: add to an engine owned by another program", w.add(x, m, t, &alice, ADD_USER) == refused);
    for (owner, name) in [(Address::new_unique(), "another program"), (market, "the market program")] {
        let x = w.place(owner, zero.clone());
        check(&format!("refused: add a trader's account owned by {name}"), w.add(e, m, x, &alice, ADD_USER) == refused);
    }
    for len in [0usize, 80, 120, 127, 129, 136] {
        let x = w.place(engine, vec![0; len]);
        check(&format!("refused: add a trader's account of {len} bytes"), w.add(e, m, x, &alice, ADD_USER) == (false, none.clone(), vec![0; len]));
    }
    // The first word keeps the kinds apart: an engine cannot be taken over as a trader, nor a trader used as an engine.
    let e2 = w.place(engine, zero.clone());
    assert!(w.init(e2, m2, &authority, INIT).0);
    check("refused: add another engine as a trader's account", w.add(e, m, e2, &alice, ADD_USER) == (false, none.clone(), engine_of(&m2, &market, 0)));
    for first in [2u64, 3, 0, 4, u64::MAX] {
        let mut d = none.clone(); put(&mut d, 0, first);
        let x = w.place(engine, d.clone());
        check(&format!("refused: add to an engine whose first word is {first}"), w.add(x, m, t, &alice, ADD_USER) == (false, d, zero.clone()));
    }

    let (mut n, mut traders) = (0u64, vec![]);
    for (k, tag, kind, name) in [(&authority, ADD_LP, 3, "add an LP"), (&alice, ADD_USER, 2, "add a user"), (&bob, ADD_USER, 2, "add another user"),
            (&alice, ADD_USER, 2, "the same signer may have a second account"), (&bob, ADD_LP, 3, "and one of the other kind")] {
        let t = w.place(engine, zero.clone());
        n += 1;
        let want = trader_of(&e, &k.pubkey(), kind);
        check(&format!("{name}; the engine counts {n}"), w.add(e, m, t, k, tag) == (true, engine_of(&m, &market, n), want.clone()));
        traders.push((t, want));
    }
    check("the accounts added first are as they were", traders.iter().all(|(t, want)| w.data(t) == *want));
    check("adding accounts leaves the market as it was", w.data(&m) == live);
    let (t0, want0) = traders[1].clone();
    for (k, name) in [(&alice, "its owner"), (&bob, "someone else")] {
        check(&format!("refused: add an account that is already a trader's, by {name}"), w.add(e, m, t0, k, ADD_USER) == (false, engine_of(&m, &market, n), want0.clone()));
        check(&format!("refused: the same with another engine, by {name}"), w.add(e2, m2, t0, k, ADD_LP) == (false, engine_of(&m2, &market, 0), want0.clone()));
    }
    check("refused: init an engine that has traders", w.init(e, m, &authority, INIT) == (false, engine_of(&m, &market, n)));
    check("refused: init over a trader's account", w.init(t0, m, &authority, INIT) == (false, want0.clone()));
    let x = w.place(engine, dirty);
    n += 1;
    check("add writes every byte of the trader's account, whatever was there",
        w.add(e, m, x, &alice, ADD_USER) == (true, engine_of(&m, &market, n), trader_of(&e, &alice.pubkey(), 2)));
    // An engine with balances keeps them.
    let mut busy = engine_of(&m, &market, 41);
    for i in 72..120 { busy[i] = (i * 7) as u8; }
    let x = w.place(engine, busy.clone());
    let t = w.place(engine, zero.clone());
    put(&mut busy, 120, 42);
    check("adding an account leaves the engine's totals as they were", w.add(x, m, t, &alice, ADD_USER) == (true, busy, trader_of(&x, &alice.pubkey(), 2)));

    // Many traders: no limit but the count.
    let (mut all, mut most) = (true, 0);
    for i in 0..200u64 {
        let k = Keypair::new();
        let t = w.place(engine, zero.clone());
        let tag = 1 + i % 2;
        let (ok, units) = w.submit(engine, add_accounts(e, m, t, &k), &[&k], tag.to_le_bytes().to_vec());
        most = most.max(units);
        n += 1;
        all &= ok && w.data(&e) == engine_of(&m, &market, n) && w.data(&t) == trader_of(&e, &k.pubkey(), tag + 1);
    }
    check(&format!("200 more traders, each with an account of their own (at most {most} compute units)"), all);
    let t = w.place(engine, zero.clone());
    let x = w.place(engine, engine_of(&m, &market, u64::MAX));
    check("refused: add when the count is at 2^64 - 1", w.add(x, m, t, &alice, ADD_USER) == (false, engine_of(&m, &market, u64::MAX), zero.clone()));
    let x = w.place(engine, engine_of(&m, &market, u64::MAX - 1));
    check("add when the count is one below that", w.add(x, m, t, &alice, ADD_USER) == (true, engine_of(&m, &market, u64::MAX), trader_of(&x, &alice.pubkey(), 2)));

    // Once the market has ended.
    for (tag, end) in [(1u64, "ruled real"), (2, "faded")] {
        let m = w.open(&authority);
        let e = w.place(engine, zero.clone());
        let t = w.place(engine, zero.clone());
        assert!(w.init(e, m, &authority, INIT).0 && w.add(e, m, t, &alice, ADD_USER).0);
        let t = w.place(engine, zero.clone());
        if tag == 2 { w.set_time(T0 + 5_000_000); }
        assert!(w.market_ix(m, &authority, tag, [0; 3]));
        for (ix, name) in [(ADD_USER, "a user"), (ADD_LP, "an LP")] {
            check(&format!("refused: add {name} once the market is {end}"), w.add(e, m, t, &bob, ix) == (false, engine_of(&m, &market, 1), zero.clone()));
        }
    }

    std::process::exit(if pass { 0 } else { 1 });
}
