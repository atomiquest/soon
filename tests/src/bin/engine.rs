// The engine's on-chain state (EngineProgram.lean) in LiteSVM, next to the real market program:
//   scripts/engine-test.sh, or
//   cargo run --release --manifest-path tests/Cargo.toml --bin engine -- build/engine.so build/soon.so
// After every instruction, accepted or refused, all 6272 bytes of the state are compared with what they should be.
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

const SIZE: usize = 6272;
const HEADER: usize = 128;
const SLOT: usize = 96;
const SLOTS: usize = 64;
const T0: u64 = 1_800_000_000;

fn put(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()); }

/// What the state should be: an engine of `market`, owned by `owner`, with these accounts (who, kind) and nothing else.
fn layout(market: &Address, owner: &Address, accounts: &[(Address, u64)]) -> Vec<u8> {
    let mut d = vec![0u8; SIZE];
    put(&mut d, 0, 1);
    d[8..40].copy_from_slice(&market.to_bytes());
    d[40..72].copy_from_slice(&owner.to_bytes());
    put(&mut d, 120, accounts.len() as u64);
    for (i, (who, kind)) in accounts.iter().enumerate() {
        let at = HEADER + SLOT * i;
        d[at..at + 32].copy_from_slice(&who.to_bytes());
        put(&mut d, at + 32, *kind);
    }
    d
}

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
    /// The usual shape of an engine instruction. Returns whether it was accepted and the state after it.
    fn go(&mut self, state: Address, market: Address, who: &Keypair, tag: u64) -> (bool, Vec<u8>) {
        let accounts = vec![AccountMeta::new(state, false), AccountMeta::new_readonly(market, false),
            AccountMeta::new_readonly(who.pubkey(), true)];
        let (ok, _) = self.submit(self.engine, accounts, &[who], tag.to_le_bytes().to_vec());
        (ok, self.data(&state))
    }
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
    for (tag, name) in [(ADD_USER, "a user"), (ADD_LP, "an LP")] {
        check(&format!("refused: add {name} to a state nobody initialized"), w.go(e, m, &alice, tag) == (false, zero.clone()));
    }
    check("refused: init by someone who is not the market's authority", w.go(e, m, &alice, INIT) == (false, zero.clone()));
    check("refused: init the authority did not sign", {
        let accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), false)];
        !w.submit(engine, accounts, &[], INIT.to_le_bytes().to_vec()).0 && w.data(&e) == zero
    });
    check("refused: init with the state not writable", {
        let accounts = vec![AccountMeta::new_readonly(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
        !w.submit(engine, accounts, &[&authority], INIT.to_le_bytes().to_vec()).0 && w.data(&e) == zero
    });
    for len in [0usize, 7, 9, 16, 32] {
        check(&format!("refused: init with {len} bytes of instruction data"), {
            let accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
            !w.submit(engine, accounts, &[&authority], vec![0; len]).0 && w.data(&e) == zero
        });
    }
    for tag in [3u64, 4, 1 << 32, u64::MAX] {
        check(&format!("refused: unknown instruction {tag} on an uninitialized state"), w.go(e, m, &authority, tag) == (false, zero.clone()));
    }
    check("refused: init with two accounts", {
        let accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false)];
        !w.submit(engine, accounts, &[], INIT.to_le_bytes().to_vec()).0 && w.data(&e) == zero
    });
    check("refused: init with the state given as the market too", {
        let accounts = vec![AccountMeta::new(e, false), AccountMeta::new(e, false), AccountMeta::new_readonly(authority.pubkey(), true)];
        !w.submit(engine, accounts, &[&authority], INIT.to_le_bytes().to_vec()).0 && w.data(&e) == zero
    });
    let x = w.place(Address::new_unique(), zero.clone());
    check("refused: init a state owned by another program", w.go(x, m, &authority, INIT) == (false, zero.clone()));
    let x = w.place(market, zero.clone());
    check("refused: init a state owned by the market program", w.go(x, m, &authority, INIT) == (false, zero.clone()));
    for len in [0usize, 80, 128, SIZE - 8, SIZE - 1, SIZE + 1, SIZE + 96] {
        let x = w.place(engine, vec![0; len]);
        check(&format!("refused: init a state of {len} bytes"), w.go(x, m, &authority, INIT) == (false, vec![0; len]));
    }
    for status in [1u64, 2, 256, 1 << 63, u64::MAX] {
        let mut d = zero.clone(); put(&mut d, 0, status);
        let x = w.place(engine, d.clone());
        check(&format!("refused: init a state with status word {status}"), w.go(x, m, &authority, INIT) == (false, d));
    }
    let blank_market = w.place(market, vec![0; 80]);
    check("refused: init for a market nobody opened", w.go(e, blank_market, &authority, INIT) == (false, zero.clone()));
    let live = w.data(&m);
    for len in [72usize, 79, 81, 88] {
        let mut d = live.clone(); d.resize(len, 0);
        let x = w.place(market, d);
        check(&format!("refused: init for a market of {len} bytes"), w.go(e, x, &authority, INIT) == (false, zero.clone()));
    }
    let ruled = w.open(&authority);
    assert!(w.market_ix(ruled, &authority, 1, [0; 3]));
    check("refused: init for a market ruled real", w.go(e, ruled, &authority, INIT) == (false, zero.clone()));
    let faded = w.open(&authority);
    w.set_time(T0 + 5_000_000);
    assert!(w.market_ix(faded, &authority, 2, [0; 3]));
    check("refused: init for a faded market", w.go(e, faded, &authority, INIT) == (false, zero.clone()));
    w.set_time(T0);

    let market_before = w.data(&m);
    check("init: the market's authority makes an empty engine of it", w.go(e, m, &authority, INIT) == (true, layout(&m, &market, &[])));
    check("init leaves the market as it was", w.data(&m) == market_before);
    check("refused: init twice", w.go(e, m, &authority, INIT) == (false, layout(&m, &market, &[])));
    // Only the status word is checked for zero. Leftover bytes in the header are overwritten; `decode` sees no slots.
    let mut dirty = vec![0xAAu8; SIZE]; put(&mut dirty, 0, 0);
    let x = w.place(engine, dirty);
    let mut want = vec![0xAAu8; SIZE]; want[..HEADER].copy_from_slice(&layout(&m, &market, &[])[..HEADER]);
    check("init writes every byte of the header, whatever was there", w.go(x, m, &authority, INIT) == (true, want.clone()));
    want[HEADER..HEADER + SLOT].copy_from_slice(&layout(&m, &market, &[(alice.pubkey(), 0)])[HEADER..HEADER + SLOT]);
    put(&mut want, 120, 1);
    check("adding an account writes every byte of its slot, whatever was there", w.go(x, m, &alice, ADD_USER) == (true, want));
    // A market of another program is accepted; its owner is stored, so anyone can tell.
    let other = Address::new_unique();
    let fake = w.place(other, live.clone());
    let x = w.place(engine, zero.clone());
    check("init stores the program that owns the market, whichever it is", w.go(x, fake, &authority, INIT) == (true, layout(&fake, &other, &[])));

    // ---- add ----
    let m2 = w.open(&authority);
    let empty = layout(&m, &market, &[]);
    check("refused: add to an engine with another market given", w.go(e, m2, &alice, ADD_USER) == (false, empty.clone()));
    check("refused: add a user who did not sign", {
        let accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(alice.pubkey(), false)];
        !w.submit(engine, accounts, &[], ADD_USER.to_le_bytes().to_vec()).0 && w.data(&e) == empty
    });
    check("refused: add with the state not writable", {
        let accounts = vec![AccountMeta::new_readonly(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(alice.pubkey(), true)];
        !w.submit(engine, accounts, &[&alice], ADD_USER.to_le_bytes().to_vec()).0 && w.data(&e) == empty
    });
    for tag in [3u64, 4, (1 << 32) + 1, u64::MAX] {
        check(&format!("refused: unknown instruction {tag} on an engine"), w.go(e, m, &alice, tag) == (false, empty.clone()));
    }
    let x = w.place(Address::new_unique(), empty.clone());
    check("refused: add to the same bytes owned by another program", w.go(x, m, &alice, ADD_USER) == (false, empty.clone()));
    let mut who = vec![];
    for (k, tag, kind, name) in [(&authority, ADD_LP, 1, "add an LP"), (&alice, ADD_USER, 0, "add a user"), (&bob, ADD_USER, 0, "add another user"),
            (&alice, ADD_USER, 0, "the same signer may have a second account"), (&bob, ADD_LP, 1, "and one of the other kind")] {
        who.push((k.pubkey(), kind));
        check(&format!("{name}: slot {}", who.len() - 1), w.go(e, m, k, tag) == (true, layout(&m, &market, &who)));
    }
    check("refused: init an engine that has accounts", w.go(e, m, &authority, INIT) == (false, layout(&m, &market, &who)));
    // A slot with balances in it is not touched by the accounts added after it.
    let mut busy = layout(&m, &market, &who);
    for i in 72..120 { busy[i] = i as u8; }
    for i in HEADER + 40..HEADER + SLOT { busy[i] = (i * 7) as u8; }
    for s in 1..who.len() { for i in 40..SLOT { busy[HEADER + SLOT * s + i] = (s * 31 + i) as u8; } }
    let x = w.place(engine, busy.clone());
    let at = HEADER + SLOT * who.len();
    busy[at..at + 32].copy_from_slice(&alice.pubkey().to_bytes());
    put(&mut busy, 120, who.len() as u64 + 1);
    check("adding an account leaves the totals and every other slot as they were", w.go(x, m, &alice, ADD_USER) == (true, busy));

    // Fill the slab.
    let mut all = true;
    let mut most = 0;
    while who.len() < SLOTS {
        let k = Keypair::new();
        let kind = (who.len() % 3 == 0) as u64;
        who.push((k.pubkey(), kind));
        let accounts = vec![AccountMeta::new(e, false), AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(k.pubkey(), true)];
        let (ok, units) = w.submit(engine, accounts, &[&k], (1 + kind).to_le_bytes().to_vec());
        most = most.max(units);
        all &= ok && w.data(&e) == layout(&m, &market, &who);
    }
    check(&format!("add accounts until all {SLOTS} slots are used, each in its own slot (at most {most} compute units)"), all);
    for (tag, name) in [(ADD_USER, "user"), (ADD_LP, "LP")] {
        check(&format!("refused: a 65th account ({name})"), w.go(e, m, &alice, tag) == (false, layout(&m, &market, &who)));
    }
    for n in [65u64, 1 << 32, 1 << 58, u64::MAX] {
        let mut d = layout(&m, &market, &[]); put(&mut d, 120, n);
        let x = w.place(engine, d.clone());
        check(&format!("refused: add to a state that says {n} slots are used"), w.go(x, m, &alice, ADD_USER) == (false, d));
    }

    // Once the market has ended.
    for (tag, end) in [(1u64, "ruled real"), (2, "faded")] {
        let m = w.open(&authority);
        let e = w.place(engine, zero.clone());
        assert!(w.go(e, m, &authority, INIT).0 && w.go(e, m, &alice, ADD_USER).0);
        let now = layout(&m, &market, &[(alice.pubkey(), 0)]);
        if tag == 2 { w.set_time(T0 + 5_000_000); }
        assert!(w.market_ix(m, &authority, tag, [0; 3]));
        check(&format!("refused: add a user once the market is {end}"), w.go(e, m, &bob, ADD_USER) == (false, now.clone()));
        check(&format!("refused: add an LP once the market is {end}"), w.go(e, m, &bob, ADD_LP) == (false, now));
    }

    std::process::exit(if pass { 0 } else { 1 });
}
