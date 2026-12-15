// The S👀N market program in LiteSVM (Agave's runtime):
//   cargo run --release --manifest-path tests/Cargo.toml -- build/soon.so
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

const OPEN: u64 = 0;
const RULE: u64 = 1;
const FADE: u64 = 2;

// Status words: 0 is an account nobody opened.
const LIVE: u64 = 1;
const REAL: u64 = 2;
const FADED: u64 = 3;

const TOP: u64 = 100_000_000;
const FADED_AT: u128 = 500_000;
const T0: u64 = 1_800_000_000;

// The rules of Soon/Rumor.lean, written again here on u128 so nothing can wrap. Checked below against
// numbers Lean evaluated from Soon/Rumor.lean itself.
fn bleed(half: u128, t: u128) -> u128 {
    let k = t / half;
    let base = if k < 100 { 1_000_000u128 >> k } else { 0 };
    base - base * (t % half) / (2 * half)
}
fn price(opening: u128, half: u128, t: u128) -> u128 {
    bleed(half, t) * opening * 1_000_000 / (1_000_000 * 1_000_000)
}
fn follow(mark: u128, target: u128, step: u128) -> u128 {
    if mark <= target { target.min(mark + step) } else { target.max(mark.saturating_sub(step)) }
}
/// (price, faded, mark) of a never-traded market `el` seconds after it opened: `Rumor.touch`.
fn touch(opening: u64, half: u64, el: u64) -> (u64, bool, u64) {
    let p = price(opening as u128, half as u128, el as u128);
    let mark = follow(opening as u128, p, (1_000_000 / 60) * el as u128);
    (p as u64, p <= FADED_AT, mark as u64)
}

// (opening, half-life, seconds since the open, price, faded, mark): evaluated by Lean from
// `Rumor.touch (Rumor.openMarket ⟨opening, 8000, half⟩ 1000) (1000 + seconds) 0`.
const FROM_LEAN: &[(u64, u64, u64, u64, bool, u64)] = &[
    (15000000, 86400, 0, 15000000, false, 15000000),
    (15000000, 86400, 43200, 11250000, false, 11250000),
    (15000000, 86400, 86400, 7500000, false, 7500000),
    (15000000, 86400, 400000, 642375, false, 642375),
    (15000000, 86400, 423935, 512520, false, 512520),
    (15000000, 86400, 423936, 512505, false, 512505),
    (15000000, 86400, 423937, 512505, false, 512505),
    (15000000, 86400, 1728000, 0, true, 0),
    (15000000, 86400, 5000000, 0, true, 0),
    (99000000, 60, 300, 3093750, false, 94000200),
    (99000000, 60, 455, 547866, false, 91416970),
    (99000000, 60, 456, 541431, false, 91400304),
    (99000000, 60, 457, 534996, false, 91383638),
    (99000000, 60, 470, 451143, true, 91166980),
    (99000000, 1, 7, 773388, false, 98883338),
    (99000000, 1, 8, 386694, true, 98866672),
    (99000000, 4294967295, 0, 99000000, false, 99000000),
    (99000000, 4294967295, 4294967295, 49500000, false, 49500000),
    (99000000, 4294967295, 30000000000, 785169, false, 785169),
    (99000000, 4294967295, 34000000000, 419166, true, 419166),
    (400000, 86400, 0, 400000, true, 400000),
    (500000, 86400, 0, 500000, true, 500000),
    (500001, 86400, 0, 500001, false, 500001),
    (500001, 86400, 1, 499998, true, 499998),
    (0, 77, 5, 0, true, 0),
    (1, 1, 0, 1, true, 1),
    (20000000, 3600, 5940, 6750000, false, 6750000),
    (20000000, 3600, 5941, 6748620, false, 6748620),
    (20000000, 3600, 19000, 538200, false, 538200),
    (20000000, 3600, 19200, 520840, false, 520840),
    (77123457, 12345, 98765, 301244, true, 301244),
    (60000000, 700, 4000, 1205400, false, 1205400),
    (60000000, 700, 4850, 502260, false, 502260),
    (60000000, 700, 4900, 468720, true, 468720),
];

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

fn main() {
    let so = std::env::args().nth(1).expect("usage: soon-tests <program.so>");
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    let authority = Keypair::new();
    let impostor = Keypair::new();
    let stranger = Keypair::new();

    let set_time = |svm: &mut LiteSVM, t: u64| {
        let mut c = svm.get_sysvar::<Clock>();
        c.unix_timestamp = t as i64;
        svm.set_sysvar::<Clock>(&c);
    };
    // An account as the System program leaves it after an allocation: `len` zero bytes, owned by `owner`.
    let blank = |svm: &mut LiteSVM, owner: Address, len: usize| {
        let market = Address::new_unique();
        svm.set_account(market, Account { lamports: 1_000_000_000, data: vec![0; len], owner, executable: false,
            rent_epoch: 0 }).unwrap();
        market
    };
    // Send one instruction with the given accounts and data; returns whether it was accepted.
    let submit = |svm: &mut LiteSVM, accounts: Vec<AccountMeta>, signer: Option<&Keypair>, data: Vec<u8>| {
        let ix = Instruction { program_id: program, data, accounts };
        let signers: Vec<&Keypair> = match signer { Some(k) => vec![&payer, k], None => vec![&payer] };
        let tx = Transaction::new(&signers, Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
        let ok = svm.send_transaction(tx).is_ok();
        svm.expire_blockhash();
        ok
    };
    let words = |tag: u64, v: [u64; 3]| {
        let mut d = tag.to_le_bytes().to_vec();
        for x in v { d.extend_from_slice(&x.to_le_bytes()); }
        d
    };
    // The usual shape: the market writable, then `who`, signing or not. Returns (accepted, market data after).
    let raw = |svm: &mut LiteSVM, market: Address, who: &Keypair, signs: bool, tag: u64, v: [u64; 3]| {
        let accounts = vec![AccountMeta::new(market, false),
            AccountMeta { pubkey: who.pubkey(), is_signer: signs, is_writable: false }];
        let ok = submit(svm, accounts, if signs { Some(who) } else { None }, words(tag, v));
        (ok, svm.get_account(&market).unwrap().data)
    };
    // What a market's 80 bytes should be.
    let layout = |who: &Keypair, opening: u64, slope: u64, half: u64, opened: u64, mark: u64, status: u64| {
        let mut d = who.pubkey().to_bytes().to_vec();
        for x in [opening, slope, half, opened, mark, status] { d.extend_from_slice(&x.to_le_bytes()); }
        d
    };
    // A live market opened by `authority` at T0.
    let new_market = |svm: &mut LiteSVM, opening: u64, slope: u64, half: u64| {
        set_time(svm, T0);
        let market = blank(svm, program, 80);
        assert!(raw(svm, market, &authority, true, OPEN, [opening, slope, half])
            == (true, layout(&authority, opening, slope, half, T0, opening, LIVE)), "open failed");
        market
    };
    let mut pass = true;
    let mut check = |name: &str, c: bool| { println!("{} {name}", if c { "ok  " } else { "FAIL" }); pass &= c; };

    // The model here is the Lean rules.
    check("the test's own model agrees with the numbers Lean evaluated from Soon/Rumor.lean",
        FROM_LEAN.iter().all(|&(o, h, el, p, f, m)| touch(o, h, el) == (p, f, m)));

    // ---- open ----
    let zero = vec![0u8; 80];
    let line = [15_000_000, 8_000, 86_400];
    set_time(&mut svm, T0);
    let m = blank(&mut svm, program, 80);
    check("refused: rule a market nobody opened", raw(&mut svm, m, &authority, true, RULE, [0; 3]) == (false, zero.clone()));
    check("refused: fade a market nobody opened", raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (false, zero.clone()));
    check("refused: open the signer did not sign", raw(&mut svm, m, &authority, false, OPEN, line) == (false, zero.clone()));
    check("refused: open with the market not writable", {
        let accounts = vec![AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
        !submit(&mut svm, accounts, Some(&authority), words(OPEN, line)) && svm.get_account(&m).unwrap().data == zero
    });
    for len in [0usize, 8, 16, 24, 40, 33] {
        check(&format!("refused: open with {len} bytes of instruction data"), {
            let accounts = vec![AccountMeta::new(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
            let mut d = words(OPEN, line); d.resize(len, 0);
            !submit(&mut svm, accounts, Some(&authority), d) && svm.get_account(&m).unwrap().data == zero
        });
    }
    check("refused: unknown instruction 3", raw(&mut svm, m, &authority, true, 3, line) == (false, zero.clone()));
    check("refused: unknown instruction 2^64 - 1", raw(&mut svm, m, &authority, true, u64::MAX, line) == (false, zero.clone()));
    check("refused: open with an opening level above 99", raw(&mut svm, m, &authority, true, OPEN, [99_000_001, 8_000, 86_400]) == (false, zero.clone()));
    check("refused: open with an opening level of 2^64 - 1", raw(&mut svm, m, &authority, true, OPEN, [u64::MAX, 8_000, 86_400]) == (false, zero.clone()));
    check("refused: open with a slope above one point per unit", raw(&mut svm, m, &authority, true, OPEN, [15_000_000, 1_000_001, 86_400]) == (false, zero.clone()));
    check("refused: open with a half-life of zero", raw(&mut svm, m, &authority, true, OPEN, [15_000_000, 8_000, 0]) == (false, zero.clone()));
    check("refused: open with a half-life of 2^32", raw(&mut svm, m, &authority, true, OPEN, [15_000_000, 8_000, 4_294_967_296]) == (false, zero.clone()));
    check("refused: open with a half-life of 2^64 - 1", raw(&mut svm, m, &authority, true, OPEN, [15_000_000, 8_000, u64::MAX]) == (false, zero.clone()));
    check("open stores the signer, the line, the clock, the mark at the opening level, live",
        raw(&mut svm, m, &authority, true, OPEN, line) == (true, layout(&authority, 15_000_000, 8_000, 86_400, T0, 15_000_000, LIVE)));
    let opened = layout(&authority, 15_000_000, 8_000, 86_400, T0, 15_000_000, LIVE);
    check("refused: open twice", raw(&mut svm, m, &authority, true, OPEN, [20_000_000, 1, 60]) == (false, opened.clone()));
    check("refused: open twice, by someone else", raw(&mut svm, m, &impostor, true, OPEN, [20_000_000, 1, 60]) == (false, opened.clone()));

    let x = blank(&mut svm, Address::new_unique(), 80);
    check("refused: open an account owned by another program", raw(&mut svm, x, &authority, true, OPEN, line) == (false, zero.clone()));
    for len in [0usize, 48, 72, 79, 81, 88] {
        let x = blank(&mut svm, program, len);
        check(&format!("refused: open with {len} bytes of data"), raw(&mut svm, x, &authority, true, OPEN, line) == (false, vec![0; len]));
    }
    for status in [LIVE, REAL, FADED, 4, u64::MAX] {
        let x = Address::new_unique();
        let mut data = vec![0u8; 80];
        data[72..80].copy_from_slice(&status.to_le_bytes());
        svm.set_account(x, Account { lamports: 1_000_000_000, data: data.clone(), owner: program, executable: false,
            rent_epoch: 0 }).unwrap();
        check(&format!("refused: open with status word {status}"), raw(&mut svm, x, &authority, true, OPEN, line) == (false, data));
    }
    let x = blank(&mut svm, program, 80);
    check("open at the bounds: level 99, slope 1, half-life 2^32 - 1",
        raw(&mut svm, x, &impostor, true, OPEN, [99_000_000, 1_000_000, 4_294_967_295])
            == (true, layout(&impostor, 99_000_000, 1_000_000, 4_294_967_295, T0, 99_000_000, LIVE)));
    let x = blank(&mut svm, program, 80);
    check("open at the bounds: level 0, slope 0, half-life 1",
        raw(&mut svm, x, &impostor, true, OPEN, [0, 0, 1]) == (true, layout(&impostor, 0, 0, 1, T0, 0, LIVE)));
    set_time(&mut svm, T0 + 12_345);
    let x = blank(&mut svm, program, 80);
    check("open stores the clock as the open time",
        raw(&mut svm, x, &authority, true, OPEN, line) == (true, layout(&authority, 15_000_000, 8_000, 86_400, T0 + 12_345, 15_000_000, LIVE)));

    // ---- rule ----
    set_time(&mut svm, T0 + 100);
    check("refused: rule by someone who is not the authority", raw(&mut svm, m, &impostor, true, RULE, [0; 3]) == (false, opened.clone()));
    check("refused: rule the authority did not sign", raw(&mut svm, m, &authority, false, RULE, [0; 3]) == (false, opened.clone()));
    check("refused: rule with the market not writable", {
        let accounts = vec![AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
        !submit(&mut svm, accounts, Some(&authority), words(RULE, [0; 3])) && svm.get_account(&m).unwrap().data == opened
    });
    check("refused: rule with 16 bytes of instruction data", {
        let accounts = vec![AccountMeta::new(m, false), AccountMeta::new_readonly(authority.pubkey(), true)];
        !submit(&mut svm, accounts, Some(&authority), RULE.to_le_bytes().iter().chain(&[0u8; 8]).cloned().collect())
            && svm.get_account(&m).unwrap().data == opened
    });
    check("refused: fade while the price is above 0.5", raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (false, opened.clone()));
    let ruled = layout(&authority, 15_000_000, 8_000, 86_400, T0, TOP, REAL);
    check("rule: the authority rules it real; the mark is 100", raw(&mut svm, m, &authority, true, RULE, [7, 8, 9]) == (true, ruled.clone()));
    check("refused: rule twice", raw(&mut svm, m, &authority, true, RULE, [0; 3]) == (false, ruled.clone()));
    check("refused: open a market ruled real", raw(&mut svm, m, &authority, true, OPEN, line) == (false, ruled.clone()));
    set_time(&mut svm, T0 + 10_000_000);
    check("refused: fade a market ruled real, however long after", raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (false, ruled.clone()));
    // The same bytes in an account another program owns.
    for tag in [RULE, FADE] {
        let x = Address::new_unique();
        svm.set_account(x, Account { lamports: 1_000_000_000, data: opened.clone(), owner: Address::new_unique(),
            executable: false, rent_epoch: 0 }).unwrap();
        check(&format!("refused: instruction {tag} on a live market owned by another program"),
            raw(&mut svm, x, &authority, true, tag, [0; 3]) == (false, opened.clone()));
    }
    // A live market whose stored half-life is zero cannot come from `open`; the program still refuses to divide by it.
    for tag in [RULE, FADE] {
        let x = Address::new_unique();
        let data = layout(&authority, 15_000_000, 8_000, 0, T0, 15_000_000, LIVE);
        svm.set_account(x, Account { lamports: 1_000_000_000, data: data.clone(), owner: program, executable: false,
            rent_epoch: 0 }).unwrap();
        check(&format!("refused: instruction {tag} on a market with a stored half-life of zero"),
            raw(&mut svm, x, &authority, true, tag, [0; 3]) == (false, data));
    }

    // ---- fade, at the second the price crosses 0.5 ----
    // The first second at which a never-traded market is at or below 0.5 (the price never rises).
    let crossing = |opening: u64, half: u64| {
        let (mut lo, mut hi) = (0u64, 40 * half);
        assert!(touch(opening, half, hi).1 && !touch(opening, half, lo).1);
        while hi - lo > 1 { let mid = lo + (hi - lo) / 2; if touch(opening, half, mid).1 { hi = mid } else { lo = mid } }
        hi
    };
    for (opening, slope, half) in [(15_000_000u64, 8_000u64, 86_400u64), (99_000_000, 1_000_000, 60), (99_000_000, 0, 1),
            (20_000_000, 5, 3_600), (600_000, 0, 4_294_967_295), (99_000_000, 3, 4_294_967_295)] {
        let m = new_market(&mut svm, opening, slope, half);
        let live = layout(&authority, opening, slope, half, T0, opening, LIVE);
        let t = crossing(opening, half);
        let (p, _, mark) = touch(opening, half, t);
        set_time(&mut svm, T0 + t - 1);
        check(&format!("refused: fade one second before the price reaches 0.5 (opens at {opening}, half-life {half})"),
            raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (false, live.clone()));
        set_time(&mut svm, T0 + t);
        check(&format!("refused: rule once the price is at 0.5 or below ({p} after {t} s)"),
            raw(&mut svm, m, &authority, true, RULE, [0; 3]) == (false, live.clone()));
        let faded = layout(&authority, opening, slope, half, T0, mark, FADED);
        check(&format!("fade: anyone, unsigned, at {p}; the mark stops at {mark}"),
            raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (true, faded.clone()));
        check("refused: fade twice", raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (false, faded.clone()));
        check("refused: rule a faded market", raw(&mut svm, m, &authority, true, RULE, [0; 3]) == (false, faded.clone()));
        check("refused: open a faded market", raw(&mut svm, m, &authority, true, OPEN, [opening, slope, half]) == (false, faded.clone()));
        // The second before, the authority can still rule a market of the same line.
        let m = new_market(&mut svm, opening, slope, half);
        set_time(&mut svm, T0 + t - 1);
        check("rule: still possible one second before the price reaches 0.5",
            raw(&mut svm, m, &authority, true, RULE, [0; 3]) == (true, layout(&authority, opening, slope, half, T0, TOP, REAL)));
    }
    let m = new_market(&mut svm, 15_000_000, 8_000, 86_400);
    let live = layout(&authority, 15_000_000, 8_000, 86_400, T0, 15_000_000, LIVE);
    set_time(&mut svm, T0 + 5_000_000);
    check("refused: fade with the market not writable", {
        let accounts = vec![AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(stranger.pubkey(), false)];
        !submit(&mut svm, accounts, None, words(FADE, [0; 3])) && svm.get_account(&m).unwrap().data == live
    });
    check("refused: the market given as both accounts", {
        let accounts = vec![AccountMeta::new(m, false), AccountMeta::new(m, false)];
        !submit(&mut svm, accounts, None, words(FADE, [0; 3])) && svm.get_account(&m).unwrap().data == live
    });
    check("refused: only one account", {
        !submit(&mut svm, vec![AccountMeta::new(m, false)], None, words(FADE, [0; 3])) && svm.get_account(&m).unwrap().data == live
    });
    check("fade: the bleed is zero after twenty half-lives and more; the mark is 0",
        raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (true, layout(&authority, 15_000_000, 8_000, 86_400, T0, 0, FADED)));
    // A clock behind the open time counts as no time passed.
    let m = new_market(&mut svm, 15_000_000, 8_000, 86_400);
    set_time(&mut svm, T0 - 1_000_000);
    check("refused: fade with the clock behind the open time", raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (false, live.clone()));
    check("rule: with the clock behind the open time the price is the opening level",
        raw(&mut svm, m, &authority, true, RULE, [0; 3]) == (true, layout(&authority, 15_000_000, 8_000, 86_400, T0, TOP, REAL)));
    // A market that opens at 0.5 or below is faded from the start.
    let m = new_market(&mut svm, 500_000, 8_000, 86_400);
    check("refused: rule a market that opened at 0.5", raw(&mut svm, m, &authority, true, RULE, [0; 3])
        == (false, layout(&authority, 500_000, 8_000, 86_400, T0, 500_000, LIVE)));
    check("fade: a market that opened at 0.5, in its first second",
        raw(&mut svm, m, &stranger, false, FADE, [0; 3]) == (true, layout(&authority, 500_000, 8_000, 86_400, T0, 500_000, FADED)));

    // ---- every row Lean evaluated, and a sweep, against the chain ----
    // Open at T0, move the clock, try to fade. If the rules say faded: accepted, with the rules' mark. If not:
    // refused, and the authority can rule instead.
    let one = |svm: &mut LiteSVM, opening: u64, half: u64, el: u64| {
        let slope = (opening ^ half) % 1_000_001;
        let m = new_market(svm, opening, slope, half);
        set_time(svm, T0 + el);
        let (_, faded, mark) = touch(opening, half, el);
        let got = raw(svm, m, &stranger, false, FADE, [0; 3]);
        if faded {
            got == (true, layout(&authority, opening, slope, half, T0, mark, FADED))
        } else {
            got == (false, layout(&authority, opening, slope, half, T0, opening, LIVE))
                && raw(svm, m, &authority, true, RULE, [0; 3]) == (true, layout(&authority, opening, slope, half, T0, TOP, REAL))
        }
    };
    let mut bad = 0;
    for &(o, h, el, _, _, _) in FROM_LEAN { if !one(&mut svm, o, h, el) { bad += 1; println!("  differs: {o} {h} {el}"); } }
    check(&format!("the chain agrees with Lean on all {} evaluated rows", FROM_LEAN.len()), bad == 0);

    let mut rng = Rng(0x5005_0000_0000_0001);
    let openings = [0u64, 1, 499_999, 500_000, 500_001, 1_000_000, 15_000_000, 98_999_999, 99_000_000];
    let halves = [1u64, 2, 3, 59, 60, 3_600, 86_400, 86_401, 4_294_967_294, 4_294_967_295];
    let (mut n, mut bad, mut fades) = (0, 0, 0);
    for i in 0..3000 {
        let opening = if i % 3 == 0 { openings[rng.below(9) as usize] } else { rng.below(99_000_001) };
        let half = if i % 2 == 0 { halves[rng.below(10) as usize] } else { let bits = 1 + rng.below(32); 1 + rng.below(1 << bits) };
        // Seconds: around a whole number of half-lives, around the crossing, around the mark's 5941, or anywhere.
        let el = match i % 5 {
            0 => (half * rng.below(25)).saturating_add(rng.below(3)).saturating_sub(1),
            1 if opening > 500_000 => { let t = crossing(opening, half); t.saturating_add(rng.below(5)).saturating_sub(2) }
            2 => 5_938 + rng.below(6),
            3 => rng.below(40 * half + 2),
            _ => rng.next() >> rng.below(64),
        };
        let el = el.min(u64::MAX - T0);
        n += 1;
        if touch(opening, half, el).1 { fades += 1; }
        if !one(&mut svm, opening, half, el) { bad += 1; if bad < 10 { println!("  differs: {opening} {half} {el}"); } }
    }
    check(&format!("the chain agrees with the rules on {n} more markets ({fades} of them faded)"), bad == 0);

    std::process::exit(if pass { 0 } else { 1 });
}
