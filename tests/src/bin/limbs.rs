// The limb arithmetic of Soon/Limbs.lean, compiled by lean-svm (LimbsProgram.lean), against Rust's own u128 and i128:
//   cargo run --release --manifest-path tests/Cargo.toml --bin limbs -- build/limbs.so
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

/// What the program should leave in the account: (lo, hi, flag).
fn expect(tag: u64, a: u128, b: u128, c: u64, d: u64) -> (u64, u64, u64) {
    let words = |v: u128, flag: u64| (v as u64, (v >> 64) as u64, flag);
    let opt = |v: Option<u128>| v.map_or((0, 0, 0), |v| words(v, 1));
    match tag {
        0 => opt(a.checked_add(b)),
        1 => opt(a.checked_sub(b)),
        2 => (0, 0, (a < b) as u64),
        3 => (0, 0, (a <= b) as u64),
        4 => words(a.min(b), 1),
        5 => (0, 0, (a == 0) as u64),
        // The same words read as signed.
        6 => opt((a as i128).checked_add(b as i128).map(|v| v as u128)),
        7 => opt((a as i128).checked_sub(b as i128).map(|v| v as u128)),
        8 => opt((a as i128).checked_neg().map(|v| v as u128)),
        9 => opt((a as i128).checked_abs().map(|v| v as u128)),
        10 => words((a as i128).unsigned_abs(), 1),
        11 => (0, 0, ((a as i128) < (b as i128)) as u64),
        12 => (0, 0, ((a as i128) <= (b as i128)) as u64),
        13 => (0, 0, ((a as i128) < 0) as u64),
        14 => opt(i128::try_from(a).ok().map(|v| v as u128)),
        15 => opt(u128::try_from(a as i128).ok()),
        // Multiply and divide.
        16 => words((a as u64 as u128) * (b as u64 as u128), 1),
        17 => opt(a.checked_mul(b as u64 as u128)),
        18 => words(a / 1_000_000, 1),
        19 => {
            let (entry, oracle) = (b as u64 as i128, (b >> 64) as u64 as i128);
            opt((oracle - entry).checked_mul(a as i128).map(|p| (p / 1_000_000) as u128))
        }
        20 => {
            let negative = b as u64 != 0;
            let limit = 1u128 << 127;
            opt(if negative { (a <= limit).then(|| (a as i128).wrapping_neg() as u128) } else { (a < limit).then_some(a) })
        }
        21 => opt(a.checked_mul(b)),
        22 => {
            // The true products, or None where one is 2^128 or more.
            let (pos, equity) = (a as i128, b as i128);
            let scale = c as u128 * d as u128; // below 2^128
            let need = if scale == 0 { Some(0) } else { pos.unsigned_abs().checked_mul(scale) };
            let avail = if equity < 0 { Some(0) } else { (equity as u128).checked_mul(10_000_000_000) };
            match (need, avail) {
                (Some(n), Some(v)) => ((n <= v && equity >= 0) as u64, 0, 1),
                _ => (0, 0, 0),
            }
        }
        23 => {
            // a + b + (c, d), exactly, by a different route than the program: high and low halves apart.
            let m = ((d as u128) << 64 | c as u128) as i128;
            let lo = (a as u64 as u128) + (b as u64 as u128) + (m as u64 as u128);
            let hi = (a >> 64) as i128 + ((b as i128) >> 64) + (m >> 64) + (lo >> 64) as i128;
            if hi >= -(1i128 << 63) && hi < (1i128 << 63) { words(((hi as u128) << 64) | (lo as u64 as u128), 1) } else { (0, 0, 0) }
        }
        24 => words(a.saturating_sub(b), 1),
        _ => unreachable!(),
    }
}

const NAMES: [&str; 25] = ["add?", "sub?", "lt", "le", "min", "isZero", "signed add?", "signed sub?", "neg?", "abs?",
    "natAbs", "signed lt", "signed le", "isNeg", "ofW?", "toW?", "mulWide", "mulWord?", "div1e6", "markPnl?",
    "ofSignMag?", "mul128?", "marginOk?", "equity?", "tsub"];

fn main() {
    let so = std::env::args().nth(1).expect("usage: limbs <limbs.so>");
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
    let out = Address::new_unique();
    svm.set_account(out, Account { lamports: 1_000_000_000, data: vec![0; 24], owner: program, executable: false,
        rent_epoch: 0 }).unwrap();

    // Words where carries and borrows happen, and every pair of them as (lo, hi).
    let edge: [u64; 7] = [0, 1, 2, u64::MAX, u64::MAX - 1, 1 << 63, (1 << 63) - 1];
    let mut values: Vec<u128> = Vec::new();
    for hi in edge { for lo in edge { values.push(((hi as u128) << 64) | lo as u128); } }
    let mut pairs: Vec<(u128, u128)> = Vec::new();
    for &a in &values { for &b in &values { pairs.push((a, b)); } }
    // And random values (xorshift, fixed seed: the run is reproducible).
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = || { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state };
    for _ in 0..600 {
        let a = ((next() as u128) << 64) | next() as u128;
        let b = ((next() as u128) << 64) | next() as u128;
        pairs.push((a, b));
        pairs.push((a, a));
        pairs.push((a >> 64, b >> 64));
        pairs.push((a, b >> 64));
    }
    // Sizes the engine sees: a position up to 1e14 either way, prices up to 1e12 (b.lo the entry, b.hi the oracle).
    for _ in 0..600 {
        let pos = (next() % 100_000_000_000_000) as i128 * if next() & 1 == 0 { 1 } else { -1 };
        let prices = (next() % 1_000_000_000_000) as u128 | (((next() % 1_000_000_000_000) as u128) << 64);
        pairs.push((pos as u128, prices));
    }
    // And positions that put price difference × position right at the edge of a signed 128-bit value.
    for _ in 0..300 {
        let (entry, oracle) = (next() >> 24, next() >> 24);
        let diff = (oracle as i128 - entry as i128).unsigned_abs().max(1);
        for delta in [-1i128, 0, 1] {
            let pos = ((1u128 << 127) / diff) as i128 + delta;
            let prices = entry as u128 | ((oracle as u128) << 64);
            pairs.push((pos as u128, prices));
            pairs.push((pos.wrapping_neg() as u128, prices));
        }
    }
    // Every pair gets two more words (c, d), cycling through small, engine-sized and extreme values.
    let extra: [u64; 9] = [0, 1, 500, 2_000, 10_000, 1_000_000_000_000, u64::MAX, 1 << 32, 3];
    let mut cases: Vec<(u128, u128, u64, u64)> =
        pairs.iter().enumerate().map(|(i, &(a, b))| (a, b, extra[i % 9], extra[(i / 9 + i) % 9])).collect();
    // The margin comparison at engine sizes: position up to 1e14, price up to 1e12, a real margin, and an
    // equity one below, at and one above what the position needs (and its negative).
    for _ in 0..500 {
        let pos = (next() % 100_000_000_000_000) as i128 * if next() & 1 == 0 { 1 } else { -1 };
        let price = next() % 1_000_000_000_000;
        let bps = [500u64, 2_000, 5_000, 10_000][(next() % 4) as usize];
        let need = pos.unsigned_abs() * price as u128 * bps as u128;
        for delta in [-1i128, 0, 1] {
            let equity = (need / 10_000_000_000) as i128 + delta;
            cases.push((pos as u128, equity as u128, price, bps));
            cases.push((pos as u128, equity.wrapping_neg() as u128, price, bps));
        }
    }
    // The equity sum where one part alone would not fit a signed value but the total does, and at both edges.
    for (cap, pnl, m) in [
        (1u128 << 127, -5i128, 0i128), (u128::MAX, i128::MIN, 0), (u128::MAX, i128::MIN, i128::MIN), (u128::MAX, i128::MIN, -1),
        (0, i128::MIN, 0), (0, i128::MIN, -1), (0, i128::MAX, 0), (0, i128::MAX, 1), (1, i128::MAX, 0), (1 << 127, i128::MIN, i128::MAX),
        (u128::MAX, i128::MAX, i128::MAX), (1 << 127, -1, 0), ((1 << 127) - 1, 0, 0), (1 << 127, 0, 0), (1 << 127, i128::MIN, 0),
    ] {
        cases.push((cap, pnl as u128, m as u64, ((m as u128) >> 64) as u64));
    }
    // And equities at the edge of what fits when multiplied by 1e10.
    for delta in [-2i128, -1, 0, 1, 2] {
        let edge = (u128::MAX / 10_000_000_000) as i128 + delta;
        cases.push((1, edge as u128, 1, 1));
        cases.push((0, edge as u128, 0, 0));
    }

    let mut pass = true;
    let mut counter = 0u64; // makes every transaction different, so none is refused as a repeat
    for tag in 0..NAMES.len() as u64 {
        let mut bad = 0u32;
        for &(a, b, c, d) in &cases {
            let mut data = tag.to_le_bytes().to_vec();
            counter += 1;
            for w in [a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64, c, d, counter] { data.extend_from_slice(&w.to_le_bytes()); }
            let ix = Instruction { program_id: program, data, accounts: vec![AccountMeta::new(out, false)] };
            let tx = Transaction::new(&[&payer], Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
            let ok = svm.send_transaction(tx).is_ok();
            let bytes = svm.get_account(&out).unwrap().data;
            let word = |i: usize| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
            let got = (word(0), word(8), word(16));
            if !ok || got != expect(tag, a, b, c, d) {
                if bad < 3 { println!("     {}: a={a:#x} b={b:#x} c={c} d={d} got {got:?} want {:?} (accepted: {ok})", NAMES[tag as usize], expect(tag, a, b, c, d)); }
                bad += 1;
            }
        }
        println!("{} {} agrees with Rust on {} cases", if bad == 0 { "ok  " } else { "FAIL" }, NAMES[tag as usize], cases.len());
        pass &= bad == 0;
    }

    // Refusals.
    let mut refuse = |name: &str, tag: u64, len: usize, owner: Address, acc_len: usize| {
        let acc = Address::new_unique();
        svm.set_account(acc, Account { lamports: 1_000_000_000, data: vec![0; acc_len], owner, executable: false,
            rent_epoch: 0 }).unwrap();
        let mut data = tag.to_le_bytes().to_vec();
        data.resize(len, 0);
        let ix = Instruction { program_id: program, data, accounts: vec![AccountMeta::new(acc, false)] };
        let tx = Transaction::new(&[&payer], Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
        let refused = svm.send_transaction(tx).is_err() && svm.get_account(&acc).unwrap().data == vec![0; acc_len];
        svm.expire_blockhash();
        println!("{} refused: {name}", if refused { "ok  " } else { "FAIL" });
        pass &= refused;
    };
    refuse("unknown tag", 99, 64, program, 24);
    refuse("instruction data too short", 0, 56, program, 24);
    refuse("account owned by another program", 0, 64, Address::new_unique(), 24);
    refuse("account data of the wrong length", 0, 64, program, 32);

    std::process::exit(if pass { 0 } else { 1 });
}
