// The heat oracle in LiteSVM (Agave's runtime): cargo run --release --manifest-path tests/Cargo.toml -- build/soon.so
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

const POST: u64 = 0;
const CONFIRM: u64 = 1;
const DENY: u64 = 2;
const DELIST: u64 = 3;
const INIT: u64 = 4;

// Status words (Soon.Status.code): 0 is an account nobody initialized.
const LIVE: u64 = 1;
const CONFIRMED: u64 = 2;
const DENIED: u64 = 3;
const DELISTED: u64 = 4;

fn main() {
    let so = std::env::args().nth(1).expect("usage: soon-tests <program.so>");
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let oracle = Keypair::new();
    let impostor = Keypair::new();

    // An account as the System program leaves it after an allocation: `len` zero bytes, owned by `owner`.
    let blank = |svm: &mut LiteSVM, owner: Address, len: usize| {
        let market = Address::new_unique();
        svm.set_account(market, Account { lamports: 1_000_000_000, data: vec![0; len], owner, executable: false,
            rent_epoch: 0 }).unwrap();
        market
    };
    // Send one instruction; returns whether it was accepted and the market's data afterwards.
    let raw = |svm: &mut LiteSVM, market: Address, who: &Keypair, signs: bool, tag: u64, value: u64| {
        let mut data = tag.to_le_bytes().to_vec();
        data.extend_from_slice(&value.to_le_bytes());
        let ix = Instruction { program_id: program, data,
            accounts: vec![AccountMeta::new(market, false), AccountMeta { pubkey: who.pubkey(), is_signer: signs,
                is_writable: false }] };
        let signers: Vec<&Keypair> = if signs { vec![&payer, who] } else { vec![&payer] };
        let tx = Transaction::new(&signers, Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
        let ok = svm.send_transaction(tx).is_ok();
        svm.expire_blockhash();
        (ok, svm.get_account(&market).unwrap().data)
    };
    // The same, for a 48-byte market; returns (accepted, heat, status) afterwards.
    let send = |svm: &mut LiteSVM, market: Address, who: &Keypair, signs: bool, tag: u64, value: u64| {
        let (ok, d) = raw(svm, market, who, signs, tag, value);
        (ok, u64::from_le_bytes(d[32..40].try_into().unwrap()), u64::from_le_bytes(d[40..48].try_into().unwrap()))
    };
    // What a market's 48 bytes should be.
    let layout = |authority: &Keypair, heat: u64, status: u64| {
        let mut d = authority.pubkey().to_bytes().to_vec();
        d.extend_from_slice(&heat.to_le_bytes());
        d.extend_from_slice(&status.to_le_bytes());
        d
    };
    // A live market whose authority is `oracle`, at the given heat: created by `init`, then one post.
    let new_market = |svm: &mut LiteSVM, heat: u64| {
        let market = blank(svm, program, 48);
        assert!(send(svm, market, &oracle, true, INIT, 0) == (true, 0, LIVE), "init failed");
        assert!(send(svm, market, &oracle, true, POST, heat) == (true, heat, LIVE), "first post failed");
        market
    };
    let mut pass = true;
    let mut check = |name: &str, c: bool| { println!("{} {name}", if c { "ok  " } else { "FAIL" }); pass &= c; };

    let m = blank(&mut svm, program, 48);
    check("refused: post to a market nobody initialized", raw(&mut svm, m, &oracle, true, POST, 7) == (false, vec![0; 48]));
    check("refused: init the signer did not sign", raw(&mut svm, m, &oracle, false, INIT, 0) == (false, vec![0; 48]));
    check("init stores the signer as authority, heat 0, live",
        raw(&mut svm, m, &oracle, true, INIT, 0) == (true, layout(&oracle, 0, LIVE)));
    check("refused: init twice", raw(&mut svm, m, &oracle, true, INIT, 0) == (false, layout(&oracle, 0, LIVE)));
    check("refused: init twice, by someone else", raw(&mut svm, m, &impostor, true, INIT, 0) == (false, layout(&oracle, 0, LIVE)));
    check("the initialized market takes its oracle's post", send(&mut svm, m, &oracle, true, POST, 9) == (true, 9, LIVE));
    check("refused: init after a post", raw(&mut svm, m, &impostor, true, INIT, 0) == (false, layout(&oracle, 9, LIVE)));
    check("delist settles the market", send(&mut svm, m, &oracle, true, DELIST, 0) == (true, 9, DELISTED));
    check("refused: init a settled market", raw(&mut svm, m, &impostor, true, INIT, 0) == (false, layout(&oracle, 9, DELISTED)));

    let m = blank(&mut svm, Address::new_unique(), 48);
    check("refused: init an account owned by another program", raw(&mut svm, m, &oracle, true, INIT, 0) == (false, vec![0; 48]));
    let m = blank(&mut svm, program, 47);
    check("refused: init with 47 bytes of data", raw(&mut svm, m, &oracle, true, INIT, 0) == (false, vec![0; 47]));
    let m = blank(&mut svm, program, 56);
    check("refused: init with 56 bytes of data", raw(&mut svm, m, &oracle, true, INIT, 0) == (false, vec![0; 56]));
    let m = blank(&mut svm, program, 0);
    check("refused: init with no data", raw(&mut svm, m, &oracle, true, INIT, 0) == (false, vec![]));
    // Status zero is not enough: every one of the 48 bytes must be zero.
    for at in [0usize, 31, 32, 39] {
        let m = Address::new_unique();
        let mut data = vec![0u8; 48];
        data[at] = 1;
        svm.set_account(m, Account { lamports: 1_000_000_000, data: data.clone(), owner: program, executable: false,
            rent_epoch: 0 }).unwrap();
        check(&format!("refused: init with byte {at} not zero"), raw(&mut svm, m, &oracle, true, INIT, 0) == (false, data));
    }

    let m = new_market(&mut svm, 100);
    check("oracle posts heat 412", send(&mut svm, m, &oracle, true, POST, 412) == (true, 412, LIVE));
    check("refused: signer is not the market's oracle", send(&mut svm, m, &impostor, true, POST, 1) == (false, 412, LIVE));
    check("refused: oracle did not sign", send(&mut svm, m, &oracle, false, POST, 1) == (false, 412, LIVE));
    check("refused: unknown instruction", send(&mut svm, m, &oracle, true, 9, 1) == (false, 412, LIVE));
    check("confirm doubles the heat and settles", send(&mut svm, m, &oracle, true, CONFIRM, 0) == (true, 824, CONFIRMED));
    check("refused: post after confirmation", send(&mut svm, m, &oracle, true, POST, 5) == (false, 824, CONFIRMED));
    check("refused: deny after confirmation", send(&mut svm, m, &oracle, true, DENY, 0) == (false, 824, CONFIRMED));

    let m = new_market(&mut svm, 412);
    check("deny cuts the heat to a fifth and settles", send(&mut svm, m, &oracle, true, DENY, 0) == (true, 82, DENIED));
    check("refused: confirm after denial", send(&mut svm, m, &oracle, true, CONFIRM, 0) == (false, 82, DENIED));

    let m = new_market(&mut svm, 31);
    check("delist settles at the last heat", send(&mut svm, m, &oracle, true, DELIST, 0) == (true, 31, DELISTED));
    check("refused: post after delisting", send(&mut svm, m, &oracle, true, POST, 500) == (false, 31, DELISTED));

    let m = new_market(&mut svm, u64::MAX);
    check("refused: confirm that would overflow", send(&mut svm, m, &oracle, true, CONFIRM, 0) == (false, u64::MAX, LIVE));

    std::process::exit(if pass { 0 } else { 1 });
}
