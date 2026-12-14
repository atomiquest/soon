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

fn main() {
    let so = std::env::args().nth(1).expect("usage: soon-tests <program.so>");
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let oracle = Keypair::new();
    let impostor = Keypair::new();

    // A live market whose authority is `oracle`, at the given heat.
    let new_market = |svm: &mut LiteSVM, heat: u64| {
        let market = Address::new_unique();
        let mut data = oracle.pubkey().to_bytes().to_vec();
        data.extend_from_slice(&heat.to_le_bytes());
        data.extend_from_slice(&0u64.to_le_bytes());
        svm.set_account(market, Account { lamports: 1_000_000_000, data, owner: program, executable: false,
            rent_epoch: 0 }).unwrap();
        market
    };
    // Send one instruction; returns (accepted, heat, status) afterwards.
    let send = |svm: &mut LiteSVM, market: Address, who: &Keypair, signs: bool, tag: u64, value: u64| {
        let mut data = tag.to_le_bytes().to_vec();
        data.extend_from_slice(&value.to_le_bytes());
        let ix = Instruction { program_id: program, data,
            accounts: vec![AccountMeta::new(market, false), AccountMeta { pubkey: who.pubkey(), is_signer: signs,
                is_writable: false }] };
        let signers: Vec<&Keypair> = if signs { vec![&payer, who] } else { vec![&payer] };
        let tx = Transaction::new(&signers, Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
        let ok = svm.send_transaction(tx).is_ok();
        svm.expire_blockhash();
        let d = svm.get_account(&market).unwrap().data;
        (ok, u64::from_le_bytes(d[32..40].try_into().unwrap()), u64::from_le_bytes(d[40..48].try_into().unwrap()))
    };
    let mut pass = true;
    let mut check = |name: &str, c: bool| { println!("{} {name}", if c { "ok  " } else { "FAIL" }); pass &= c; };

    let m = new_market(&mut svm, 100);
    check("oracle posts heat 412", send(&mut svm, m, &oracle, true, POST, 412) == (true, 412, 0));
    check("refused: signer is not the market's oracle", send(&mut svm, m, &impostor, true, POST, 1) == (false, 412, 0));
    check("refused: oracle did not sign", send(&mut svm, m, &oracle, false, POST, 1) == (false, 412, 0));
    check("refused: unknown instruction", send(&mut svm, m, &oracle, true, 9, 1) == (false, 412, 0));
    check("confirm doubles the heat and settles", send(&mut svm, m, &oracle, true, CONFIRM, 0) == (true, 824, 1));
    check("refused: post after confirmation", send(&mut svm, m, &oracle, true, POST, 5) == (false, 824, 1));
    check("refused: deny after confirmation", send(&mut svm, m, &oracle, true, DENY, 0) == (false, 824, 1));

    let m = new_market(&mut svm, 412);
    check("deny cuts the heat to a fifth and settles", send(&mut svm, m, &oracle, true, DENY, 0) == (true, 82, 2));
    check("refused: confirm after denial", send(&mut svm, m, &oracle, true, CONFIRM, 0) == (false, 82, 2));

    let m = new_market(&mut svm, 31);
    check("delist settles at the last heat", send(&mut svm, m, &oracle, true, DELIST, 0) == (true, 31, 3));
    check("refused: post after delisting", send(&mut svm, m, &oracle, true, POST, 500) == (false, 31, 3));

    let m = new_market(&mut svm, u64::MAX);
    check("refused: confirm that would overflow", send(&mut svm, m, &oracle, true, CONFIRM, 0) == (false, u64::MAX, 0));

    std::process::exit(if pass { 0 } else { 1 });
}
