// Runs one small program built by lean-svm and prints what it leaves in its account
// (docs/lean-svm-bugs.md, scripts/lean-svm-bugs.sh):
//   cargo run --release --manifest-path tests/Cargo.toml --bin repro -- <program.so> <word> <word> ...
// The words (decimal u64) are the instruction data. The account has 16 bytes: two u64 words.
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

fn main() {
    let mut args = std::env::args().skip(1);
    let so = args.next().expect("usage: repro <program.so> <word>...");
    let words: Vec<u64> = args.map(|w| w.parse().expect("a u64")).collect();
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let out = Address::new_unique();
    svm.set_account(out, Account { lamports: 1_000_000_000, data: vec![0; 16], owner: program, executable: false,
        rent_epoch: 0 }).unwrap();
    let data: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let ix = Instruction { program_id: program, accounts: vec![AccountMeta::new(out, false)], data };
    let tx = Transaction::new(&[&payer], Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(_) => {
            let d = svm.get_account(&out).unwrap().data;
            let w = |i: usize| u64::from_le_bytes(d[i..i + 8].try_into().unwrap());
            println!("compiled program: {} {}", w(0), w(8));
        }
        Err(e) => println!("compiled program: failed, {:?}", e.err),
    }
}
