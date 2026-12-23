//! Balances that many lanes update at once without locks.
//!
//! Every lane has its own column of credits, and only the thread applying that lane writes to it.
//! An account's debits are written only by the account's home lane. A balance is the genesis amount
//! plus all credits minus the debits, so it does not matter in which order lanes are applied.
//!
//! Cells count everything that ever moved, so they may wrap around. The difference is still right,
//! because a real balance always fits: the total supply is far below `2^63`.

use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

use super::ACCOUNTS;

/// One number per account.
pub struct Column(Box<[AtomicU64; ACCOUNTS]>);

impl Column {
    fn new() -> Self {
        let cells: Box<[AtomicU64]> = (0..ACCOUNTS).map(|_| AtomicU64::new(0)).collect();
        Self(
            cells
                .try_into()
                .unwrap_or_else(|_| unreachable!("length is ACCOUNTS")),
        )
    }

    pub fn cells(&self) -> &[AtomicU64; ACCOUNTS] {
        &self.0
    }

    pub fn get(&self, account: u16) -> u64 {
        self.0[usize::from(account)].load(Relaxed)
    }

    pub fn set(&self, account: u16, value: u64) {
        self.0[usize::from(account)].store(value, Relaxed);
    }

    /// Only the single writer of this cell may call this.
    pub fn add(&self, account: u16, amount: u64) {
        self.set(account, self.get(account).wrapping_add(amount));
    }

    pub fn sub(&self, account: u16, amount: u64) {
        self.set(account, self.get(account).wrapping_sub(amount));
    }
}

/// Balances of every account on one node.
pub struct Ledger {
    genesis: Column,
    supply: u64,
    /// Credits applied by each lane.
    pub credits: Vec<Column>,
    /// Debits of batches this node has checked, including ones that are not ordered yet.
    pub reserved: Column,
    /// Debits of ordered batches, including runs that have not taken effect.
    pub ordered: Column,
    /// Debits of runs that took effect.
    pub paid: Column,
}

impl Ledger {
    pub fn new(lanes: usize) -> Self {
        Self {
            genesis: Column::new(),
            supply: 0,
            credits: (0..lanes).map(|_| Column::new()).collect(),
            reserved: Column::new(),
            ordered: Column::new(),
            paid: Column::new(),
        }
    }

    /// Give `account` its genesis amount. Fails if the supply would exceed `max_supply`.
    pub fn fund(&mut self, account: u16, amount: u64, max_supply: u64) -> bool {
        match self.supply.checked_add(amount) {
            Some(supply) if supply <= max_supply => {
                self.supply = supply;
                self.genesis.add(account, amount);
                true
            }
            _ => false,
        }
    }

    pub fn supply(&self) -> u64 {
        self.supply
    }

    fn after(&self, account: u16, debits: &Column) -> i64 {
        let credits = self.credits.iter().map(|lane| lane.get(account));
        let received = credits.fold(self.genesis.get(account), u64::wrapping_add);
        received.wrapping_sub(debits.get(account)) as i64
    }

    /// What `account` can still spend. Reading while other lanes add credits only makes this too
    /// low, never too high.
    pub fn spendable(&self, account: u16) -> i64 {
        self.after(account, &self.reserved)
    }

    /// Balance after every run that took effect.
    pub fn balance(&self, account: u16) -> i64 {
        self.after(account, &self.paid)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn balance_is_right_when_the_running_totals_wrap() {
        let mut ledger = Ledger::new(2);
        assert!(ledger.fund(1, 100, 100));
        assert!(!ledger.fund(2, 1, 100), "supply cap");
        ledger.credits[0].set(1, u64::MAX - 10);
        ledger.paid.set(1, u64::MAX - 10);
        ledger.reserved.set(1, u64::MAX - 10);
        ledger.credits[1].add(1, 7);
        ledger.credits[0].add(1, 40);
        ledger.paid.add(1, 60);
        assert_eq!(ledger.balance(1), 87);
        ledger.reserved.add(1, 150);
        assert_eq!(
            ledger.spendable(1),
            -3,
            "an overdraft shows as negative, not as a huge balance"
        );
    }
}
