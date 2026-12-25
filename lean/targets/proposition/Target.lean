import Mathlib.Init

def zhouIsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def zhouPredecessor (p q : Nat) : Prop :=
  zhouIsPrime q ∧ q < p ∧ ∃ a b : Nat, p - q = 2 ^ a * 3 ^ b

def zhouPrimeAt (n p : Nat) : Prop :=
  zhouIsPrime p ∧ ∃ ps : List Nat, ps.Nodup ∧ ps.length = n ∧
    ∀ k : Nat, k ∈ ps ↔ zhouIsPrime k ∧ k ≤ p

def wishpool_target_prop : Prop :=
  ∀ n : Nat, 2 ≤ n → n ≤ 10 ^ 7 →
    ∃ p q : Nat, zhouPrimeAt n p ∧ zhouPredecessor p q
