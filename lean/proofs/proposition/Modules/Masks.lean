import Mathlib
namespace Smooth
def mask (w : ℕ) : ℕ → ℕ
  | 0 => 2^w-1
  | n+1 => let x := mask w n; x ||| x <<< (2*w*2^n)

theorem laneMask_bits (w n j i : ℕ) (hi : i < 2*w) :
    (mask w n).testBit (2*w*j+i) = true ↔ j < 2^n ∧ i < w := by
  induction n generalizing j with
  | zero =>
    rw [mask,Nat.testBit_two_pow_sub_one,decide_eq_true_iff,pow_zero]
    cases j <;> simp only [Nat.mul_succ,Nat.mul_zero] <;> omega
  | succ n ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_iff,ih,pow_succ]
    by_cases hj : j < 2^n
    · have h := Nat.mul_le_mul_left (2*w) (show j+1 ≤ 2^n from hj)
      rw [Nat.mul_succ] at h
      omega
    have e : 2*w*j+i-2*w*2^n = 2*w*(j-2^n)+i := by
      have a := Nat.mul_le_mul_left (2*w) (le_of_not_gt hj)
      rw [Nat.mul_sub_left_distrib]
      omega
    have b := Nat.mul_le_mul_left (2*w) (le_of_not_gt hj)
    rw [e,ih]
    omega
end Smooth
