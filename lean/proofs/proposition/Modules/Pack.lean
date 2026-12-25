import Lanes
import Masks
namespace Smooth
def pack (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | n+1, r =>
    let y := pack x n (r+1)
    let m := mask (2^n) r
    (y &&& m) + ((y >>> (2^n)) &&& m)

theorem pack_spec (x n r j : ℕ) (hj : j < 2^r) :
    lane (pack x n r) (2^n*j) (2^n) =
    Nat.count (fun i => x.testBit (2^n*j+i) = true) (2^n) := by
  induction n generalizing r j with
  | zero =>
    simp only [pack,lane,pow_zero,one_mul,pow_one,Nat.count_one,add_zero]
    have h : (x >>> j) % 2 = 1 ↔ (x >>> j).testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero
    rw [Nat.testBit_shiftRight,add_zero] at h
    split
    · exact h.mpr (by assumption)
    have t : (x >>> j) % 2 ≠ 1 := mt h.mp (by assumption)
    omega
  | succ n ih =>
    have a := ih (r+1) (2*j) (by rw [pow_succ]; omega)
    have b := ih (r+1) (2*j+1) (by rw [pow_succ]; omega)
    rw [show 2^n*(2*j)=2*2^n*j by ring] at a
    rw [show 2^n*(2*j+1)=2*2^n*j+2^n by ring] at b
    rw [pack,pow_succ',merge _ _ _ _ (by positivity) (by
      intro t ht i hi
      apply Bool.eq_iff_iff.mpr
      rw [laneMask_bits _ _ _ _ hi,decide_eq_true_iff]
      simp [show t < 2^r from lt_of_le_of_lt ht hj]),a,b]
    conv_rhs =>
      arg -1
      rw [two_mul]
    rw [Nat.count_add]
    simp only [add_assoc]

def population (x n : ℕ) := pack x n 0 % 2^(2^n)

theorem pop_spec (x n : ℕ) :
    population x n = Nat.count (fun i => x.testBit i = true) (2^n) := by
  simpa [population,lane] using pack_spec x n 0 0 (by decide)
end Smooth
