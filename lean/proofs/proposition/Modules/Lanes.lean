import Mathlib
namespace Smooth

def lane (x p w : ℕ) := (x >>> p) % 2^w

lemma lane_add (x y p w : ℕ) (h : x % 2^p + y % 2^p < 2^p) :
    lane (x+y) p w = (lane x p w + lane y p w) % 2^w := by
  simp only [lane,Nat.shiftRight_eq_div_pow]
  rw [Nat.add_div (by positivity : 0 < 2^p),ite_eq_right (not_le.mpr h),add_zero]
  exact Nat.add_mod _ _ _

lemma lane_mask (m x p w : ℕ) (h : ∀ i < 2*w, m.testBit (p+i) = decide (i<w)) :
    lane (x &&& m) p (2*w) = lane x p w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
  by_cases t : i < 2*w
  · rw [h i t]
    simp [t,Bool.and_comm]
  have n : ¬i<w := by omega
  simp [t,n]

lemma bound_mask (m x w : ℕ) (hw : 0 < w) (j : ℕ)
    (h : ∀ t < j, ∀ i < 2*w, m.testBit (2*w*t+i) = decide (i<w)) :
    2*((x &&& m) % 2^(2*w*j)) < 2^(2*w*j) := by
  cases j with
  | zero => simp [Nat.mod_one]
  | succ j =>
    let p := 2*w*j
    let y := x &&& m
    have f : y % 2^(p+2*w) / 2^p = lane x p w := by
      rw [pow_add,Nat.mod_mul_right_div_self,← Nat.shiftRight_eq_div_pow]
      exact lane_mask m x p w (h j (by omega))
    have b : lane x p w < 2^w := Nat.mod_lt _ (by positivity)
    have c : y % 2^(p+2*w) < 2^w * 2^p :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (f.trans_lt b)
    rw [Nat.mul_succ]
    change 2*(y % 2^(p+2*w)) < 2^(p+2*w)
    apply (Nat.mul_lt_mul_of_pos_left c (by decide : 0 < 2)).trans_le
    rw [← mul_assoc,← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma merge (m x w j : ℕ) (hw : 0 < w)
    (h : ∀ t ≤ j, ∀ i < 2*w, m.testBit (2*w*t+i) = decide (i<w)) :
    lane ((x &&& m) + ((x >>> w) &&& m)) (2*w*j) (2*w) =
      lane x (2*w*j) w + lane x (2*w*j+w) w := by
  have g := fun t (ht : t < j) => h t ht.le
  have a := bound_mask m x w hw j g
  have b := bound_mask m (x >>> w) w hw j g
  rw [lane_add _ _ _ _ (by omega),lane_mask _ _ _ _ (h j le_rfl),
      lane_mask _ _ _ _ (h j le_rfl)]
  unfold lane
  rw [← Nat.shiftRight_add, Nat.add_comm w (2*w*j)]
  apply Nat.mod_eq_of_lt
  have a' := Nat.mod_lt (x >>> (2*w*j)) (by positivity : 0 < 2^w)
  have b' := Nat.mod_lt (x >>> (2*w*j+w)) (by positivity : 0 < 2^w)
  have c : 2^w * 2 ≤ 2^(2*w) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega
end Smooth
