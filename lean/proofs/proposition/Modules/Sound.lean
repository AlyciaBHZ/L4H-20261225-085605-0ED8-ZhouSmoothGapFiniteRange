import Mathlib
-- Adapted from KHudali17/open-math-agents, commit 53b2c46f25c9a86da2e8b9760f73f50e8c012ee5
-- reductions/oeis-a394660.R3.lean, Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Original credit @KHudali17 (claude-code, claude-opus-5-5).
-- Modified by Codex (GPT-6) for Lean4Human 0ED8. Extended the prime list,
-- block length, overlap, smooth offsets and range. Exposed sieve lemmas for counting.
namespace Smooth
theorem rep_bits (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w)) (l : ℕ) (_hl : 0 < l) :
    ∀ k j x, (∀ i, x.testBit i = true ↔ i % l = 0 ∧ i < l * 2^j) →
      ∀ i, (rep k (l * 2^j) x).testBit i = true ↔ i % l = 0 ∧ i < l * 2^(j+k) := by
  intro k
  induction k with
  | zero => intro j x hx i; simpa [hr0] using hx i
  | succ k ih =>
    intro j x hx i
    rw [hrs, show 2 * (l * 2^j) = l * 2^(j+1) by ring]
    rw [ih (j+1) (x ||| x <<< (l*2^j)) ?_ i, show j + 1 + k = j + (k+1) by ring]
    intro i
    have e : l * 2^(j+1) = 2 * (l*2^j) := by ring
    have hmod : (l * 2^j) % l = 0 := Nat.mul_mod_right l _
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_iff, hx, hx]
    generalize l * 2^j = t at hmod ⊢
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : i = (i - t) + t := by omega
        rw [this, Nat.add_mod, h1, hmod]; simp
    · rintro ⟨h1, h2⟩
      by_cases h : i < t
      · left; exact ⟨h1, h⟩
      · right
        refine ⟨by omega, Nat.sub_mod_eq_zero_of_mod_eq (by rw [h1, hmod]), by omega⟩

theorem rep_bits1 (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w)) (l : ℕ) (hl : 0 < l)
    (k i : ℕ) : (rep k l 1).testBit i = true ↔ i % l = 0 ∧ i < l * 2^k := by
  have := rep_bits rep hr0 hrs l hl k 0 1 ?_ i
  · simpa using this
  · intro i
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; simp [hl]
    · rintro ⟨h1, h2⟩
      simp only [pow_zero, mul_one] at h2
      rwa [Nat.mod_eq_of_lt h2] at h1

theorem off_dvd (l B : ℕ) (hl : 0 < l) : l ∣ B + (l - B % l) % l := by
  have hB := Nat.div_add_mod B l
  have hr := Nat.mod_lt B hl
  by_cases h0 : B % l = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact Nat.dvd_of_mod_eq_zero h0
  · rw [Nat.mod_eq_of_lt (by omega : l - B % l < l)]
    have : B + (l - B % l) = l * (B / l) + l := by omega
    rw [this]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) dvd_rfl

theorem off_le (l B i : ℕ) (hl : 0 < l) (h : l ∣ B + i) :
    (l - B % l) % l ≤ i ∧ l ∣ i - (l - B % l) % l := by
  have hB := Nat.div_add_mod B l
  have hi := Nat.div_add_mod i l
  have hr := Nat.mod_lt B hl
  have hu := Nat.mod_lt i hl
  have hd : l ∣ B % l + i % l := by
    have e : B + i = l * (B / l + i / l) + (B % l + i % l) := by rw [Nat.mul_add]; omega
    rw [e] at h
    exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).mp h
  obtain ⟨c, hc⟩ := hd
  have hi' : l ∣ i - i % l := by
    rw [show i - i % l = l * (i / l) by omega]; exact Nat.dvd_mul_right _ _
  rcases c with _ | _ | c
  · have h1 : B % l = 0 := by omega
    have h2 : i % l = 0 := by omega
    rw [h1, Nat.sub_zero, Nat.mod_self]
    simpa [h2] using hi'
  · have h1 : 0 < B % l := by
      rcases Nat.eq_zero_or_pos (B % l) with h | h
      · omega
      · exact h
    rw [Nat.mod_eq_of_lt (by omega : l - B % l < l)]
    have : l - B % l = i % l := by omega
    rw [this]
    exact ⟨Nat.mod_le _ _, hi'⟩
  · nlinarith

theorem mask_bits (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w)) (l B L i : ℕ) (hl : 0 < l)
    (hi : i < L) :
    (rep (Nat.log2 (L / l) + 1) l 1 <<<
      (if B ≤ l * l then l * l - B else (l - B % l) % l)).testBit i = true ↔
      (l ∣ B + i ∧ l * l ≤ B + i) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, rep_bits1 rep hr0 hrs l hl]
  have hlog : L / l < 2 ^ (Nat.log2 (L / l) + 1) := Nat.lt_log2_self
  have hL : L < l * (L / l + 1) := Nat.lt_mul_div_succ L hl
  have hbig : L ≤ l * 2 ^ (Nat.log2 (L / l) + 1) :=
    hL.le.trans (Nat.mul_le_mul_left _ hlog)
  split_ifs with hB
  · constructor
    · rintro ⟨h1, h2, _⟩
      refine ⟨?_, by omega⟩
      have e : B + i = l * l + (i - (l * l - B)) := by omega
      rw [e]
      exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero h2)
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_, by omega⟩
      have e : i - (l * l - B) = (B + i) - l * l := by omega
      rw [e]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h1 (Nat.dvd_mul_right _ _))
  · constructor
    · rintro ⟨h1, h2, _⟩
      refine ⟨?_, by omega⟩
      have e : B + i = (B + (l - B % l) % l) + (i - (l - B % l) % l) := by omega
      rw [e]
      exact Nat.dvd_add (off_dvd l B hl) (Nat.dvd_of_mod_eq_zero h2)
    · rintro ⟨h1, h2⟩
      obtain ⟨o1, o2⟩ := off_le l B i hl h1
      exact ⟨o1, Nat.mod_eq_zero_of_dvd o2, by omega⟩

theorem comp_bits (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w))
    (comp : ℕ → ℕ → List ℕ → ℕ → ℕ) (hc0 : ∀ B L acc, comp B L [] acc = acc)
    (hcs : ∀ B L l r acc, comp B L (l :: r) acc = comp B L r
      (if B + L ≤ l * l then acc else acc ||| (rep (Nat.log2 (L / l) + 1) l 1 <<<
        (if B ≤ l * l then l * l - B else (l - B % l) % l))))
    (B L i : ℕ) (hi : i < L) :
    ∀ ps : List ℕ, (∀ l ∈ ps, 0 < l) → ∀ acc, (comp B L ps acc).testBit i = true ↔
      (acc.testBit i = true ∨ ∃ l ∈ ps, l ∣ B + i ∧ l * l ≤ B + i) := by
  intro ps
  induction ps with
  | nil => intro _ acc; simp [hc0]
  | cons l r ih =>
    intro hpos acc
    have hl : 0 < l := hpos l (by simp)
    rw [hcs, ih (fun x hx => hpos x (by simp [hx]))]
    by_cases hBL : B + L ≤ l * l
    · rw [ite_eq_left hBL]
      constructor
      · rintro (h | ⟨x, hx, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, by simp [hx], h⟩
      · rintro (h | ⟨x, hx, h⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact Or.inr ⟨x, hx, h⟩
    · rw [ite_eq_right hBL, Nat.testBit_or, Bool.or_eq_true, mask_bits rep hr0 hrs l B L i hl hi]
      constructor
      · rintro ((h | h) | ⟨x, hx, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨l, by simp, h⟩
        · exact Or.inr ⟨x, by simp [hx], h⟩
      · rintro (h | ⟨x, hx, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨x, hx, h⟩

theorem wit_bits (wit : ℕ → List ℕ → ℕ → ℕ) (hw0 : ∀ P acc, wit P [] acc = acc)
    (hws : ∀ P s r acc, wit P (s :: r) acc = wit P r (acc ||| P <<< s)) (P i : ℕ) :
    ∀ S : List ℕ, ∀ acc, (wit P S acc).testBit i = true ↔
      (acc.testBit i = true ∨ ∃ s ∈ S, s ≤ i ∧ P.testBit (i - s) = true) := by
  intro S
  induction S with
  | nil => intro acc; simp [hw0]
  | cons s r ih =>
    intro acc
    rw [hws, ih, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, List.mem_cons]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨x, hx, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl rfl, h1, h2⟩
      · exact Or.inr ⟨x, Or.inr hx, h⟩
    · rintro (h | ⟨x, rfl | hx, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨x, hx, h⟩

theorem rough_prime (ps : List ℕ) (X : ℕ) (hps : ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m)
    (n : ℕ) (hn : 2 ≤ n) (hX : n < (X+1)^2) (h : ¬ ∃ l ∈ ps, l ∣ n ∧ l * l ≤ n) : n.Prime := by
  by_contra hnp
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  have hqX : n.minFac ≤ X := by
    by_contra hc
    have : (X+1)^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨l, hl, hlq⟩ := hps _ hq.two_le hqX
  have hle : l ≤ n.minFac := Nat.le_of_dvd hq.pos hlq
  exact h ⟨l, hl, hlq.trans (Nat.minFac_dvd n), by nlinarith⟩

theorem prime_unmarked (ps : List ℕ) (hpos : ∀ l ∈ ps, 2 ≤ l) (p : ℕ) (hp : p.Prime) :
    ¬ ∃ l ∈ ps, l ∣ p ∧ l * l ≤ p := by
  rintro ⟨l, hl, hd, hle⟩
  have h2 := hpos l hl
  rcases hp.eq_one_or_self_of_dvd l hd with h | h
  · omega
  · subst h; nlinarith

theorem P_bits (C L P j : ℕ) (hP : P = (C &&& (2^L-1)) ^^^ (2^L-1)) :
    P.testBit j = true ↔ j < L ∧ C.testBit j = false := by
  subst hP
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < L <;> cases C.testBit j <;> simp [hj]

theorem block_sound (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w))
    (comp : ℕ → ℕ → List ℕ → ℕ → ℕ) (hc0 : ∀ B L acc, comp B L [] acc = acc)
    (hcs : ∀ B L l r acc, comp B L (l :: r) acc = comp B L r
      (if B + L ≤ l * l then acc else acc ||| (rep (Nat.log2 (L / l) + 1) l 1 <<<
        (if B ≤ l * l then l * l - B else (l - B % l) % l))))
    (wit : ℕ → List ℕ → ℕ → ℕ) (hw0 : ∀ P acc, wit P [] acc = acc)
    (hws : ∀ P s r acc, wit P (s :: r) acc = wit P r (acc ||| P <<< s))
    (ps S : List ℕ) (X : ℕ) (hps : ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m)
    (hpos : ∀ l ∈ ps, 2 ≤ l) (B L smax P : ℕ)
    (hP : P = (comp B L ps 0 &&& (2^L-1)) ^^^ (2^L-1))
    (hb : Nat.beq ((P &&& (wit P S 0 ^^^ (2^L-1))) >>> smax) 0 = true)
    (hB : 2 ≤ B) (hX : B + L ≤ (X+1)^2) (i : ℕ) (hi1 : smax ≤ i) (hi2 : i < L)
    (hp : (B + i).Prime) : ∃ s ∈ S, s ≤ i ∧ (B + i - s).Prime := by
  have hpos' : ∀ l ∈ ps, 0 < l := fun l hl => by have := hpos l hl; omega
  have hC : ∀ j, j < L → ((comp B L ps 0).testBit j = true ↔
      ∃ l ∈ ps, l ∣ B + j ∧ l * l ≤ B + j) := by
    intro j hj
    rw [comp_bits rep hr0 hrs comp hc0 hcs B L j hj ps hpos' 0, Nat.zero_testBit]
    simp
  have hCi : (comp B L ps 0).testBit i = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    exact prime_unmarked ps hpos _ hp ((hC i hi2).mp h)
  have hPi : P.testBit i = true := (P_bits _ L P i hP).mpr ⟨hi2, hCi⟩
  have hb' := Nat.eq_of_beq_eq_true hb
  have h1 : ((P &&& (wit P S 0 ^^^ (2^L-1))) >>> smax).testBit (i - smax) = false := by
    rw [hb', Nat.zero_testBit]
  rw [Nat.testBit_shiftRight, show smax + (i - smax) = i by omega, Nat.testBit_and,
    Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hPi] at h1
  have hW : (wit P S 0).testBit i = true := by
    revert h1; cases (wit P S 0).testBit i <;> simp [hi2]
  rw [wit_bits wit hw0 hws P i S 0, Nat.zero_testBit] at hW
  obtain ⟨s, hs, hsi, hPs⟩ := hW.resolve_left (by simp)
  obtain ⟨hj, hCj⟩ := (P_bits _ L P _ hP).mp hPs
  refine ⟨s, hs, hsi, ?_⟩
  rw [show B + i - s = B + (i - s) by omega]
  apply rough_prime ps X hps _ (by omega) (by omega)
  intro h
  rw [← hC _ hj] at h
  rw [h] at hCj
  exact absurd hCj (by simp)

theorem run_sound (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w))
    (comp : ℕ → ℕ → List ℕ → ℕ → ℕ) (hc0 : ∀ B L acc, comp B L [] acc = acc)
    (hcs : ∀ B L l r acc, comp B L (l :: r) acc = comp B L r
      (if B + L ≤ l * l then acc else acc ||| (rep (Nat.log2 (L / l) + 1) l 1 <<<
        (if B ≤ l * l then l * l - B else (l - B % l) % l))))
    (wit : ℕ → List ℕ → ℕ → ℕ) (hw0 : ∀ P acc, wit P [] acc = acc)
    (hws : ∀ P s r acc, wit P (s :: r) acc = wit P r (acc ||| P <<< s))
    (ps S : List ℕ) (X : ℕ) (hps : ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m)
    (hpos : ∀ l ∈ ps, 2 ≤ l) (hS : ∀ s ∈ S, ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)
    (L smax : ℕ) (hsL : smax < L) (k B : ℕ)
    (h : ∀ j, j < k → Nat.beq ((((comp (B + j * (L - smax)) L ps 0 &&& (2^L-1)) ^^^ (2^L-1)) &&&
        (wit ((comp (B + j * (L - smax)) L ps 0 &&& (2^L-1)) ^^^ (2^L-1)) S 0 ^^^ (2^L-1)))
          >>> smax) 0 = true)
    (hB : 2 ≤ B) (hX : B + k * (L - smax) + smax ≤ (X+1)^2)
    (p : ℕ) (hp : p.Prime) (h1 : B + smax ≤ p) (h2 : p < B + smax + k * (L - smax)) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p - q = 2 ^ a * 3 ^ b := by
  have hD : 0 < L - smax := by omega
  set D := L - smax with hDdef
  set j := (p - (B + smax)) / D with hjdef
  have hj1 : j * D ≤ p - (B + smax) := Nat.div_mul_le_self _ _
  have hj2 : p - (B + smax) < j * D + D := Nat.lt_div_mul_add hD
  have hjk : j < k := by
    rw [hjdef, Nat.div_lt_iff_lt_mul hD]; omega
  have hjk' : (j + 1) * D ≤ k * D := Nat.mul_le_mul_right _ hjk
  rw [Nat.succ_mul] at hjk'
  obtain ⟨s, hs, hsi, hq⟩ := block_sound rep hr0 hrs comp hc0 hcs wit hw0 hws ps S X hps
    hpos (B + j * D) L smax _ rfl (h j hjk) (by omega) (by omega) (p - (B + j * D))
    (by omega) (by omega) (by rw [show B + j * D + (p - (B + j * D)) = p by omega]; exact hp)
  obtain ⟨a, b, rfl⟩ := hS s hs
  have hpos2 : 0 < 2 ^ a * 3 ^ b := by positivity
  exact ⟨B + j * D + (p - (B + j * D)) - 2 ^ a * 3 ^ b, hq, by omega, a, b, by omega⟩

theorem hps_of_check (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w))
    (comp : ℕ → ℕ → List ℕ → ℕ → ℕ) (hc0 : ∀ B L acc, comp B L [] acc = acc)
    (hcs : ∀ B L l r acc, comp B L (l :: r) acc = comp B L r
      (if B + L ≤ l * l then acc else acc ||| (rep (Nat.log2 (L / l) + 1) l 1 <<<
        (if B ≤ l * l then l * l - B else (l - B % l) % l))))
    (wit : ℕ → List ℕ → ℕ → ℕ) (hw0 : ∀ P acc, wit P [] acc = acc)
    (hws : ∀ P s r acc, wit P (s :: r) acc = wit P r (acc ||| P <<< s))
    (ps : List ℕ) (hpos : ∀ l ∈ ps, 2 ≤ l) (X : ℕ)
    (h : Nat.beq ((comp 0 (X+1) ps 0 ||| wit 1 ps 0 ||| 3) &&& (2^(X+1)-1)) (2^(X+1)-1) = true) :
    ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m := by
  have hpos' : ∀ l ∈ ps, 0 < l := fun l hl => by have := hpos l hl; omega
  intro m hm2 hmX
  have h' := congrArg (fun x => x.testBit m) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one] at h'
  have h3 : (3 : ℕ).testBit m = false := Nat.testBit_eq_false_of_lt (by
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2)
  have hmX' : decide (m < X + 1) = true := by simp; omega
  rw [h3, hmX'] at h'
  simp only [Bool.or_false, Bool.and_true, Bool.or_eq_true] at h'
  rcases h' with h' | h'
  · rw [comp_bits rep hr0 hrs comp hc0 hcs 0 (X+1) m (by omega) ps hpos' 0] at h'
    rcases h' with h' | ⟨l, hl, hd, _⟩
    · simp at h'
    · exact ⟨l, hl, by simpa using hd⟩
  · rw [wit_bits wit hw0 hws 1 m ps 0] at h'
    rcases h' with h' | ⟨l, hl, hle, he⟩
    · simp at h'
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at he
      exact ⟨l, hl, by rw [show m = l by omega]⟩
end Smooth
