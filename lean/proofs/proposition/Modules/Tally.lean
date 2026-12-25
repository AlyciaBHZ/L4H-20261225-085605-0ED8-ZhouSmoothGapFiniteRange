import Sound
import Pack
namespace Smooth
def tile (k w x : ℕ) := ((fun (p : ℕ × ℕ) => (2*p.1, p.2 ||| p.2 <<< p.1))^[k] (w,x)).2
def strike (B L : ℕ) (ps : List ℕ) (a : ℕ) :=
  ps.foldl (fun acc l => if B + L ≤ l*l then acc else acc |||
    (tile (Nat.log2 (L/l) + 1) l 1 <<< (if B ≤ l*l then l*l-B else (l-B%l)%l))) a
def cover (x : ℕ) (ps : List ℕ) (a : ℕ) :=
  ps.foldl (fun acc s => acc ||| x <<< s) a

def bitmap (ps : List ℕ) (B n : ℕ) :=
  (strike B (2^n) ps 0 &&& (2^(2^n)-1)) ^^^ (2^(2^n)-1)

theorem count_block (ps : List ℕ) (hpos : ∀ l ∈ ps, 2 ≤ l)
    (X : ℕ) (hps : ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m)
    (B n : ℕ) (hb : 2 ≤ B) (hx : B + 2^n ≤ (X+1)^2) :
    Nat.count Nat.Prime (B + 2^n) = Nat.count Nat.Prime B + population (bitmap ps B n) n := by
  rw [Nat.count_add,pop_spec]
  congr 1
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := comp_bits tile (fun _ _ => rfl) (fun _ _ _ => rfl) strike
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) B (2^n) i hi' ps
      (fun l hl => lt_of_lt_of_le (by decide) (hpos l hl)) 0
  rw [P_bits _ _ _ _ (show bitmap ps B n = _ from rfl),and_iff_right hi']
  constructor
  · intro hp
    by_contra! hne
    have h' := h.mp (by simpa using hne)
    exact prime_unmarked ps hpos _ hp (h'.resolve_left (by simp))
  intro hfalse
  apply rough_prime ps X hps _ (by omega) (by omega)
  intro bad
  have ht := h.mpr (Or.inr bad)
  simp [hfalse] at ht

theorem checked_list (ps : List ℕ) (hpos : ∀ l ∈ ps, 2 ≤ l)
    (X : ℕ) (h : Nat.beq ((strike 0 (X+1) ps 0 ||| cover 1 ps 0 ||| 3) &&& (2^(X+1)-1)) (2^(X+1)-1) = true) :
    ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m :=
  hps_of_check tile (fun _ _ => rfl) (fun _ _ _ => rfl) strike (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) cover (fun _ _ => rfl) (fun _ _ _ _ => rfl) ps hpos X h
end Smooth
