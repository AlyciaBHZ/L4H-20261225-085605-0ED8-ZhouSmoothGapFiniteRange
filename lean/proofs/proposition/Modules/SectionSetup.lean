import Witness
namespace Smooth

def Interval (a b : ℕ) := ∀ p : ℕ, p.Prime → a ≤ p → p < b →
  ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ x y : ℕ, p-q = 2^x*3^y

theorem glue {a b c : ℕ} (l : Interval a b) (r : Interval b c) : Interval a c := by
  intro p hp h t
  by_cases f : p < b
  · exact l p hp h f
  exact r p hp (le_of_not_gt f) t

end Smooth
