import Sievers
namespace Smooth

def offsets : List ℕ :=
  (((List.range 21).flatMap (fun a => (List.range 13).map (fun b => 2 ^ a * 3 ^ b))).filter (fun s => decide (s ≤ 1048576)))

def testBlock (B L d : ℕ) :=
  let P := (strike B L smallPrimes 0 &&& (2^L-1)) ^^^ (2^L-1)
  Nat.beq ((P &&& (cover P offsets 0 ^^^ (2^L-1))) >>> d) 0

theorem certified (B L d : ℕ) (hd : d < L) (hb : 2 ≤ B) (hx : B+L ≤ (13600+1)^2)
    (ht : testBlock B L d = true) (p : ℕ) (hp : p.Prime) (h : B+d ≤ p) (u : p < B+L) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p-q=2^a*3^b := by
  have off : ∀ s ∈ offsets, ∃ a b : ℕ, s = 2^a*3^b := by
    intro s hs
    simp only [offsets,List.mem_filter,List.mem_flatMap,List.mem_map] at hs
    obtain ⟨⟨a,_,b,_,rfl⟩,_⟩ := hs
    exact ⟨a,b,rfl⟩
  apply run_sound tile (fun _ _ => rfl) (fun _ _ _ => rfl)
    strike (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    cover (fun _ _ => rfl) (fun _ _ _ _ => rfl) smallPrimes offsets 13600 divisors
    smallPrimes_ok off L d hd 1 B _ hb _ p hp h
  · omega
  · intro j hj
    obtain rfl : j=0 := by omega
    simpa only [testBlock,zero_mul,add_zero] using ht
  · omega
end Smooth
