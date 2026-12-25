import Target
import BlockCounts
import Complete

theorem Smooth.reduceIndex (N : ℕ) (count : 10^7 ≤ Nat.count Nat.Prime N)
    (gaps : ∀ p : ℕ, p.Prime → 3 ≤ p → p < N →
      ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p - q = 2^a * 3^b) :
    wishpool_target_prop := by
  intro n hn hn'
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have c : Nat.count Nat.Prime p = n-1 := Nat.primeCounting'_nth_eq _
  have lt : p < N := by
    by_contra! h
    have := Nat.count_monotone Nat.Prime h
    omega
  have lb : 3 ≤ p := by
    have := hp.two_le
    by_contra! h
    rw [show p=2 by omega, Nat.count_eq_card_filter_range] at c
    have z : ((Finset.range 2).filter Nat.Prime).card = 0 := by decide
    rw [z] at c
    omega
  obtain ⟨q,hq,hqp,a,b,e⟩ := gaps p hp lb lt
  refine ⟨p,q,⟨Nat.prime_def.mp hp,((Finset.range (p+1)).filter Nat.Prime).toList,
    Finset.nodup_toList _,?_,?_⟩,Nat.prime_def.mp hq,hqp,a,b,e⟩
  · rw [Finset.length_toList,← Nat.count_eq_card_filter_range,Nat.count_succ,c,ite_eq_left hp]
    omega
  intro k
  simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
    zhouIsPrime,← Nat.prime_def,and_comm]


theorem wishpool_solution : wishpool_target_prop :=
  Smooth.reduceIndex 180355074 Smooth.enough Smooth.allGaps
