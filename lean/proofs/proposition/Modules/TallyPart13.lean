import Trial
namespace Smooth
theorem cell27 : Nat.count Nat.Prime 117440514 = Nat.count Nat.Prime 113246210 + 225702 := by
  have h : population (bitmap smallPrimes 113246210 22) 22 = 225702 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 113246210 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 113246210 + ·) h)

theorem cell28 : Nat.count Nat.Prime 121634818 = Nat.count Nat.Prime 117440514 + 225332 := by
  have h : population (bitmap smallPrimes 117440514 22) 22 = 225332 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 117440514 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 117440514 + ·) h)
end Smooth
