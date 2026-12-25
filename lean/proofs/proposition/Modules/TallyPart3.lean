import Trial
namespace Smooth
theorem cell7 : Nat.count Nat.Prime 33554434 = Nat.count Nat.Prime 29360130 + 243044 := by
  have h : population (bitmap smallPrimes 29360130 22) 22 = 243044 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 29360130 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 29360130 + ·) h)

theorem cell8 : Nat.count Nat.Prime 37748738 = Nat.count Nat.Prime 33554434 + 240966 := by
  have h : population (bitmap smallPrimes 33554434 22) 22 = 240966 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 33554434 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 33554434 + ·) h)
end Smooth
