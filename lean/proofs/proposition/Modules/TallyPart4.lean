import Trial
namespace Smooth
theorem cell9 : Nat.count Nat.Prime 41943042 = Nat.count Nat.Prime 37748738 + 239746 := by
  have h : population (bitmap smallPrimes 37748738 22) 22 = 239746 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 37748738 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 37748738 + ·) h)

theorem cell10 : Nat.count Nat.Prime 46137346 = Nat.count Nat.Prime 41943042 + 238404 := by
  have h : population (bitmap smallPrimes 41943042 22) 22 = 238404 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 41943042 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 41943042 + ·) h)
end Smooth
