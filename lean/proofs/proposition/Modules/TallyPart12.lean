import Trial
namespace Smooth
theorem cell25 : Nat.count Nat.Prime 109051906 = Nat.count Nat.Prime 104857602 + 226973 := by
  have h : population (bitmap smallPrimes 104857602 22) 22 = 226973 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 104857602 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 104857602 + ·) h)

theorem cell26 : Nat.count Nat.Prime 113246210 = Nat.count Nat.Prime 109051906 + 226410 := by
  have h : population (bitmap smallPrimes 109051906 22) 22 = 226410 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 109051906 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 109051906 + ·) h)
end Smooth
