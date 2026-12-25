import Trial
namespace Smooth
theorem cell13 : Nat.count Nat.Prime 58720258 = Nat.count Nat.Prime 54525954 + 235052 := by
  have h : population (bitmap smallPrimes 54525954 22) 22 = 235052 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 54525954 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 54525954 + ·) h)

theorem cell14 : Nat.count Nat.Prime 62914562 = Nat.count Nat.Prime 58720258 + 233924 := by
  have h : population (bitmap smallPrimes 58720258 22) 22 = 233924 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 58720258 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 58720258 + ·) h)
end Smooth
