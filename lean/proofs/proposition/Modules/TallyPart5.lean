import Trial
namespace Smooth
theorem cell11 : Nat.count Nat.Prime 50331650 = Nat.count Nat.Prime 46137346 + 237010 := by
  have h : population (bitmap smallPrimes 46137346 22) 22 = 237010 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 46137346 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 46137346 + ·) h)

theorem cell12 : Nat.count Nat.Prime 54525954 = Nat.count Nat.Prime 50331650 + 235787 := by
  have h : population (bitmap smallPrimes 50331650 22) 22 = 235787 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 50331650 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 50331650 + ·) h)
end Smooth
