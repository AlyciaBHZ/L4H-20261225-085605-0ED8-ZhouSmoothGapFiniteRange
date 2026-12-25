import Trial
namespace Smooth
theorem cell35 : Nat.count Nat.Prime 150994946 = Nat.count Nat.Prime 146800642 + 222693 := by
  have h : population (bitmap smallPrimes 146800642 22) 22 = 222693 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 146800642 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 146800642 + ·) h)

theorem cell36 : Nat.count Nat.Prime 155189250 = Nat.count Nat.Prime 150994946 + 222504 := by
  have h : population (bitmap smallPrimes 150994946 22) 22 = 222504 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 150994946 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 150994946 + ·) h)
end Smooth
