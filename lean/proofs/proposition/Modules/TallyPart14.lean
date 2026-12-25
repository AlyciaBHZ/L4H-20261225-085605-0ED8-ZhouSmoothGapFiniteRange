import Trial
namespace Smooth
theorem cell29 : Nat.count Nat.Prime 125829122 = Nat.count Nat.Prime 121634818 + 225205 := by
  have h : population (bitmap smallPrimes 121634818 22) 22 = 225205 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 121634818 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 121634818 + ·) h)

theorem cell30 : Nat.count Nat.Prime 130023426 = Nat.count Nat.Prime 125829122 + 224782 := by
  have h : population (bitmap smallPrimes 125829122 22) 22 = 224782 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 125829122 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 125829122 + ·) h)
end Smooth
