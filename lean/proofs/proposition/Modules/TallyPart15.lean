import Trial
namespace Smooth
theorem cell31 : Nat.count Nat.Prime 134217730 = Nat.count Nat.Prime 130023426 + 224139 := by
  have h : population (bitmap smallPrimes 130023426 22) 22 = 224139 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 130023426 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 130023426 + ·) h)

theorem cell32 : Nat.count Nat.Prime 138412034 = Nat.count Nat.Prime 134217730 + 223864 := by
  have h : population (bitmap smallPrimes 134217730 22) 22 = 223864 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 134217730 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 134217730 + ·) h)
end Smooth
