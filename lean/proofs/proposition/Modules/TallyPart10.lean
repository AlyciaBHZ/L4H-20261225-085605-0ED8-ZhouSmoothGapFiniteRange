import Trial
namespace Smooth
theorem cell21 : Nat.count Nat.Prime 92274690 = Nat.count Nat.Prime 88080386 + 228918 := by
  have h : population (bitmap smallPrimes 88080386 22) 22 = 228918 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 88080386 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 88080386 + ·) h)

theorem cell22 : Nat.count Nat.Prime 96468994 = Nat.count Nat.Prime 92274690 + 228432 := by
  have h : population (bitmap smallPrimes 92274690 22) 22 = 228432 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 92274690 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 92274690 + ·) h)
end Smooth
