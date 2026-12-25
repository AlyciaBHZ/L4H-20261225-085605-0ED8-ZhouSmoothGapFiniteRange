import Trial
namespace Smooth
theorem cell3 : Nat.count Nat.Prime 16777218 = Nat.count Nat.Prime 12582914 + 254122 := by
  have h : population (bitmap smallPrimes 12582914 22) 22 = 254122 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 12582914 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 12582914 + ·) h)

theorem cell4 : Nat.count Nat.Prime 20971522 = Nat.count Nat.Prime 16777218 + 250359 := by
  have h : population (bitmap smallPrimes 16777218 22) 22 = 250359 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 16777218 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 16777218 + ·) h)
end Smooth
