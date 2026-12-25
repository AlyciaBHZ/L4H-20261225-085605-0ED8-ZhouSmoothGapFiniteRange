import Trial
namespace Smooth
theorem cell1 : Nat.count Nat.Prime 8388610 = Nat.count Nat.Prime 4194306 + 268216 := by
  have h : population (bitmap smallPrimes 4194306 22) 22 = 268216 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 4194306 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 4194306 + ·) h)

theorem cell2 : Nat.count Nat.Prime 12582914 = Nat.count Nat.Prime 8388610 + 259586 := by
  have h : population (bitmap smallPrimes 8388610 22) 22 = 259586 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 8388610 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 8388610 + ·) h)
end Smooth
