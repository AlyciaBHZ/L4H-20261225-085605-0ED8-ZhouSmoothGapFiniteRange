import Trial
namespace Smooth
theorem cell17 : Nat.count Nat.Prime 75497474 = Nat.count Nat.Prime 71303170 + 231667 := by
  have h : population (bitmap smallPrimes 71303170 22) 22 = 231667 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 71303170 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 71303170 + ·) h)

theorem cell18 : Nat.count Nat.Prime 79691778 = Nat.count Nat.Prime 75497474 + 230670 := by
  have h : population (bitmap smallPrimes 75497474 22) 22 = 230670 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 75497474 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 75497474 + ·) h)
end Smooth
