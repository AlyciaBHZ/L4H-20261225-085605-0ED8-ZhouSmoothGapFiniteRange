import Trial
namespace Smooth
theorem cell19 : Nat.count Nat.Prime 83886082 = Nat.count Nat.Prime 79691778 + 230318 := by
  have h : population (bitmap smallPrimes 79691778 22) 22 = 230318 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 79691778 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 79691778 + ·) h)

theorem cell20 : Nat.count Nat.Prime 88080386 = Nat.count Nat.Prime 83886082 + 229472 := by
  have h : population (bitmap smallPrimes 83886082 22) 22 = 229472 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 83886082 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 83886082 + ·) h)
end Smooth
