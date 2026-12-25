import Trial
namespace Smooth
theorem cell33 : Nat.count Nat.Prime 142606338 = Nat.count Nat.Prime 138412034 + 223616 := by
  have h : population (bitmap smallPrimes 138412034 22) 22 = 223616 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 138412034 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 138412034 + ·) h)

theorem cell34 : Nat.count Nat.Prime 146800642 = Nat.count Nat.Prime 142606338 + 223395 := by
  have h : population (bitmap smallPrimes 142606338 22) 22 = 223395 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 142606338 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 142606338 + ·) h)
end Smooth
