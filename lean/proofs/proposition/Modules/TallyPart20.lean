import Trial
namespace Smooth
theorem cell41 : Nat.count Nat.Prime 176160770 = Nat.count Nat.Prime 171966466 + 221086 := by
  have h : population (bitmap smallPrimes 171966466 22) 22 = 221086 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 171966466 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 171966466 + ·) h)

theorem cell42 : Nat.count Nat.Prime 180355074 = Nat.count Nat.Prime 176160770 + 221008 := by
  have h : population (bitmap smallPrimes 176160770 22) 22 = 221008 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 176160770 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 176160770 + ·) h)
end Smooth
