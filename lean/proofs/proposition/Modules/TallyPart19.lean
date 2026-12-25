import Trial
namespace Smooth
theorem cell39 : Nat.count Nat.Prime 167772162 = Nat.count Nat.Prime 163577858 + 221569 := by
  have h : population (bitmap smallPrimes 163577858 22) 22 = 221569 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 163577858 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 163577858 + ·) h)

theorem cell40 : Nat.count Nat.Prime 171966466 = Nat.count Nat.Prime 167772162 + 221542 := by
  have h : population (bitmap smallPrimes 167772162 22) 22 = 221542 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 167772162 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 167772162 + ·) h)
end Smooth
