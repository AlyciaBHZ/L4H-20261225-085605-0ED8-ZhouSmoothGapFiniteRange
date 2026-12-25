import Sievers
namespace Smooth
theorem cell0 : Nat.count Nat.Prime 4194306 = Nat.count Nat.Prime 2 + 295947 := by
  have h : population (bitmap smallPrimes 2 22) 22 = 295947 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 2 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 2 + ·) h)
end Smooth
