import Trial
namespace Smooth
theorem cell23 : Nat.count Nat.Prime 100663298 = Nat.count Nat.Prime 96468994 + 227778 := by
  have h : population (bitmap smallPrimes 96468994 22) 22 = 227778 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 96468994 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 96468994 + ·) h)

theorem cell24 : Nat.count Nat.Prime 104857602 = Nat.count Nat.Prime 100663298 + 227604 := by
  have h : population (bitmap smallPrimes 100663298 22) 22 = 227604 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 100663298 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 100663298 + ·) h)
end Smooth
