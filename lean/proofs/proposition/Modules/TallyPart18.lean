import Trial
namespace Smooth
theorem cell37 : Nat.count Nat.Prime 159383554 = Nat.count Nat.Prime 155189250 + 222175 := by
  have h : population (bitmap smallPrimes 155189250 22) 22 = 222175 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 155189250 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 155189250 + ·) h)

theorem cell38 : Nat.count Nat.Prime 163577858 = Nat.count Nat.Prime 159383554 + 222032 := by
  have h : population (bitmap smallPrimes 159383554 22) 22 = 222032 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 159383554 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 159383554 + ·) h)
end Smooth
