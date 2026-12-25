import Trial
namespace Smooth
theorem cell5 : Nat.count Nat.Prime 25165826 = Nat.count Nat.Prime 20971522 + 247431 := by
  have h : population (bitmap smallPrimes 20971522 22) 22 = 247431 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 20971522 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 20971522 + ·) h)

theorem cell6 : Nat.count Nat.Prime 29360130 = Nat.count Nat.Prime 25165826 + 244984 := by
  have h : population (bitmap smallPrimes 25165826 22) 22 = 244984 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 25165826 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 25165826 + ·) h)
end Smooth
