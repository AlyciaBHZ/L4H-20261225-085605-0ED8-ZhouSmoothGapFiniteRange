import Trial
namespace Smooth
theorem cell15 : Nat.count Nat.Prime 67108866 = Nat.count Nat.Prime 62914562 + 233231 := by
  have h : population (bitmap smallPrimes 62914562 22) 22 = 233231 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 62914562 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 62914562 + ·) h)

theorem cell16 : Nat.count Nat.Prime 71303170 = Nat.count Nat.Prime 67108866 + 232342 := by
  have h : population (bitmap smallPrimes 67108866 22) 22 = 232342 := by decide +kernel
  exact (count_block smallPrimes smallPrimes_ok 13600 divisors 67108866 22 (by decide) (by decide)).trans (congrArg (Nat.count Nat.Prime 67108866 + ·) h)
end Smooth
