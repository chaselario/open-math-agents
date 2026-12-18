import OMAStatements.S_oeis_a333838

/-!
# Reduction oeis-a333838.R1: prove n = 1 and two infinite prime families inline; split remaining n by parity

For `n = 1`, `q = 1, r = 1` gives `φ(1) + φ(1) = 2`.
Whenever `2n - 1` is prime, `q = 3, r = 2n - 1` gives `φ(3) + φ(2n - 1) = 2 + (2n - 2) = 2n`.
Whenever `2n - 3` is prime, `q = 5, r = 2n - 3` gives `φ(5) + φ(2n - 3) = 4 + (2n - 4) = 2n`.
All of these cases (including `n = 1, 2, 3, 4`) are proved inline in `main`. What remains splits
`n ≥ 5` with both `2n - 1` and `2n - 3` composite by parity:

* `H1`: even `n ≥ 6` with `2n - 1` and `2n - 3` composite;
* `H2`: odd `n ≥ 5` with `2n - 1` and `2n - 3` composite.
-/

namespace OMA.R_oeis_a333838_R1

open OMA.S_oeis_a333838

/-- Erdős-Moser totient sum conjecture for even n ≥ 6 with 2n - 1 and 2n - 3 composite. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.totient q + Nat.totient r = 2 * n

/-- Erdős-Moser totient sum conjecture for odd n ≥ 5 with 2n - 1 and 2n - 3 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333838.main := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨1, 1, by norm_num, by norm_num, by decide⟩
  · by_cases hp1 : (2 * n - 1).Prime
    · refine ⟨3, 2 * n - 1, by norm_num, by omega, ?_⟩
      rw [Nat.totient_prime hp1, show Nat.totient 3 = 2 by decide]
      omega
    · by_cases hp3 : (2 * n - 3).Prime
      · refine ⟨5, 2 * n - 3, by norm_num, by omega, ?_⟩
        rw [Nat.totient_prime hp3, show Nat.totient 5 = 4 by decide]
        omega
      · have hn2 : n ≠ 2 := fun h => by subst h; exact hp1 (by norm_num)
        have hn3 : n ≠ 3 := fun h => by subst h; exact hp1 (by norm_num)
        have hn4 : n ≠ 4 := fun h => by subst h; exact hp1 (by norm_num)
        rcases Nat.even_or_odd n with he | ho
        · exact h1 n (by have := Nat.even_iff.mp he; omega) he hp1 hp3
        · exact h2 n (by have := Nat.odd_iff.mp ho; omega) ho hp1 hp3

end OMA.R_oeis_a333838_R1
