import OMAStatements.S_oeis_a247835

/-!
# Reduction oeis-a247835.R1: prove n = 0 and n = 1 (the sole exception p = 3); split finite vs. asymptotic

For `n = 0` (`p = 2, q = 3`), `r = 3` satisfies `2^3 = 8 ≤ 9 ≤ 12 = 2^2 * 3`.
For `n = 1` (`p = 3, q = 5`), no prime `r` satisfies `27 ≤ r^2 ≤ 45` (since `5^2 = 25 < 27`,
`7^2 = 49 > 45`, and `6` is not prime). Both cases are proved inline in `main`.
For `n ≥ 2`, `n ≠ 1` holds automatically, so the equivalence reduces to existence, split into:

* `H1`: finite verification for `2 ≤ n ≤ 100`;
* `H2`: asymptotic open core for `100 < n`.
-/

namespace OMA.R_oeis_a247835_R1

open OMA.S_oeis_a247835

/-- Existence of a prime r with p_n^3 ≤ r^2 ≤ p_n^2 * p_{n+1} for 2 ≤ n ≤ 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 100 →
    ∃ r : ℕ, r.Prime ∧ (Nat.nth Nat.Prime n) ^ 3 ≤ r ^ 2 ∧
      r ^ 2 ≤ (Nat.nth Nat.Prime n) ^ 2 * Nat.nth Nat.Prime (n + 1)

/-- Existence of a prime r with p_n^3 ≤ r^2 ≤ p_n^2 * p_{n+1} for n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ r : ℕ, r.Prime ∧ (Nat.nth Nat.Prime n) ^ 3 ≤ r ^ 2 ∧
      r ^ 2 ≤ (Nat.nth Nat.Prime n) ^ 2 * Nat.nth Nat.Prime (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247835.main := by
  intro h1 h2 n
  dsimp only
  match n with
  | 0 =>
    rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    constructor
    · intro _; decide
    · intro _
      exact ⟨3, Nat.prime_three, by decide, by decide⟩
  | 1 =>
    rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    constructor
    · rintro ⟨r, hr, hlo, hhi⟩
      have h5 : ¬ r ≤ 5 := by
        intro hle
        have : r * r ≤ 5 * 5 := Nat.mul_le_mul hle hle
        have : r ^ 2 ≤ 25 := by simpa [sq] using this
        omega
      have h7 : ¬ 7 ≤ r := by
        intro hge
        have : 7 * 7 ≤ r * r := Nat.mul_le_mul hge hge
        have : 49 ≤ r ^ 2 := by simpa [sq] using this
        omega
      have hr6 : r = 6 := by omega
      subst hr6
      exact absurd hr (by decide)
    · intro hne
      exact absurd rfl hne
  | n + 2 =>
    constructor
    · intro _; omega
    · intro _
      by_cases hle : n + 2 ≤ 100
      · exact h1 (n + 2) (by omega) hle
      · exact h2 (n + 2) (by omega)

end OMA.R_oeis_a247835_R1
