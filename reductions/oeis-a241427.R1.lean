import OMAStatements.S_oeis_a241427

/-!
# Reduction oeis-a241427.R1: prove n = 2 and all n with (n - 1) prime inline; split remaining even vs. odd n

Whenever `n - 1` is prime, `k = 1` gives `n^1 - 1^n = n - 1`, which is prime with `1^n < n^1`.
For `n = 2`, `k = 5` gives `2^5 - 5^2 = 7`, which is prime. For `n = 4 = (1 * 2)^2`, the
hypothesis excludes `n` vacuously. All of these cases (including the infinite family `n = p + 1`)
are proved inline in `main`. What remains splits `n ≥ 5` with `n - 1` composite into:

* `H1`: even `n ≥ 6` with `n - 1` composite and `n ∉ A097764`;
* `H2`: odd `n ≥ 5` with `n - 1` composite and `n ∉ A097764`.
-/

namespace OMA.R_oeis_a241427_R1

open OMA.S_oeis_a241427

/-- A241427 conjecture for even n ≥ 6 with n - 1 composite and n ∉ A097764. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ¬ (n - 1).Prime →
    (¬ ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ n = (k * p) ^ p) →
    ∃ k : ℕ, k ^ n < n ^ k ∧ (n ^ k - k ^ n).Prime

/-- A241427 conjecture for odd n ≥ 5 with n - 1 composite and n ∉ A097764. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ¬ (n - 1).Prime →
    (¬ ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ n = (k * p) ^ p) →
    ∃ k : ℕ, k ^ n < n ^ k ∧ (n ^ k - k ^ n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241427.main := by
  intro h1 h2 n hn hnot
  by_cases hpred : (n - 1).Prime
  · refine ⟨1, ?_, ?_⟩
    · simp only [one_pow, pow_one]; omega
    · simpa [one_pow, pow_one] using hpred
  · by_cases hn2 : n = 2
    · subst hn2
      exact ⟨5, by norm_num, by norm_num⟩
    · by_cases hn4 : n = 4
      · subst hn4
        exact (hnot ⟨1, 2, le_rfl, Nat.prime_two, by norm_num⟩).elim
      · have hn3 : n ≠ 3 := fun h => by subst h; exact hpred Nat.prime_two
        rcases Nat.even_or_odd n with he | ho
        · exact h1 n (by have := Nat.even_iff.mp he; omega) he hpred hnot
        · exact h2 n (by have := Nat.odd_iff.mp ho; omega) ho hpred hnot

end OMA.R_oeis_a241427_R1
