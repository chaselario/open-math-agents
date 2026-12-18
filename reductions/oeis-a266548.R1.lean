import OMAStatements.S_oeis_a266548

/-!
# Reduction oeis-a266548.R1: prove all positive squares m = k^2 inline for both parts; split the two parts

For any positive square `m = k^2` (`k ≥ 1`), taking `x = k, y = 2, p = 2` gives
`x^2 + y^3 - p^3 = k^2 + 8 - 8 = k^2` and `x^2 - y^3 + p^3 = k^2 - 8 + 8 = k^2`.
This infinite family is proved inline in `main` for both conjectures. What remains splits
non-positive-square integers `m : ℤ` into the two parts of Zhi-Wei Sun's conjecture:

* `H1`: part (i), `m = x^2 + y^3 - p^3`, for `m` not a positive square;
* `H2`: part (ii), `m = x^2 - y^3 + p^3`, for `m` not a positive square.
-/

namespace OMA.R_oeis_a266548_R1

open OMA.S_oeis_a266548

/-- Every integer m that is not a positive square has the form x^2 + y^3 - p^3. -/
def H1 : Prop :=
  ∀ m : ℤ, (¬ ∃ k : ℕ, 0 < k ∧ m = (k : ℤ) ^ 2) →
    ∃ x y p : ℕ, 0 < x ∧ 0 < y ∧ p.Prime ∧ (x : ℤ) ^ 2 + (y : ℤ) ^ 3 - (p : ℤ) ^ 3 = m

/-- Every integer m that is not a positive square has the form x^2 - y^3 + p^3. -/
def H2 : Prop :=
  ∀ m : ℤ, (¬ ∃ k : ℕ, 0 < k ∧ m = (k : ℤ) ^ 2) →
    ∃ x y p : ℕ, 0 < x ∧ 0 < y ∧ p.Prime ∧ (x : ℤ) ^ 2 - (y : ℤ) ^ 3 + (p : ℤ) ^ 3 = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266548.main := by
  intro h1 h2
  constructor
  · intro m
    by_cases hsq : ∃ k : ℕ, 0 < k ∧ m = (k : ℤ) ^ 2
    · obtain ⟨k, hk, rfl⟩ := hsq
      exact ⟨k, 2, 2, hk, by norm_num, Nat.prime_two, by ring⟩
    · exact h1 m hsq
  · intro m
    by_cases hsq : ∃ k : ℕ, 0 < k ∧ m = (k : ℤ) ^ 2
    · obtain ⟨k, hk, rfl⟩ := hsq
      exact ⟨k, 2, 2, hk, by norm_num, Nat.prime_two, by ring⟩
    · exact h2 m hsq

end OMA.R_oeis_a266548_R1
