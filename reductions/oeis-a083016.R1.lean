import OMAStatements.S_oeis_a083016

/-!
# Reduction oeis-a083016.R1: prove n = 0 inline (q = 7, 2 + 7 = 3^2); split finite (1 ≤ n ≤ 10) vs. asymptotic (n ≥ 11)

For `n = 0`, `seqRev 0 = [2]`, and `q = 7` is prime, not in `[2]`, and `2 + 7 = 9 = 3^2`.
This base case is proved inline in `main`. What remains splits `n ≥ 1` into:

* `H1`: finite prefix `1 ≤ n ≤ 10`;
* `H2`: asymptotic open core `11 ≤ n`.
-/

namespace OMA.R_oeis_a083016_R1

open OMA.S_oeis_a083016

/-- Continuation of A083016 for 1 ≤ n ≤ 10. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
    ∃ q : ℕ, Nat.Prime q ∧ q ∉ seqRev n ∧ IsSquare ((seqRev n).headD 2 + q)

/-- Continuation of A083016 for n ≥ 11. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n →
    ∃ q : ℕ, Nat.Prime q ∧ q ∉ seqRev n ∧ IsSquare ((seqRev n).headD 2 + q)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083016.main := by
  intro h1 h2 n
  match n with
  | 0 =>
    refine ⟨7, by norm_num, by decide, ⟨3, by decide⟩⟩
  | m + 1 =>
    by_cases hle : m + 1 ≤ 10
    · exact h1 (m + 1) (by omega) hle
    · exact h2 (m + 1) (by omega)

end OMA.R_oeis_a083016_R1
