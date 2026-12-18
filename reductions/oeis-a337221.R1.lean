import OMAStatements.S_oeis_a337221

/-!
# Reduction oeis-a337221.R1: prove lengths L ≤ 3 inline; split finite (4 ≤ L ≤ 10) vs. asymptotic (L ≥ 11)

For `L = 0, 1`, `p = 2` works; for `L = 2`, `p = 3 → 5`; for `L = 3`, `p = 7 → 11 → 17`.
These base cases are proved inline in `main`. What remains splits into:

* `H1`: finite chain lengths `4 ≤ L ≤ 10`;
* `H2`: asymptotic open core `11 ≤ L`.
-/

namespace OMA.R_oeis_a337221_R1

open OMA.S_oeis_a337221

/-- Existence of prime chains under x ↦ (3x + 1)/2 of length 4 ≤ L ≤ 10. -/
def H1 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L ≤ 10 →
    ∃ p : ℕ, (∀ i < L, (step^[i] p).Prime) ∧ (∀ i, i + 1 < L → Odd (step^[i] p))

/-- Existence of prime chains under x ↦ (3x + 1)/2 of length L ≥ 11. -/
def H2 : Prop :=
  ∀ L : ℕ, 11 ≤ L →
    ∃ p : ℕ, (∀ i < L, (step^[i] p).Prime) ∧ (∀ i, i + 1 < L → Odd (step^[i] p))

theorem len_three :
    ∃ p : ℕ, (∀ i < 3, (step^[i] p).Prime) ∧ (∀ i, i + 1 < 3 → Odd (step^[i] p)) := by
  refine ⟨7, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> decide
  · intro i hi
    have hi2 : i < 2 := by omega
    interval_cases i
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337221.main := by
  intro h1 h2 L
  match L with
  | 0 => exact ⟨2, by simp, by simp⟩
  | 1 =>
    refine ⟨2, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this; decide
    · intro i hi; omega
  | 2 =>
    refine ⟨3, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> decide
    · intro i hi
      have : i = 0 := by omega
      subst this; exact ⟨1, by decide⟩
  | 3 => exact len_three
  | n + 4 =>
    by_cases hle : n + 4 ≤ 10
    · exact h1 (n + 4) (by omega) hle
    · exact h2 (n + 4) (by omega)

end OMA.R_oeis_a337221_R1
