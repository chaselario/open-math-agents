import OMAStatements.S_oeis_a083428

/-!
# Reduction oeis-a083428.R1: prove n = 1 inline (p = 1423); split finite (2 ≤ n ≤ 10) vs. asymptotic (n ≥ 11)

For `n = 1`, `3*1 + 1 = 4`, and `p = 1423` is prime with base-10 digits `{1, 2, 3, 4}` matching
`digitsMultisetUpTo 4`. This base case is proved inline in `main`. What remains splits `n ≥ 2` into:

* `H1`: finite range `2 ≤ n ≤ 10`;
* `H2`: asymptotic open core `11 ≤ n`.
-/

namespace OMA.R_oeis_a083428_R1

open OMA.S_oeis_a083428

/-- Existence of a prime formed from digits of 1..(3n + 1) for 2 ≤ n ≤ 10. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10 →
    ∃ p : ℕ, Nat.Prime p ∧ Multiset.ofList (Nat.digits 10 p) = digitsMultisetUpTo (3 * n + 1)

/-- Existence of a prime formed from digits of 1..(3n + 1) for n ≥ 11. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n →
    ∃ p : ℕ, Nat.Prime p ∧ Multiset.ofList (Nat.digits 10 p) = digitsMultisetUpTo (3 * n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083428.main := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨1423, by norm_num, by decide⟩
  · by_cases hle : n ≤ 10
    · exact h1 n (by omega) hle
    · exact h2 n (by omega)

end OMA.R_oeis_a083428_R1
