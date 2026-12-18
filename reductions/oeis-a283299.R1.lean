import OMAStatements.S_oeis_a283299

/-!
# Reduction oeis-a283299.R1: deduce positivity on S from uniqueness, prove n = 1 of part (ii), split the 3 parts

The conjecture has three parts. In `main`, we deduce `0 < a n` for all `n ∈ S` directly from `H2`
(since `a n = 1` implies `0 < a n`), and prove the base case `n = 1` of part (ii) via `(1, 0, 0)`.
What remains splits into:

* `H1`: `0 < a n` for all `n ∉ S`;
* `H2`: `a n = 1 ↔ n ∈ S`;
* `H3`: part (ii) for odd `n ≥ 3`.
-/

namespace OMA.R_oeis_a283299_R1

open OMA.S_oeis_a283299

/-- Positivity of A283299(n) outside the 17 listed exceptions where a(n) = 1. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 3, 6, 8, 17, 23, 41, 128, 197, 372, 764, 1143, 1893, 3761, 4307, 6408,
    6918} : Finset ℕ) → 0 < a n

/-- Characterization of the exact set S of n with A283299(n) = 1. -/
def H2 : Prop :=
  ∀ n : ℕ, a n = 1 ↔ n ∈ ({0, 3, 6, 8, 17, 23, 41, 128, 197, 372, 764, 1143, 1893, 3761, 4307, 6408,
    6918} : Finset ℕ)

/-- Part (ii) of Zhi-Wei Sun's conjecture for odd n ≥ 3. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = n ∧ SqOrTwice (x + 2 * y + 3 * z)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a283299.main := by
  intro h1 h2 h3
  refine ⟨?_, h2, ?_⟩
  · intro n
    by_cases hn : n ∈ ({0, 3, 6, 8, 17, 23, 41, 128, 197, 372, 764, 1143, 1893, 3761, 4307, 6408,
        6918} : Finset ℕ)
    · have ha : a n = 1 := (h2 n).mpr hn
      omega
    · exact h1 n hn
  · intro n hodd
    by_cases hn : 3 ≤ n
    · exact h3 n hodd hn
    · obtain ⟨k, rfl⟩ := hodd
      have hk : k = 0 := by omega
      subst hk
      exact ⟨1, 0, 0, by norm_num, ⟨1, Or.inl (by norm_num)⟩⟩

end OMA.R_oeis_a283299_R1
