import OMAStatements.S_oeis_a229769

/-!
# Reduction oeis-a229769.R1: exclude n = x^2 + 8 and n = x^2 + 12 inline; split even vs. odd exceptions

Any `n = x^2 + 8` (`x > 0`) has representation `x^2 + 2 * 2^2`, and any `n = x^2 + 12` (`x > 0`)
has representation `x^2 + 3 * 2^2`, so neither lies in the exceptional set. Both infinite families
are ruled out inline in `main`. What remains splits the exceptional set into even and odd parts
(where `x` and `P * y^2` have equal vs. opposite parity):

* `H1`: the set of even exceptional positive integers is finite;
* `H2`: the set of odd exceptional positive integers is finite.
-/

namespace OMA.R_oeis_a229769_R1

open OMA.S_oeis_a229769

/-- Only finitely many positive even n are not of the form x^2 + P*y^2 (x > 0, y > 1, P prime). -/
def H1 : Prop :=
  {n : ℕ | 0 < n ∧ Even n ∧ (¬ ∃ x : ℕ, 0 < x ∧ (n = x ^ 2 + 8 ∨ n = x ^ 2 + 12)) ∧
    ¬ ∃ x y P : ℕ, 0 < x ∧ 1 < y ∧ P.Prime ∧ n = x ^ 2 + P * y ^ 2}.Finite

/-- Only finitely many positive odd n are not of the form x^2 + P*y^2 (x > 0, y > 1, P prime). -/
def H2 : Prop :=
  {n : ℕ | 0 < n ∧ Odd n ∧ (¬ ∃ x : ℕ, 0 < x ∧ (n = x ^ 2 + 8 ∨ n = x ^ 2 + 12)) ∧
    ¬ ∃ x y P : ℕ, 0 < x ∧ 1 < y ∧ P.Prime ∧ n = x ^ 2 + P * y ^ 2}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229769.main := by
  intro h1 h2
  have hsub :
      {n : ℕ | 0 < n ∧ ¬ ∃ x y P : ℕ, 0 < x ∧ 1 < y ∧ P.Prime ∧ n = x ^ 2 + P * y ^ 2} ⊆
      {n : ℕ | 0 < n ∧ Even n ∧ (¬ ∃ x : ℕ, 0 < x ∧ (n = x ^ 2 + 8 ∨ n = x ^ 2 + 12)) ∧
        ¬ ∃ x y P : ℕ, 0 < x ∧ 1 < y ∧ P.Prime ∧ n = x ^ 2 + P * y ^ 2} ∪
      {n : ℕ | 0 < n ∧ Odd n ∧ (¬ ∃ x : ℕ, 0 < x ∧ (n = x ^ 2 + 8 ∨ n = x ^ 2 + 12)) ∧
        ¬ ∃ x y P : ℕ, 0 < x ∧ 1 < y ∧ P.Prime ∧ n = x ^ 2 + P * y ^ 2} := by
    intro n ⟨hpos, hnot⟩
    have h812 : ¬ ∃ x : ℕ, 0 < x ∧ (n = x ^ 2 + 8 ∨ n = x ^ 2 + 12) := by
      rintro ⟨x, hx, rfl | rfl⟩
      · exact hnot ⟨x, 2, 2, hx, by norm_num, Nat.prime_two, by norm_num⟩
      · exact hnot ⟨x, 2, 3, hx, by norm_num, Nat.prime_three, by norm_num⟩
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl ⟨hpos, he, h812, hnot⟩
    · exact Or.inr ⟨hpos, ho, h812, hnot⟩
  exact (h1.union h2).subset hsub

end OMA.R_oeis_a229769_R1
