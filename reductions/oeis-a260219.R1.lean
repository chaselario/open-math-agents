import OMAStatements.S_oeis_a260219

/-!
# Reduction oeis-a260219.R1: deduce Part 1 from Part 2; split Part 2 by discriminant sign

Part 1 (`π(pn)^2 + 1 = prime(qn)`) is the special case `(a, b, c) = (1, 0, 1)` of Part 2
(with discriminant `b^2 - 4ac = -4 < 0`, not a square). Furthermore, discriminant `0 = 0^2` is
already excluded by `¬ IsSquare (b^2 - 4ac)`. Thus `main` proves Part 1 directly from `H1`
and splits Part 2 into definite vs. indefinite non-square discriminants:

* `H1`: Part 2 for negative discriminants `b^2 - 4ac < 0`;
* `H2`: Part 2 for positive non-square discriminants `0 < b^2 - 4ac`.
-/

namespace OMA.R_oeis_a260219_R1

open OMA.S_oeis_a260219

/-- Zhi-Wei Sun's general quadratic prime-counting conjecture for negative discriminant. -/
def H1 : Prop :=
  ∀ a b c : ℤ, 0 < a → Int.gcd (Int.gcd a b) c = 1 → (Odd (a + b) ∨ Odd c) →
    b ^ 2 - 4 * a * c < 0 → ∀ n : ℕ, 1 ≤ n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        a * Nat.primeCounting (p * n) ^ 2 + b * Nat.primeCounting (p * n) + c =
          (Nat.nth Nat.Prime (q * n - 1) : ℤ)

/-- Zhi-Wei Sun's general quadratic prime-counting conjecture for positive non-square discriminant. -/
def H2 : Prop :=
  ∀ a b c : ℤ, 0 < a → Int.gcd (Int.gcd a b) c = 1 → (Odd (a + b) ∨ Odd c) →
    0 < b ^ 2 - 4 * a * c → ¬ IsSquare (b ^ 2 - 4 * a * c) → ∀ n : ℕ, 1 ≤ n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        a * Nat.primeCounting (p * n) ^ 2 + b * Nat.primeCounting (p * n) + c =
          (Nat.nth Nat.Prime (q * n - 1) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260219.main := by
  intro h1 h2
  constructor
  · intro n hn
    obtain ⟨p, q, hp, hq, heq⟩ :=
      h1 1 0 1 (by norm_num) (by decide) (Or.inl ⟨0, by norm_num⟩) (by norm_num) n hn
    refine ⟨p, q, hp, hq, ?_⟩
    simp only [one_mul, zero_mul, add_zero] at heq
    exact_mod_cast heq
  · intro a b c ha hgcd hodd hnsq n hn
    rcases lt_trichotomy (b ^ 2 - 4 * a * c) 0 with hlt | heq | hgt
    · exact h1 a b c ha hgcd hodd hlt n hn
    · exfalso
      exact hnsq ⟨0, by omega⟩
    · exact h2 a b c ha hgcd hodd hgt hnsq n hn

end OMA.R_oeis_a260219_R1
