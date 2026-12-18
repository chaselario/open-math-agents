import OMAStatements.S_oeis_a263466

/-!
# Reduction oeis-a263466.R1: prove infinite families (k^2 + 9 prime, k^2 + 25 prime) inline; split remaining k mod 4

Whenever `k^2 + 9` is prime, `p = 3` witnesses the conjecture; whenever `k^2 + 25` is prime,
`p = 5` witnesses it. (In particular this covers `k = 2, 4, 6, 8`.) Both infinite families are
proved inline in `main`. What remains splits positive even `k` with `k^2 + 9` and `k^2 + 25`
composite by `k mod 4`:

* `H1`: `k ≡ 0 (mod 4)` (with `k^2 + 9` and `k^2 + 25` composite);
* `H2`: `k ≡ 2 (mod 4)` (with `k^2 + 9` and `k^2 + 25` composite).
-/

namespace OMA.R_oeis_a263466_R1

open OMA.S_oeis_a263466

/-- Conjecture A263466 for positive k ≡ 0 (mod 4) when k^2 + 9 and k^2 + 25 are composite. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k % 4 = 0 → ¬ Nat.Prime (k ^ 2 + 9) → ¬ Nat.Prime (k ^ 2 + 25) →
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (k ^ 2 + p ^ 2)

/-- Conjecture A263466 for positive k ≡ 2 (mod 4) when k^2 + 9 and k^2 + 25 are composite. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k % 4 = 2 → ¬ Nat.Prime (k ^ 2 + 9) → ¬ Nat.Prime (k ^ 2 + 25) →
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (k ^ 2 + p ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263466.main := by
  intro h1 h2 k hk heven
  by_cases h9 : Nat.Prime (k ^ 2 + 9)
  · exact ⟨3, by norm_num, by simpa using h9⟩
  · by_cases h25 : Nat.Prime (k ^ 2 + 25)
    · exact ⟨5, by norm_num, by simpa using h25⟩
    · have hk2 : k % 2 = 0 := Nat.even_iff.mp heven
      have hmod4 : k % 4 = 0 ∨ k % 4 = 2 := by omega
      rcases hmod4 with h40 | h42
      · exact h1 k hk h40 h9 h25
      · exact h2 k hk h42 h9 h25

end OMA.R_oeis_a263466_R1
