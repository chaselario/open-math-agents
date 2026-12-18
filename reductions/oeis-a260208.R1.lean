import OMAStatements.S_oeis_a260208

/-!
# Reduction oeis-a260208.R1: deduce Part 1 from Part 2; split Part 2 into b = 1 vs. b = -1

Part 1 (`2 * p * n + 1 = prime(q * n)`) is the special case `a = 2, b = 1` of Part 2.
Thus `main` proves Part 1 directly from `H1` and splits Part 2 into its two sign cases:

* `H1`: Part 2 for `b = 1` (`a * p * n + 1 = prime(q * n)`);
* `H2`: Part 2 for `b = -1` (`a * p * n - 1 = prime(q * n)`).
-/

namespace OMA.R_oeis_a260208_R1

open OMA.S_oeis_a260208

/-- General Sun conjecture A260208 for b = 1: a*p*n + 1 = prime(q*n). -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → Even a → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℤ) * p * n + 1 = (Nat.nth Nat.Prime (q * n - 1) : ℤ)

/-- General Sun conjecture A260208 for b = -1: a*p*n - 1 = prime(q*n). -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → Even a → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℤ) * p * n - 1 = (Nat.nth Nat.Prime (q * n - 1) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260208.main := by
  intro h1 h2
  constructor
  · intro n hn
    obtain ⟨p, q, hp, hq, heq⟩ := h1 2 (by norm_num) ⟨1, rfl⟩ n hn
    refine ⟨p, q, hp, hq, ?_⟩
    exact_mod_cast heq
  · intro a ha heven b hb n hn
    rcases hb with rfl | rfl
    · exact h1 a ha heven n hn
    · obtain ⟨p, q, hp, hq, heq⟩ := h2 a ha heven n hn
      exact ⟨p, q, hp, hq, by linarith⟩

end OMA.R_oeis_a260208_R1
