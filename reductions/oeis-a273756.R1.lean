import OMAStatements.S_oeis_a273756

/-!
# Reduction oeis-a273756.R1: prove L = 0 and L = 1 inline; split Polignac (L = 2) vs. longer quadratic runs (L ≥ 3)

For `L = 0` and `L = 1`, `p = 2` works immediately (proved inline in `main`).
For `L = 2`, the condition is `p` and `p + 2n + 2` both prime (Polignac's conjecture for all even gaps).
For `L ≥ 3`, it asks for longer Euler-type prime-generating quadratic runs. What remains splits into:

* `H1`: `L = 2` (Polignac's conjecture: every even gap `2n + 2` occurs between two primes);
* `H2`: `3 ≤ L` (longer initial prime runs of `p + (2n + 1)x + x^2`).
-/

namespace OMA.R_oeis_a273756_R1

open OMA.S_oeis_a273756

/-- Every even gap 2n + 2 occurs between two primes p and p + 2n + 2 (L = 2). -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ (p + (2 * n + 2)).Prime

/-- Arbitrarily long (L ≥ 3) initial prime runs for p + (2n + 1)x + x^2. -/
def H2 : Prop :=
  ∀ n L : ℕ, 3 ≤ L → ∃ p : ℕ, p.Prime ∧
    ∀ x : ℕ, x < L → (p + (2 * n + 1) * x + x ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273756.main := by
  intro h1 h2 n L
  match L with
  | 0 => exact ⟨2, Nat.prime_two, fun x hx => by omega⟩
  | 1 =>
    refine ⟨2, Nat.prime_two, fun x hx => ?_⟩
    have hx0 : x = 0 := by omega
    subst hx0
    simpa using Nat.prime_two
  | 2 =>
    obtain ⟨p, hp, hp2⟩ := h1 n
    refine ⟨p, hp, fun x hx => ?_⟩
    have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl
    · simpa using hp
    · have : p + (2 * n + 1) * 1 + 1 ^ 2 = p + (2 * n + 2) := by omega
      rwa [this]
  | m + 3 => exact h2 n (m + 3) (by omega)

end OMA.R_oeis_a273756_R1
