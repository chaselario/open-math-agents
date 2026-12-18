import OMAStatements.S_oeis_a114735

/-!
# Reduction oeis-a114735.R1: prove orders 0 and 1; split binary, ternary, and higher orders

For `order = 0` (`∅`, `Φ_1(X) = X - 1`) and `order = 1` (`{3}`, `Φ_3(X) = 1 + X + X^2`),
all coefficients lie in `{-1, 0, 1}`. These are proved inline in `main`. What remains:

* `H1`: `order = 2` (binary flat cyclotomic polynomials, e.g. `{3, 5}`, provable finitely);
* `H2`: `order = 3` (ternary flat cyclotomic polynomials, provable finitely);
* `H3`: `4 ≤ order` (higher-order flat cyclotomic polynomials, the open core).
-/

namespace OMA.R_oeis_a114735_R1

open OMA.S_oeis_a114735

/-- There is a flat binary cyclotomic polynomial (product of 2 distinct odd primes). -/
def H1 : Prop :=
  ∃ primes : Finset ℕ,
    primes.card = 2 ∧
    (∀ p ∈ primes, Nat.Prime p ∧ Odd p) ∧
    ∀ k : ℕ, ((Polynomial.cyclotomic (∏ p ∈ primes, p) ℤ).coeff k).natAbs ≤ 1

/-- There is a flat ternary cyclotomic polynomial (product of 3 distinct odd primes). -/
def H2 : Prop :=
  ∃ primes : Finset ℕ,
    primes.card = 3 ∧
    (∀ p ∈ primes, Nat.Prime p ∧ Odd p) ∧
    ∀ k : ℕ, ((Polynomial.cyclotomic (∏ p ∈ primes, p) ℤ).coeff k).natAbs ≤ 1

/-- There is a flat cyclotomic polynomial of every order ≥ 4. -/
def H3 : Prop :=
  ∀ order : ℕ, 4 ≤ order → ∃ primes : Finset ℕ,
    primes.card = order ∧
    (∀ p ∈ primes, Nat.Prime p ∧ Odd p) ∧
    ∀ k : ℕ, ((Polynomial.cyclotomic (∏ p ∈ primes, p) ℤ).coeff k).natAbs ≤ 1

theorem order_zero :
    ∃ primes : Finset ℕ,
      primes.card = 0 ∧
      (∀ p ∈ primes, Nat.Prime p ∧ Odd p) ∧
      ∀ k : ℕ, ((Polynomial.cyclotomic (∏ p ∈ primes, p) ℤ).coeff k).natAbs ≤ 1 := by
  refine ⟨∅, rfl, by simp, fun k => ?_⟩
  simp only [Finset.prod_empty, Polynomial.cyclotomic_one]
  rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]

theorem order_one :
    ∃ primes : Finset ℕ,
      primes.card = 1 ∧
      (∀ p ∈ primes, Nat.Prime p ∧ Odd p) ∧
      ∀ k : ℕ, ((Polynomial.cyclotomic (∏ p ∈ primes, p) ℤ).coeff k).natAbs ≤ 1 := by
  refine ⟨{3}, rfl, ?_, fun k => ?_⟩
  · intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact ⟨by norm_num, ⟨1, rfl⟩⟩
  · simp only [Finset.prod_singleton]
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [Polynomial.cyclotomic_prime ℤ 3]
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    by_cases hk : k < 3
    · have hsum : (∑ x ∈ Finset.range 3, if k = x then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hk)]
      rw [hsum]; norm_num
    · have hsum : (∑ x ∈ Finset.range 3, if k = x then (1 : ℤ) else 0) = 0 := by
        rw [Finset.sum_ite_eq, if_neg (by simpa [Finset.mem_range] using hk)]
      rw [hsum]; norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a114735.main := by
  intro h1 h2 h3 order
  match order with
  | 0 => exact order_zero
  | 1 => exact order_one
  | 2 => exact h1
  | 3 => exact h2
  | n + 4 => exact h3 (n + 4) (by omega)

end OMA.R_oeis_a114735_R1
