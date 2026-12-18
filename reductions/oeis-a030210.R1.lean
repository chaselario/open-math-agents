import OMAStatements.S_oeis_a030210

/-!
# Reduction oeis-a030210.R1: prove p = 2; split ramified/small primes vs. split and inert primes in Q(sqrt(5))

The modular form `(η(q) η(q^5))^4` has level `Γ_0(5)`. For `p = 2`, direct expansion gives
`etaCoeff 2 = -4`, so `(-4)^2 = 16 < 32 = 4 * 2^3`, proved inline in `main`.
What remains splits odd primes `p ≥ 3` according to their splitting behavior in `ℚ(√5)` (mod 5):

* `H1`: `p = 5` (the ramified level prime) and split primes `p ≡ 1, 4 (mod 5)`;
* `H2`: inert primes `p ≡ 2, 3 (mod 5)` (including `p = 3`).
-/

namespace OMA.R_oeis_a030210_R1

open OMA.S_oeis_a030210

/-- Ramanujan-Petersson bound for p = 5 and primes p ≡ 1 or 4 (mod 5). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → (p = 5 ∨ p % 5 = 1 ∨ p % 5 = 4) → (etaCoeff p) ^ 2 < 4 * (p : ℤ) ^ 3

/-- Ramanujan-Petersson bound for odd primes p ≡ 2 or 3 (mod 5). -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 ≤ p → (p % 5 = 2 ∨ p % 5 = 3) → (etaCoeff p) ^ 2 < 4 * (p : ℤ) ^ 3

theorem etaCoeff_two : etaCoeff 2 = -4 := by
  unfold etaCoeff
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  rw [Finset.prod_pair (by decide)]
  rw [Polynomial.coeff_X_mul]
  have h1 : (((1 - Polynomial.X ^ 1 : Polynomial ℤ) ^ 4 * (1 - Polynomial.X ^ (5 * 1)) ^ 4) *
      ((1 - Polynomial.X ^ 2) ^ 4 * (1 - Polynomial.X ^ (5 * 2)) ^ 4)).coeff 1 = -4 := by
    simp only [pow_one, mul_one, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add]
    have c10 : ((1 - Polynomial.X : Polynomial ℤ) ^ 4).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero]
    have c11 : ((1 - Polynomial.X : Polynomial ℤ) ^ 4).coeff 1 = -4 := by
      have : (1 - Polynomial.X : Polynomial ℤ) ^ 4 =
          1 - 4 * Polynomial.X + 6 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by ring
      rw [this]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have c50 : ((1 - Polynomial.X ^ 5 : Polynomial ℤ) ^ 4).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero]
    have c51 : ((1 - Polynomial.X ^ 5 : Polynomial ℤ) ^ 4).coeff 1 = 0 := by
      have : (1 - Polynomial.X ^ 5 : Polynomial ℤ) ^ 4 =
          1 - 4 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 10 - 4 * Polynomial.X ^ 15 + Polynomial.X ^ 20 := by ring
      rw [this]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have c20 : ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 4).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero]
    have c21 : ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 4).coeff 1 = 0 := by
      have : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 4 =
          1 - 4 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 6 + Polynomial.X ^ 8 := by ring
      rw [this]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have c100 : ((1 - Polynomial.X ^ 10 : Polynomial ℤ) ^ 4).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero]
    have c101 : ((1 - Polynomial.X ^ 10 : Polynomial ℤ) ^ 4).coeff 1 = 0 := by
      have : (1 - Polynomial.X ^ 10 : Polynomial ℤ) ^ 4 =
          1 - 4 * Polynomial.X ^ 10 + 6 * Polynomial.X ^ 20 - 4 * Polynomial.X ^ 30 + Polynomial.X ^ 40 := by ring
      rw [this]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
    simp [c10, c11, c50, c51, c20, c21, c100, c101]
  exact h1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030210.main := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    rw [etaCoeff_two]
    norm_num
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hp5 : p = 5
    · exact h1 p hp (Or.inl hp5)
    · have hnd5 : ¬ 5 ∣ p := fun hdvd => hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd).symm
      have hmod : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
        have hne0 : p % 5 ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
        omega
      rcases hmod with h | h | h | h
      · exact h1 p hp (Or.inr (Or.inl h))
      · exact h2 p hp hp3 (Or.inl h)
      · exact h2 p hp hp3 (Or.inr h)
      · exact h1 p hp (Or.inr (Or.inr h))

end OMA.R_oeis_a030210_R1
