import OMAStatements.S_oeis_a176549

/-!
# Reduction oeis-a176549.R1: prove mod-3 obstruction (3 ∣ n) and n = 3 (M_37 composite) inline; split n = 6k vs. n = 6k + 3

For `f n = 2*n^2 + 6*n + 1`, if `n % 3 ≠ 0` then `3 ∣ f n` and `f n ≥ 9 > 3`, so `f n` is composite.
For `n = 0`, `f 0 = 1` is not prime. For `n = 3`, `f 3 = 37` and `2^37 - 1 = 223 * 616318177` is
composite. All of these cases (over two-thirds of all `n`) are proved inline in `main`.
What remains splits multiples of 3 (`n ≥ 6`) by parity:

* `H1`: `6 ∣ n` with `6 ≤ n`;
* `H2`: `n % 6 = 3` with `9 ≤ n`.
-/

namespace OMA.R_oeis_a176549_R1

open OMA.S_oeis_a176549

/-- For n ≥ 6 with 6 ∣ n, if 2n^2 + 6n + 1 is prime then 2^(2n^2 + 6n + 1) - 1 is composite. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 6 = 0 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

/-- For n ≥ 9 with n % 6 = 3, if 2n^2 + 6n + 1 is prime then 2^(2n^2 + 6n + 1) - 1 is composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n % 6 = 3 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem not_prime_of_mod3_ne_zero {n : ℕ} (hn : n % 3 ≠ 0) : ¬ (f n).Prime := by
  intro hp
  have h3 : 3 ∣ f n := by
    unfold f
    have hcases : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases hcases with h1 | h2
    · have : (2 * n ^ 2 + 6 * n + 1) % 3 = (2 * (n % 3) ^ 2 + 6 * (n % 3) + 1) % 3 := by
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [this, h1]; decide
    · have : (2 * n ^ 2 + 6 * n + 1) % 3 = (2 * (n % 3) ^ 2 + 6 * (n % 3) + 1) % 3 := by
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [this, h2]; decide
  have hgt : 3 < f n := by
    unfold f
    have h1 : 1 ≤ n := by omega
    nlinarith
  rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega

theorem not_prime_M37 : ¬ (2 ^ 37 - 1).Prime := by
  intro hp
  have hdiv : 223 ∣ 2 ^ 37 - 1 := ⟨616318177, by norm_num⟩
  rcases hp.eq_one_or_self_of_dvd 223 hdiv with h | h <;> norm_num at h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176549.main := by
  intro h1 h2 n hp
  by_cases hn0 : n = 0
  · subst hn0; exact absurd hp (by unfold f; decide)
  · by_cases hmod3 : n % 3 = 0
    · by_cases hn3 : n = 3
      · subst hn3
        simpa [f] using not_prime_M37
      · have hmod6 : n % 6 = 0 ∨ n % 6 = 3 := by omega
        rcases hmod6 with h60 | h63
        · exact h1 n (by omega) h60 hp
        · exact h2 n (by omega) h63 hp
    · exact (not_prime_of_mod3_ne_zero hmod3 hp).elim

end OMA.R_oeis_a176549_R1
