import OMAStatements.S_mse_2960850

/-!
# Reduction mse-2960850.R1: rule out composite Fermat numbers F_5, F_6, F_7; split known vs. unknown Fermat primes

The Fermat numbers `F_5 = 2^32 + 1 = 641 * 6700417`, `F_6 = 2^64 + 1 = 274177 * 67280421310721`,
and `F_7 = 2^128 + 1 = 59649589127497217 * 5704689200685129054721` are composite, so `n = 5, 6, 7`
hold vacuously. This is proved inline in `main`. What remains splits into:

* `H1`: none of the five known Fermat primes (`n ≤ 4`, i.e., `3, 5, 17, 257, 65537`) divides an odd perfect number;
* `H2`: no hypothetical Fermat prime with `n ≥ 8` divides an odd perfect number.
-/

namespace OMA.R_mse_2960850_R1

open OMA.S_mse_2960850

/-- None of the five known Fermat primes (n ≤ 4) divides an odd perfect number. -/
def H1 : Prop :=
  ∀ n N : ℕ, n ≤ 4 → (2 ^ 2 ^ n + 1).Prime → Odd N → 0 < N →
    ArithmeticFunction.sigma 1 N = 2 * N → ¬ (2 ^ 2 ^ n + 1) ∣ N

/-- No hypothetical Fermat prime with n ≥ 8 divides an odd perfect number. -/
def H2 : Prop :=
  ∀ n N : ℕ, 8 ≤ n → (2 ^ 2 ^ n + 1).Prime → Odd N → 0 < N →
    ArithmeticFunction.sigma 1 N = 2 * N → ¬ (2 ^ 2 ^ n + 1) ∣ N

theorem not_prime_F5 : ¬ (2 ^ 2 ^ 5 + 1).Prime := by
  intro hp
  have hdiv : 641 ∣ 2 ^ 2 ^ 5 + 1 := ⟨6700417, by norm_num⟩
  rcases hp.eq_one_or_self_of_dvd 641 hdiv with h | h <;> norm_num at h

theorem not_prime_F6 : ¬ (2 ^ 2 ^ 6 + 1).Prime := by
  intro hp
  have hdiv : 274177 ∣ 2 ^ 2 ^ 6 + 1 := ⟨67280421310721, by norm_num⟩
  rcases hp.eq_one_or_self_of_dvd 274177 hdiv with h | h <;> norm_num at h

theorem not_prime_F7 : ¬ (2 ^ 2 ^ 7 + 1).Prime := by
  intro hp
  have hdiv : 59649589127497217 ∣ 2 ^ 2 ^ 7 + 1 := ⟨5704689200685129054721, by norm_num⟩
  rcases hp.eq_one_or_self_of_dvd 59649589127497217 hdiv with h | h <;> norm_num at h

theorem main : H1 → H2 → type_of% @OMA.S_mse_2960850.main := by
  intro h1 h2 n N hp hodd hpos hsig
  by_cases hn4 : n ≤ 4
  · exact h1 n N hn4 hp hodd hpos hsig
  · by_cases hn8 : 8 ≤ n
    · exact h2 n N hn8 hp hodd hpos hsig
    · have : n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl
      · exact (not_prime_F5 hp).elim
      · exact (not_prime_F6 hp).elim
      · exact (not_prime_F7 hp).elim

end OMA.R_mse_2960850_R1
