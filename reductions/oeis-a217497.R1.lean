import OMAStatements.S_oeis_a217497

/-!
# Reduction oeis-a217497.R1: eliminate 12 of 15 residue classes mod 15 inline; split n ≡ 6, 9, 12 (mod 15)

For `f n = 2*n^2 + 54*n + 25 ≥ 25`:
* modulo 3, `f n ≡ 2*n^2 + 1 (mod 3)`, so `3 ∣ f n` whenever `n % 3 ≠ 0`;
* modulo 5, `f n ≡ 2*n^2 - n (mod 5)`, so `5 ∣ f n` whenever `n % 5 = 0` or `n % 5 = 3`.
Since `f n ≥ 25 > 5`, `f n` is composite in all 12 of those residue classes mod 15!
Only `n % 15 ∈ {6, 9, 12}` can yield a prime `f n`. This is proved inline in `main`, splitting
the 3 surviving classes into:

* `H1`: `n % 15 = 6`;
* `H2`: `n % 15 = 9`;
* `H3`: `n % 15 = 12`.
-/

namespace OMA.R_oeis_a217497_R1

open OMA.S_oeis_a217497

/-- Conjecture A217497 for n ≡ 6 (mod 15). -/
def H1 : Prop :=
  ∀ n : ℕ, n % 15 = 6 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

/-- Conjecture A217497 for n ≡ 9 (mod 15). -/
def H2 : Prop :=
  ∀ n : ℕ, n % 15 = 9 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

/-- Conjecture A217497 for n ≡ 12 (mod 15). -/
def H3 : Prop :=
  ∀ n : ℕ, n % 15 = 12 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem not_prime_mod3 {n : ℕ} (hn : n % 3 ≠ 0) : ¬ (f n).Prime := by
  intro hp
  have h3 : 3 ∣ f n := by
    unfold f
    rw [Nat.dvd_iff_mod_eq_zero]
    have hred : (2 * n ^ 2 + 54 * n + 25) % 3 = (2 * (n % 3) ^ 2 + 54 * (n % 3) + 25) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rw [hred]
    have hcases : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h <;> (rw [h]; decide)
  have hgt : 3 < f n := by unfold f; nlinarith
  rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega

theorem not_prime_mod5 {n : ℕ} (hn : n % 5 = 0 ∨ n % 5 = 3) : ¬ (f n).Prime := by
  intro hp
  have h5 : 5 ∣ f n := by
    unfold f
    rw [Nat.dvd_iff_mod_eq_zero]
    have hred : (2 * n ^ 2 + 54 * n + 25) % 5 = (2 * (n % 5) ^ 2 + 54 * (n % 5) + 25) % 5 := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rw [hred]
    rcases hn with h | h <;> (rw [h]; decide)
  have hgt : 5 < f n := by unfold f; nlinarith
  rcases hp.eq_one_or_self_of_dvd 5 h5 with h | h <;> omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a217497.main := by
  intro h1 h2 h3 n hp
  by_cases hm3 : n % 3 = 0
  · by_cases h5 : n % 5 = 0 ∨ n % 5 = 3
    · exact (not_prime_mod5 h5 hp).elim
    · have h15 : n % 15 = 6 ∨ n % 15 = 9 ∨ n % 15 = 12 := by
        have hlt : n % 15 < 15 := Nat.mod_lt n (by decide)
        have h50 : n % 5 ≠ 0 := fun h => h5 (Or.inl h)
        have h53 : n % 5 ≠ 3 := fun h => h5 (Or.inr h)
        have h3' : (n % 15) % 3 = 0 := by omega
        have h50' : (n % 15) % 5 ≠ 0 := by omega
        have h53' : (n % 15) % 5 ≠ 3 := by omega
        generalize n % 15 = r at hlt h3' h50' h53' ⊢
        interval_cases r <;> omega
      rcases h15 with hm | hm | hm
      · exact h1 n hm hp
      · exact h2 n hm hp
      · exact h3 n hm hp
  · exact (not_prime_mod3 hm3 hp).elim

end OMA.R_oeis_a217497_R1
