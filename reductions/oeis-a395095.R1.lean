import OMAStatements.S_oeis_a395095

/-!
# Reduction oeis-a395095.R1: prove n = 0, 1, 2, 3 inline; split n ≥ 4 by parity

For `n = 0, 1, 2, 3`, the primorials are `1, 2, 6, 30`, and `d = 1` gives the primes
`1 + 1 = 2`, `1 + 2 = 3`, `1 + 6 = 7`, and `1 + 30 = 31`. All four base cases are proved
inline in `main`. What remains splits `n ≥ 4` by parity:

* `H1`: even `n ≥ 4`;
* `H2`: odd `n ≥ 5`.
-/

namespace OMA.R_oeis_a395095_R1

open OMA.S_oeis_a395095

/-- Existence of a divisor d of primorial(n) with d + primorial(n)/d prime for even n ≥ 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    ∃ d : ℕ, 0 < d ∧ d ∣ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i ∧
      (d + (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / d).Prime

/-- Existence of a divisor d of primorial(n) with d + primorial(n)/d prime for odd n ≥ 5. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n →
    ∃ d : ℕ, 0 < d ∧ d ∣ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i ∧
      (d + (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395095.main := by
  intro h1 h2 n
  match n with
  | 0 =>
    exact ⟨1, by norm_num, one_dvd _, by simp; norm_num⟩
  | 1 =>
    refine ⟨1, by norm_num, one_dvd _, ?_⟩
    simp [Finset.prod_range_one, Nat.nth_prime_zero_eq_two]
    norm_num
  | 2 =>
    refine ⟨1, by norm_num, one_dvd _, ?_⟩
    rw [Finset.prod_range_succ, Finset.prod_range_one, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three]
    norm_num
  | 3 =>
    refine ⟨1, by norm_num, one_dvd _, ?_⟩
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    norm_num
  | n + 4 =>
    rcases Nat.even_or_odd (n + 4) with he | ho
    · exact h1 (n + 4) (by omega) he
    · exact h2 (n + 4) (by have := Nat.odd_iff.mp ho; omega) ho

end OMA.R_oeis_a395095_R1
