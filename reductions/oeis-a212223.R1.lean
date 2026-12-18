import OMAStatements.S_oeis_a212223

/-!
# Reduction oeis-a212223.R1: prove n = 1, 2, 3 inline via m = 10; split finite (4 ≤ n ≤ 10) vs. asymptotic (n ≥ 11)

The integer `m = 10` has digit sum `2` in base `2` (`1010_2`), base `3` (`101_3`), and base `5` (`20_5`).
This proves `n = 1, 2, 3` simultaneously inline in `main`. What remains splits `n ≥ 4` into:

* `H1`: finite range `4 ≤ n ≤ 10`;
* `H2`: asymptotic open core `11 ≤ n`.
-/

namespace OMA.R_oeis_a212223_R1

open OMA.S_oeis_a212223

/-- Existence of m > 1 with equal digit sums in all prime bases up to prime(n) for 4 ≤ n ≤ 10. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 10 → ∃ m : ℕ, 1 < m ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ Nat.nth Nat.Prime (n - 1) →
      q ≤ Nat.nth Nat.Prime (n - 1) →
      (Nat.digits p m).sum = (Nat.digits q m).sum

/-- Existence of m > 1 with equal digit sums in all prime bases up to prime(n) for n ≥ 11. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → ∃ m : ℕ, 1 < m ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ Nat.nth Nat.Prime (n - 1) →
      q ≤ Nat.nth Nat.Prime (n - 1) →
      (Nat.digits p m).sum = (Nat.digits q m).sum

theorem digits_sum_ten_of_prime_le_five {p : ℕ} (hp : p.Prime) (hle : p ≤ 5) :
    (Nat.digits p 10).sum = 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · decide
  · decide
  · exact absurd hp (by decide)
  · decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212223.main := by
  intro h1 h2 n hn
  by_cases hn3 : n ≤ 3
  · refine ⟨10, by norm_num, fun p q hp hq hple hqle => ?_⟩
    have hnth : Nat.nth Nat.Prime (n - 1) ≤ 5 := by
      have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl
      · simp [Nat.nth_prime_zero_eq_two]
      · simp [Nat.nth_prime_one_eq_three]
      · simp [Nat.nth_prime_two_eq_five]
    rw [digits_sum_ten_of_prime_le_five hp (le_trans hple hnth),
      digits_sum_ten_of_prime_le_five hq (le_trans hqle hnth)]
  · by_cases hle : n ≤ 10
    · exact h1 n (by omega) hle
    · exact h2 n (by omega)

end OMA.R_oeis_a212223_R1
