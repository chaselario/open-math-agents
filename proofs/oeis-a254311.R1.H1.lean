import OMAReductions.R_oeis_a254311_R1
import Mathlib

-- Step oeis-a254311.R1.H1: the entries of the array A254312 are pairwise distinct.

/-!
`6 * A n k = 2 ^ n * o + 4` with `o = 2 ^ (a n - n) * (6 k - c) - 1` odd, because the numerator is divisible
by `6` and `a n ≥ 2 n`. The `2`-adic valuation of `6 A - 4` recovers `n`, then `k` follows by cancellation.
-/

namespace OMA.P_oeis_a254311_R1_H1

open OMA.S_oeis_a254311

lemma a_ge (n : ℕ) : 2 * n ≤ a n := by
  unfold a
  apply Nat.le_floor
  have h1 : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h2 : 2 * Real.log (3 / 2) ≤ Real.log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    apply Real.log_le_log (by positivity)
    norm_num
  rw [le_div_iff₀ h1]
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma four_pow_mod (u : ℕ) : (4 : ℤ) ^ u % 3 = 1 := by
  have : (4 : ℤ) ^ u ≡ 1 ^ u [ZMOD 3] := Int.ModEq.pow u (by decide)
  simpa [Int.ModEq] using this

/-- The numerator is divisible by `6`. -/
lemma six_dvd (n k : ℕ) (hn : 1 ≤ n) :
    (6 : ℤ) ∣ 2 ^ a n * (6 * (k : ℤ) - (3 - (-1) ^ a n) * (1 - (-1) ^ n) / 2) - 2 ^ n + 4 := by
  have ha : 2 ≤ a n := by have := a_ge n; omega
  obtain ⟨v, hv | hv⟩ := Nat.even_or_odd' n <;> obtain ⟨u, hu | hu⟩ := Nat.even_or_odd' (a n)
  all_goals
    rw [hu, hv]
    simp only [pow_succ, pow_mul, neg_one_sq, one_pow, neg_one_mul]
    norm_num
    have hX := four_pow_mod u
    have hY := four_pow_mod v
    first
    | (have hv1 : 1 ≤ v := by omega
       obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
       have hZ := four_pow_mod w
       simp only [pow_succ] at hY ⊢
       generalize (4 : ℤ) ^ u = X at *
       generalize (4 : ℤ) ^ w = Z at *
       first
       | (rw [show X * (6 * (k : ℤ)) - Z * 4 + 4 = 6 * (X * k) + (4 - 4 * Z) by ring]; omega)
       | (rw [show X * 2 * (6 * (k : ℤ)) - Z * 4 + 4 = 6 * (2 * X * k) + (4 - 4 * Z) by ring]; omega)
       | omega)
    | (generalize (4 : ℤ) ^ u = X at *
       generalize (4 : ℤ) ^ v = Y at *
       first
       | (rw [show X * (6 * (k : ℤ) - 2) - Y * 2 + 4 = 6 * (X * k) + (4 - 2 * X - 2 * Y) by ring]; omega)
       | (rw [show X * 2 * (6 * (k : ℤ) - 4) - Y * 2 + 4 = 6 * (2 * X * k) + (4 - 8 * X - 2 * Y) by ring]; omega)
       | omega)

lemma pow_odd_inj (n m : ℕ) (o o' : ℤ) (ho : Odd o) (ho' : Odd o')
    (h : (2 : ℤ) ^ n * o = 2 ^ m * o') : n = m := by
  wlog hnm : n ≤ m generalizing n m o o'
  · exact (this m n o' o ho' ho h.symm (by omega)).symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, mul_assoc] at h
  have h2 : o = 2 ^ j * o' := mul_left_cancel₀ (by positivity) h
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · exfalso
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [h2, pow_add, pow_one] at ho
    exact (Int.not_even_iff_odd.mpr ho) ⟨2 ^ i * o', by ring⟩

lemma key (n k : ℕ) (hn : 1 ≤ n) :
    6 * A n k - 4 = 2 ^ n *
      (2 ^ (a n - n) * (6 * (k : ℤ) - (3 - (-1) ^ a n) * (1 - (-1) ^ n) / 2) - 1) := by
  unfold A
  rw [Int.mul_ediv_cancel' (six_dvd n k hn)]
  have h2 : (2 : ℤ) ^ a n = 2 ^ n * 2 ^ (a n - n) := by
    rw [← pow_add]; congr 1; have := a_ge n; omega
  rw [h2]
  ring

lemma odd_part (n k : ℕ) (hn : 1 ≤ n) :
    Odd (2 ^ (a n - n) * (6 * (k : ℤ) - (3 - (-1) ^ a n) * (1 - (-1) ^ n) / 2) - 1) := by
  have : 1 ≤ a n - n := by have := a_ge n; omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le this
  rw [hi, pow_add, pow_one]
  exact ⟨2 ^ i * (6 * (k : ℤ) - (3 - (-1) ^ a n) * (1 - (-1) ^ n) / 2) - 1, by ring⟩

theorem main : OMA.R_oeis_a254311_R1.H1 := by
  intro p q hp1 hp2 hq1 hq2 h
  obtain ⟨n, k⟩ := p
  obtain ⟨m, l⟩ := q
  simp only at hp1 hp2 hq1 hq2 h
  have e : 6 * A n k - 4 = 6 * A m l - 4 := by rw [h]
  rw [key n k hp1, key m l hq1] at e
  have hnm : n = m := pow_odd_inj _ _ _ _ (odd_part n k hp1) (odd_part m l hq1) e
  subst hnm
  have e2 := mul_left_cancel₀ (by positivity) e
  have e3 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (a n - n) ≠ 0) (sub_left_inj.mp e2)
  have : (k : ℤ) = l := by linarith
  simp only [Prod.mk.injEq, true_and]
  exact_mod_cast this

end OMA.P_oeis_a254311_R1_H1

theorem OMA.solution : OMA.R_oeis_a254311_R1.H1 := OMA.P_oeis_a254311_R1_H1.main
