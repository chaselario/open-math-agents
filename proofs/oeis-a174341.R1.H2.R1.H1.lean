import OMAReductions.R_oeis_a174341_R1_H2_R1

-- Step oeis-a174341.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a174341.R1.H2.R1
-- Credit: @chaselario
-- Proof: Mathlib's von Staudt-Clausen gives B_n + sum_{q prime, (q-1) | n} 1/q = z in Z. Multiplying
-- by P = prod q shows B_n * P is an integer, so den(B_n) | P, and a prime p | den(B_n) is one of the q.

open Finset in
theorem OMA.solution : OMA.R_oeis_a174341_R1_H2_R1.H1 := by
  intro n p hn hev hp hdvd
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by obtain ⟨r, hr⟩ := hev; omega⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set T := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hT
  set P : ℕ := ∏ q ∈ T, q with hP
  have hP0 : (P : ℚ) ≠ 0 := by
    rw [hP, Nat.cast_prod]
    exact prod_ne_zero_iff.2 fun q hq => by
      have := (mem_filter.1 hq).2.1.pos; positivity
  have hS : (∑ q ∈ T, (1 : ℚ) / q) * P = ((∑ q ∈ T, ∏ r ∈ T.erase q, r : ℕ) : ℚ) := by
    rw [sum_mul, Nat.cast_sum]
    refine sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by have := (mem_filter.1 hq).2.1.pos; positivity
    rw [hP, Nat.cast_prod, ← mul_prod_erase T (fun r => (r : ℚ)) hq, Nat.cast_prod]
    field_simp
  have hB : bernoulli' (2 * k) = bernoulli (2 * k) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  obtain ⟨m, hBP⟩ : ∃ m : ℤ, bernoulli' (2 * k) * P = (m : ℚ) := by
    refine ⟨z * P - (∑ q ∈ T, ∏ r ∈ T.erase q, r : ℕ), ?_⟩
    rw [hB, eq_sub_of_add_eq hz.symm, sub_mul, hS]
    push_cast; ring
  have hden : (bernoulli' (2 * k)).den ∣ P := by
    have key : bernoulli' (2 * k) = (m : ℚ) / (P : ℚ) := by
      rw [eq_div_iff hP0, hBP]
    have h2 := Rat.den_dvd m (P : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, ← key] at h2
    exact_mod_cast h2
  have hpP : p ∣ P := dvd_trans hdvd hden
  rw [hP] at hpP
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpP
  have hq' := mem_filter.1 hq
  rw [(Nat.prime_dvd_prime_iff_eq hp hq'.2.1).1 hpq]
  exact hq'.2.2
