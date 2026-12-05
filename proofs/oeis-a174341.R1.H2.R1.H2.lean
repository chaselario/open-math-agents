import OMAReductions.R_oeis_a174341_R1_H2_R1

-- Step oeis-a174341.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a174341.R1.H2.R1
-- Credit: @chaselario
-- Proof: by Mathlib's von Staudt-Clausen, B_n = z - sum_{q in T} 1/q. First p | den forces p in T.
-- With P' = prod of the other q, B_n * (p P') = M = z p P' - P' - p N', so num * P' = M d and
-- (num + d) P' = p d (z P' - N'). Since p is coprime to P', p | num + d.

open Finset in
theorem OMA.solution : OMA.R_oeis_a174341_R1_H2_R1.H2 := by
  intro n p hn hev hp d hd
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by obtain ⟨r, hr⟩ := hev; omega⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set T := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hT
  have hpos : ∀ q ∈ T, (q : ℚ) ≠ 0 := fun q hq => by
    have := (mem_filter.1 hq).2.1.pos; positivity
  have hB : bernoulli' (2 * k) = bernoulli (2 * k) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  -- integrality: B * prod T is an integer
  have intg : ∀ U ⊆ T, ∃ N : ℤ, (∑ q ∈ U, (1 : ℚ) / q) * (∏ q ∈ U, (q : ℚ)) = N := by
    intro U hU
    refine ⟨((∑ q ∈ U, ∏ r ∈ U.erase q, r : ℕ) : ℤ), ?_⟩
    rw [sum_mul]; push_cast
    refine sum_congr rfl fun q hq => ?_
    rw [← mul_prod_erase U (fun r => (r : ℚ)) hq]
    have := hpos q (hU hq)
    field_simp
  have hP0 : ∀ U ⊆ T, (∏ q ∈ U, (q : ℚ)) ≠ 0 := fun U hU =>
    prod_ne_zero_iff.2 fun q hq => hpos q (hU hq)
  -- p ∈ T
  have hpT : p ∈ T := by
    obtain ⟨N, hN⟩ := intg T subset_rfl
    have hBP : bernoulli' (2 * k) * (∏ q ∈ T, (q : ℚ)) = ((z * ∏ q ∈ T, (q : ℤ) - N : ℤ) : ℚ) := by
      rw [hB, eq_sub_of_add_eq hz.symm, sub_mul, hN]; push_cast; ring
    have key : bernoulli' (2 * k) = ((z * ∏ q ∈ T, (q : ℤ) - N : ℤ) : ℚ) / ((∏ q ∈ T, q : ℕ) : ℤ) := by
      rw [Int.cast_natCast, Nat.cast_prod, eq_div_iff (hP0 T subset_rfl), hBP]
    have h2 := Rat.den_dvd (z * ∏ q ∈ T, (q : ℤ) - N) ((∏ q ∈ T, q : ℕ) : ℤ)
    rw [Rat.divInt_eq_div, ← key] at h2
    have hpd : (p : ℤ) ∣ (bernoulli' (2 * k)).den := ⟨d, hd⟩
    have : p ∣ ∏ q ∈ T, q := by exact_mod_cast dvd_trans hpd h2
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 this
    rwa [(Nat.prime_dvd_prime_iff_eq hp (mem_filter.1 hq).2.1).1 hpq]
  set U := T.erase p with hU
  have hUT : U ⊆ T := erase_subset p T
  obtain ⟨N', hN'⟩ := intg U hUT
  set P' : ℤ := ∏ q ∈ U, (q : ℤ) with hP'
  have hP'Q : ((P' : ℤ) : ℚ) = ∏ q ∈ U, (q : ℚ) := by rw [hP']; push_cast; rfl
  have hp0 : (p : ℚ) ≠ 0 := by have := hp.pos; positivity
  -- B * (p * P') = M
  have hS : (∑ q ∈ T, (1 : ℚ) / q) = 1 / p + ∑ q ∈ U, (1 : ℚ) / q := by
    rw [hU, ← add_sum_erase T _ hpT]
  have hM : bernoulli' (2 * k) * ((p : ℚ) * P') = ((z * p * P' - P' - p * N' : ℤ) : ℚ) := by
    rw [hB, eq_sub_of_add_eq hz.symm, hS, hP'Q]
    have e : (∑ q ∈ U, (1 : ℚ) / q) * (p * ∏ q ∈ U, (q : ℚ)) = p * N' := by
      rw [mul_left_comm, hN']
    have e2 : (z - (1 / p + ∑ q ∈ U, (1 : ℚ) / q)) * (p * ∏ q ∈ U, (q : ℚ))
        = z * p * (∏ q ∈ U, (q : ℚ)) - (∏ q ∈ U, (q : ℚ)) - (∑ q ∈ U, (1 : ℚ) / q) * (p * ∏ q ∈ U, (q : ℚ)) := by
      field_simp; ring
    rw [e2, e]; push_cast; rw [hP'Q]
  -- num * P' = M * d
  have hnum : (bernoulli' (2 * k)).num * P' = (z * p * P' - P' - p * N') * d := by
    have hden0 : ((bernoulli' (2 * k)).den : ℚ) ≠ 0 := by positivity
    have h1 := Rat.num_div_den (bernoulli' (2 * k))
    have hdQ : ((bernoulli' (2 * k)).den : ℚ) = (p : ℚ) * d := by exact_mod_cast hd
    rw [← h1, hdQ] at hM
    have hd0 : (d : ℚ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hdQ; exact hden0 (by rw [hdQ])
    have : ((bernoulli' (2 * k)).num : ℚ) * P' = ((z * p * P' - P' - p * N' : ℤ) : ℚ) * d := by
      rw [← hM]; field_simp
    exact_mod_cast this
  have hcop : IsCoprime (p : ℤ) P' := by
    have e : P' = ((∏ q ∈ U, q : ℕ) : ℤ) := by rw [hP']; push_cast; rfl
    rw [e, Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqT := mem_erase.1 hq
    exact (Nat.coprime_primes hp (mem_filter.1 hqT.2).2.1).2 (Ne.symm hqT.1)
  have : (p : ℤ) ∣ ((bernoulli' (2 * k)).num + d) * P' :=
    ⟨d * (z * P' - N'), by rw [add_mul, hnum]; ring⟩
  exact hcop.dvd_of_dvd_mul_right this
