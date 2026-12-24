import OMAReductions.R_mo_510326_R2_H2_R1

-- Credit: @chaselario

theorem OMA.solution : OMA.R_mo_510326_R2_H2_R1.H1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (Real.exp (3 : ℝ)) + 3)
  refine ⟨N, ?_⟩
  intro n hn _hnodd hlen
  have hNm : N ≤ n - 1 := by omega
  have hNm' : (N : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hNm
  have hN3' : (3 : ℝ) < (N : ℝ) := by
    linarith [Real.exp_pos (Real.exp (3 : ℝ))]
  have hN3 : 3 ≤ N := by exact_mod_cast (le_of_lt hN3')
  have hm3 : 3 ≤ n - 1 := le_trans hN3 hNm
  have hlarge : Real.exp (Real.exp (3 : ℝ)) < ((n - 1 : ℕ) : ℝ) := by
    linarith
  have hmpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) :=
    (Real.exp_pos _).trans hlarge
  have hinner : Real.exp (3 : ℝ) < Real.log ((n - 1 : ℕ) : ℝ) :=
    (Real.lt_log_iff_exp_lt hmpos).2 hlarge
  have hlogpos : 0 < Real.log ((n - 1 : ℕ) : ℝ) :=
    (Real.exp_pos _).trans hinner
  have hfinal : (3 : ℝ) < Real.log (Real.log ((n - 1 : ℕ) : ℝ)) :=
    (Real.lt_log_iff_exp_lt hlogpos).2 hinner
  refine ⟨0, n - 1, hm3, ?_, ?_⟩
  · simp only [pow_zero]
    omega
  · rw [hlen]
    exact hfinal
