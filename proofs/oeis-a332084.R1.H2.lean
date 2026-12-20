import OMAReductions.R_oeis_a332084_R1

-- Credit: @chaselario

open Filter Topology
open scoped BigOperators

private noncomputable def wPhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private noncomputable def wAvg (z : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, z n

private lemma wPhase_add (s t : ℝ) : wPhase (s + t) = wPhase s * wPhase t := by
  simp only [wPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma wPhase_neg (t : ℝ) : wPhase (-t) = starRingEnd ℂ (wPhase t) := by
  simp only [wPhase]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private lemma wPhase_sub (s t : ℝ) : wPhase (s - t) = wPhase s * starRingEnd ℂ (wPhase t) := by
  rw [sub_eq_add_neg, wPhase_add, wPhase_neg]

private lemma wPhase_norm (t : ℝ) : ‖wPhase t‖ = 1 := by
  change ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1
  rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma wAvg_sum {ι : Type*} (s : Finset ι) (z : ℕ → ι → ℂ) (N : ℕ) :
    wAvg (fun n => ∑ j ∈ s, z n j) N = ∑ j ∈ s, wAvg (fun n => z n j) N := by
  simp only [wAvg, Finset.mul_sum]
  exact Finset.sum_comm

private lemma wAvg_one : Tendsto (wAvg (fun _ => (1 : ℂ))) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp [wAvg, hn]

private lemma wInt {u : ℕ → ℝ}
    (hw : ∀ h : ℕ, 1 ≤ h → Tendsto (wAvg (fun n => wPhase ((h : ℝ) * u n))) atTop (𝓝 0))
    {h : ℤ} (hh : h ≠ 0) :
    Tendsto (wAvg (fun n => wPhase ((h : ℝ) * u n))) atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · set k := h.natAbs
    have hk : 1 ≤ k := by omega
    have he : (h : ℝ) = -(k : ℝ) := by
      exact_mod_cast (show h = -(k : ℤ) by omega)
    have hc : ∀ N, wAvg (fun n => wPhase ((h : ℝ) * u n)) N =
        starRingEnd ℂ (wAvg (fun n => wPhase ((k : ℝ) * u n)) N) := by
      intro N
      simp only [wAvg, map_mul, map_inv₀, map_natCast, map_sum, he, neg_mul, wPhase_neg]
    have hlim := (Complex.continuous_conj.tendsto (0 : ℂ)).comp (hw k hk)
    have hlim' : Tendsto (fun N => starRingEnd ℂ (wAvg (fun n => wPhase ((k : ℝ) * u n)) N))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using hlim
    exact hlim'.congr' (Eventually.of_forall fun N => (hc N).symm)
  · set k := h.toNat
    have hk : 1 ≤ k := by omega
    have he : (h : ℝ) = (k : ℝ) := by
      exact_mod_cast (show h = (k : ℤ) by omega)
    simpa only [he] using hw k hk

private noncomputable def wBlock (v : ℕ → ℂ) (r K n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range K, v (n + r * j)

private noncomputable def wRealAvg (z : ℕ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, z n

private lemma wMoments (x : ℝ) (b r h K : ℕ) (hb : 2 ≤ b) (hr : 0 < r) (hh : 1 ≤ h)
    (hw : ∀ k : ℕ, 1 ≤ k →
      Tendsto (wAvg (fun n => wPhase ((k : ℝ) * (x * (b : ℝ)^n)))) atTop (𝓝 0)) :
    Tendsto (wRealAvg (fun n => ‖wBlock (fun m => wPhase ((h : ℝ) * (x * (b : ℝ)^m))) r K n‖^2))
      atTop (𝓝 (K : ℝ)) := by
  let v : ℕ → ℂ := fun n => wPhase ((h : ℝ) * (x * (b : ℝ)^n))
  let P : ℕ → ℕ := fun i => b^(r*i)
  let z : ℕ → ℕ → ℕ → ℂ := fun n i j => v (n+r*i) * starRingEnd ℂ (v (n+r*j))
  have hv (n : ℕ) : ‖v n‖ = 1 := wPhase_norm _
  have hz (i j : ℕ) : Tendsto (wAvg (fun n => z n i j)) atTop
      (𝓝 (if i = j then (1 : ℂ) else 0)) := by
    by_cases hij : i = j
    · subst j
      simp only [if_pos rfl]
      refine wAvg_one.congr' (Eventually.of_forall fun N => ?_)
      congr 1
      funext n
      change (1 : ℂ) = v (n+r*i) * starRingEnd ℂ (v (n+r*i))
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
      norm_num
    · simp only [if_neg hij]
      let k : ℤ := (h : ℤ) * ((P i : ℤ) - (P j : ℤ))
      have hp : P i ≠ P j := fun hp =>
        hij (Nat.eq_of_mul_eq_mul_left hr (Nat.pow_right_injective hb hp))
      have hk : k ≠ 0 := by
        change (h : ℤ) * ((P i : ℤ) - (P j : ℤ)) ≠ 0
        apply mul_ne_zero
        · exact_mod_cast (by omega : h ≠ 0)
        · exact sub_ne_zero.mpr (by exact_mod_cast hp)
      refine (wInt hw hk).congr' (Eventually.of_forall fun N => ?_)
      congr 1
      funext n
      change wPhase ((k : ℝ) * (x * (b : ℝ)^n)) =
        wPhase ((h : ℝ) * (x * (b : ℝ)^(n+r*i))) *
          starRingEnd ℂ (wPhase ((h : ℝ) * (x * (b : ℝ)^(n+r*j))))
      rw [← wPhase_sub]
      congr 1
      simp only [k, P, pow_add]
      push_cast
      ring
  have hExpand (n : ℕ) : ((‖wBlock v r K n‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, z n i j := by
    calc
      _ = wBlock v r K n * starRingEnd ℂ (wBlock v r K n) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = _ := by simp only [wBlock, z, map_sum, Finset.sum_mul_sum]
  have hsum := tendsto_finsetSum (Finset.range K) fun i _ =>
    tendsto_finsetSum (Finset.range K) fun j _ => hz i j
  have hdiag : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
      (if i = j then (1 : ℂ) else 0)) = (K : ℂ) := by
    calc
      _ = ∑ _i ∈ Finset.range K, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hi]
      _ = _ := by simp
  rw [hdiag] at hsum
  have hC : Tendsto (fun N => ((wRealAvg (fun n => ‖wBlock v r K n‖^2) N : ℝ) : ℂ))
      atTop (𝓝 (K : ℂ)) := by
    refine hsum.congr' (Eventually.of_forall fun N => ?_)
    symm
    calc
      _ = wAvg (fun n => ((‖wBlock v r K n‖^2 : ℝ) : ℂ)) N := by
        simp only [wRealAvg, wAvg]
        push_cast
        rfl
      _ = _ := by simp_rw [hExpand, wAvg_sum]
  simpa [Function.comp_def, v] using (Complex.continuous_re.tendsto (K : ℂ)).comp hC

private lemma shift_sum_bound (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) (j N : ℕ) :
    ‖(∑ n ∈ Finset.range N, z (n+j)) - ∑ n ∈ Finset.range N, z n‖ ≤ 2 * (j : ℝ) := by
  have h₁ : (∑ n ∈ Finset.range (N+j), z n) =
      (∑ n ∈ Finset.range j, z n) + ∑ n ∈ Finset.range N, z (n+j) := by
    simpa only [Nat.add_comm j] using (Finset.sum_range_add z j N)
  have h₂ := Finset.sum_range_add z N j
  have hd : (∑ n ∈ Finset.range N, z (n+j)) - (∑ n ∈ Finset.range N, z n) =
      (∑ n ∈ Finset.range j, z (N+n)) - ∑ n ∈ Finset.range j, z n := by
    linear_combination h₂ - h₁
  have hb (k : ℕ) : ‖∑ n ∈ Finset.range j, z (k+n)‖ ≤ (j : ℝ) := by
    simpa using (norm_sum_le_of_le (Finset.range j) (f := fun n => z (k+n))
      (n := fun _ => (1 : ℝ)) (fun n _ => hz (k+n)))
  rw [hd]
  calc
    _ ≤ ‖∑ n ∈ Finset.range j, z (N+n)‖ + ‖∑ n ∈ Finset.range j, z n‖ := norm_sub_le _ _
    _ ≤ (j : ℝ) + (j : ℝ) := add_le_add (hb N) (by simpa using hb 0)
    _ = _ := by ring

private lemma shift_error (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) (j : ℕ) :
    Tendsto (fun N : ℕ => wAvg (fun n => z (n+j)) N - wAvg z N) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (j : ℝ)))
  simp only [wAvg, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  rw [div_eq_mul_inv, mul_comm (2 * (j : ℝ))]
  exact mul_le_mul_of_nonneg_left (shift_sum_bound z hz j N) (inv_nonneg.mpr (Nat.cast_nonneg N))

private lemma avg_norm_sq_le (u : ℕ → ℂ) (N : ℕ) :
    ‖wAvg u N‖ ^ 2 ≤ wRealAvg (fun n => ‖u n‖ ^ 2) N := by
  have hcs : ‖∑ n ∈ Finset.range N, u n‖ ^ 2 ≤
      (N : ℝ) * ∑ n ∈ Finset.range N, ‖u n‖ ^ 2 := by
    calc
      _ ≤ (∑ n ∈ Finset.range N, ‖u n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := by
        simpa only [Finset.card_range] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun n => ‖u n‖))
  simp only [wAvg, wRealAvg, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq ?_
  by_cases h : N = 0
  · subst N; simp
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp <;> ring

private lemma sparse_sq_bound (B : ℕ → ℂ) {r N : ℕ} (hr : 0 < r) (hN : 0 < N) :
    ‖wAvg (fun n => B (r*n)) N‖^2 ≤ (r : ℝ) * wRealAvg (fun n => ‖B n‖^2) (r*N) := by
  classical
  have hinj : Function.Injective (fun n : ℕ => r*n) := fun i j h => Nat.eq_of_mul_eq_mul_left hr h
  have hsub : (Finset.range N).image (fun n => r*n) ⊆ Finset.range (r*N) := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hn) hr)
  have hi : (∑ n ∈ (Finset.range N).image (fun n => r*n), ‖B n‖^2) =
      ∑ n ∈ Finset.range N, ‖B (r*n)‖^2 :=
    Finset.sum_image (fun i _ j _ hij => hinj hij)
  have hs : (∑ n ∈ Finset.range N, ‖B (r*n)‖^2) ≤ ∑ n ∈ Finset.range (r*N), ‖B n‖^2 := by
    rw [← hi]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro n hn hnot; positivity)
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖B (r*n)‖^2 := avg_norm_sq_le _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (r*N), ‖B n‖^2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      simp only [wRealAvg, Nat.cast_mul]
      field_simp [hr0, hN0] <;> ring

private lemma block_shift (v : ℕ → ℂ) (hv : ∀ n, ‖v n‖ ≤ 1) (r K : ℕ) :
    Tendsto (fun N => wAvg (fun n => wBlock v r K (r*n)) N -
      (K : ℂ) * wAvg (fun n => v (r*n)) N) atTop (𝓝 0) := by
  have hs := tendsto_finsetSum (Finset.range K) (fun j _ => shift_error (fun n => v (r*n))
    (fun n => hv (r*n)) j)
  simp only [Finset.sum_const_zero] at hs
  refine hs.congr' (Eventually.of_forall fun N => ?_)
  have hw : wAvg (fun n => wBlock v r K (r*n)) N =
      ∑ j ∈ Finset.range K, wAvg (fun n => v (r*(n+j))) N := by
    simp only [wBlock, ← Nat.mul_add, wAvg_sum]
  dsimp only
  rw [hw, Finset.sum_sub_distrib]
  simp [nsmul_eq_mul]

theorem OMA.solution : OMA.R_oeis_a332084_R1.H2 := by
  intro x b r hb hr hw h hh
  classical
  let v : ℕ → ℂ := fun n => wPhase ((h : ℝ) * (x * (b : ℝ)^n))
  let A : ℕ → ℂ := wAvg (fun n => v (r*n))
  have hv (n : ℕ) : ‖v n‖ ≤ 1 := (wPhase_norm _).le
  have hr' : 0 < r := by omega
  have hr₀ : 0 ≤ (r : ℝ) := by positivity
  have htop : Tendsto (fun N : ℕ => r*N) atTop atTop := by
    refine tendsto_atTop.2 (fun M => ?_)
    filter_upwards [eventually_ge_atTop M] with N hN
    calc
      M ≤ N := hN
      _ = 1*N := by simp
      _ ≤ r*N := Nat.mul_le_mul_right N hr
  have hA : Tendsto A atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (8 * (r : ℝ) / ε^2 + 1)
    have h0 : 0 ≤ 8 * (r : ℝ) / ε^2 := by positivity
    have hK1 : 1 ≤ (K : ℝ) := by linarith
    have hKp : 0 < (K : ℝ) := by linarith
    have he2 : 0 < ε^2 := by positivity
    have hKt : 8 * (r : ℝ) < (K : ℝ) * ε^2 := (div_lt_iff₀ he2).mp (by linarith)
    let B := wBlock v r K
    let Q := wRealAvg (fun n => ‖B n‖^2)
    let W := wAvg (fun n => B (r*n))
    have hM : Tendsto Q atTop (𝓝 (K : ℝ)) := wMoments x b r h K hb hr' hh hw
    have hD : Tendsto (fun N => W N - (K : ℂ) * A N) atTop (𝓝 0) := block_shift v hv r K
    have hMq := Metric.tendsto_nhds.mp (hM.comp htop) 1 zero_lt_one
    have hεK : 0 < (K : ℝ)*ε/2 := by positivity
    have hDq := Metric.tendsto_nhds.mp hD ((K : ℝ)*ε/2) hεK
    filter_upwards [hMq, hDq, eventually_ge_atTop (1 : ℕ)] with N hq hd hN
    have habs : |Q (r*N) - (K : ℝ)| < 1 := by simpa [Function.comp_def, Real.dist_eq] using hq
    have hq' : Q (r*N) ≤ (K : ℝ)+1 := by linarith [le_abs_self (Q (r*N)-(K:ℝ))]
    have hd' : ‖W N - (K : ℂ) * A N‖ < (K : ℝ)*ε/2 := by simpa [dist_eq_norm] using hd
    have hbnd : ‖W N‖^2 ≤ (r : ℝ) * Q (r*N) := sparse_sq_bound B hr' (by omega)
    have hsq : ‖W N‖^2 < ((K : ℝ)*ε/2)^2 := by
      calc
        _ ≤ (r : ℝ) * Q (r*N) := hbnd
        _ ≤ (r : ℝ) * ((K : ℝ)+1) := mul_le_mul_of_nonneg_left hq' hr₀
        _ ≤ (r : ℝ) * (2*(K : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hr₀
        _ < _ := by nlinarith [mul_lt_mul_of_pos_right hKt hKp]
    have hW : ‖W N‖ < (K : ℝ)*ε/2 := by
      by_contra! hx
      exact (not_le_of_gt hsq) (pow_le_pow_left₀ hεK.le hx 2)
    have hadd : (K : ℂ)*A N = W N - (W N - (K : ℂ)*A N) := by ring
    have htri : ‖(K : ℂ)*A N‖ ≤ ‖W N‖ + ‖W N - (K : ℂ)*A N‖ := by
      calc
        _ = ‖W N - (W N - (K : ℂ)*A N)‖ := congrArg norm hadd
        _ ≤ _ := norm_sub_le _ _
    have hlt : ‖(K : ℂ)*A N‖ < (K : ℝ)*ε := by linarith
    rw [norm_mul, Complex.norm_natCast] at hlt
    simpa [dist_eq_norm] using (lt_of_mul_lt_mul_left hlt hKp.le)
  have hpow (m : ℕ) : ((b^r : ℕ) : ℝ)^m = (b : ℝ)^(r*m) := by
    push_cast
    rw [pow_mul]
  change Tendsto (fun N => wAvg (fun n => v (r*n)) N) atTop (𝓝 0) at hA
  simpa only [v, wAvg, wPhase, hpow] using hA

