import OMAReductions.R_Erdos288_erdos_288_R2_H1_R1

-- Credit: @chaselario

open scoped BigOperators
open OMA.R_Erdos288_erdos_288_R2.Bridge.Erdos288NL2

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R2_H1_R1.H1 := by
  classical
  intro a b c d n p ha hab hbc hcd hlen hc h3 hp hkp hx hy hsum
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  let U := Finset.Icc a b ∪ Finset.Icc c d
  have bounds (z : ℕ) (hz : z ∈ U) : 0 < z ∧ z ≤ d := by
    rcases Finset.mem_union.mp hz with hz | hz <;>
      rw [Finset.mem_Icc] at hz <;> omega
  have mult (z : ℕ) (hz : z ∈ U) (h : p ∣ z) : z = p ∨ z = 2*p := by
    obtain ⟨zpos, zle⟩ := bounds z hz
    obtain ⟨j, rfl⟩ := h
    have hj0 : 0 < j := by
      by_contra! h
      have hj : j = 0 := by omega
      simp [hj] at zpos
    have hj3 : j < 3 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      omega
    interval_cases j <;> simp [Nat.mul_comm]
  obtain ⟨x, hxmem, hxp⟩ := hx
  obtain ⟨y, hymem, hyp⟩ := hy
  have hxU : x ∈ U := Finset.mem_union_right _ hxmem
  have hyU : y ∈ U := Finset.mem_union_left _ hymem
  have hxy : y < x := by
    rw [Finset.mem_Icc] at hxmem hymem
    omega
  have hxcase := mult x hxU hxp
  have hycase := mult y hyU hyp
  have hx2 : x = 2*p := by
    rcases hxcase with h | h <;> rcases hycase with h' | h' <;> omega
  have hy1 : y = p := by
    rcases hycase with h | h <;> omega
  have h2U : 2*p ∈ U := hx2 ▸ hxU
  have hpU : p ∈ U := hy1 ▸ hyU
  have hd2 : 2*p ≤ d := by
    have := (bounds x hxU).2
    omega
  have hpgt : 3 < p := by omega
  have hnd3 : ¬ p ∣ 3 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) h
    omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc c d) := by
    rw [Finset.disjoint_left]
    intro z h h'
    rw [Finset.mem_Icc] at h h'
    omega
  have hsumU : (∑ z ∈ U, (z : ℚ)⁻¹) = (n : ℚ) := by
    simpa only [U, Finset.sum_union hdisj] using hsum
  let T := U.erase p
  have h2T : 2*p ∈ T := Finset.mem_erase.mpr ⟨by omega, h2U⟩
  let F : ℕ → ℚ := fun z => (z : ℚ)⁻¹ + if z = 2*p then (p : ℚ)⁻¹ else 0
  have hsingle : (∑ z ∈ T, if z = 2*p then (p : ℚ)⁻¹ else 0) = (p : ℚ)⁻¹ := by
    calc
      _ = (if 2*p = 2*p then (p : ℚ)⁻¹ else 0) :=
        Finset.sum_eq_single_of_mem (2*p) h2T (fun z hz hne => by simp [hne])
      _ = _ := by simp
  have hsumT : (∑ z ∈ T, F z) = (n : ℚ) := by
    simp only [F, Finset.sum_add_distrib, hsingle]
    exact (Finset.sum_erase_add U (fun z : ℕ => (z : ℚ)⁻¹) hpU).trans hsumU
  have hFpos (z : ℕ) (hz : z ∈ T) : 0 < F z := by
    have hz0 := (bounds z (Finset.mem_erase.mp hz).2).1
    have hzq : 0 < (z : ℚ) := by exact_mod_cast hz0
    have hpq : 0 < (p : ℚ) := by exact_mod_cast hp0
    dsimp only [F]
    split <;> positivity
  have hval3 : padicValRat p (3 : ℚ) = 0 := by
    change padicValRat p ((3 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd3]
    simp
  have h2p0 : (2*p : ℕ) ≠ 0 := by omega
  have hvalNat : 1 ≤ padicValNat p (2*p) :=
    one_le_padicValNat_of_dvd h2p0 (by exact ⟨2, Nat.mul_comm 2 p⟩)
  have hmerge : F (2*p) = (3 : ℚ) / ((2*p : ℕ) : ℚ) := by
    simp only [F, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    have hpnz : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    <;> ring
  have hlow : padicValRat p (F (2*p)) < 0 := by
    have hq2 : ((2*p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h2p0
    rw [hmerge, padicValRat.div (by norm_num) hq2, hval3, padicValRat.of_nat]
    omega
  have hother (z : ℕ) (hz : z ∈ T) (hne : z ≠ 2*p) : padicValRat p (F z) = 0 := by
    have hzU := (Finset.mem_erase.mp hz).2
    have hnd : ¬ p ∣ z := by
      intro h
      rcases mult z hzU h with he | he
      · exact (Finset.mem_erase.mp hz).1 he
      · exact hne he
    simp only [F, if_neg hne, add_zero, padicValRat.inv, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero, neg_zero]
  have hall : padicValRat p (∑ z ∈ T, F z) = padicValRat p (F (2*p)) :=
    padicValRat_sum_of_unique_min (p := p) (F := F) h2T hFpos (by
      intro z hz hne
      rw [hother z hz hne]
      exact hlow)
  rw [hsumT, padicValRat.of_nat] at hall
  omega
