import OMAReductions.R_Erdos402_erdos_402_R3_H2_R1

-- Credit: @chaselario

private theorem residue_gap {p a b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hba : b < a) (hpa : ¬ p ∣ a) (hmod : b ≡ a [MOD p]) :
    (p + 1) * a.gcd b ≤ a := by
  let g := a.gcd b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  obtain ⟨x, hx⟩ := hga
  obtain ⟨y, hy⟩ := hgb
  have hxy : y < x := by
    by_contra h
    have hle : x ≤ y := by omega
    exact (not_le_of_gt hba) (calc
      a = g * x := hx
      _ ≤ g * y := Nat.mul_le_mul_left g hle
      _ = b := hy.symm)
  have hypos : 0 < y := by
    by_contra h
    have hy0 : y = 0 := by omega
    rw [hy, hy0, mul_zero] at hb
    omega
  have hd : p ∣ a - b := hmod.dvd'
  have hd' : p ∣ g * (x - y) := by
    rw [Nat.mul_sub_left_distrib, ← hx, ← hy]
    exact hd
  have hng : ¬ p ∣ g := fun h => hpa (h.trans (show g ∣ a from ⟨x, hx⟩))
  have hpq : p ∣ x - y := (hp.dvd_mul.mp hd').resolve_left hng
  have hpx := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hpq
  have hpx' : p + 1 ≤ x := by omega
  calc
    (p + 1) * a.gcd b = (p + 1) * g := rfl
    _ ≤ x * g := Nat.mul_le_mul_right g hpx'
    _ = a := (mul_comm x g).trans hx.symm

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R3_H2_R1.H2 := by
  classical
  intro A p hzero hp hcard hconst
  have hA : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hp.pos hcard)
  obtain ⟨a₀, ha₀⟩ := hA
  let k := a₀.factorization p
  have ha0 (a : ℕ) (ha : a ∈ A) : a ≠ 0 := fun h => hzero (h ▸ ha)
  have heq (a : ℕ) (ha : a ∈ A) : a.factorization p = k := hconst a ha a₀ ha₀
  have hdvd (a : ℕ) (ha : a ∈ A) : p ^ k ∣ a :=
    (hp.pow_dvd_iff_le_factorization (ha0 a ha)).mpr (heq a ha).ge
  have hmul (a : ℕ) (ha : a ∈ A) : p ^ k * (a / p ^ k) = a :=
    Nat.mul_div_cancel' (hdvd a ha)
  have hnot (a : ℕ) (ha : a ∈ A) : ¬ p ∣ a / p ^ k := by
    intro h
    have hd : p ^ (k + 1) ∣ a := by
      simpa only [pow_succ, hmul a ha] using Nat.mul_dvd_mul_left (p ^ k) h
    have ht := (hp.pow_dvd_iff_le_factorization (ha0 a ha)).mp hd
    rw [heq a ha] at ht
    omega
  have hpos (a : ℕ) (ha : a ∈ A) : 0 < a / p ^ k := by
    apply Nat.pos_of_ne_zero
    intro h
    apply ha0 a ha
    rw [← hmul a ha, h, mul_zero]
  let f : ℕ → ℕ := fun a => a / p ^ k % p
  have hmap : Set.MapsTo f (↑A : Set ℕ) (↑(Finset.Ioo 0 p) : Set ℕ) := by
    intro a ha
    apply Finset.mem_Ioo.mpr
    exact ⟨Nat.pos_of_ne_zero fun h => hnot a ha (Nat.dvd_iff_mod_eq_zero.mpr h),
      Nat.mod_lt _ hp.pos⟩
  have hinj : ¬ Set.InjOn f (↑A : Set ℕ) := by
    intro h
    have hc := Finset.card_le_card_of_injOn f hmap h
    rw [Nat.card_Ioo] at hc
    have hppos := hp.pos
    omega
  obtain ⟨a, ha, b, hb, hab, hf⟩ : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ f a = f b := by
    by_contra h
    apply hinj
    intro a ha b hb hf
    by_contra hab
    exact h ⟨a, ha, b, hb, hab, hf⟩
  have hNormNe : a / p ^ k ≠ b / p ^ k := by
    intro h
    exact hab ((hmul a ha).symm.trans ((congrArg (fun u : ℕ => p ^ k * u) h).trans (hmul b hb)))
  have hscale (u : ℕ) (hu : u ∈ A) (v : ℕ) (hv : v ∈ A)
      (h : (p + 1) * (u / p ^ k).gcd (v / p ^ k) ≤ u / p ^ k) :
      (p + 1) * u.gcd v ≤ u := by
    calc
      (p + 1) * u.gcd v = (p + 1) * (p ^ k * (u / p ^ k)).gcd (p ^ k * (v / p ^ k)) := by
        rw [hmul u hu, hmul v hv]
      _ = p ^ k * ((p + 1) * (u / p ^ k).gcd (v / p ^ k)) := by
        rw [Nat.gcd_mul_left]
        ring
      _ ≤ p ^ k * (u / p ^ k) := Nat.mul_le_mul_left _ h
      _ = u := hmul u hu
  rcases lt_or_gt_of_ne hNormNe with h | h
  · exact ⟨b, hb, a, ha, hscale b hb a ha (residue_gap hp (hpos a ha) h (hnot b hb) hf)⟩
  · exact ⟨a, ha, b, hb, hscale a ha b hb (residue_gap hp (hpos b hb) h (hnot a ha) hf.symm)⟩
