import OMAReductions.R_mo_206188_R2_H2_R1

/-!
# Step H1 of reduction mo-206188.R2.H2.R1 (abelian chief factor)

Let `M = H ⊔ B ⊔ ⟨g⟩`. If `M = ⊤` we are done. Otherwise pick `a ∈ A \ B` and let
`K = H ⊔ B ⊔ ⟨g a⟩`; if `K = ⊤` we are done. Otherwise both `M` and `K` contain `B` and
satisfy `· ⊔ A = ⊤`. For such a proper `L`, `L ⊓ A` is normalised by `L` (as `A` is normal)
and by `A` (as `[A, A] ≤ B ≤ L`), hence is normal in `G = L ⊔ A`; it lies between `B` and `A`
and is not `A` (else `L = ⊤`), so `L ⊓ A = B`. Then `A.index * L.index = B.index`, so `M` and
`K` have the same order, and the uniqueness hypothesis gives `M = K`. Hence `g a ∈ M`, so
`a ∈ M ⊓ A = B`, a contradiction.
-/

theorem OMA.solution : OMA.R_mo_206188_R2_H2_R1.H1 := by
  intro G _ _ H B A huniq _ hA hBA hchief hcomm ⟨g, hg⟩
  have key : ∀ K : Subgroup G, B ≤ K → K ⊔ A = ⊤ → K ≠ ⊤ → K ⊓ A = B := by
    intro K hBK hKA hKne
    have hle : K ⊔ A ≤ Subgroup.normalizer ((K ⊓ A : Subgroup G) : Set G) := by
      apply sup_le
      · intro k hk
        rw [Subgroup.mem_normalizer_iff]
        intro n
        simp only [Subgroup.mem_inf]
        constructor
        · rintro ⟨hnK, hnA⟩
          exact ⟨K.mul_mem (K.mul_mem hk hnK) (K.inv_mem hk), hA.conj_mem n hnA k⟩
        · rintro ⟨h1, h2⟩
          have e : n = k⁻¹ * (k * n * k⁻¹) * k⁻¹⁻¹ := by group
          refine ⟨?_, ?_⟩
          · rw [e]; exact K.mul_mem (K.mul_mem (K.inv_mem hk) h1) (K.inv_mem (K.inv_mem hk))
          · rw [e]; exact hA.conj_mem _ h2 k⁻¹
      · intro a ha
        rw [Subgroup.mem_normalizer_iff]
        intro n
        simp only [Subgroup.mem_inf]
        constructor
        · rintro ⟨hnK, hnA⟩
          have e : a * n * a⁻¹ = (a * n * a⁻¹ * n⁻¹) * n := by group
          refine ⟨?_, hA.conj_mem n hnA a⟩
          rw [e]; exact K.mul_mem (hBK (hcomm a ha n hnA)) hnK
        · rintro ⟨h1, h2⟩
          have hnA : n ∈ A := by
            have e : n = a⁻¹ * (a * n * a⁻¹) * a⁻¹⁻¹ := by group
            rw [e]; exact hA.conj_mem _ h2 a⁻¹
          refine ⟨?_, hnA⟩
          have e : n = (a⁻¹ * (a * n * a⁻¹) * a⁻¹⁻¹ * (a * n * a⁻¹)⁻¹) * (a * n * a⁻¹) := by group
          rw [e]; exact K.mul_mem (hBK (hcomm _ (A.inv_mem ha) _ h2)) h1
    rw [hKA, top_le_iff, Subgroup.normalizer_eq_top_iff] at hle
    rcases hchief (K ⊓ A) hle (le_inf hBK hBA.le) inf_le_right with h | h
    · exact h
    · exfalso
      apply hKne
      have hAK : A ≤ K := h ▸ inf_le_left
      exact (sup_eq_left.mpr hAK).symm.trans hKA
  have idx : ∀ K : Subgroup G, B ≤ K → K ⊔ A = ⊤ → K ⊓ A = B → A.index * K.index = B.index := by
    intro K hBK hKA hKinf
    have h1 : A.relIndex (K ⊔ A) = A.relIndex K := Subgroup.relIndex_sup_right K A
    rw [hKA, Subgroup.relIndex_top_right] at h1
    have h2 : (A ⊓ K).relIndex K = A.relIndex K := Subgroup.inf_relIndex_right A K
    rw [inf_comm, hKinf] at h2
    rw [h1, ← h2, Subgroup.relIndex_mul_index hBK]
  by_cases hM : H ⊔ B ⊔ Subgroup.zpowers g = ⊤
  · exact ⟨g, hM⟩
  obtain ⟨a, haA, haB⟩ := SetLike.exists_of_lt hBA
  by_cases hK : H ⊔ B ⊔ Subgroup.zpowers (g * a) = ⊤
  · exact ⟨g * a, hK⟩
  exfalso
  set M := H ⊔ B ⊔ Subgroup.zpowers g with hMdef
  set K := H ⊔ B ⊔ Subgroup.zpowers (g * a) with hKdef
  have hgM : g ∈ M := le_sup_right (a := H ⊔ B) (Subgroup.mem_zpowers g)
  have hgaK : g * a ∈ K := le_sup_right (a := H ⊔ B) (Subgroup.mem_zpowers (g * a))
  have hHM : H ≤ M := le_sup_left.trans le_sup_left
  have hHK : H ≤ K := le_sup_left.trans le_sup_left
  have hBM : B ≤ M := le_sup_right.trans le_sup_left
  have hBK : B ≤ K := le_sup_right.trans le_sup_left
  have hMA : M ⊔ A = ⊤ := by
    rw [eq_top_iff, ← hg]
    refine sup_le (sup_le (hHM.trans le_sup_left) le_sup_right) ?_
    rw [Subgroup.zpowers_le]
    exact le_sup_left (a := M) hgM
  have hKA : K ⊔ A = ⊤ := by
    rw [eq_top_iff, ← hg]
    refine sup_le (sup_le (hHK.trans le_sup_left) le_sup_right) ?_
    rw [Subgroup.zpowers_le]
    have e : g = (g * a) * a⁻¹ := by group
    rw [e]
    exact Subgroup.mul_mem _ (le_sup_left (a := K) hgaK) (le_sup_right (b := A) (A.inv_mem haA))
  have hMinf := key M hBM hMA hM
  have hKinf := key K hBK hKA hK
  have i1 := idx M hBM hMA hMinf
  have i2 := idx K hBK hKA hKinf
  have hAi : A.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx : M.index = K.index := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hAi) (i1.trans i2.symm)
  have hcard : Nat.card M = Nat.card K := by
    have c1 := Subgroup.card_mul_index M
    have c2 := Subgroup.card_mul_index K
    have hMi : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rw [← hidx] at c2
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hMi) (c1.trans c2.symm)
  have hMK : M = K := huniq M K hHM hHK hcard
  have hgaM : g * a ∈ M := hMK ▸ hgaK
  have haM : a ∈ M := by
    have e : a = g⁻¹ * (g * a) := by group
    rw [e]; exact M.mul_mem (M.inv_mem hgM) hgaM
  apply haB
  rw [← hMinf]
  exact ⟨haM, haA⟩
