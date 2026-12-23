import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1

-- Credit: @chaselario
-- Count nonunit differences by combining one focused coset with the three
-- residue classes of the rest of the set.

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1
open scoped BigOperators

private theorem p84_same_class_card {X : Type*} [DecidableEq X]
    (f : X → Fin 3) (A B : Finset X) :
    ((A ×ˢ B).filter (fun p => f p.1 = f p.2)).card =
      ∑ i : Fin 3, (A.filter (fun x => f x = i)).card *
        (B.filter (fun x => f x = i)).card := by
  let P := (A ×ˢ B).filter (fun p => f p.1 = f p.2)
  change P.card = _
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : X × X => f p.1) (s := P) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  have h :
      P.filter (fun p => f p.1 = i) =
        A.filter (fun x => f x = i) ×ˢ B.filter (fun x => f x = i) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, he⟩, hi⟩
      exact ⟨⟨ha, hi⟩, ⟨hb, he.symm.trans hi⟩⟩
    · rintro ⟨⟨ha, hi⟩, ⟨hb, hj⟩⟩
      exact ⟨⟨⟨ha, hb⟩, hi.trans hj.symm⟩, hi⟩
  rw [h, Finset.card_product]

private theorem p84_pair_count {X : Type*} [DecidableEq X]
    (f : X → Fin 3) (S A : Finset X) (hA : A ⊆ S)
    (P : Finset (X × X))
    (hAA : ∀ x ∈ A, ∀ y ∈ A, (x,y) ∈ P)
    (hP : ∀ x ∈ S, ∀ y ∈ S, f x = f y → (x,y) ∈ P) :
    A.card ^ 2 +
      (∑ i : Fin 3, (let a := (A.filter (fun x => f x = i)).card
        let b := ((S \ A).filter (fun x => f x = i)).card
        b ^ 2 + 2 * a * b)) ≤ P.card := by
  let B := S \ A
  let V := A ×ˢ A
  let W := (B ×ˢ B).filter (fun p => f p.1 = f p.2)
  let X₁ := (A ×ˢ B).filter (fun p => f p.1 = f p.2)
  let Y := (B ×ˢ A).filter (fun p => f p.1 = f p.2)
  have sep (x : X) (ha : x ∈ A) (hb : x ∈ B) : False :=
    (Finset.mem_sdiff.mp hb).2 ha
  have d1 : Disjoint V W := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hv hw
    exact sep x (Finset.mem_product.mp hv).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1
  have d2 : Disjoint (V ∪ W) X₁ := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    rcases Finset.mem_union.mp h with hv | hw
    · exact sep y (Finset.mem_product.mp hv).2 hb
    · exact sep x ha (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1
  have d3 : Disjoint ((V ∪ W) ∪ X₁) Y := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h hy
    obtain ⟨hb,ha⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
    rcases Finset.mem_union.mp h with hvw | hx
    · rcases Finset.mem_union.mp hvw with hv | hw
      · exact sep x (Finset.mem_product.mp hv).1 hb
      · exact sep y ha (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).2
    · exact sep x (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1 hb
  have hsub : ((V ∪ W) ∪ X₁) ∪ Y ⊆ P := by
    rintro ⟨x,y⟩ h
    rcases Finset.mem_union.mp h with hvwx | hy
    · rcases Finset.mem_union.mp hvwx with hvw | hx
      · rcases Finset.mem_union.mp hvw with hv | hw
        · obtain ⟨hx,hy⟩ := Finset.mem_product.mp hv
          exact hAA x hx y hy
        · obtain ⟨hxy,he⟩ := Finset.mem_filter.mp hw
          obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
          exact hP x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 he
      · obtain ⟨hxy,he⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
        exact hP x (hA hx) y (Finset.mem_sdiff.mp hy).1 he
    · obtain ⟨hxy,he⟩ := Finset.mem_filter.mp hy
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      exact hP x (Finset.mem_sdiff.mp hx).1 y (hA hy) he
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1] at h
  dsimp only [V,W,X₁,Y] at h
  rw [Finset.card_product, p84_same_class_card, p84_same_class_card,
    p84_same_class_card] at h
  rw [pow_two, show (∑ i : Fin 3, (let a := (A.filter (fun x => f x = i)).card
        let b := ((S \ A).filter (fun x => f x = i)).card
        b ^ 2 + 2 * a * b)) =
      (∑ i : Fin 3, (B.filter (fun x => f x = i)).card * (B.filter (fun x => f x = i)).card) +
      (∑ i : Fin 3, (A.filter (fun x => f x = i)).card * (B.filter (fun x => f x = i)).card) +
      (∑ i : Fin 3, (B.filter (fun x => f x = i)).card * (A.filter (fun x => f x = i)).card) by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [B]
      ring]
  omega

private theorem p84_arithmetic (m a b z a0 a1 a2 b0 b1 b2 : ℝ)
    (hm : 0 < m) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (ha : a = a0 + a1 + a2) (hb : b = b0 + b1 + b2)
    (hmab : m = a + b) (hz : 0 ≤ z) (hzm : z ≤ m * m)
    (hza : z ≤ m * a)
    (hc : a^2 + (b0^2 + 2*a0*b0) + (b1^2 + 2*a1*b1) + (b2^2 + 2*a2*b2)
      ≤ m*m - z) : 3*z^2 ≤ (m*m)^2 := by
  by_cases hsmall : 3*z ≤ m*m
  · calc
      3*z^2 = (3*z)*z := by ring
      _ ≤ (m*m)*z := mul_le_mul_of_nonneg_right hsmall hz
      _ ≤ (m*m)^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hzm (mul_nonneg hm.le hm.le)
  push Not at hsmall
  let x := z / m
  have hx : x ≤ a := (div_le_iff₀ hm).2 (by simpa [mul_comm] using hza)
  have he : x*m = z := div_mul_cancel₀ _ hm.ne'
  have hxlarge : m < 3*x := by nlinarith [he, hsmall, hm]
  have hpos : 0 ≤ 2*a-b := by linarith
  let u := min b0 (min b1 b2)
  have h0 : u ≤ b0 := min_le_left _ _
  have h1 : u ≤ b1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : u ≤ b2 := (min_le_right _ _).trans (min_le_right _ _)
  have hu : 0 ≤ u := le_min hb0 (le_min hb1 hb2)
  have hsq : 2*(b0^2+b1^2+b2^2) ≥ 2*u^2+(b-u)^2 := by
    rw [hb]
    dsimp [u]
    rcases le_total b0 (min b1 b2) with h | h
    · rw [min_eq_left h]; nlinarith [sq_nonneg (b1-b2)]
    · rw [min_eq_right h]
      rcases le_total b1 b2 with h' | h'
      · rw [min_eq_left h']; nlinarith [sq_nonneg (b0-b2)]
      · rw [min_eq_right h']; nlinarith [sq_nonneg (b0-b1)]
  have hcross : a*u ≤ a0*b0+a1*b1+a2*b2 := by
    have p0 := mul_le_mul_of_nonneg_left h0 ha0
    have p1 := mul_le_mul_of_nonneg_left h1 ha1
    have p2 := mul_le_mul_of_nonneg_left h2 ha2
    rw [ha]
    linarith
  have hbound : 2*a^2+b^2 ≤ 2*(m*m-z) := by
    nlinarith [mul_nonneg hpos hu, sq_nonneg u]
  have hbsub : b = m-a := by linarith
  rw [hbsub] at hbound
  have hgap := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ 3*a+3*x-2*m by linarith)
  have hg : 3*x^2 ≤ m^2 := by nlinarith [hbound, hgap, he]
  calc
    3*z^2 = (3*x^2)*m^2 := by rw [← he]; ring
    _ ≤ (m*m)^2 := by
      exact (mul_le_mul_of_nonneg_right hg (sq_nonneg m)).trans_eq (by ring)

private theorem p84_carrier {N k : ℕ} [NeZero N] [Nontrivial (ZMod k)]
    (h : k ∣ N) {x y : ZMod N}
    (hxy : ZMod.castHom h (ZMod k) x = ZMod.castHom h (ZMod k) y) :
    ¬ IsUnit (x-y) := by
  intro hu
  have hv := hu.map (ZMod.castHom h (ZMod k))
  exact hv.ne_zero (by rw [map_sub, hxy, sub_self])

private theorem p84_focus {N k : ℕ} [NeZero N] (h : k ∣ N) {x y : ZMod N}
    (hxy : x.val % k = y.val % k) :
    ZMod.castHom h (ZMod k) x = ZMod.castHom h (ZMod k) y := by
  calc
    ZMod.castHom h (ZMod k) x = (x.val : ZMod k) := by
      simpa only [ZMod.natCast_zmod_val] using
        (map_natCast (ZMod.castHom h (ZMod k)) x.val)
    _ = (y.val : ZMod k) := (ZMod.natCast_eq_natCast_iff x.val y.val k).2 hxy
    _ = ZMod.castHom h (ZMod k) y := by
      symm
      simpa only [ZMod.natCast_zmod_val] using
        (map_natCast (ZMod.castHom h (ZMod k)) y.val)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  classical
  intro N l _ hl hld h3 S T hd hST hcard hS hT c hc
  letI : Fact l.Prime := ⟨hl⟩
  let A := S.filter (fun x : ZMod N => x.val % l = c.val % l)
  have hA : A ⊆ S := Finset.filter_subset _ _
  let B := S \ A
  let f (x : ZMod N) : Fin 3 :=
    ⟨(ZMod.castHom h3 (ZMod 3) x).val, ZMod.val_lt _⟩
  let E := (S ×ˢ S).filter (fun p => ¬ IsUnit (p.1 - p.2))
  let U := (Finset.univ : Finset (ZMod N)ˣ).map
    (⟨fun u => (u : ZMod N), Units.val_injective⟩ : (ZMod N)ˣ ↪ ZMod N)
  have hU (x : ZMod N) : x ∈ U ↔ IsUnit x := by
    simp only [U, Finset.mem_map, Finset.mem_univ, true_and] <;> rfl
  have hUc : U.card = N.totient := by
    rw [Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient]
  have hunitCount : ((S ×ˢ S).filter (fun p => IsUnit (p.1 - p.2))).card = N.totient := by
    let E' := (S ×ˢ S).filter (fun p => IsUnit (p.1 - p.2))
    change E'.card = N.totient
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ZMod N × ZMod N => p.1 - p.2)
      (s := E') (t := U) (fun p hp => (hU _).2 (Finset.mem_filter.mp hp).2)]
    rw [← hUc]
    calc
      _ = ∑ y ∈ U, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro y hy
        obtain ⟨u, rfl⟩ := (hU y).1 hy
        rw [← hS u]
        unfold nu
        congr 1
        ext p
        simp only [E', Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp,hu⟩,he⟩
          exact ⟨hp,he.symm⟩
        · rintro ⟨hp,he⟩
          exact ⟨⟨hp,he ▸ u.isUnit⟩,he.symm⟩
      _ = U.card := by simp
  have hEc : E.card + N.totient = S.card * S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S ×ˢ S)
      (p := fun p => IsUnit (p.1 - p.2))
    rw [hunitCount, Finset.card_product] at h
    exact (Nat.add_comm E.card N.totient).trans h
  have hnon (x : ZMod N) (hx : x ∈ A) (y : ZMod N) (hy : y ∈ A) : (x,y) ∈ E := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hA hx,hA hy⟩,
      p84_carrier hld (p84_focus hld ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))⟩
  have hres (x : ZMod N) (hx : x ∈ S) (y : ZMod N) (hy : y ∈ S)
      (he : f x = f y) : (x,y) ∈ E := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hx,hy⟩, p84_carrier h3
      (ZMod.val_injective 3 (congrArg Fin.val he))⟩
  have hcoeff (y : ZMod N) (hy : y ∈ U) :
      ‖∑ s ∈ A, chi N y s‖^2 = (S.card : ℝ) := by
    obtain ⟨u,rfl⟩ := (hU y).1 hy
    rw [← hc u]
    have he := hd.2.2 (u : ZMod N)
    rw [hT u, Nat.cast_one, mul_one, ← hST] at he
    have hp : (0:ℝ) < (S.card : ℝ) := by exact_mod_cast hd.1.card_pos
    have hh := mul_left_cancel₀ hp.ne' (show (S.card:ℝ)*‖∑ s ∈ S, chi N ↑u s‖^2 =
        (S.card:ℝ) * (S.card:ℝ) by simpa [pow_two] using he)
    exact hh
  have henergy : (N.totient : ℝ) * S.card ≤ (N : ℝ) * A.card := by
    calc
      _ = ∑ y ∈ U, ‖∑ s ∈ A, chi N y s‖^2 := by
        simp_rw [← hUc]
        rw [Finset.sum_congr rfl hcoeff]
        simp [nsmul_eq_mul]
      _ ≤ ∑ y : ZMod N, ‖∑ s ∈ A, chi N y s‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := sum_norm_sq_chi_eq A
  have hN : N = S.card * S.card := by simpa [← hST] using hcard.symm
  have hmpos : (0:ℝ) < (S.card : ℝ) := by exact_mod_cast hd.1.card_pos
  have hNreal : (N:ℝ) = (S.card:ℝ) * S.card := by exact_mod_cast hN
  have hza : (N.totient:ℝ) ≤ (S.card:ℝ) * A.card := by
    rw [hNreal] at henergy
    nlinarith [henergy, hmpos]
  have hbc : A.card + B.card = S.card := by
    have h := Finset.card_sdiff_of_subset hA
    change B.card = S.card - A.card at h
    have ha := Finset.card_le_card hA
    omega
  have haClass := Finset.card_eq_sum_card_fiberwise (f := f) (s := A)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hbClass := Finset.card_eq_sum_card_fiberwise (f := f) (s := B)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hpair := p84_pair_count f S A hA E hnon hres
  simp only [Fin.sum_univ_three] at haClass hbClass hpair
  change A.card ^ 2 + (((B.filter (fun y => f y = 0)).card ^ 2 +
      2*(A.filter (fun y => f y = 0)).card*(B.filter (fun y => f y = 0)).card) +
      ((B.filter (fun y => f y = 1)).card ^ 2 +
      2*(A.filter (fun y => f y = 1)).card*(B.filter (fun y => f y = 1)).card) +
      ((B.filter (fun y => f y = 2)).card ^ 2 +
      2*(A.filter (fun y => f y = 2)).card*(B.filter (fun y => f y = 2)).card)) ≤ E.card at hpair
  have hbound := (show (A.card:ℝ)^2 +
      (((B.filter (fun y => f y = 0)).card:ℝ)^2 +
        2*(A.filter (fun y => f y = 0)).card*(B.filter (fun y => f y = 0)).card) +
      (((B.filter (fun y => f y = 1)).card:ℝ)^2 +
        2*(A.filter (fun y => f y = 1)).card*(B.filter (fun y => f y = 1)).card) +
      (((B.filter (fun y => f y = 2)).card:ℝ)^2 +
        2*(A.filter (fun y => f y = 2)).card*(B.filter (fun y => f y = 2)).card)
      ≤ (S.card:ℝ)*S.card-N.totient by
      have hp : (A.card:ℝ)^2 +
        ((((B.filter (fun y => f y = 0)).card:ℝ)^2 + 2*(A.filter (fun y => f y = 0)).card*(B.filter (fun y => f y = 0)).card) +
        (((B.filter (fun y => f y = 1)).card:ℝ)^2 + 2*(A.filter (fun y => f y = 1)).card*(B.filter (fun y => f y = 1)).card) +
        (((B.filter (fun y => f y = 2)).card:ℝ)^2 + 2*(A.filter (fun y => f y = 2)).card*(B.filter (fun y => f y = 2)).card)) ≤ (E.card:ℝ) := by
          exact_mod_cast hpair
      have he : (E.card:ℝ) + N.totient = (S.card:ℝ)*S.card := by exact_mod_cast hEc
      linarith)
  have h := p84_arithmetic (S.card:ℝ) (A.card:ℝ) (B.card:ℝ) (N.totient:ℝ)
    ((A.filter (fun y => f y = 0)).card:ℝ) ((A.filter (fun y => f y = 1)).card:ℝ)
    ((A.filter (fun y => f y = 2)).card:ℝ)
    ((B.filter (fun y => f y = 0)).card:ℝ) ((B.filter (fun y => f y = 1)).card:ℝ)
    ((B.filter (fun y => f y = 2)).card:ℝ)
    hmpos (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast haClass) (by exact_mod_cast hbClass)
    (by exact_mod_cast hbc.symm) (by positivity)
    (by rw [← hNreal]; exact_mod_cast Nat.totient_le N) hza hbound
  rw [← hNreal] at h
  exact_mod_cast h
