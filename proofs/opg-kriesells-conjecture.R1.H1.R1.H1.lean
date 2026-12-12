import OMAReductions.R_opg_kriesells_conjecture_R1_H1_R1
import Mathlib

-- Credit: @chaselario

open SimpleGraph OMA.S_opg_kriesells_conjecture Module

section RankSelection

variable {E W : Type} [AddCommGroup W] [Module ℚ W]


private noncomputable def joint (A : E → Submodule ℚ W) (S : Finset E) : Submodule ℚ W :=
  ⨅ e ∈ S, A e

private lemma joint_le {A : E → Submodule ℚ W} {S : Finset E} {e : E} (he : e ∈ S) :
    joint A S ≤ A e := iInf₂_le e he

private lemma joint_anti (A : E → Submodule ℚ W) {S T : Finset E} (hst : S ⊆ T) :
    joint A T ≤ joint A S :=
  le_iInf₂ fun _ he => joint_le (hst he)

variable [FiniteDimensional ℚ W] [DecidableEq E]

private def enough (D : Finset E) (A : E → Submodule ℚ W) : Prop :=
  ∀ S ⊆ D, finrank ℚ (joint A S) + S.card ≤ 2 + D.card

-- If imposing just one of the proposed constraints fails, it must already
-- follow from a tight collection of constraints not involving e.
private lemma obstruction {D : Finset E} {A : E → Submodule ℚ W}
    (ha : enough D A) (e : E) (B : Submodule ℚ W)
    (hbad : ¬ enough D (Function.update A e B)) :
    ∃ S ⊆ D, e ∉ S ∧ finrank ℚ (joint A S) + S.card = 2 + D.card ∧ joint A S ≤ B := by
  unfold enough at hbad
  push Not at hbad
  obtain ⟨T, ht, h⟩ := hbad
  let A' := Function.update A e B
  have hle : joint A' T ≤ joint A (T.erase e) := by
    refine le_iInf₂ fun f hf => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hf
    simpa [A', hne] using (joint_le hmem : joint A' T ≤ A' f)
  have hdim := Submodule.finrank_mono hle
  change 2 + D.card < finrank ℚ (joint A' T) + T.card at h
  have hs := (Finset.erase_subset e T).trans ht
  have hk := ha _ hs
  have he : e ∈ T := by
    by_contra hne
    rw [Finset.erase_eq_of_notMem hne] at hdim
    have := ha T ht
    omega
  have hc := Finset.card_erase_add_one he
  refine ⟨T.erase e, hs, Finset.notMem_erase _ _, by omega, ?_⟩
  have heq : joint A' T = joint A (T.erase e) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [← heq]
  simpa [A'] using (joint_le he : joint A' T ≤ A' e)

-- Tight collections are closed under union by supermodularity of nullity.
private lemma choose_one {D : Finset E} {A : E → Submodule ℚ W}
    (ha : enough D A) {e : E} (he : e ∈ D) (B : Fin 2 → Submodule ℚ W)
    (hB : A e = B 0 ⊓ B 1) :
    ∃ i, enough D (Function.update A e (B i)) := by
  by_contra! hn
  obtain ⟨S, hs, hse, hsd, hsb⟩ := obstruction ha e _ (hn 0)
  obtain ⟨T, ht, hte, htd, htb⟩ := obstruction ha e _ (hn 1)
  have hu : S ∪ T ⊆ D := Finset.union_subset hs ht
  have hnot : e ∉ S ∪ T := by simp [hse, hte]
  have ha' := ha (S ∩ T) ((Finset.inter_subset_left).trans hs)
  have hsub : joint A S ⊔ joint A T ≤ joint A (S ∩ T) :=
    sup_le (joint_anti A Finset.inter_subset_left) (joint_anti A Finset.inter_subset_right)
  have heq : joint A S ⊓ joint A T ≤ joint A (insert e (S ∪ T)) := by
    refine le_iInf₂ fun f hf => ?_
    rcases Finset.mem_insert.mp hf with rfl | h
    · rw [hB]
      exact inf_le_inf hsb htb
    rcases Finset.mem_union.mp h with h | h
    · exact inf_le_left.trans (joint_le h)
    · exact inf_le_right.trans (joint_le h)
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_mono heq
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (joint A S) (joint A T)
  have h4 := ha _ (Finset.insert_subset he hu)
  rw [Finset.card_insert_of_notMem hnot] at h4
  have h5 := Finset.card_union_add_card_inter S T
  omega

private lemma split_all (D : Finset E) (K : E → Fin 2 → Submodule ℚ W)
    (ha : enough D fun e => K e 0 ⊓ K e 1) :
    ∃ c : E → Fin 2, finrank ℚ (joint (fun e => K e (c e)) D) ≤ 2 := by
  have go (S : Finset E) (hs : S ⊆ D) :
      ∃ c : E → Fin 2, enough D (fun e => if e ∈ S then K e (c e) else K e 0 ⊓ K e 1) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simpa using ha⟩
    | @insert e S he ih =>
      obtain ⟨c, hc⟩ := ih ((Finset.subset_insert _ _).trans hs)
      obtain ⟨i, hi⟩ := choose_one hc (hs (Finset.mem_insert_self _ _)) (K e) (by simp [he])
      refine ⟨Function.update c e i, ?_⟩
      convert hi using 1
      funext f
      by_cases h : f = e
      · subst f; simp
      · simp [h]
  obtain ⟨c, hc⟩ := go D (Finset.Subset.refl D)
  refine ⟨c, ?_⟩
  have hl : joint (fun e => K e (c e)) D ≤
      joint (fun e => if e ∈ D then K e (c e) else K e 0 ⊓ K e 1) D := by
    refine le_iInf₂ fun e he => ?_
    simp only [if_pos he]
    exact joint_le he
  exact (Submodule.finrank_mono hl).trans (Nat.le_of_add_le_add_right (hc D (Finset.Subset.refl D)))

end RankSelection

section Cuts
variable {V : Type} {G : SimpleGraph V}

private def equalAt (e : Sym2 V) (i : Fin 2) : Submodule ℚ (V → Fin 2 → ℚ) where
  carrier := {f | ∀ x y : V, e = s(x,y) → f x i = f y i}
  zero_mem' := by intros x y _; rfl
  add_mem' := by
    intro f g hf hg x y h
    exact congrArg₂ (· + ·) (hf x y h) (hg x y h)
  smul_mem' := by
    intro a f hf x y h
    exact congrArg (a • ·) (hf x y h)

private lemma first_change {L : Type} (l : V → L) {a : L} {x y : V}
    (p : G.Walk x y) (hx : l x = a) (hy : l y ≠ a) :
    ∃ u v, s(u,v) ∈ p.edges ∧ G.Adj u v ∧ l u = a ∧ l v ≠ a := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y hxz p ih =>
    by_cases h : l z = a
    · obtain ⟨u, v, hp, hadj, hu, hv⟩ := ih h hy
      exact ⟨u, v, by simp [hp], hadj, hu, hv⟩
    · exact ⟨x, z, by simp, hxz, hx, h⟩

variable [Fintype V]

-- Compress vertex labels to their distinct values. Each value in a
-- nonconstant labeling meets four different edges outside S.
private lemma count_labels [DecidableEq V] [DecidableRel G.Adj]
    (paths : ∀ x y, HasEdgeDisjointPaths G x y 4)
    {L : Type} [DecidableEq L] (l : V → L) (S : Finset (Sym2 V))
    (hs : S ⊆ G.edgeFinset) (hl : ∀ x y, s(x,y) ∈ S → l x = l y) :
    2 * (Finset.univ.image l).card + S.card ≤ 2 + G.edgeFinset.card := by
  classical
  let U := Finset.univ.image l
  let D := G.edgeFinset \ S
  change 2 * U.card + _ ≤ _
  by_cases hu : U.card ≤ 1
  · have := Finset.card_le_card hs
    omega
  let R : L → Sym2 V → Prop := fun a e => ∃ v ∈ e, l v = a
  have count : U.card * 4 ≤ D.card * 2 := by
    refine Finset.card_mul_le_card_mul R ?_ ?_
    · intro a ha
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ha
      have other : ∃ y, l y ≠ a := by
        by_contra! h
        apply hu
        exact Finset.card_le_one.mpr (by
          intro b hb c hc
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
          exact (h i).trans (h j).symm)
      obtain ⟨y, hy⟩ := other
      obtain ⟨P, _, hdisj⟩ := paths x y
      choose u v hp hadj hu' hv using fun i => first_change l (P i) hx hy
      let E : Fin 4 → Sym2 V := fun i => s(u i, v i)
      have hinj : Function.Injective E := by
        intro i j he
        by_contra hij
        exact hdisj i j hij (hp i) (show E i ∈ (P j).edges from he.symm ▸ hp j)
      have hsub : Finset.univ.image E ⊆ D.bipartiteAbove R a := by
        intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        refine (Finset.mem_bipartiteAbove R).mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
        · exact SimpleGraph.mem_edgeFinset.mpr (hadj i)
        · exact fun h => hv i ((hl (u i) (v i) h).symm.trans (hu' i))
        · exact ⟨u i, Sym2.mem_mk_left _ _, hu' i⟩
      simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
    · intro e _
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hsub : U.bipartiteBelow R s(x,y) ⊆ {l x, l y} := by
          intro a ha
          obtain ⟨v, hv, rfl⟩ := ((Finset.mem_bipartiteBelow R).mp ha).2
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hd : D.card = G.edgeFinset.card - S.card := Finset.card_sdiff_of_subset hs
  omega

private lemma room [DecidableEq V] [DecidableRel G.Adj]
    (paths : ∀ x y, HasEdgeDisjointPaths G x y 4) :
    enough G.edgeFinset fun e => equalAt e 0 ⊓ equalAt e 1 := by
  classical
  intro S hs
  let J := joint (fun e => equalAt e 0 ⊓ equalAt e 1) S
  let l : V → (J → Fin 2 → ℚ) := fun v f => f.val v
  have hl : ∀ x y, s(x,y) ∈ S → l x = l y := by
    intro x y he
    funext f i
    have h : f.val ∈ equalAt s(x,y) 0 ⊓ equalAt s(x,y) 1 :=
      (joint_le he : J ≤ _) f.property
    fin_cases i
    · exact h.1 x y rfl
    · exact h.2 x y rfl
  have hcount := count_labels paths l S hs hl
  let U := Finset.univ.image l
  have rep (a : U) : ∃ v, l v = a.val := by
    obtain ⟨v, _, h⟩ := Finset.mem_image.mp a.property
    exact ⟨v, h⟩
  choose r hr using rep
  let ev : J →ₗ[ℚ] (U → Fin 2 → ℚ) :=
    { toFun := fun f a => f.val (r a)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective ev := by
    intro f g h
    apply Subtype.ext
    funext v
    let a : U := ⟨l v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    change l v f = l v g
    rw [show l v = l (r a) from (hr a).symm]
    exact congrFun h a
  have hd : finrank ℚ J ≤ 2 * U.card := by
    have he := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype] at he
    simpa [Module.finrank_pi, mul_comm] using he
  exact (Nat.add_le_add_right hd _).trans hcount

end Cuts

theorem OMA.solution : OMA.R_opg_kriesells_conjecture_R1_H1_R1.H1 := by
  classical
  intro V _ G hV paths
  obtain ⟨v₀, _⟩ := hV
  obtain ⟨c, hc⟩ := split_all G.edgeFinset equalAt
    (room (fun x y => paths x (Set.mem_univ x) y (Set.mem_univ y)))
  let J := joint (fun e => equalAt e (c e)) G.edgeFinset
  let constMap : (Fin 2 → ℚ) →ₗ[ℚ] (V → Fin 2 → ℚ) :=
    { toFun := fun a _ => a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hconst : LinearMap.range constMap = J := by
    apply Submodule.eq_of_le_of_finrank_le
    · refine le_iInf₂ fun e _ => ?_
      rintro _ ⟨a, rfl⟩ x y _
      rfl
    · have hinj : Function.Injective constMap := fun _ _ h => congrFun h v₀
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
      exact hc
  refine ⟨c, ?_⟩
  rintro i S ⟨u, _, hu⟩ ⟨v, _, hv⟩
  by_contra! hn
  let f : V → Fin 2 → ℚ := fun x j => if x ∈ S ∧ j = i then 1 else 0
  have hmem : f ∈ J := by
    refine (Submodule.mem_iInf _).mpr fun e => (Submodule.mem_iInf _).mpr fun he => ?_
    rintro x y rfl
    have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    by_cases hi : c s(x,y) = i
    · have hiff : x ∈ S ↔ y ∈ S := by
        constructor
        · intro hx
          by_contra hy
          exact hn x hx y hy hadj hi
        · intro hy
          by_contra hx
          exact hn y hy x hx hadj.symm (by rw [Sym2.eq_swap]; exact hi)
      simp [f, hiff]
    · simp [f, hi]
  rw [← hconst] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h : f u i = f v i := by rw [← ha]; rfl
  simp [f, hu, hv] at h
