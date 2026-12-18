import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1

/-!
# Reduction opg-limiting-subsequence-sums-in-z-n-x-z-n.R1.H1.R1

Proves directly (no hypotheses needed):
* Olson's Davenport constant bound `D(ℤ_p²) ≤ 2p - 1` for every prime `p` via Chevalley–Warning,
  settling `t = p - 1` for ALL primes `p`.
* `t = 0` (all primes), `p = 2` (all `t`), and `p = 3` (all `t`).

Remaining prime cases (`p ≥ 5`, `1 ≤ t ≤ p - 2`): `H1` (`t = 1`), `H2` (`2 ≤ t ≤ p - 3`),
`H3` (`t = p - 2`).
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H1_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

private lemma mem_subseq {ℓ : ℕ} {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : Fin ℓ → G) (I : Finset (Fin ℓ)) (hI : I.Nonempty) :
    (∑ i ∈ I, a i) ∈ subseqSums a := by
  simp only [subseqSums, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨I, ⟨Finset.subset_univ _, hI⟩, rfl⟩

/-- If `F : (Fin m → ZMod p) → ZMod p` does not depend on coordinate `i₀`, then its sum over
all `t : Fin m → ZMod p` is `0` in `ZMod p`. -/
private lemma sum_eq_zero_of_indep {p m : ℕ} [Fact p.Prime]
    (F : (Fin m → ZMod p) → ZMod p) (i₀ : Fin m)
    (hind : ∀ (t : Fin m → ZMod p) (x : ZMod p), F (Function.update t i₀ x) = F t) :
    (∑ t : Fin m → ZMod p, F t) = 0 := by
  let e : (Fin m → ZMod p) ≃ ZMod p × ({j : Fin m // j ≠ i₀} → ZMod p) :=
    Equiv.piSplitAt i₀ (fun _ => ZMod p)
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  have hconst : ∀ (y : {j : Fin m // j ≠ i₀} → ZMod p) (x : ZMod p),
      F (e.symm (x, y)) = F (e.symm (0, y)) := by
    intro y x
    have hupd : Function.update (e.symm (0, y)) i₀ x = e.symm (x, y) := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [e]
      · simp [e, hj]
    rw [← hupd, hind]
  have hswap : (∑ x : ZMod p, ∑ y : {j : Fin m // j ≠ i₀} → ZMod p, F (e.symm (x, y))) =
      ∑ y : {j : Fin m // j ≠ i₀} → ZMod p, ∑ x : ZMod p, F (e.symm (x, y)) :=
    Finset.sum_comm
  rw [hswap]
  apply Finset.sum_eq_zero
  intro y _
  simp_rw [hconst y]
  simp [Finset.sum_const, ZMod.card]

private lemma sum_prod_fin_pow_eq_zero {p m k : ℕ} [Fact p.Prime]
    (hk : k < m) (c : Fin m → ZMod p) :
    (∑ t : Fin m → ZMod p, (∑ i : Fin m, c i * (t i) ^ (p - 1)) ^ k) = 0 := by
  simp_rw [Finset.sum_pow']
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro φ _
  have hcard : (Finset.univ.image φ).card < (Finset.univ : Finset (Fin m)).card := by
    calc (Finset.univ.image φ).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
      _ < m := hk
      _ = (Finset.univ : Finset (Fin m)).card := by simp
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hmiss : ∀ j : Fin k, φ j ≠ i₀ := fun j hj => hi₀ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
  apply sum_eq_zero_of_indep _ i₀
  intro t x
  apply Finset.prod_congr rfl
  intro j _
  simp [Function.update_of_ne (hmiss j)]

private lemma sum_prod_two_pow_eq_zero {p m k₁ k₂ : ℕ} [Fact p.Prime]
    (hk : k₁ + k₂ < m) (c₁ c₂ : Fin m → ZMod p) :
    (∑ t : Fin m → ZMod p,
      (∑ i : Fin m, c₁ i * (t i) ^ (p - 1)) ^ k₁ *
      (∑ i : Fin m, c₂ i * (t i) ^ (p - 1)) ^ k₂) = 0 := by
  simp_rw [Finset.sum_pow', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro φ _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro ψ _
  have hcard : (Finset.univ.image φ ∪ Finset.univ.image ψ).card <
      (Finset.univ : Finset (Fin m)).card := by
    calc (Finset.univ.image φ ∪ Finset.univ.image ψ).card
        ≤ (Finset.univ.image φ).card + (Finset.univ.image ψ).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin k₁)).card + (Finset.univ : Finset (Fin k₂)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = k₁ + k₂ := by simp
      _ < m := hk
      _ = (Finset.univ : Finset (Fin m)).card := by simp
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hmiss1 : ∀ j : Fin k₁, φ j ≠ i₀ := fun j hj =>
    hi₀ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
  have hmiss2 : ∀ j : Fin k₂, ψ j ≠ i₀ := fun j hj =>
    hi₀ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
  apply sum_eq_zero_of_indep _ i₀
  intro t x
  congr 1
  · apply Finset.prod_congr rfl; intro j _; simp [Function.update_of_ne (hmiss1 j)]
  · apply Finset.prod_congr rfl; intro j _; simp [Function.update_of_ne (hmiss2 j)]

/-- **Olson (1969) / Chevalley–Warning**: every sequence of length `2p - 1` in `ℤ_p²`
(`p` prime) has a nonempty zero-sum subsequence. -/
private lemma davenport_zmod_prime_sq (p : ℕ) [hp : Fact p.Prime]
    (b : Fin (2 * p - 1) → ZMod p × ZMod p) :
    (0 : ZMod p × ZMod p) ∈ subseqSums b := by
  by_contra h0
  have hp2 : 2 ≤ p := hp.out.two_le
  let f₁ : (Fin (2 * p - 1) → ZMod p) → ZMod p :=
    fun t => ∑ i, (b i).1 * (t i) ^ (p - 1)
  let f₂ : (Fin (2 * p - 1) → ZMod p) → ZMod p :=
    fun t => ∑ i, (b i).2 * (t i) ^ (p - 1)
  let P : (Fin (2 * p - 1) → ZMod p) → ZMod p :=
    fun t => (1 - (f₁ t) ^ (p - 1)) * (1 - (f₂ t) ^ (p - 1))
  have hsum0 : (∑ t : Fin (2 * p - 1) → ZMod p, P t) = 0 := by
    have hexp : ∀ t, P t = 1 - (f₁ t) ^ (p - 1) - (f₂ t) ^ (p - 1) +
        (f₁ t) ^ (p - 1) * (f₂ t) ^ (p - 1) := fun t => by simp [P]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ _t : Fin (2 * p - 1) → ZMod p, (1 : ZMod p)) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hpos : 0 < 2 * p - 1 := by omega
      rw [nsmul_eq_mul, mul_one, Nat.cast_pow, ZMod.natCast_self, zero_pow (Nat.ne_of_gt hpos)]
    have h2 : (∑ t, (f₁ t) ^ (p - 1)) = 0 :=
      sum_prod_fin_pow_eq_zero (by omega) (fun i => (b i).1)
    have h3 : (∑ t, (f₂ t) ^ (p - 1)) = 0 :=
      sum_prod_fin_pow_eq_zero (by omega) (fun i => (b i).2)
    have h4 : (∑ t, (f₁ t) ^ (p - 1) * (f₂ t) ^ (p - 1)) = 0 :=
      sum_prod_two_pow_eq_zero (by omega) (fun i => (b i).1) (fun i => (b i).2)
    rw [h1, h2, h3, h4]
    ring
  have hP0 : P 0 = 1 := by
    have hne : p - 1 ≠ 0 := by omega
    simp [P, f₁, f₂, zero_pow hne]
  have hPne : ∀ t : Fin (2 * p - 1) → ZMod p, t ≠ 0 → P t = 0 := by
    intro t ht
    let I : Finset (Fin (2 * p - 1)) := Finset.univ.filter (fun i => t i ≠ 0)
    have hI : I.Nonempty := by
      by_contra hne
      apply ht
      funext i
      by_contra hti
      exact hne ⟨i, by simpa [I] using hti⟩
    have hf1 : f₁ t = (∑ i ∈ I, b i).1 := by
      simp only [f₁, Prod.fst_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => t i ≠ 0)]
      have hzero : (∑ i ∈ Finset.univ.filter (fun i => ¬ t i ≠ 0), (b i).1 * (t i) ^ (p - 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rw [hi, zero_pow (by omega : p - 1 ≠ 0), mul_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [ZMod.pow_card_sub_one_eq_one hi, mul_one]
    have hf2 : f₂ t = (∑ i ∈ I, b i).2 := by
      simp only [f₂, Prod.snd_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => t i ≠ 0)]
      have hzero : (∑ i ∈ Finset.univ.filter (fun i => ¬ t i ≠ 0), (b i).2 * (t i) ^ (p - 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rw [hi, zero_pow (by omega : p - 1 ≠ 0), mul_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [ZMod.pow_card_sub_one_eq_one hi, mul_one]
    have hsum_ne : ∑ i ∈ I, b i ≠ 0 := fun heq => h0 (heq ▸ mem_subseq b I hI)
    have hcomp : f₁ t ≠ 0 ∨ f₂ t ≠ 0 := by
      rw [hf1, hf2]
      by_contra hboth
      push Not at hboth
      exact hsum_ne (Prod.ext hboth.1 hboth.2)
    rcases hcomp with h1 | h2
    · simp [P, ZMod.pow_card_sub_one_eq_one h1]
    · simp [P, ZMod.pow_card_sub_one_eq_one h2]
  have hsum1 : (∑ t : Fin (2 * p - 1) → ZMod p, P t) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (2 * p - 1) → ZMod p)]
    · exact hP0
    · intro t _ ht; exact hPne t ht
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum1] at hsum0
  exact one_ne_zero hsum0

private lemma case_t_eq_n_sub_one_of_davenport (n : ℕ) (hn : 2 ≤ n)
    (hdav : ∀ b : Fin (2 * n - 1) → ZMod n × ZMod n, (0 : ZMod n × ZMod n) ∈ subseqSums b)
    (a : Fin (n - 1 + (n - 1)) → ZMod n × ZMod n) (h0 : 0 ∉ subseqSums a) :
    n * (n - 1 + 1) - 1 ≤ (subseqSums a).card := by
  have : NeZero n := ⟨by omega⟩
  have hsub : (Finset.univ.erase (0 : ZMod n × ZMod n)) ⊆ subseqSums a := by
    intro g hg
    have hg0 : g ≠ 0 := (Finset.mem_erase.mp hg).1
    let b : Fin (2 * n - 1) → ZMod n × ZMod n := fun i =>
      if hi : (i : ℕ) < n - 1 + (n - 1) then a ⟨i, hi⟩ else -g
    have hzb := hdav b
    simp only [subseqSums, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hzb
    obtain ⟨J, ⟨_, hJne⟩, hJsum⟩ := hzb
    let last : Fin (2 * n - 1) := ⟨n - 1 + (n - 1), by omega⟩
    have hlast : last ∈ J := by
      by_contra hnl
      let I : Finset (Fin (n - 1 + (n - 1))) :=
        J.attach.image (fun j => ⟨j.1.1, by
          have := j.1.2
          have hne : j.1 ≠ last := fun heq => hnl (heq ▸ j.2)
          have hne' : j.1.1 ≠ n - 1 + (n - 1) := fun h => hne (Fin.ext h)
          omega⟩)
      have hIne : I.Nonempty := by
        obtain ⟨j, hj⟩ := hJne
        exact ⟨_, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hIsum : ∑ i ∈ I, a i = 0 := by
        rw [Finset.sum_image]
        · calc (∑ j ∈ J.attach, a ⟨j.1.1, _⟩) = ∑ j ∈ J.attach, b j.1 := by
                apply Finset.sum_congr rfl
                intro j _
                have hlt : j.1.1 < n - 1 + (n - 1) := by
                  have := j.1.2
                  have hne : j.1 ≠ last := fun heq => hnl (heq ▸ j.2)
                  have hne' : j.1.1 ≠ n - 1 + (n - 1) := fun h => hne (Fin.ext h)
                  omega
                simp [b, hlt]
            _ = ∑ j ∈ J, b j := Finset.sum_attach J b
            _ = 0 := hJsum
        · intro x _ y _ hxy
          exact Subtype.ext (Fin.ext (congrArg (fun z : Fin (n - 1 + (n - 1)) => z.val) hxy))
      exact h0 (hIsum ▸ mem_subseq a I hIne)
    let J' := J.erase last
    have hJ'ne : J'.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hJeq : J = {last} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hne'
          have hmem : j ∈ J' := Finset.mem_erase.mpr ⟨hne', hj⟩
          rw [hne] at hmem; exact absurd hmem (by simp)
        · rintro rfl; exact hlast
      rw [hJeq, Finset.sum_singleton] at hJsum
      simp [b, last] at hJsum
      exact hg0 hJsum
    let I : Finset (Fin (n - 1 + (n - 1))) :=
      J'.attach.image (fun j => ⟨j.1.1, by
        have := j.1.2
        have hne : j.1 ≠ last := (Finset.mem_erase.mp j.2).1
        have hne' : j.1.1 ≠ n - 1 + (n - 1) := fun h => hne (Fin.ext h)
        omega⟩)
    have hIne : I.Nonempty := by
      obtain ⟨j, hj⟩ := hJ'ne
      exact ⟨_, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hIsum : ∑ i ∈ I, a i = g := by
      have hsumJ : ∑ j ∈ J', b j + (-g) = 0 := by
        have h1 := Finset.add_sum_erase J b hlast
        have hbl : b last = -g := by simp [b, last]
        rw [hbl, add_comm] at h1
        exact h1.trans hJsum
      have hJ'eq : ∑ j ∈ J', b j = g := by
        calc ∑ j ∈ J', b j = (∑ j ∈ J', b j + (-g)) + g := by abel
          _ = 0 + g := by rw [hsumJ]
          _ = g := zero_add g
      rw [Finset.sum_image]
      · calc (∑ j ∈ J'.attach, a ⟨j.1.1, _⟩) = ∑ j ∈ J'.attach, b j.1 := by
              apply Finset.sum_congr rfl
              intro j _
              have hlt : j.1.1 < n - 1 + (n - 1) := by
                have := j.1.2
                have hne : j.1 ≠ last := (Finset.mem_erase.mp j.2).1
                have hne' : j.1.1 ≠ n - 1 + (n - 1) := fun h => hne (Fin.ext h)
                omega
              simp [b, hlt]
          _ = ∑ j ∈ J', b j := Finset.sum_attach J' b
          _ = g := hJ'eq
      · intro x _ y _ hxy
        exact Subtype.ext (Fin.ext (congrArg (fun z : Fin (n - 1 + (n - 1)) => z.val) hxy))
    exact hIsum ▸ mem_subseq a I hIne
  have hn1 : n - 1 + 1 = n := by omega
  calc n * (n - 1 + 1) - 1 = n * n - 1 := by rw [hn1]
    _ = (Finset.univ.erase (0 : ZMod n × ZMod n)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_prod, ZMod.card]
    _ ≤ (subseqSums a).card := Finset.card_le_card hsub

private lemma add_self_ne_zero_mod3 {x : ZMod 3 × ZMod 3} (hx : x ≠ 0) : x + x ≠ 0 := by
  intro h; apply hx; rcases x with ⟨u, v⟩
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at h ⊢; revert u v h; decide

private lemma three_add_eq_zero_mod3 (x : ZMod 3 × ZMod 3) : x + x + x = 0 := by
  rcases x with ⟨u, v⟩; simp only [Prod.mk_add_mk, Prod.mk_eq_zero]; revert u v; decide

private lemma case_n3_t1 (a : Fin 3 → ZMod 3 × ZMod 3) (h0 : 0 ∉ subseqSums a) :
    5 ≤ (subseqSums a).card := by
  have hm : ∀ (I : Finset (Fin 3)), I.Nonempty → (∑ i ∈ I, a i) ∈ subseqSums a :=
    fun I hI => mem_subseq a I hI
  have s0 : a 0 ∈ subseqSums a := by simpa using hm {0} ⟨0, by simp⟩
  have s1 : a 1 ∈ subseqSums a := by simpa using hm {1} ⟨1, by simp⟩
  have s2 : a 2 ∈ subseqSums a := by simpa using hm {2} ⟨2, by simp⟩
  have s01 : a 0 + a 1 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using hm {0, 1} ⟨0, by simp⟩
  have s02 : a 0 + a 2 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hm {0, 2} ⟨0, by simp⟩
  have s12 : a 1 + a 2 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hm {1, 2} ⟨1, by simp⟩
  have s012 : a 0 + a 1 + a 2 ∈ subseqSums a := by
    have h := hm ({0, 1, 2} : Finset (Fin 3)) ⟨0, by simp⟩
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), a i = a 0 + a 1 + a 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; abel
    rwa [hsum] at h
  have ne0 : a 0 ≠ 0 := fun e => h0 (e ▸ s0)
  have ne1 : a 1 ≠ 0 := fun e => h0 (e ▸ s1)
  have ne2 : a 2 ≠ 0 := fun e => h0 (e ▸ s2)
  have ne01 : a 0 + a 1 ≠ 0 := fun e => h0 (e ▸ s01)
  have ne02 : a 0 + a 2 ≠ 0 := fun e => h0 (e ▸ s02)
  have ne12 : a 1 + a 2 ≠ 0 := fun e => h0 (e ▸ s12)
  have ne012 : a 0 + a 1 + a 2 ≠ 0 := fun e => h0 (e ▸ s012)
  have check5 : ∀ x₁ x₂ x₃ x₄ x₅ : ZMod 3 × ZMod 3,
      x₁ ∈ subseqSums a → x₂ ∈ subseqSums a → x₃ ∈ subseqSums a →
      x₄ ∈ subseqSums a → x₅ ∈ subseqSums a →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₁ ≠ x₅ →
      x₂ ≠ x₃ → x₂ ≠ x₄ → x₂ ≠ x₅ →
      x₃ ≠ x₄ → x₃ ≠ x₅ → x₄ ≠ x₅ →
      5 ≤ (subseqSums a).card := by
    intro x₁ x₂ x₃ x₄ x₅ h₁ h₂ h₃ h₄ h₅ d12 d13 d14 d15 d23 d24 d25 d34 d35 d45
    have hsub : ({x₁, x₂, x₃, x₄, x₅} : Finset (ZMod 3 × ZMod 3)) ⊆ subseqSums a := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    calc 5 = ({x₁, x₂, x₃, x₄, x₅} : Finset (ZMod 3 × ZMod 3)).card := by
          simp [Finset.card_insert_of_notMem, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45]
      _ ≤ (subseqSums a).card := Finset.card_le_card hsub
  by_cases h01 : a 0 = a 1
  · have h2_ne_0 : a 2 ≠ a 0 := fun e => ne012 (by rw [← h01, e]; exact three_add_eq_zero_mod3 (a 0))
    have h2_ne_01 : a 2 ≠ a 0 + a 1 := fun e => ne02 (by rw [e, ← h01, ← add_assoc]; exact three_add_eq_zero_mod3 (a 0))
    apply check5 (a 0) (a 0 + a 1) (a 2) (a 0 + a 2) (a 0 + a 1 + a 2) s0 s01 s2 s02 s012
    · intro e; exact ne1 (by simpa using e.symm)
    · exact h2_ne_0.symm
    · intro e; exact ne2 (by simpa using e.symm)
    · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
        _ = 0 := by rw [← e]; abel
    · exact h2_ne_01.symm
    · intro e; apply h2_ne_0; rw [← h01] at e; exact (add_left_cancel e).symm
    · intro e; exact ne2 (by simpa using e.symm)
    · intro e; exact ne0 (by calc a 0 = (a 0 + a 2) - a 2 := by abel
        _ = 0 := by rw [← e]; abel)
    · intro e; apply ne01; calc a 0 + a 1 = (a 0 + a 1 + a 2) - a 2 := by abel
        _ = 0 := by rw [← e]; abel
    · intro e; apply ne1; calc a 1 = (a 0 + a 1 + a 2) - (a 0 + a 2) := by abel
        _ = 0 := by rw [← e]; abel
  · by_cases h02 : a 0 = a 2
    · have h1_ne_02 : a 1 ≠ a 0 + a 2 := fun e => ne01 (by rw [e, ← h02, ← add_assoc]; exact three_add_eq_zero_mod3 (a 0))
      apply check5 (a 0) (a 0 + a 2) (a 1) (a 0 + a 1) (a 0 + a 1 + a 2) s0 s02 s1 s01 s012
      · intro e; exact ne2 (by simpa using e.symm)
      · exact h01
      · intro e; exact ne1 (by simpa using e.symm)
      · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
          _ = 0 := by rw [← e]; abel
      · exact h1_ne_02.symm
      · intro e; exact h01 (by rw [← h02] at e; exact add_left_cancel e)
      · intro e; apply ne1; calc a 1 = (a 0 + a 1 + a 2) - (a 0 + a 2) := by abel
          _ = 0 := by rw [← e]; abel
      · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
          _ = 0 := by rw [← e]; abel)
      · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
          _ = 0 := by rw [← e]; abel
      · intro e; exact ne2 (by simpa using e.symm)
    · by_cases h12 : a 1 = a 2
      · have h0_ne_12 : a 0 ≠ a 1 + a 2 := fun e => ne01 (by rw [e, ← h12]; exact three_add_eq_zero_mod3 (a 1))
        apply check5 (a 1) (a 1 + a 2) (a 0) (a 0 + a 1) (a 0 + a 1 + a 2) s1 s12 s0 s01 s012
        · intro e; exact ne2 (by simpa using e.symm)
        · exact Ne.symm h01
        · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
            _ = 0 := by rw [← e]; abel)
        · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
            _ = 0 := by rw [← e]; abel
        · exact h0_ne_12.symm
        · intro e; exact h01 (by
            have h' : a 1 + a 1 = a 0 + a 1 := by rwa [← h12] at e
            exact (add_right_cancel h').symm)
        · intro e; apply ne0; calc a 0 = (a 0 + a 1 + a 2) - (a 1 + a 2) := by abel
            _ = 0 := by rw [← e]; abel
        · intro e; exact ne1 (by simpa using e.symm)
        · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
            _ = 0 := by rw [← e]; abel
        · intro e; exact ne2 (by simpa using e.symm)
      · by_cases h2_01 : a 2 = a 0 + a 1
        · have h0_ne_12 : a 0 ≠ a 1 + a 2 := by
            intro e; rw [h2_01] at e; apply add_self_ne_zero_mod3 ne1
            calc a 1 + a 1 = (a 1 + (a 0 + a 1)) - a 0 := by abel
              _ = 0 := by rw [← e]; abel
          have h1_ne_02 : a 1 ≠ a 0 + a 2 := by
            intro e; rw [h2_01] at e; apply add_self_ne_zero_mod3 ne0
            calc a 0 + a 0 = (a 0 + (a 0 + a 1)) - a 1 := by abel
              _ = 0 := by rw [← e]; abel
          apply check5 (a 0) (a 1) (a 0 + a 1) (a 0 + a 2) (a 1 + a 2) s0 s1 s01 s02 s12
          · exact h01
          · intro e; exact ne1 (by simpa using e.symm)
          · intro e; exact ne2 (by simpa using e.symm)
          · exact h0_ne_12
          · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
              _ = 0 := by rw [← e]; abel)
          · exact h1_ne_02
          · intro e; exact ne2 (by simpa using e.symm)
          · intro e; exact h12 (add_left_cancel e)
          · intro e; exact h02 (by
              have h' : a 0 + a 1 = a 2 + a 1 := by rw [add_comm (a 1) (a 2)] at e; exact e
              exact add_right_cancel h')
          · exact fun e => h01 (add_right_cancel e)
        · apply check5 (a 0) (a 1) (a 2) (a 0 + a 1) (a 0 + a 1 + a 2) s0 s1 s2 s01 s012
          · exact h01
          · exact h02
          · intro e; exact ne1 (by simpa using e.symm)
          · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
              _ = 0 := by rw [← e]; abel
          · exact h12
          · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
              _ = 0 := by rw [← e]; abel)
          · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
              _ = 0 := by rw [← e]; abel
          · exact h2_01
          · intro e; apply ne01; calc a 0 + a 1 = (a 0 + a 1 + a 2) - a 2 := by abel
              _ = 0 := by rw [← e]; abel
          · intro e; exact ne2 (by simpa using e.symm)


/-- Prime `p ≥ 5`, `t = 1`: every zero-free sequence of length `p` in `ℤ_p²` has at least
`2p - 1` distinct nonempty subsequence sums. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ a : Fin (p - 1 + 1) → ZMod p × ZMod p,
    0 ∉ subseqSums a → p * 2 - 1 ≤ (subseqSums a).card

/-- Prime `p ≥ 5`, interior regime `2 ≤ t ≤ p - 3` (Peng–Qu–Li 2020): every zero-free sequence
of length `p - 1 + t` in `ℤ_p²` has at least `p(t + 1) - 1` subsequence sums. -/
def H2 : Prop :=
  ∀ p t : ℕ, p.Prime → 5 ≤ p → 2 ≤ t → t ≤ p - 3 →
    ∀ a : Fin (p - 1 + t) → ZMod p × ZMod p,
    0 ∉ subseqSums a → p * (t + 1) - 1 ≤ (subseqSums a).card

/-- Prime `p ≥ 5`, near-extremal regime `t = p - 2`: every zero-free sequence of length
`2p - 3` in `ℤ_p²` has at least `p(p - 1) - 1` subsequence sums. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ a : Fin (p - 1 + (p - 2)) → ZMod p × ZMod p,
    0 ∉ subseqSums a → p * (p - 2 + 1) - 1 ≤ (subseqSums a).card

theorem main : H1 → H2 → H3 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.H1 := by
  intro h1 h2 h3 p t hp ht a h0
  by_cases ht0 : t = 0
  · subst ht0
    have hlen := OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.length_le_card a h0
    simpa using hlen
  · by_cases htop : t = p - 1
    · subst htop
      have : Fact p.Prime := ⟨hp⟩
      exact case_t_eq_n_sub_one_of_davenport p hp.two_le (davenport_zmod_prime_sq p) a h0
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      by_cases hp3eq : p = 3
      · subst hp3eq
        have ht1 : t = 1 := by omega
        subst ht1
        exact case_n3_t1 a h0
      · have hp5 : 5 ≤ p := by
          by_contra hlt
          have h4 : p = 4 := by omega
          subst h4
          exact absurd hp (by decide)
        by_cases ht1 : t = 1
        · subst ht1; exact h1 p hp hp5 a h0
        · by_cases ht2 : t = p - 2
          · subst ht2; exact h3 p hp hp5 a h0
          · exact h2 p t hp hp5 (by omega) (by omega) a h0

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H1_R1
