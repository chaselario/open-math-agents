import OMAReductions.R_mo_66311_R2_H2_R1
-- Credit: @chaselario
-- Elementary-degree character identities adapted from @evstki's quadratic proof.

open OMA.S_mo_66311 (schurCharacter symmetricPowerCharacter)

private def a : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
private def b : Nat.Partition 2 := ⟨{1,1}, by simp, by simp⟩

private def z : Nat.Partition 0 := ⟨0, by simp, by simp⟩
private def u : Nat.Partition 1 := ⟨{1}, by simp, by simp⟩

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

private def jt (r : List ℕ) : ℤ :=
  (Matrix.of fun i j : Fin r.length =>
    symmetricPowerCharacter σ ((r.get i : ℤ) - i.val + j.val)).det

private theorem cz : schurCharacter z σ = 1 := by
  change jt σ (z.parts.sort (· ≥ ·)) = _
  simp only [z, Multiset.sort_zero]
  have : IsEmpty (Fin ([] : List ℕ).length) := inferInstanceAs (IsEmpty (Fin 0))
  exact Matrix.det_isEmpty

private theorem cu : schurCharacter u σ = symmetricPowerCharacter σ 1 := by
  change jt σ (u.parts.sort (· ≥ ·)) = _
  simp only [u, Multiset.sort_singleton]
  unfold jt
  rw [Matrix.det_fin_one]
  rfl

private theorem ca : schurCharacter a σ = symmetricPowerCharacter σ 2 := by
  change jt σ (a.parts.sort (· ≥ ·)) = _
  simp only [a, Multiset.sort_singleton]
  unfold jt
  rw [Matrix.det_fin_one]
  rfl

private theorem cb : schurCharacter b σ = symmetricPowerCharacter σ 1 *
    symmetricPowerCharacter σ 1 - symmetricPowerCharacter σ 2 := by
  have h : symmetricPowerCharacter σ 0 = 1 := by
    have e (x : Sym (Fin n) 0) : Sym.map σ x = x := Subsingleton.elim _ _
    simp [symmetricPowerCharacter, e]
  change jt σ (b.parts.sort (· ≥ ·)) = _
  rw [show b.parts.sort (· ≥ ·) = [1,1] by simp [b, Multiset.sort_cons]]
  unfold jt
  rw [Matrix.det_fin_two]
  change symmetricPowerCharacter σ 1 * symmetricPowerCharacter σ 1 -
    symmetricPowerCharacter σ 2 * symmetricPowerCharacter σ 0 = _
  rw [h, mul_one]

private theorem casesTwo (p : Nat.Partition 2) : p = a ∨ p = b := by
  obtain ⟨s, hp, hs⟩ := p
  induction s using Multiset.induction_on
  · simp at hs
  rename_i x t ih
  clear ih
  have hx := hp (Multiset.mem_cons_self x t)
  induction t using Multiset.induction_on
  · simp at hs
    subst x
    exact .inl rfl
  rename_i y v ih
  clear ih
  have hy : 0 < y := hp (by simp)
  induction v using Multiset.induction_on
  · simp at hs
    obtain rfl : x = 1 := by omega
    obtain rfl : y = 1 := by omega
    exact .inr rfl
  rename_i w r ih
  clear ih
  have hw : 0 < w := hp (by simp)
  simp only [Multiset.sum_cons] at hs
  omega


private def c : Nat.Partition 3 := ⟨{3}, by simp, by simp⟩
private def d : Nat.Partition 3 := ⟨{2,1}, by simp, by simp⟩
private def e : Nat.Partition 3 := ⟨{1,1,1}, by simp, by simp⟩

private theorem cc : schurCharacter c σ = symmetricPowerCharacter σ 3 := by
  change jt σ (c.parts.sort (· ≥ ·)) = _
  simp only [c, Multiset.sort_singleton]
  unfold jt
  rw [Matrix.det_fin_one]
  rfl

private theorem cd : schurCharacter d σ =
    symmetricPowerCharacter σ 2 * symmetricPowerCharacter σ 1 - symmetricPowerCharacter σ 3 := by
  change jt σ (d.parts.sort (· ≥ ·)) = _
  rw [show d.parts.sort (· ≥ ·) = [2,1] by simp [d, Multiset.sort_cons]]
  unfold jt
  rw [Matrix.det_fin_two]
  have h : symmetricPowerCharacter σ 0 = 1 := by
    have es (x : Sym (Fin n) 0) : Sym.map σ x = x := Subsingleton.elim _ _
    simp [symmetricPowerCharacter, es]
  change symmetricPowerCharacter σ 2 * symmetricPowerCharacter σ 1 -
    symmetricPowerCharacter σ 3 * symmetricPowerCharacter σ 0 = _
  rw [h, mul_one]

private theorem ce : schurCharacter e σ =
    symmetricPowerCharacter σ 1 ^ 3 - 2 * symmetricPowerCharacter σ 1 *
      symmetricPowerCharacter σ 2 + symmetricPowerCharacter σ 3 := by
  have h0 : symmetricPowerCharacter σ 0 = 1 := by
    have es (x : Sym (Fin n) 0) : Sym.map σ x = x := Subsingleton.elim _ _
    simp [symmetricPowerCharacter, es]
  have hn : symmetricPowerCharacter σ (-1) = 0 := by simp [symmetricPowerCharacter]
  change jt σ (e.parts.sort (· ≥ ·)) = _
  rw [show e.parts.sort (· ≥ ·) = [1,1,1] by simp [e, Multiset.sort_cons]]
  unfold jt
  rw [Matrix.det_fin_three]
  change symmetricPowerCharacter σ 1 * symmetricPowerCharacter σ 1 * symmetricPowerCharacter σ 1 -
    symmetricPowerCharacter σ 1 * symmetricPowerCharacter σ 2 * symmetricPowerCharacter σ 0 -
    symmetricPowerCharacter σ 2 * symmetricPowerCharacter σ 0 * symmetricPowerCharacter σ 1 +
    symmetricPowerCharacter σ 2 * symmetricPowerCharacter σ 2 * symmetricPowerCharacter σ (-1) +
    symmetricPowerCharacter σ 3 * symmetricPowerCharacter σ 0 * symmetricPowerCharacter σ 0 -
    symmetricPowerCharacter σ 3 * symmetricPowerCharacter σ 1 * symmetricPowerCharacter σ (-1) = _
  rw [h0, hn]
  ring

private theorem casesThree (p : Nat.Partition 3) : p = c ∨ p = d ∨ p = e := by
  obtain ⟨s, hp, hs⟩ := p
  induction s using Multiset.induction_on
  · simp at hs
  rename_i x t ih
  clear ih
  have hx := hp (Multiset.mem_cons_self x t)
  induction t using Multiset.induction_on
  · simp at hs
    subst x
    exact .inl rfl
  rename_i y v ih
  clear ih
  have hy : 0 < y := hp (by simp)
  induction v using Multiset.induction_on
  · simp at hs
    have hxy : (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by omega
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr (.inl rfl)
    · right; left
      apply Nat.Partition.ext
      change (1 ::ₘ 2 ::ₘ 0 : Multiset ℕ) = 2 ::ₘ 1 ::ₘ 0
      exact Multiset.cons_swap 1 2 0
  rename_i w r ih
  clear ih
  have hw : 0 < w := hp (by simp)
  induction r using Multiset.induction_on
  · simp at hs
    obtain rfl : x = 1 := by omega
    obtain rfl : y = 1 := by omega
    obtain rfl : w = 1 := by omega
    exact .inr (.inr rfl)
  rename_i v r ih
  clear ih
  have hv : 0 < v := hp (by simp)
  simp only [Multiset.sum_cons] at hs
  omega

private abbrev I := Σ j : Fin 4, Nat.Partition j.val
private def Z : I := ⟨0,z⟩
private def U : I := ⟨1,u⟩
private def A : I := ⟨2,a⟩
private def B : I := ⟨2,b⟩
private def C : I := ⟨3,c⟩
private def D : I := ⟨3,d⟩
private def E : I := ⟨3,e⟩

private theorem casesI (i : I) : i = Z ∨ i = U ∨ i = A ∨ i = B ∨ i = C ∨ i = D ∨ i = E := by
  obtain ⟨j,p⟩ := i
  fin_cases j
  · change Nat.Partition 0 at p
    obtain rfl := Subsingleton.elim p z
    exact .inl rfl
  · change Nat.Partition 1 at p
    obtain rfl := Subsingleton.elim p u
    exact .inr (.inl rfl)
  · change Nat.Partition 2 at p
    rcases casesTwo p with rfl | rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
  · change Nat.Partition 3 at p
    rcases casesThree p with rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))

private theorem sumI {M : Type} [AddCommMonoid M] (f : I → M) :
    ∑ i, f i = f Z + (f U + (f A + (f B + (f C + (f D + f E))))) := by
  have h : (Finset.univ : Finset I) = {Z,U,A,B,C,D,E} := by
    ext i
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact casesI i
  rw [h, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton]

private theorem sumThree {M : Type} [AddCommMonoid M] (f : Nat.Partition 3 → M) :
    ∑ i, f i = f c + (f d + f e) := by
  have h : (Finset.univ : Finset (Nat.Partition 3)) = {c,d,e} := by
    ext i
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact casesThree i
  rw [h, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel), Finset.sum_singleton]

private theorem small (hn : n < 3) : schurCharacter e σ = 0 := by
  rw [ce]
  revert σ
  interval_cases n <;> decide +kernel

private theorem atThree :
    LinearIndependent ℂ (fun (p : Nat.Partition 3) (τ : Equiv.Perm (Fin 3)) => (schurCharacter p τ : ℂ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  rw [sumThree] at h
  have ev (τ : Equiv.Perm (Fin 3)) (x y t : ℤ)
      (v : symmetricPowerCharacter τ 1 = x ∧ symmetricPowerCharacter τ 2 = y ∧ symmetricPowerCharacter τ 3 = t) :
      g c * t + (g d * ((y : ℂ) * x - t) + g e * ((x : ℂ)^3 - 2*x*y + t)) = 0 := by
    simpa [cc, cd, ce, v.1, v.2.1, v.2.2] using congrFun h τ
  have r := ev 1 3 6 10 (by decide +kernel)
  have s := ev (Equiv.swap 0 1) 1 2 2 (by decide +kernel)
  have t := ev (finRotate 3) 0 0 1 (by decide +kernel)
  norm_num at r s t
  rcases casesThree i with rfl | rfl | rfl
  · linear_combination (r + 9*s + 8*t) / 36
  · linear_combination (r - 3*s - 4*t) / 12
  · linear_combination (r - 9*s + 8*t) / 18

private theorem atSix :
    LinearIndependent ℂ (fun (p : I) (τ : Equiv.Perm (Fin 6)) => (schurCharacter p.2 τ : ℂ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  rw [sumI] at h
  have ev (τ : Equiv.Perm (Fin 6)) (x y t : ℤ)
      (v : symmetricPowerCharacter τ 1 = x ∧ symmetricPowerCharacter τ 2 = y ∧ symmetricPowerCharacter τ 3 = t) :
      g Z + (g U * x + (g A * y + (g B * ((x : ℂ) * x - y) +
      (g C * t + (g D * ((y : ℂ) * x - t) + g E * ((x : ℂ)^3 - 2*x*y + t)))))) = 0 := by
    simpa [Z, U, A, B, C, D, E, cz, cu, ca, cb, cc, cd, ce, v.1, v.2.1, v.2.2] using congrFun h τ
  have r0 := ev (finRotate 6) 0 0 0 (by decide +kernel)
  have r1 := ev (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 4 5) 0 0 2 (by decide +kernel)
  have r2 := ev (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5) 0 1 0 (by decide +kernel)
  have r3 := ev (Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5) 1 1 1 (by decide +kernel)
  have r4 := ev (Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 4 5) 1 2 3 (by decide +kernel)
  have r5 := ev (Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5) 2 3 4 (by decide +kernel)
  have r6 := ev (Equiv.swap 3 4 * Equiv.swap 4 5) 3 6 11 (by decide +kernel)
  norm_num at r0 r1 r2 r3 r4 r5 r6
  rcases casesI i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r0
  · linear_combination (-6*r0 - 2*r1 - 3*r2 + 18*r3 - 9*r5 + 2*r6) / 6
  · linear_combination (-r0 + r1 + 2*r2 - 4*r3 - r4 + 4*r5 - r6) / 2
  · linear_combination (r0 + r1 - 4*r3 - r4 + 4*r5 - r6) / 2
  · linear_combination (3*r0 - r1 - 3*r2 + 3*r4 - 3*r5 + r6) / 6
  · linear_combination (-r1 + 3*r3 - 3*r5 + r6) / 3
  · linear_combination (-6*r0 + 2*r1 + 3*r2 + 6*r3 - 3*r4 - 3*r5 + r6) / 6

private theorem rel3 : ∀ τ : Equiv.Perm (Fin 3),
    symmetricPowerCharacter τ 2 = 2 * symmetricPowerCharacter τ 1 := by decide +kernel

private theorem rel4 : ∀ τ : Equiv.Perm (Fin 4),
    symmetricPowerCharacter τ 3 = symmetricPowerCharacter τ 1 + symmetricPowerCharacter τ 1 ^ 2 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rel5_0 : ∀ τ : Equiv.Perm (Fin 5), τ 0 = 0 →
    symmetricPowerCharacter τ 3 = symmetricPowerCharacter τ 1 ^ 2 +
      symmetricPowerCharacter τ 2 - symmetricPowerCharacter τ 1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rel5_1 : ∀ τ : Equiv.Perm (Fin 5), τ 0 = 1 →
    symmetricPowerCharacter τ 3 = symmetricPowerCharacter τ 1 ^ 2 +
      symmetricPowerCharacter τ 2 - symmetricPowerCharacter τ 1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rel5_2 : ∀ τ : Equiv.Perm (Fin 5), τ 0 = 2 →
    symmetricPowerCharacter τ 3 = symmetricPowerCharacter τ 1 ^ 2 +
      symmetricPowerCharacter τ 2 - symmetricPowerCharacter τ 1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rel5_3 : ∀ τ : Equiv.Perm (Fin 5), τ 0 = 3 →
    symmetricPowerCharacter τ 3 = symmetricPowerCharacter τ 1 ^ 2 +
      symmetricPowerCharacter τ 2 - symmetricPowerCharacter τ 1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rel5_4 : ∀ τ : Equiv.Perm (Fin 5), τ 0 = 4 →
    symmetricPowerCharacter τ 3 = symmetricPowerCharacter τ 1 ^ 2 +
      symmetricPowerCharacter τ 2 - symmetricPowerCharacter τ 1 := by decide +kernel

private theorem rel5 (τ : Equiv.Perm (Fin 5)) :
    symmetricPowerCharacter τ 3 = symmetricPowerCharacter τ 1 ^ 2 +
      symmetricPowerCharacter τ 2 - symmetricPowerCharacter τ 1 := by
  have h : τ 0 = 0 ∨ τ 0 = 1 ∨ τ 0 = 2 ∨ τ 0 = 3 ∨ τ 0 = 4 := by
    exact (show ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 from by decide) (τ 0)
  rcases h with h | h | h | h | h
  · exact rel5_0 τ h
  · exact rel5_1 τ h
  · exact rel5_2 τ h
  · exact rel5_3 τ h
  · exact rel5_4 τ h

private theorem belowSix {m : ℕ} (h : m < 6) :
    ¬ LinearIndependent ℂ (fun (p : I) (τ : Equiv.Perm (Fin m)) => (schurCharacter p.2 τ : ℂ)) := by
  intro hl
  by_cases k : m < 3
  · apply LinearIndependent.ne_zero E hl
    funext τ
    simp [E, small τ k]
  let g : I → ℂ := fun i =>
    if i = C then (if m = 3 then 0 else 1) else
    if i = A then (if m = 3 then 1 else if m = 4 then -1 else -2) else
    if i = B then (if m = 3 then 0 else -1) else
    if i = U then (if m = 3 then -2 else if m = 4 then -1 else 1) else 0
  have gZ : g Z = 0 := by simp [g, Z, U, A, B, C]
  have gU : g U = (if m = 3 then -2 else if m = 4 then -1 else 1) := by simp [g, U, A, B, C]
  have gA : g A = (if m = 3 then 1 else if m = 4 then -1 else -2) := by simp [g, A, C]
  have gB : g B = (if m = 3 then 0 else -1) := by
    have hab : b ≠ a := by decide +kernel
    simp [g, B, A, C, hab]
  have gC : g C = (if m = 3 then 0 else 1) := by simp [g]
  have gD : g D = 0 := by
    have hdc : d ≠ c := by decide +kernel
    simp [g,D,C,A,B,U,hdc]
  have gE : g E = 0 := by
    have hec : e ≠ c := by decide +kernel
    simp [g,E,C,A,B,U,hec]
  have bad := Fintype.linearIndependent_iff.mp hl g
  have hz : ∀ i, g i = 0 := by
    apply bad
    rw [sumI]
    funext τ
    simp only [gZ, gU, gA, gB, gC, gD, gE, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [show schurCharacter Z.2 τ = 1 from cz τ,
      show schurCharacter U.2 τ = symmetricPowerCharacter τ 1 from cu τ,
      show schurCharacter A.2 τ = symmetricPowerCharacter τ 2 from ca τ,
      show schurCharacter B.2 τ = symmetricPowerCharacter τ 1 * symmetricPowerCharacter τ 1 -
        symmetricPowerCharacter τ 2 from cb τ,
      show schurCharacter C.2 τ = symmetricPowerCharacter τ 3 from cc τ]
    interval_cases m
    · have hr := rel3 τ
      rw [hr]
      push_cast
      norm_num <;> ring
    · have hr := rel4 τ
      rw [hr]
      push_cast
      norm_num <;> ring
    · have hr := rel5 τ
      rw [hr]
      push_cast
      norm_num <;> ring
  by_cases hm : m = 3
  · have hh := hz A
    simp [gA, hm] at hh
  · have hh := hz C
    simp [gC, hm] at hh

theorem OMA.solution : OMA.R_mo_66311_R2_H2_R1.H1 := by
  refine ⟨⟨atThree, ?_⟩, ⟨atSix, ?_⟩⟩
  · intro m hm
    by_contra! h
    apply LinearIndependent.ne_zero e hm
    funext τ
    simp [small τ h]
  · intro m hm
    by_contra! h
    exact belowSix h hm

