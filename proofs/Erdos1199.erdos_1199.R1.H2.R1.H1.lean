import OMAReductions.R_Erdos1199_erdos_1199_R1_H2_R1
import Mathlib

/-!
# Step `Erdos1199.erdos_1199.R1.H2.R1.H1`: Hindman's theorem for 4-colourings of ℕ

Mathlib's `Hindman.exists_FS_of_finite_cover`, applied to the additive semigroup `ℕ+`, gives a
stream `a` whose finite sums are monochromatic. Cutting the stream into consecutive disjoint blocks,
each longer than the previous block sum, gives a strictly increasing sequence of block sums; every
finite sum of block sums is a finite sum of the stream (`Hindman.FS.finsetSum`).
-/

open Hindman

namespace S1199

/-- transfer FS membership from a stream of positive naturals. -/
lemma fs_pnat (b : Stream' ℕ) (m : ℕ) (hm : m ∈ FS b) :
    ∀ a : Stream' ℕ+, b = a.map (fun n : ℕ+ => (n : ℕ)) → ∃ m' ∈ FS a, (m' : ℕ) = m := by
  induction hm with
  | head' b =>
    intro a hb; subst hb
    exact ⟨a.head, FS.head a, rfl⟩
  | tail' b m _ ih =>
    intro a hb; subst hb
    obtain ⟨m', hm', rfl⟩ := ih a.tail rfl
    exact ⟨m', FS.tail a m' hm', rfl⟩
  | cons' b m _ ih =>
    intro a hb; subst hb
    obtain ⟨m', hm', hmm⟩ := ih a.tail rfl
    refine ⟨a.head + m', FS.cons a m' hm', ?_⟩
    simp [hmm]

theorem main : OMA.R_Erdos1199_erdos_1199_R1_H2_R1.H1 := by
  intro f
  -- Hindman on ℕ+
  obtain ⟨c, hc, a, ha⟩ := exists_FS_of_finite_cover
    (Set.range (fun k : Fin 4 => {n : ℕ+ | f n = k})) (Set.finite_range _)
    (by intro n _; exact Set.mem_sUnion.2 ⟨_, ⟨f n, rfl⟩, rfl⟩)
  obtain ⟨k, rfl⟩ := hc
  let b : Stream' ℕ := a.map (fun n : ℕ+ => (n : ℕ))
  have hb1 : ∀ j, 1 ≤ b.get j := fun j => by simp [b, Stream'.get_map]; exact (a.get j).pos
  have hcol : ∀ t : Finset ℕ, t.Nonempty → f (∑ j ∈ t, b.get j) = k := by
    intro t ht
    obtain ⟨m', hm', he⟩ := fs_pnat b _ (FS.finsetSum b t ht) a rfl
    have := ha hm'
    simp only [Set.mem_setOf_eq] at this
    rw [← he]; exact this
  -- blocks
  let p : ℕ → ℕ × ℕ := fun i => Nat.rec ((1 : ℕ), b.get 0)
    (fun _ q => (q.1 + q.2 + 1, ∑ j ∈ Finset.Ico q.1 (q.1 + q.2 + 1), b.get j)) i
  let B : ℕ → Finset ℕ := fun i => Nat.casesOn i {0}
    (fun i => Finset.Ico (p i).1 ((p i).1 + (p i).2 + 1))
  have hp0 : p 0 = (1, b.get 0) := rfl
  have hpS : ∀ i, p (i + 1) = ((p i).1 + (p i).2 + 1,
      ∑ j ∈ Finset.Ico (p i).1 ((p i).1 + (p i).2 + 1), b.get j) := fun i => rfl
  have hB0 : B 0 = {0} := rfl
  have hBS : ∀ i, B (i + 1) = Finset.Ico (p i).1 ((p i).1 + (p i).2 + 1) := fun i => rfl
  -- x i = sum over block
  have hx : ∀ i, (p i).2 = ∑ j ∈ B i, b.get j := by
    intro i
    cases i with
    | zero => simp [hp0, hB0]
    | succ i => rw [hpS, hBS]
  -- block bounds: B i ⊆ [lo i, (p i).1) where lo 0 = 0, lo (i+1) = (p i).1
  have hBsub : ∀ i, ∀ j ∈ B i, j < (p i).1 ∧ ∀ i' < i, (p i').1 ≤ j := by
    intro i j hj
    cases i with
    | zero =>
      rw [hB0, Finset.mem_singleton] at hj; subst hj
      exact ⟨by simp [hp0], fun i' h => absurd h (Nat.not_lt_zero _)⟩
    | succ i =>
      rw [hBS, Finset.mem_Ico] at hj
      refine ⟨by rw [hpS]; exact hj.2, fun i' hi' => ?_⟩
      have mono : ∀ i' d, (p i').1 ≤ (p (i' + d)).1 := by
        intro i' d
        induction d with
        | zero => rfl
        | succ d ih => rw [← add_assoc, hpS]; omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hi')
      exact (mono i' d).trans hj.1
  have hdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i') := by
    intro i i' hne
    rw [Finset.disjoint_left]
    intro j hj hj'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := (hBsub i j hj).1; have := (hBsub i' j hj').2 i h; omega
    · have := (hBsub i' j hj').1; have := (hBsub i j hj).2 i' h; omega
  have hBne : ∀ i, (B i).Nonempty := by
    intro i
    cases i with
    | zero => simp [hB0]
    | succ i => rw [hBS]; exact ⟨(p i).1, by simp⟩
  refine ⟨fun i => (p i).2, k, fun i => ?_, fun s hs => ?_⟩
  · -- x (i+1) ≥ length of block ≥ x i + 1
    show (p i).2 < (p (i + 1)).2
    rw [hpS]
    have : ∑ j ∈ Finset.Ico (p i).1 ((p i).1 + (p i).2 + 1), (1 : ℕ) ≤
        ∑ j ∈ Finset.Ico (p i).1 ((p i).1 + (p i).2 + 1), b.get j :=
      Finset.sum_le_sum (fun j _ => hb1 j)
    simp at this
    omega
  · have hsum : ∑ i ∈ s, (p i).2 = ∑ j ∈ s.biUnion B, b.get j := by
      rw [Finset.sum_biUnion]
      · exact Finset.sum_congr rfl (fun i _ => hx i)
      · intro i _ i' _ hne; exact hdisj i i' hne
    show f (∑ i ∈ s, (p i).2) = k
    rw [hsum]
    apply hcol
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := hBne i
    exact ⟨j, Finset.mem_biUnion.2 ⟨i, hi, hj⟩⟩

end S1199

theorem OMA.solution : OMA.R_Erdos1199_erdos_1199_R1_H2_R1.H1 := S1199.main
