import OMAStatements.S_oeis_a091689

/-!
# Reduction oeis-a091689.R1: prove p = 2 and p = 3 inline; split primes p ≥ 5 mod 4

Explicit enumeration of `Nat.Partition 2` (`{2}, {1, 1}`, cardinality 2) and `Nat.Partition 3`
(`{3}, {2, 1}, {1, 1, 1}`, cardinality 3) proves the conjecture for `p = 2` and `p = 3` inline
in `main`. What remains splits primes `p ≥ 5` by residue modulo 4:

* `H1`: primes `p ≥ 5` with `p ≡ 1 (mod 4)`;
* `H2`: primes `p ≥ 5` with `p ≡ 3 (mod 4)`.
-/

namespace OMA.R_oeis_a091689_R1

open OMA.S_oeis_a091689

/-- Every prime p ≥ 5 with p ≡ 1 (mod 4) divides some partition number p(n). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p % 4 = 1 → ∃ n : ℕ, p ∣ Fintype.card (Nat.Partition n)

/-- Every prime p ≥ 5 with p ≡ 3 (mod 4) divides some partition number p(n). -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p % 4 = 3 → ∃ n : ℕ, p ∣ Fintype.card (Nat.Partition n)

theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  let p1 : Nat.Partition 2 := ⟨{2}, by decide, by decide⟩
  let p2 : Nat.Partition 2 := ⟨{1, 1}, by decide, by decide⟩
  have hne : p1 ≠ p2 := by
    intro h
    have := congrArg Nat.Partition.parts h
    exact absurd this (by decide)
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {p1, p2} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases q with ⟨parts, hpos, hsum⟩
    induction parts using Multiset.induction_on with
    | empty => simp at hsum
    | @cons a s _ =>
      have ha1 : 1 ≤ a := (hpos (Multiset.mem_cons_self a s))
      simp only [Multiset.sum_cons] at hsum
      by_cases ha2 : a = 2
      · subst ha2
        have hs0 : s.sum = 0 := by omega
        have hs_empty : s = 0 := by
          by_contra hne0
          obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne0
          have hb1 : 1 ≤ b := (hpos (Multiset.mem_cons_of_mem hb))
          have hble : b ≤ s.sum := Multiset.le_sum_of_mem hb
          omega
        subst hs_empty
        exact Or.inl rfl
      · have ha1' : a = 1 := by omega
        subst ha1'
        have hs1 : s.sum = 1 := by omega
        induction s using Multiset.induction_on with
        | empty => simp at hs1
        | @cons b t _ =>
          have hb1 : 1 ≤ b := (hpos (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b t)))
          simp only [Multiset.sum_cons] at hs1
          have hb_eq : b = 1 := by omega
          subst hb_eq
          have ht0 : t.sum = 0 := by omega
          have ht_empty : t = 0 := by
            by_contra hne0
            obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne0
            have hc1 : 1 ≤ c := (hpos (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc)))
            have hcle : c ≤ t.sum := Multiset.le_sum_of_mem hc
            omega
          subst ht_empty
          exact Or.inr rfl
  rw [Fintype.card, huniv, Finset.card_pair hne]

theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  let p1 : Nat.Partition 3 := ⟨{3}, by decide, by decide⟩
  let p2 : Nat.Partition 3 := ⟨{2, 1}, by decide, by decide⟩
  let p3 : Nat.Partition 3 := ⟨{1, 1, 1}, by decide, by decide⟩
  have h12 : p1 ≠ p2 := fun h => absurd (congrArg Nat.Partition.parts h) (by decide)
  have h13 : p1 ≠ p3 := fun h => absurd (congrArg Nat.Partition.parts h) (by decide)
  have h23 : p2 ≠ p3 := fun h => absurd (congrArg Nat.Partition.parts h) (by decide)
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) = {p1, p2, p3} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases q with ⟨parts, hpos, hsum⟩
    have mem_pos : ∀ x ∈ parts, 1 ≤ x := fun x hx => (hpos hx)
    have empty_of_sum_zero : ∀ t : Multiset ℕ, (∀ x ∈ t, 1 ≤ x) → t.sum = 0 → t = 0 := by
      intro t ht h0
      by_contra hne0
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne0
      have := ht x hx
      have := Multiset.le_sum_of_mem hx
      omega
    induction parts using Multiset.induction_on with
    | empty => simp at hsum
    | @cons a s _ =>
      have ha : 1 ≤ a := mem_pos a (Multiset.mem_cons_self a s)
      simp only [Multiset.sum_cons] at hsum
      have ha_cases : a = 3 ∨ a = 2 ∨ a = 1 := by omega
      rcases ha_cases with rfl | rfl | rfl
      · have hs : s = 0 := empty_of_sum_zero s (fun x hx => mem_pos x (Multiset.mem_cons_of_mem hx)) (by omega)
        subst hs; exact Or.inl rfl
      · induction s using Multiset.induction_on with
        | empty => simp at hsum
        | @cons b t _ =>
          have hb : 1 ≤ b := mem_pos b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b t))
          simp only [Multiset.sum_cons] at hsum
          have hb1 : b = 1 := by omega
          subst hb1
          have ht : t = 0 := empty_of_sum_zero t
            (fun x hx => mem_pos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))) (by omega)
          subst ht; exact Or.inr (Or.inl rfl)
      · induction s using Multiset.induction_on with
        | empty => simp at hsum
        | @cons b t _ =>
          have hb : 1 ≤ b := mem_pos b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b t))
          simp only [Multiset.sum_cons] at hsum
          have hb_cases : b = 2 ∨ b = 1 := by omega
          rcases hb_cases with rfl | rfl
          · have ht : t = 0 := empty_of_sum_zero t
              (fun x hx => mem_pos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))) (by omega)
            subst ht
            right; left
            apply Nat.Partition.ext
            show ({1, 2} : Multiset ℕ) = {2, 1}
            exact Multiset.pair_comm 1 2
          · induction t using Multiset.induction_on with
            | empty => simp at hsum
            | @cons c u _ =>
              have hc : 1 ≤ c := mem_pos c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self c u)))
              simp only [Multiset.sum_cons] at hsum
              have hc1 : c = 1 := by omega
              subst hc1
              have hu : u = 0 := empty_of_sum_zero u
                (fun x hx => mem_pos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))) (by omega)
              subst hu; exact Or.inr (Or.inr rfl)
  rw [Fintype.card, huniv, Finset.card_insert_of_notMem, Finset.card_pair h23]
  simp [h12, h13]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091689.main := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨2, by rw [card_partition_two]⟩
  · by_cases hp3 : p = 3
    · subst hp3; exact ⟨3, by rw [card_partition_three]⟩
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h41 | h43
      · exact h1 p hp hp5 h41
      · exact h2 p hp hp5 h43

end OMA.R_oeis_a091689_R1
