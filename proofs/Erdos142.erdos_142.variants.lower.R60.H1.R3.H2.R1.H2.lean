import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1

-- Credit: @chaselario
-- Use a shear of slope k−1. A forbidden corner upstairs projects to
-- k−1 consecutive terms; the foot on the lower row supplies the last.
open Finset

private lemma progression_contradiction {k d a : ℕ} {B : Finset ℕ}
    (hk : 1 < k) (hd : 0 < d) (hf : (B : Set ℕ).IsAPOfLengthFree k)
    (h : ∀ i < k, a + i * d ∈ B) : False := by
  let f (i : ℕ) := a + i * d
  let S := (range k).image f
  have hinj : Function.Injective f := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have hsub : (S : Set ℕ) ⊆ B := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact h i (mem_range.mp hi)
  have hp : (S : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
      unfold S
      rw [card_image_of_injective _ hinj, card_range]
    · ext x
      simp [S, f]
  have := hf _ hsub hp
  exact (not_le_of_gt hk) (by exact_mod_cast this)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1.H2 := by
  intro k N hk B hB hfree
  let shear (p : ℕ × ℕ) := (p.2 + (k-1) * p.1, p.1)
  let G := (Icc 1 N ×ˢ B).image shear
  have hinj : Function.Injective shear := by
    rintro ⟨y,b⟩ ⟨z,c⟩ he
    obtain ⟨h, rfl⟩ := Prod.mk.inj he
    exact Prod.ext rfl (Nat.add_right_cancel h)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨y,b⟩, hym, rfl⟩ := mem_image.mp hp
    obtain ⟨hy, hb⟩ := mem_product.mp hym
    obtain ⟨hb1, hbN⟩ := mem_Icc.mp (hB hb)
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hy⟩
    · exact hb1.trans (Nat.le_add_right _ _)
    · calc
        b + (k - 1) * y ≤ N + (k - 1) * N :=
          Nat.add_le_add hbN (Nat.mul_le_mul_left _ (mem_Icc.mp hy).2)
        _ = k * N := by
          rw [Nat.sub_mul, one_mul]
          have := Nat.le_mul_of_pos_left N (by omega : 0 < k)
          omega
  · unfold G
    rw [card_image_of_injective _ hinj, card_product, Nat.card_Icc]
    simp
  · have project {x y : ℕ} (h : (x, y) ∈ G) : ∃ b ∈ B, x = b + (k-1) * y := by
      obtain ⟨⟨z,b⟩, hz, he⟩ := mem_image.mp h
      change (b + (k-1) * z, z) = (x, y) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨b, (mem_product.mp hz).2, rfl⟩
    intro x y d hd hxy harm
    obtain ⟨b, hb, hx⟩ := project hxy
    obtain ⟨a, _, hstart⟩ := project (harm 0 (by omega))
    simp only [zero_mul, add_zero] at hstart
    apply progression_contradiction (by omega : 1 < k) hd hfree (a := a)
    intro i hi
    by_cases last : i = k - 1
    · rw [last, show a + (k - 1) * d = b by rw [mul_add] at hstart; omega]
      exact hb
    · obtain ⟨c, hc, hupper⟩ := project (harm i (by omega))
      rw [show a + i * d = c by omega]
      exact hc
