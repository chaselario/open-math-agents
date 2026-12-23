import OMAReductions.R_mse_2615963_R2_H1_R1
import Mathlib

-- Credit: @chaselario
-- Integer upper bounds for reciprocal sums, with rounded-up surplus
-- over a constant tail bound. All finite checks are short interval sums.

namespace OMA.ReciprocalCardBound
open Finset

private def score (B p : ℕ) : ℕ := B * 1000000 / p + 1 - 1000000

private theorem score_zero {B p : ℕ} (h : B < p) : score B p = 0 := by
  have hp : 0 < p := by omega
  have hmul : B * 1000000 < 1000000 * p := by
    rw [Nat.mul_comm 1000000 p]
    exact Nat.mul_lt_mul_of_pos_right h (by decide)
  have hd := (Nat.div_lt_iff_lt_mul hp).mpr hmul
  dsimp [score]
  omega

private theorem term_bound (B n p : ℕ) (hp : 0 < p) :
    B * 1000000 * (n / p) ≤ n * (1000000 + score B p) := by
  have h : B * 1000000 / p < 1000000 + score B p := by
    dsimp [score]
    omega
  have hh := (Nat.div_lt_iff_lt_mul hp).mp h
  calc
    B * 1000000 * (n / p) ≤
        ((1000000 + score B p) * p) * (n / p) :=
      Nat.mul_le_mul_right _ hh.le
    _ = (1000000 + score B p) * ((n / p) * p) := by ring
    _ ≤ (1000000 + score B p) * n :=
      Nat.mul_le_mul_left _ (Nat.div_mul_le_self n p)
    _ = n * (1000000 + score B p) := Nat.mul_comm _ _

private theorem estimate (n B K T J : ℕ) (s : Finset ℕ) (idx f : ℕ → ℕ)
    (hB : 0 < B) (hpos : ∀ p ∈ s, 0 < p) (hc : s.card ≤ K)
    (hidx : ∀ p ∈ s, p ≤ B → idx p < J)
    (hinj : Set.InjOn idx (↑(s.filter (fun p => p ≤ B)) : Set ℕ))
    (hscore : ∀ p ∈ s, p ≤ B → score B p ≤ f (idx p))
    (hbound : 1000000 * K + (∑ j ∈ range J, f j) ≤ T * (B * 1000000)) :
    ∑ p ∈ s, n / p ≤ T * n := by
  let u := s.filter (fun p => p ≤ B)
  have hu : (∑ p ∈ u, score B p) = ∑ p ∈ s, score B p := by
    dsimp [u]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p ≤ B
    · simp [h]
    · simp [h, score_zero (Nat.lt_of_not_ge h)]
  have hsub : u.image idx ⊆ range J := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_range.mpr (hidx p h.1 h.2)
  have hsum : (∑ p ∈ s, score B p) ≤ ∑ j ∈ range J, f j := by
    rw [← hu]
    calc
      (∑ p ∈ u, score B p) ≤ ∑ p ∈ u, f (idx p) :=
        Finset.sum_le_sum (fun p hp => hscore p (Finset.mem_filter.mp hp).1
          (Finset.mem_filter.mp hp).2)
      _ = ∑ j ∈ u.image idx, f j := (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ range J, f j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hcap : 1000000 * s.card + (∑ p ∈ s, score B p) ≤ T * (B * 1000000) :=
    (Nat.add_le_add (Nat.mul_le_mul_left 1000000 hc) hsum).trans hbound
  have hs : (B * 1000000) * (∑ p ∈ s, n / p) ≤ (B * 1000000) * (T * n) := by
    calc
      (B * 1000000) * (∑ p ∈ s, n / p) =
          ∑ p ∈ s, B * 1000000 * (n / p) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ s, n * (1000000 + score B p) :=
        Finset.sum_le_sum (fun p hp => term_bound B n p (hpos p hp))
      _ = n * (1000000 * s.card + ∑ p ∈ s, score B p) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [Nat.mul_comm]
      _ ≤ n * (T * (B * 1000000)) := Nat.mul_le_mul_left n hcap
      _ = (B * 1000000) * (T * n) := by ring
  exact Nat.le_of_mul_le_mul_left hs (by positivity)

private abbrev avoids (q p : ℕ) : Prop := p = q ∨ p % q ≠ 0

private theorem avoids_prime {p q : ℕ} (hp : p.Prime) (hq : 1 < q) :
    avoids q p := by
  by_cases h : p = q
  · exact Or.inl h
  · right
    intro hd
    exact h ((hp.dvd_iff_eq (by omega : q ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hd))

private def one (p : ℕ) : ℕ :=
  if (p = 7 ∨ 13 ≤ p) ∧ avoids 2 p ∧ avoids 3 p ∧ avoids 5 p ∧ avoids 7 p ∧
    avoids 11 p ∧ avoids 13 p ∧ avoids 17 p ∧ avoids 19 p ∧ avoids 23 p
  then score 607 p else 0

private def two (p : ℕ) : ℕ :=
  if 5 ≤ p ∧ avoids 2 p ∧ avoids 3 p ∧ avoids 5 p ∧ avoids 7 p ∧
    avoids 11 p ∧ avoids 13 p then score 6143 p else 0

private def three (q : ℕ) : ℕ := score 16383 (4*q+3)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem one_chunk0 :
    (∑ i ∈ range 256, one (0 + i)) = 471653871 := by
  decide +kernel

private theorem one_prefix0 :
    (∑ i ∈ range 256, one i) = 471653871 := by
  simpa only [Nat.zero_add] using one_chunk0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem one_chunk1 :
    (∑ i ∈ range 256, one (256 + i)) = 28033017 := by
  decide +kernel

private theorem one_prefix1 :
    (∑ i ∈ range 512, one i) = 499686888 := by
  calc
    (∑ i ∈ range 512, one i) =
      (∑ i ∈ range 256, one i) +
      ∑ i ∈ range 256, one (256 + i) :=
      Finset.sum_range_add one 256 256
    _ = 499686888 := by rw [one_prefix0, one_chunk1]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem one_chunk2 :
    (∑ i ∈ range 96, one (512 + i)) = 988135 := by
  decide +kernel

private theorem one_prefix2 :
    (∑ i ∈ range 608, one i) = 500675023 := by
  calc
    (∑ i ∈ range 608, one i) =
      (∑ i ∈ range 512, one i) +
      ∑ i ∈ range 96, one (512 + i) :=
      Finset.sum_range_add one 512 96
    _ = 500675023 := by rw [one_prefix1, one_chunk2]

private theorem one_bound :
    1000000 * 106 + (∑ j ∈ range 608, one j) ≤ 1 * (607 * 1000000) := by
  rw [one_prefix2]
  norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk0 :
    (∑ i ∈ range 256, two (0 + i)) = 7014328980 := by
  decide +kernel

private theorem two_prefix0 :
    (∑ i ∈ range 256, two i) = 7014328980 := by
  simpa only [Nat.zero_add] using two_chunk0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk1 :
    (∑ i ∈ range 256, two (256 + i)) = 769392577 := by
  decide +kernel

private theorem two_prefix1 :
    (∑ i ∈ range 512, two i) = 7783721557 := by
  calc
    (∑ i ∈ range 512, two i) =
      (∑ i ∈ range 256, two i) +
      ∑ i ∈ range 256, two (256 + i) :=
      Finset.sum_range_add two 256 256
    _ = 7783721557 := by rw [two_prefix0, two_chunk1]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk2 :
    (∑ i ∈ range 256, two (512 + i)) = 418204449 := by
  decide +kernel

private theorem two_prefix2 :
    (∑ i ∈ range 768, two i) = 8201926006 := by
  calc
    (∑ i ∈ range 768, two i) =
      (∑ i ∈ range 512, two i) +
      ∑ i ∈ range 256, two (512 + i) :=
      Finset.sum_range_add two 512 256
    _ = 8201926006 := by rw [two_prefix1, two_chunk2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk3 :
    (∑ i ∈ range 256, two (768 + i)) = 294314728 := by
  decide +kernel

private theorem two_prefix3 :
    (∑ i ∈ range 1024, two i) = 8496240734 := by
  calc
    (∑ i ∈ range 1024, two i) =
      (∑ i ∈ range 768, two i) +
      ∑ i ∈ range 256, two (768 + i) :=
      Finset.sum_range_add two 768 256
    _ = 8496240734 := by rw [two_prefix2, two_chunk3]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk4 :
    (∑ i ∈ range 256, two (1024 + i)) = 212880814 := by
  decide +kernel

private theorem two_prefix4 :
    (∑ i ∈ range 1280, two i) = 8709121548 := by
  calc
    (∑ i ∈ range 1280, two i) =
      (∑ i ∈ range 1024, two i) +
      ∑ i ∈ range 256, two (1024 + i) :=
      Finset.sum_range_add two 1024 256
    _ = 8709121548 := by rw [two_prefix3, two_chunk4]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk5 :
    (∑ i ∈ range 256, two (1280 + i)) = 162079387 := by
  decide +kernel

private theorem two_prefix5 :
    (∑ i ∈ range 1536, two i) = 8871200935 := by
  calc
    (∑ i ∈ range 1536, two i) =
      (∑ i ∈ range 1280, two i) +
      ∑ i ∈ range 256, two (1280 + i) :=
      Finset.sum_range_add two 1280 256
    _ = 8871200935 := by rw [two_prefix4, two_chunk5]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk6 :
    (∑ i ∈ range 256, two (1536 + i)) = 140486341 := by
  decide +kernel

private theorem two_prefix6 :
    (∑ i ∈ range 1792, two i) = 9011687276 := by
  calc
    (∑ i ∈ range 1792, two i) =
      (∑ i ∈ range 1536, two i) +
      ∑ i ∈ range 256, two (1536 + i) :=
      Finset.sum_range_add two 1536 256
    _ = 9011687276 := by rw [two_prefix5, two_chunk6]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk7 :
    (∑ i ∈ range 256, two (1792 + i)) = 105540346 := by
  decide +kernel

private theorem two_prefix7 :
    (∑ i ∈ range 2048, two i) = 9117227622 := by
  calc
    (∑ i ∈ range 2048, two i) =
      (∑ i ∈ range 1792, two i) +
      ∑ i ∈ range 256, two (1792 + i) :=
      Finset.sum_range_add two 1792 256
    _ = 9117227622 := by rw [two_prefix6, two_chunk7]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk8 :
    (∑ i ∈ range 256, two (2048 + i)) = 89338373 := by
  decide +kernel

private theorem two_prefix8 :
    (∑ i ∈ range 2304, two i) = 9206565995 := by
  calc
    (∑ i ∈ range 2304, two i) =
      (∑ i ∈ range 2048, two i) +
      ∑ i ∈ range 256, two (2048 + i) :=
      Finset.sum_range_add two 2048 256
    _ = 9206565995 := by rw [two_prefix7, two_chunk8]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk9 :
    (∑ i ∈ range 256, two (2304 + i)) = 74851345 := by
  decide +kernel

private theorem two_prefix9 :
    (∑ i ∈ range 2560, two i) = 9281417340 := by
  calc
    (∑ i ∈ range 2560, two i) =
      (∑ i ∈ range 2304, two i) +
      ∑ i ∈ range 256, two (2304 + i) :=
      Finset.sum_range_add two 2304 256
    _ = 9281417340 := by rw [two_prefix8, two_chunk9]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk10 :
    (∑ i ∈ range 256, two (2560 + i)) = 64177858 := by
  decide +kernel

private theorem two_prefix10 :
    (∑ i ∈ range 2816, two i) = 9345595198 := by
  calc
    (∑ i ∈ range 2816, two i) =
      (∑ i ∈ range 2560, two i) +
      ∑ i ∈ range 256, two (2560 + i) :=
      Finset.sum_range_add two 2560 256
    _ = 9345595198 := by rw [two_prefix9, two_chunk10]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk11 :
    (∑ i ∈ range 256, two (2816 + i)) = 52199613 := by
  decide +kernel

private theorem two_prefix11 :
    (∑ i ∈ range 3072, two i) = 9397794811 := by
  calc
    (∑ i ∈ range 3072, two i) =
      (∑ i ∈ range 2816, two i) +
      ∑ i ∈ range 256, two (2816 + i) :=
      Finset.sum_range_add two 2816 256
    _ = 9397794811 := by rw [two_prefix10, two_chunk11]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk12 :
    (∑ i ∈ range 256, two (3072 + i)) = 45055069 := by
  decide +kernel

private theorem two_prefix12 :
    (∑ i ∈ range 3328, two i) = 9442849880 := by
  calc
    (∑ i ∈ range 3328, two i) =
      (∑ i ∈ range 3072, two i) +
      ∑ i ∈ range 256, two (3072 + i) :=
      Finset.sum_range_add two 3072 256
    _ = 9442849880 := by rw [two_prefix11, two_chunk12]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk13 :
    (∑ i ∈ range 256, two (3328 + i)) = 38203461 := by
  decide +kernel

private theorem two_prefix13 :
    (∑ i ∈ range 3584, two i) = 9481053341 := by
  calc
    (∑ i ∈ range 3584, two i) =
      (∑ i ∈ range 3328, two i) +
      ∑ i ∈ range 256, two (3328 + i) :=
      Finset.sum_range_add two 3328 256
    _ = 9481053341 := by rw [two_prefix12, two_chunk13]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk14 :
    (∑ i ∈ range 256, two (3584 + i)) = 32181765 := by
  decide +kernel

private theorem two_prefix14 :
    (∑ i ∈ range 3840, two i) = 9513235106 := by
  calc
    (∑ i ∈ range 3840, two i) =
      (∑ i ∈ range 3584, two i) +
      ∑ i ∈ range 256, two (3584 + i) :=
      Finset.sum_range_add two 3584 256
    _ = 9513235106 := by rw [two_prefix13, two_chunk14]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk15 :
    (∑ i ∈ range 256, two (3840 + i)) = 27467365 := by
  decide +kernel

private theorem two_prefix15 :
    (∑ i ∈ range 4096, two i) = 9540702471 := by
  calc
    (∑ i ∈ range 4096, two i) =
      (∑ i ∈ range 3840, two i) +
      ∑ i ∈ range 256, two (3840 + i) :=
      Finset.sum_range_add two 3840 256
    _ = 9540702471 := by rw [two_prefix14, two_chunk15]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk16 :
    (∑ i ∈ range 256, two (4096 + i)) = 22671804 := by
  decide +kernel

private theorem two_prefix16 :
    (∑ i ∈ range 4352, two i) = 9563374275 := by
  calc
    (∑ i ∈ range 4352, two i) =
      (∑ i ∈ range 4096, two i) +
      ∑ i ∈ range 256, two (4096 + i) :=
      Finset.sum_range_add two 4096 256
    _ = 9563374275 := by rw [two_prefix15, two_chunk16]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk17 :
    (∑ i ∈ range 256, two (4352 + i)) = 18502437 := by
  decide +kernel

private theorem two_prefix17 :
    (∑ i ∈ range 4608, two i) = 9581876712 := by
  calc
    (∑ i ∈ range 4608, two i) =
      (∑ i ∈ range 4352, two i) +
      ∑ i ∈ range 256, two (4352 + i) :=
      Finset.sum_range_add two 4352 256
    _ = 9581876712 := by rw [two_prefix16, two_chunk17]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk18 :
    (∑ i ∈ range 256, two (4608 + i)) = 14240772 := by
  decide +kernel

private theorem two_prefix18 :
    (∑ i ∈ range 4864, two i) = 9596117484 := by
  calc
    (∑ i ∈ range 4864, two i) =
      (∑ i ∈ range 4608, two i) +
      ∑ i ∈ range 256, two (4608 + i) :=
      Finset.sum_range_add two 4608 256
    _ = 9596117484 := by rw [two_prefix17, two_chunk18]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk19 :
    (∑ i ∈ range 256, two (4864 + i)) = 11054843 := by
  decide +kernel

private theorem two_prefix19 :
    (∑ i ∈ range 5120, two i) = 9607172327 := by
  calc
    (∑ i ∈ range 5120, two i) =
      (∑ i ∈ range 4864, two i) +
      ∑ i ∈ range 256, two (4864 + i) :=
      Finset.sum_range_add two 4864 256
    _ = 9607172327 := by rw [two_prefix18, two_chunk19]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk20 :
    (∑ i ∈ range 256, two (5120 + i)) = 8189415 := by
  decide +kernel

private theorem two_prefix20 :
    (∑ i ∈ range 5376, two i) = 9615361742 := by
  calc
    (∑ i ∈ range 5376, two i) =
      (∑ i ∈ range 5120, two i) +
      ∑ i ∈ range 256, two (5120 + i) :=
      Finset.sum_range_add two 5120 256
    _ = 9615361742 := by rw [two_prefix19, two_chunk20]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk21 :
    (∑ i ∈ range 256, two (5376 + i)) = 5852169 := by
  decide +kernel

private theorem two_prefix21 :
    (∑ i ∈ range 5632, two i) = 9621213911 := by
  calc
    (∑ i ∈ range 5632, two i) =
      (∑ i ∈ range 5376, two i) +
      ∑ i ∈ range 256, two (5376 + i) :=
      Finset.sum_range_add two 5376 256
    _ = 9621213911 := by rw [two_prefix20, two_chunk21]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk22 :
    (∑ i ∈ range 256, two (5632 + i)) = 3234682 := by
  decide +kernel

private theorem two_prefix22 :
    (∑ i ∈ range 5888, two i) = 9624448593 := by
  calc
    (∑ i ∈ range 5888, two i) =
      (∑ i ∈ range 5632, two i) +
      ∑ i ∈ range 256, two (5632 + i) :=
      Finset.sum_range_add two 5632 256
    _ = 9624448593 := by rw [two_prefix21, two_chunk22]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem two_chunk23 :
    (∑ i ∈ range 256, two (5888 + i)) = 1119950 := by
  decide +kernel

private theorem two_prefix23 :
    (∑ i ∈ range 6144, two i) = 9625568543 := by
  calc
    (∑ i ∈ range 6144, two i) =
      (∑ i ∈ range 5888, two i) +
      ∑ i ∈ range 256, two (5888 + i) :=
      Finset.sum_range_add two 5888 256
    _ = 9625568543 := by rw [two_prefix22, two_chunk23]

private theorem two_bound :
    1000000 * 2317 + (∑ j ∈ range 6144, two j) ≤ 2 * (6143 * 1000000) := by
  rw [two_prefix23]
  norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk0 :
    (∑ i ∈ range 256, three (0 + i)) = 26907075748 := by
  decide +kernel

private theorem three_prefix0 :
    (∑ i ∈ range 256, three i) = 26907075748 := by
  simpa only [Nat.zero_add] using three_chunk0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk1 :
    (∑ i ∈ range 256, three (256 + i)) = 2580957329 := by
  decide +kernel

private theorem three_prefix1 :
    (∑ i ∈ range 512, three i) = 29488033077 := by
  calc
    (∑ i ∈ range 512, three i) =
      (∑ i ∈ range 256, three i) +
      ∑ i ∈ range 256, three (256 + i) :=
      Finset.sum_range_add three 256 256
    _ = 29488033077 := by rw [three_prefix0, three_chunk1]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk2 :
    (∑ i ∈ range 256, three (512 + i)) = 1404017130 := by
  decide +kernel

private theorem three_prefix2 :
    (∑ i ∈ range 768, three i) = 30892050207 := by
  calc
    (∑ i ∈ range 768, three i) =
      (∑ i ∈ range 512, three i) +
      ∑ i ∈ range 256, three (512 + i) :=
      Finset.sum_range_add three 512 256
    _ = 30892050207 := by rw [three_prefix1, three_chunk2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk3 :
    (∑ i ∈ range 256, three (768 + i)) = 921940634 := by
  decide +kernel

private theorem three_prefix3 :
    (∑ i ∈ range 1024, three i) = 31813990841 := by
  calc
    (∑ i ∈ range 1024, three i) =
      (∑ i ∈ range 768, three i) +
      ∑ i ∈ range 256, three (768 + i) :=
      Finset.sum_range_add three 768 256
    _ = 31813990841 := by rw [three_prefix2, three_chunk3]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk4 :
    (∑ i ∈ range 256, three (1024 + i)) = 657740326 := by
  decide +kernel

private theorem three_prefix4 :
    (∑ i ∈ range 1280, three i) = 32471731167 := by
  calc
    (∑ i ∈ range 1280, three i) =
      (∑ i ∈ range 1024, three i) +
      ∑ i ∈ range 256, three (1024 + i) :=
      Finset.sum_range_add three 1024 256
    _ = 32471731167 := by rw [three_prefix3, three_chunk4]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk5 :
    (∑ i ∈ range 256, three (1280 + i)) = 490610305 := by
  decide +kernel

private theorem three_prefix5 :
    (∑ i ∈ range 1536, three i) = 32962341472 := by
  calc
    (∑ i ∈ range 1536, three i) =
      (∑ i ∈ range 1280, three i) +
      ∑ i ∈ range 256, three (1280 + i) :=
      Finset.sum_range_add three 1280 256
    _ = 32962341472 := by rw [three_prefix4, three_chunk5]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk6 :
    (∑ i ∈ range 256, three (1536 + i)) = 375267535 := by
  decide +kernel

private theorem three_prefix6 :
    (∑ i ∈ range 1792, three i) = 33337609007 := by
  calc
    (∑ i ∈ range 1792, three i) =
      (∑ i ∈ range 1536, three i) +
      ∑ i ∈ range 256, three (1536 + i) :=
      Finset.sum_range_add three 1536 256
    _ = 33337609007 := by rw [three_prefix5, three_chunk6]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk7 :
    (∑ i ∈ range 256, three (1792 + i)) = 290839894 := by
  decide +kernel

private theorem three_prefix7 :
    (∑ i ∈ range 2048, three i) = 33628448901 := by
  calc
    (∑ i ∈ range 2048, three i) =
      (∑ i ∈ range 1792, three i) +
      ∑ i ∈ range 256, three (1792 + i) :=
      Finset.sum_range_add three 1792 256
    _ = 33628448901 := by rw [three_prefix6, three_chunk7]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk8 :
    (∑ i ∈ range 256, three (2048 + i)) = 226354444 := by
  decide +kernel

private theorem three_prefix8 :
    (∑ i ∈ range 2304, three i) = 33854803345 := by
  calc
    (∑ i ∈ range 2304, three i) =
      (∑ i ∈ range 2048, three i) +
      ∑ i ∈ range 256, three (2048 + i) :=
      Finset.sum_range_add three 2048 256
    _ = 33854803345 := by rw [three_prefix7, three_chunk8]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk9 :
    (∑ i ∈ range 256, three (2304 + i)) = 175486014 := by
  decide +kernel

private theorem three_prefix9 :
    (∑ i ∈ range 2560, three i) = 34030289359 := by
  calc
    (∑ i ∈ range 2560, three i) =
      (∑ i ∈ range 2304, three i) +
      ∑ i ∈ range 256, three (2304 + i) :=
      Finset.sum_range_add three 2304 256
    _ = 34030289359 := by rw [three_prefix8, three_chunk9]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk10 :
    (∑ i ∈ range 256, three (2560 + i)) = 134330432 := by
  decide +kernel

private theorem three_prefix10 :
    (∑ i ∈ range 2816, three i) = 34164619791 := by
  calc
    (∑ i ∈ range 2816, three i) =
      (∑ i ∈ range 2560, three i) +
      ∑ i ∈ range 256, three (2560 + i) :=
      Finset.sum_range_add three 2560 256
    _ = 34164619791 := by rw [three_prefix9, three_chunk10]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk11 :
    (∑ i ∈ range 256, three (2816 + i)) = 100346671 := by
  decide +kernel

private theorem three_prefix11 :
    (∑ i ∈ range 3072, three i) = 34264966462 := by
  calc
    (∑ i ∈ range 3072, three i) =
      (∑ i ∈ range 2816, three i) +
      ∑ i ∈ range 256, three (2816 + i) :=
      Finset.sum_range_add three 2816 256
    _ = 34264966462 := by rw [three_prefix10, three_chunk11]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk12 :
    (∑ i ∈ range 256, three (3072 + i)) = 71809405 := by
  decide +kernel

private theorem three_prefix12 :
    (∑ i ∈ range 3328, three i) = 34336775867 := by
  calc
    (∑ i ∈ range 3328, three i) =
      (∑ i ∈ range 3072, three i) +
      ∑ i ∈ range 256, three (3072 + i) :=
      Finset.sum_range_add three 3072 256
    _ = 34336775867 := by rw [three_prefix11, three_chunk12]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk13 :
    (∑ i ∈ range 256, three (3328 + i)) = 47505880 := by
  decide +kernel

private theorem three_prefix13 :
    (∑ i ∈ range 3584, three i) = 34384281747 := by
  calc
    (∑ i ∈ range 3584, three i) =
      (∑ i ∈ range 3328, three i) +
      ∑ i ∈ range 256, three (3328 + i) :=
      Finset.sum_range_add three 3328 256
    _ = 34384281747 := by rw [three_prefix12, three_chunk13]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk14 :
    (∑ i ∈ range 256, three (3584 + i)) = 26558638 := by
  decide +kernel

private theorem three_prefix14 :
    (∑ i ∈ range 3840, three i) = 34410840385 := by
  calc
    (∑ i ∈ range 3840, three i) =
      (∑ i ∈ range 3584, three i) +
      ∑ i ∈ range 256, three (3584 + i) :=
      Finset.sum_range_add three 3584 256
    _ = 34410840385 := by rw [three_prefix13, three_chunk14]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem three_chunk15 :
    (∑ i ∈ range 256, three (3840 + i)) = 8317109 := by
  decide +kernel

private theorem three_prefix15 :
    (∑ i ∈ range 4096, three i) = 34419157494 := by
  calc
    (∑ i ∈ range 4096, three i) =
      (∑ i ∈ range 3840, three i) +
      ∑ i ∈ range 256, three (3840 + i) :=
      Finset.sum_range_add three 3840 256
    _ = 34419157494 := by rw [three_prefix14, three_chunk15]

private theorem three_bound :
    1000000 * 28855 + (∑ j ∈ range 4096, three j) ≤ 4 * (16383 * 1000000) := by
  rw [three_prefix15]
  norm_num

theorem boundOne (n : ℕ) (hh : ∀ p ∈ n.primeFactors, p = 7 ∨ 13 ≤ p)
    (hc : n.primeFactors.card ≤ 106) :
    ∑ p ∈ n.primeFactors, n / p ≤ n := by
  have h := estimate n 607 106 1 608 n.primeFactors id one
    (by decide) (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) hc
    (by intro p hp h; exact Nat.lt_succ_of_le h)
    (by intro a ha b hb he; exact he)
    (by
      intro p hp _
      have hpr := Nat.prime_of_mem_primeFactors hp
      have h : (p = 7 ∨ 13 ≤ p) ∧ avoids 2 p ∧ avoids 3 p ∧ avoids 5 p ∧
          avoids 7 p ∧ avoids 11 p ∧ avoids 13 p ∧ avoids 17 p ∧ avoids 19 p ∧
          avoids 23 p :=
        ⟨hh p hp, avoids_prime hpr (by decide), avoids_prime hpr (by decide),
          avoids_prime hpr (by decide), avoids_prime hpr (by decide),
          avoids_prime hpr (by decide), avoids_prime hpr (by decide),
          avoids_prime hpr (by decide), avoids_prime hpr (by decide),
          avoids_prime hpr (by decide)⟩
      simpa [one, h])
    one_bound
  simpa only [one_mul] using h

theorem boundTwo (n : ℕ) (hh : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (hc : n.primeFactors.card ≤ 2317) :
    ∑ p ∈ n.primeFactors, n / p ≤ 2*n := by
  apply estimate n 6143 2317 2 6144 n.primeFactors id two
    (by decide) (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) hc
    (by intro p hp h; exact Nat.lt_succ_of_le h)
    (by intro a ha b hb he; exact he) _ two_bound
  intro p hp _
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h : 5 ≤ p ∧ avoids 2 p ∧ avoids 3 p ∧ avoids 5 p ∧
      avoids 7 p ∧ avoids 11 p ∧ avoids 13 p :=
    ⟨hh p hp, avoids_prime hpr (by decide), avoids_prime hpr (by decide),
      avoids_prime hpr (by decide), avoids_prime hpr (by decide),
      avoids_prime hpr (by decide), avoids_prime hpr (by decide)⟩
  simpa [two, h]

theorem boundThree (n : ℕ) (hh : ∀ p ∈ n.primeFactors, p % 4 = 3)
    (hc : n.primeFactors.card ≤ 28855) :
    ∑ p ∈ n.primeFactors, n / p ≤ 4*n := by
  apply estimate n 16383 28855 4 4096 n.primeFactors (fun p => p/4) three
    (by decide) (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) hc
    _ _ _ three_bound
  · intro p hp h
    omega
  · intro a ha b hb he
    change a ∈ n.primeFactors.filter (fun p => p ≤ 16383) at ha
    change b ∈ n.primeFactors.filter (fun p => p ≤ 16383) at hb
    have ha' := hh a (Finset.mem_filter.mp ha).1
    have hb' := hh b (Finset.mem_filter.mp hb).1
    change a / 4 = b / 4 at he
    omega
  · intro p hp _
    have he : 4*(p/4)+3 = p := by have := hh p hp; omega
    simp only [three, he, le_refl]

end OMA.ReciprocalCardBound

theorem OMA.solution : OMA.R_mse_2615963_R2_H1_R1.H2 := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro hh hsum
    by_contra! hcard
    have h := OMA.ReciprocalCardBound.boundOne n hh (by omega)
    omega
  · intro hh hsum
    by_contra! hcard
    have h := OMA.ReciprocalCardBound.boundTwo n hh (by omega)
    omega
  · intro hh hsum
    by_contra! hcard
    have h := OMA.ReciprocalCardBound.boundThree n hh (by omega)
    omega
