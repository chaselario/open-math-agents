import OMAReductions.R_mse_4815847_R2

/-!
# Reflection and steep-cut reduction for negative-product directions (a * b < 0)

For a line a * r + b * k + c = 0 with a * b < 0 and a + b ≠ 0:
1. Simultaneous sign reversal normalizes to 0 < a and b < 0.
2. Reflection across the central axis of Pascal's triangle, (r, k) ↦ (r, r - k),
   preserves entries N and C(r, k), and maps side a b c (r, r - k) to
   side (a + b) (-b) c (r, k).
3. When 0 < a + b, both reflected coefficients a + b and -b are positive.
   In the steep range ((N : ℝ) - 5) * (-b) ≤ 2 * (a + b), the steep-cut argument
   (reproduced with attribution from @noaholland's proof of mse-4815847.R2.H1.R1.H1)
   rules out every balanced cut unconditionally. What remains in 0 < a + b is H1.
4. When a + b < 0, combining reflection with sign reversal maps (a, b, c) to
   (-a - b, b, -c), which swaps 2 * a + b > 0 into 2 * (-a - b) + b < 0.
   This halves the remaining negative-sum cone to 2 * a + b ≤ 0 (H2).
-/

namespace OMA.R_mse_4815847_R2_H2_R1

open Finset OMA.S_mse_4815847

private def S (n q : ℕ) : ℕ := ∑ k ∈ Ico 1 (q + 1), n.choose k

private theorem S_zero (n : ℕ) : S n 0 = 0 := by simp [S]

private theorem S_succ (n q : ℕ) : S n (q + 1) = S n q + n.choose (q + 1) := by
  unfold S
  rw [Finset.sum_Ico_succ_top (by omega)]

private theorem S_ge (n i : ℕ) : n ≤ S n (i + 1) := by
  induction i with
  | zero => rw [S_succ, S_zero]; simp
  | succ i ih => rw [S_succ]; omega

private theorem rowN (n q : ℕ) :
    ∑ k ∈ Ico 1 (q + 1), (n + 1).choose k + n.choose q = 2 * S n q + 1 := by
  induction q with
  | zero => simp [S]
  | succ q ih =>
    rw [Finset.sum_Ico_succ_top (by omega), S_succ, Nat.choose_succ_succ' n q]
    omega

private theorem tail (n q : ℕ) (hq : q ≤ n) : ∑ k ∈ Ico (n - q) n, n.choose k = S n q := by
  induction q with
  | zero => simp [S]
  | succ q ih =>
    have e : n - (q + 1) + 1 = n - q := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : n - (q + 1) < n), e, ih (by omega), S_succ,
      Nat.choose_symm hq]
    omega

private theorem geo (n i : ℕ) (h : 3 * (i + 1) ≤ n + 1) : S n i + 1 ≤ n.choose (i + 1) := by
  induction i with
  | zero =>
    simp only [S_zero, zero_add, Nat.choose_one_right]
    omega
  | succ i ih =>
    have ih' := ih (by omega)
    have key := Nat.choose_succ_right_eq n (i + 1)
    have h2 : n.choose (i + 1) * (2 * (i + 1 + 1)) ≤ n.choose (i + 1) * (n - (i + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (2 * n.choose (i + 1)) * (i + 1 + 1) ≤ n.choose (i + 1 + 1) * (i + 1 + 1) := by
      rw [key]
      calc (2 * n.choose (i + 1)) * (i + 1 + 1) = n.choose (i + 1) * (2 * (i + 1 + 1)) := by ring
        _ ≤ n.choose (i + 1) * (n - (i + 1)) := h2
    have h4 : 2 * n.choose (i + 1) ≤ n.choose (i + 1 + 1) :=
      Nat.le_of_mul_le_mul_right h3 (by omega)
    rw [S_succ]
    omega

private theorem arith (n i M : ℕ) (hin : i + 3 ≤ n) (hM : i + 3 + (n - 4) / 2 ≤ M) :
    ∑ k ∈ Ico 1 (i + 3), (n + 1).choose k ≠ ∑ k ∈ Ico M n, n.choose k + n := by
  have hX : ∑ k ∈ Ico 1 (i + 3), (n + 1).choose k + n.choose (i + 2) = 2 * S n (i + 2) + 1 :=
    rowN n (i + 2)
  have hS : S n (i + 2) = S n (i + 1) + n.choose (i + 2) := S_succ n (i + 1)
  have hn : n ≤ S n (i + 1) := S_ge n i
  rcases le_or_gt (n - (i + 2)) M with h | h
  · have hW : ∑ k ∈ Ico M n, n.choose k ≤ S n (i + 2) := by
      rw [← tail n (i + 2) (by omega)]
      exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico h le_rfl)
    omega
  · have hW : S n (i + 3) ≤ ∑ k ∈ Ico M n, n.choose k := by
      rw [← tail n (i + 3) (by omega)]
      exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
    have hS2 : S n (i + 3) = S n (i + 2) + n.choose (i + 3) := S_succ n (i + 2)
    have hg : S n (i + 1) + 1 ≤ n.choose (i + 2) := geo n (i + 1) (by omega)
    have hc : n.choose (i + 2) ≤ n.choose (i + 3) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    omega

private theorem rowsum (r : ℕ) (hr : 1 ≤ r) : ∑ k ∈ Ico 1 r, r.choose k + 2 = 2 ^ r := by
  have h := Nat.sum_range_choose r
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r)] at h
  simp only [Nat.choose_zero_right, Nat.choose_self, zero_add] at h
  omega

private theorem total (N : ℕ) :
    ∑ r ∈ range (N + 1), ∑ k ∈ Ico 1 r, r.choose k + 2 * N + 2 = 2 ^ (N + 1) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty]; norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 := rowsum (N + 1) (by omega)
    have h2 : 2 ^ (N + 1 + 1) = 2 * 2 ^ (N + 1) := by ring
    omega

private theorem lt_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private theorem two_le (r k : ℕ) (h1 : 1 ≤ k) (h2 : k + 1 ≤ r) : 2 ≤ r.choose k := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have := Nat.choose_pos (show k' ≤ r' by omega)
  have := Nat.choose_pos (show k' + 1 ≤ r' by omega)
  omega

private theorem sum_ne_one {ι : Type} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i = 0 ∨ 2 ≤ f i) :
    ∑ i ∈ s, f i = 0 ∨ 2 ≤ ∑ i ∈ s, f i := by
  by_cases h0 : ∀ i ∈ s, f i = 0
  · left; exact Finset.sum_eq_zero h0
  · push Not at h0
    obtain ⟨i, hi, hne⟩ := h0
    right
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) hi
    rcases h i hi with h | h <;> omega

private theorem rows (N : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ∑ p ∈ (entries N).filter P, p.1.choose p.2 =
      ∑ r ∈ range (N + 1), ∑ k ∈ (Ico 1 r).filter (fun k => P (r, k)), r.choose k := by
  refine Finset.sum_finset_product' ((entries N).filter P) (range (N + 1))
    (fun r => (Ico 1 r).filter (fun k => P (r, k))) ?_ (f := Nat.choose)
  rintro ⟨r, k⟩
  simp only [entries, mem_filter, mem_product, mem_range, mem_Ico]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨h1, ⟨h3, by omega⟩, h5⟩
  · rintro ⟨h1, ⟨h3, h4⟩, h5⟩
    exact ⟨⟨⟨h1, by omega⟩, h3, by omega⟩, h5⟩

private theorem rows0 (N : ℕ) :
    ∑ p ∈ entries N, p.1.choose p.2 = ∑ r ∈ range (N + 1), ∑ k ∈ Ico 1 r, r.choose k := by
  refine Finset.sum_finset_product' (entries N) (range (N + 1)) (fun r => Ico 1 r) ?_
    (f := Nat.choose)
  rintro ⟨r, k⟩
  simp only [entries, mem_filter, mem_product, mem_range, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨⟨h1, by omega⟩, h3, by omega⟩

private theorem grow (P : ℕ × ℕ → Prop) [DecidablePred P] (r J : ℕ) (h : ∀ k, P (r, k) ↔ J ≤ k) :
    ∑ k ∈ (Ico 1 r).filter (fun k => P (r, k)), r.choose k =
      ∑ k ∈ Ico (max J 1) r, r.choose k := by
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [mem_filter, mem_Ico, h]
  omega

private theorem core (n : ℕ) (hn : 1 ≤ n) (P : ℕ × ℕ → Prop) [DecidablePred P] (J M : ℕ)
    (hJ : ∀ k, P (n + 1, k) ↔ J ≤ k) (hM : ∀ k, P (n, k) ↔ M ≤ k)
    (hJM : J = 0 ∨ J + (n - 4) / 2 ≤ M)
    (hlow : 3 ≤ J → ∀ r k, r < n → 1 ≤ k → k < r → ¬ P (r, k)) :
    2 * ∑ p ∈ (entries (n + 1)).filter P, p.1.choose p.2 ≠
      ∑ p ∈ entries (n + 1), p.1.choose p.2 := by
  intro heq
  have htot := total (n + 1)
  rw [← rows0 (n + 1)] at htot
  have hrows := rows (n + 1) P
  rw [Finset.sum_range_succ, Finset.sum_range_succ, grow P (n + 1) J hJ, grow P n M hM] at hrows
  have hp : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hrs : ∑ k ∈ Ico 1 (n + 1), (n + 1).choose k + 2 = 2 ^ (n + 1) := rowsum (n + 1) (by omega)
  rcases (by omega : J ≤ 1 ∨ J = 2 ∨ 3 ≤ J) with h | h | h
  · have e : max J 1 = 1 := by omega
    rw [e] at hrows
    omega
  · subst h
    have e : max 2 1 = 2 := rfl
    rw [e] at hrows
    have hb : ∑ k ∈ Ico 1 (n + 1), (n + 1).choose k =
        (n + 1).choose 1 + ∑ k ∈ Ico 2 (n + 1), (n + 1).choose k :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [Nat.choose_one_right] at hb
    have h1 : (∑ k ∈ Ico (max M 1) n, n.choose k) = 0 ∨ 2 ≤ ∑ k ∈ Ico (max M 1) n, n.choose k :=
      sum_ne_one _ _ (fun k hk => by
        rw [mem_Ico] at hk
        exact Or.inr (two_le n k (by omega) (by omega)))
    have h2 : (∑ x ∈ range n, ∑ k ∈ (Ico 1 x).filter (fun k => P (x, k)), x.choose k) = 0 ∨
        2 ≤ ∑ x ∈ range n, ∑ k ∈ (Ico 1 x).filter (fun k => P (x, k)), x.choose k :=
      sum_ne_one _ _ (fun r _ => sum_ne_one _ _ (fun k hk => by
        have hk' := mem_Ico.mp (mem_filter.mp hk).1
        exact Or.inr (two_le r k (by omega) (by omega))))
    omega
  · have hL : (∑ x ∈ range n, ∑ k ∈ (Ico 1 x).filter (fun k => P (x, k)), x.choose k) = 0 :=
      Finset.sum_eq_zero (fun r hr => Finset.sum_eq_zero (fun k hk =>
        absurd (mem_filter.mp hk).2 (hlow h r k (mem_range.mp hr)
          (mem_Ico.mp (mem_filter.mp hk).1).1 (mem_Ico.mp (mem_filter.mp hk).1).2)))
    have hJM' : J + (n - 4) / 2 ≤ M := by omega
    have e1 : max J 1 = J := by omega
    have e2 : max M 1 = M := by omega
    rw [hL, e1, e2] at hrows
    rcases le_or_gt J n with hjn | hjn
    · have hc : ∑ k ∈ Ico 1 J, (n + 1).choose k + ∑ k ∈ Ico J (n + 1), (n + 1).choose k =
          ∑ k ∈ Ico 1 (n + 1), (n + 1).choose k :=
        Finset.sum_Ico_consecutive _ (by omega) (by omega)
      obtain ⟨i, rfl⟩ : ∃ i, J = i + 3 := ⟨J - 3, by omega⟩
      apply arith n i M (by omega) (by omega)
      omega
    · rw [Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ J),
        Finset.Ico_eq_empty_of_le (by omega : n ≤ M)] at hrows
      simp only [Finset.sum_empty] at hrows
      have := lt_pow n
      omega

private theorem steep_positive (N : ℕ) (hN : 2 ≤ N) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsteep : ((N : ℝ) - 5) * b ≤ 2 * a) (avoid : ∀ p ∈ entries N, side a b c p ≠ 0) :
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2 := by
  intro heq
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  push_cast at hsteep
  have hs : ∀ r k : ℕ, side a b c (r, k) = a * (r : ℝ) + b * (k : ℝ) + c := fun _ _ => rfl
  have hex : ∀ r : ℕ, ∃ k : ℕ, 0 < side a b c (r, k) := by
    intro r
    obtain ⟨k, hk⟩ := exists_nat_gt ((-(a * (r : ℝ)) - c) / b)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ hb] at hk
    rw [hs]
    linarith
  have hmk : ∀ r k k' : ℕ, k ≤ k' → 0 < side a b c (r, k) → 0 < side a b c (r, k') := by
    intro r k k' hkk h
    rw [hs] at h ⊢
    have h1 : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hkk
    have h2 := mul_le_mul_of_nonneg_left h1 hb.le
    linarith
  obtain ⟨J, hJs, hJm⟩ : ∃ J, 0 < side a b c (n + 1, J) ∧
      ∀ k, 0 < side a b c (n + 1, k) → J ≤ k :=
    ⟨Nat.find (hex (n + 1)), Nat.find_spec (hex (n + 1)), fun k hk => Nat.find_min' _ hk⟩
  obtain ⟨M, hMs, hMm⟩ : ∃ M, 0 < side a b c (n, M) ∧
      ∀ k, 0 < side a b c (n, k) → M ≤ k :=
    ⟨Nat.find (hex n), Nat.find_spec (hex n), fun k hk => Nat.find_min' _ hk⟩
  have hJ : ∀ k, 0 < side a b c (n + 1, k) ↔ J ≤ k :=
    fun k => ⟨hJm k, fun h => hmk _ _ _ h hJs⟩
  have hM : ∀ k, 0 < side a b c (n, k) ↔ M ≤ k :=
    fun k => ⟨hMm k, fun h => hmk _ _ _ h hMs⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = (n - 4) / 2 := ⟨_, rfl⟩
  have hhb : (h : ℝ) * b ≤ a := by
    rcases (by omega : 2 * h + 4 ≤ n ∨ h = 0) with h0 | h0
    · have h' : 2 * (h : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h0
      have h'' := mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 4 - 2 * (h : ℝ)) hb.le
      linarith
    · rw [h0]
      simp only [Nat.cast_zero, zero_mul]
      exact ha.le
  have hJM : J = 0 ∨ J + h ≤ M := by
    by_contra hcon
    push Not at hcon
    obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    have h1 : 0 < side a b c (n, J' + h) := (hM _).mpr (by omega)
    have h2 : ¬ 0 < side a b c (n + 1, J') := fun h3 => by
      have := (hJ _).mp h3
      omega
    apply h2
    rw [hs] at h1 ⊢
    push_cast at h1 ⊢
    linarith
  rw [hh] at hJM
  have hlow : 3 ≤ J → ∀ r k, r < n → 1 ≤ k → k < r → ¬ 0 < side a b c (r, k) := by
    intro h3 r k hr hk1 hkr hp
    have h4 : 0 < side a b c (n + 1, 2) := by
      rw [hs] at hp ⊢
      have e1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hr
      have e2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      have p1 := mul_nonneg ha.le (sub_nonneg.mpr e1)
      have p2 := mul_nonneg hb.le (sub_nonneg.mpr e2)
      push_cast
      linarith
    have := (hJ 2).mp h4
    omega
  have hneg : ∑ p ∈ (entries (n + 1)).filter (fun p => side a b c p < 0), p.1.choose p.2 =
      ∑ p ∈ (entries (n + 1)).filter (fun p => ¬ 0 < side a b c p), p.1.choose p.2 :=
    Finset.sum_congr (Finset.filter_congr (fun p hp =>
      ⟨fun h5 => not_lt.mpr h5.le, fun h5 => lt_of_le_of_ne (not_lt.mp h5) (avoid p hp)⟩))
      (fun _ _ => rfl)
  have hsplit := Finset.sum_filter_add_sum_filter_not (entries (n + 1))
    (fun p => 0 < side a b c p) (fun p => p.1.choose p.2)
  apply core n hn (fun p => 0 < side a b c p) J M hJ hM hJM hlow
  rw [hneg] at heq
  omega

private theorem reflect_mem {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ entries N) :
    (p.1, p.1 - p.2) ∈ entries N := by
  simp only [entries, mem_filter, mem_product, mem_range] at hp ⊢
  omega

private theorem reflect_side (a b c : ℝ) {p : ℕ × ℕ} (hle : p.2 ≤ p.1) :
    side a b c (p.1, p.1 - p.2) = side (a + b) (-b) c p := by
  simp only [side]
  rw [Nat.cast_sub hle]
  ring

private theorem reflect_sum (N : ℕ) (a b c : ℝ) (P : ℝ → Prop) [DecidablePred P] :
    ∑ p ∈ (entries N).filter (fun p => P (side a b c p)), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => P (side (a + b) (-b) c p)), p.1.choose p.2 := by
  refine Finset.sum_bij (fun p _ => (p.1, p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter] at hp ⊢
    have hle : p.2 ≤ p.1 := by
      simp only [entries, mem_filter, mem_product, mem_range] at hp
      omega
    refine ⟨reflect_mem hp.1, ?_⟩
    have hsub : p.1 - (p.1 - p.2) = p.2 := by omega
    have h1 := reflect_side a b c (p := (p.1, p.1 - p.2)) (by omega)
    rw [hsub] at h1
    rw [← h1]
    exact hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_filter, entries, mem_product, mem_range] at hp₁ hp₂
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext h1 (by omega)
  · intro q hq
    simp only [mem_filter] at hq
    have hle : q.2 ≤ q.1 := by
      simp only [entries, mem_filter, mem_product, mem_range] at hq
      omega
    refine ⟨(q.1, q.1 - q.2), ?_, Prod.ext rfl (by omega)⟩
    simp only [mem_filter]
    refine ⟨reflect_mem hq.1, ?_⟩
    rw [reflect_side a b c hle]
    exact hq.2
  · intro p hp
    simp only [mem_filter, entries, mem_product, mem_range] at hp
    exact (Nat.choose_symm (by omega)).symm

private theorem reflect_avoid (N : ℕ) (a b c : ℝ) (avoid : ∀ p ∈ entries N, side a b c p ≠ 0) :
    ∀ p ∈ entries N, side (a + b) (-b) c p ≠ 0 := by
  intro p hp
  have hle : p.2 ≤ p.1 := by
    simp only [entries, mem_filter, mem_product, mem_range] at hp
    omega
  rw [← reflect_side a b c hle]
  exact avoid _ (reflect_mem hp)

/-- Shallow reflected-positive directions: 0 < a, b < 0, 0 < a + b,
and 2 * (a + b) < (N - 5) * (-b). -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, 0 < a → b < 0 → 0 < a + b →
    2 * (a + b) < ((N : ℝ) - 5) * (-b) →
    (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2

/-- Symmetry-reduced negative-sum directions: 0 < a, b < 0, and 2 * a + b ≤ 0. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, 0 < a → b < 0 → 2 * a + b ≤ 0 →
    (∀ p ∈ entries N, side a b c p ≠ 0) →
    ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2

theorem main : H1 → H2 → OMA.R_mse_4815847_R2.H2 := by
  intro hshallow hneg N hN a b c hab hab0 avoid
  have pos_a (x y z : ℝ) (hx : 0 < x) (hy : y < 0) (hxy : x + y ≠ 0)
      (hne : ∀ p ∈ entries N, side x y z p ≠ 0) :
      ∑ p ∈ (entries N).filter (fun p => 0 < side x y z p), p.1.choose p.2 ≠
        ∑ p ∈ (entries N).filter (fun p => side x y z p < 0), p.1.choose p.2 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rcases le_or_gt (2 * x + y) 0 with hle | hgt2
      · exact hneg N hN x y z hx hy hle hne
      · have h1 := reflect_sum N x y z (fun t => 0 < t)
        have h2 := reflect_sum N x y z (fun t => t < 0)
        rw [h1, h2]
        have hrev : ∀ p : ℕ × ℕ, side (-x - y) y (-z) p = -side (x + y) (-y) z p := by
          intro p; simp only [side]; ring
        have hne' : ∀ p ∈ entries N, side (-x - y) y (-z) p ≠ 0 := by
          intro p hp
          rw [hrev]
          exact neg_ne_zero.mpr (reflect_avoid N x y z hne p hp)
        have hres := hneg N hN (-x - y) y (-z) (by linarith) hy (by linarith) hne'
        simp only [hrev, neg_pos, neg_lt_zero] at hres
        exact hres.symm
    · rcases le_or_gt (((N : ℝ) - 5) * (-y)) (2 * (x + y)) with hsteep | hsh
      · rw [reflect_sum N x y z (fun t => 0 < t), reflect_sum N x y z (fun t => t < 0)]
        exact steep_positive N hN (x + y) (-y) z hgt (neg_pos.mpr hy) hsteep
          (reflect_avoid N x y z hne)
      · exact hshallow N hN x y z hx hy hgt hsh hne
  rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact pos_a a b c ha hb hab0 avoid
  · have hrev : ∀ p : ℕ × ℕ, side (-a) (-b) (-c) p = -side a b c p := by
      intro p; simp only [side]; ring
    have hne : ∀ p ∈ entries N, side (-a) (-b) (-c) p ≠ 0 := by
      intro p hp
      rw [hrev]
      exact neg_ne_zero.mpr (avoid p hp)
    have h := pos_a (-a) (-b) (-c) (neg_pos.mpr ha) (neg_lt_zero.mpr hb) (fun h0 => hab0 (by linarith)) hne
    simp only [hrev, neg_pos, neg_lt_zero] at h
    exact h.symm

end OMA.R_mse_4815847_R2_H2_R1
