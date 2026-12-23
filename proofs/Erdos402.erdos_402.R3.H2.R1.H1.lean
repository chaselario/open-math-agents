import OMAReductions.R_Erdos402_erdos_402_R3_H2_R1
import Mathlib

-- Credit: @chaselario

open Finset

private lemma cross_data {p n h l : ℕ} (hp : p.Prime) (hh : 0 < h) (hl : 0 < l)
    (hv : l.factorization p < h.factorization p) (hn : n ≤ 2 * p)
    (hbH : h < n * h.gcd l) (hbL : l < n * l.gcd h) :
    p < n ∧ h = p * (h / p) ∧ h / p ∣ l ∧
      0 < l / (h / p) ∧ l / (h / p) < n ∧ ¬ p ∣ l / (h / p) := by
  let d := h.gcd l
  have hd : 0 < d := Nat.gcd_pos_of_pos_left l hh
  have dh : d ∣ h := Nat.gcd_dvd_left h l
  have dl : d ∣ l := Nat.gcd_dvd_right h l
  have hpos : 0 < h / d := Nat.div_pos (Nat.le_of_dvd hh dh) hd
  have lpos : 0 < l / d := Nat.div_pos (Nat.le_of_dvd hl dl) hd
  have hfd : d.factorization p = l.factorization p := by
    dsimp [d]
    rw [Nat.factorization_gcd hh.ne' hl.ne']
    change min (h.factorization p) (l.factorization p) = l.factorization p
    exact min_eq_right hv.le
  have hfh : (h / d).factorization p = h.factorization p - l.factorization p := by
    rw [Nat.factorization_div dh]
    change h.factorization p - d.factorization p = h.factorization p - l.factorization p
    rw [hfd]
  have hfl : (l / d).factorization p = 0 := by
    rw [Nat.factorization_div dl]
    change l.factorization p - d.factorization p = 0
    rw [hfd, Nat.sub_self]
  have hpd : p ∣ h / d := (hp.dvd_iff_one_le_factorization hpos.ne').2 (by rw [hfh]; omega)
  have hnd : ¬ p ∣ l / d := by
    intro hu
    have he := (hp.dvd_iff_one_le_factorization lpos.ne').1 hu
    rw [hfl] at he
    omega
  have hhb : h / d < n := by
    by_contra! he
    have hm := Nat.mul_le_mul_right d he
    rw [Nat.div_mul_cancel dh] at hm
    exact (not_le_of_gt hbH) hm
  have hlb : l / d < n := by
    by_contra! he
    have hm := Nat.mul_le_mul_right d he
    rw [Nat.div_mul_cancel dl] at hm
    rw [Nat.gcd_comm l h] at hbL
    exact (not_le_of_gt hbL) hm
  obtain ⟨m, hm⟩ := hpd
  have hmpos : 0 < m := by
    by_contra! hmzero
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  have hm1 : m = 1 := by
    by_contra hneq
    have hm2 : 2 ≤ m := by omega
    have he := Nat.mul_le_mul_left p hm2
    omega
  have hq : h / d = p := by simpa only [hm1, mul_one] using hm
  have hf : h = p * d := by rw [← hq, Nat.div_mul_cancel dh]
  have hpd' : h / p = d := by
    calc
      h / p = (d * p) / p := by rw [mul_comm d p, ← hf]
      _ = d := Nat.mul_div_cancel _ hp.pos
  rw [hpd']
  exact ⟨by omega, hf, dl, lpos, hlb, hnd⟩

private lemma cut_impossible {A : Finset ℕ} {p t : ℕ} (h0 : 0 ∉ A)
    (hp : p.Prime) (hn : A.card ≤ 2 * p)
    (fail : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b)
    (low : ∃ l ∈ A, l.factorization p ≤ t)
    (high : ∃ h ∈ A, t < h.factorization p) : False := by
  let L := A.filter (fun a => a.factorization p ≤ t)
  let H := A.filter (fun a => t < a.factorization p)
  have Lne : L.Nonempty := by
    obtain ⟨l, hl, ht⟩ := low
    exact ⟨l, Finset.mem_filter.mpr ⟨hl, ht⟩⟩
  have Hne : H.Nonempty := by
    obtain ⟨h, hh, ht⟩ := high
    exact ⟨h, Finset.mem_filter.mpr ⟨hh, ht⟩⟩
  let l₀ := L.min' Lne
  let h₀ := H.min' Hne
  have hl₀ : l₀ ∈ L := Finset.min'_mem L Lne
  have hh₀ : h₀ ∈ H := Finset.min'_mem H Hne
  have pos {a : ℕ} (ha : a ∈ A) : 0 < a := by
    by_contra! h
    have he : a = 0 := by omega
    exact h0 (he ▸ ha)
  have pair {h l : ℕ} (hh : h ∈ H) (hl : l ∈ L) :
      p < A.card ∧ h = p * (h / p) ∧ h / p ∣ l ∧
        0 < l / (h / p) ∧ l / (h / p) < A.card ∧ ¬ p ∣ l / (h / p) := by
    obtain ⟨hhA, hhv⟩ := Finset.mem_filter.mp hh
    obtain ⟨hlA, hlv⟩ := Finset.mem_filter.mp hl
    exact cross_data hp (pos hhA) (pos hlA) (hlv.trans_lt hhv) hn
      (fail h hhA l hlA) (fail l hlA h hhA)
  have hpN : p < A.card := (pair hh₀ hl₀).1
  have fac {a : ℕ} (ha : a ∈ H) : a = p * (a / p) := (pair ha hl₀).2.1
  have denpos : 0 < h₀ / p := by
    by_contra! he
    have hx : h₀ / p = 0 := Nat.eq_zero_of_le_zero he
    have hh := fac hh₀
    rw [hx, mul_zero] at hh
    exact (pos (Finset.mem_filter.mp hh₀).1).ne' hh
  have prod_eq {h l : ℕ} (hh : h ∈ H) (hl : l ∈ L) :
      l / (h / p) * (h / p) = l := Nat.div_mul_cancel (pair hh hl).2.2.1
  let f (l : ℕ) := l / (h₀ / p)
  let g (h : ℕ) := l₀ / (h / p)
  have injf : Set.InjOn f (↑L : Set ℕ) := by
    intro a ha b hb he
    change a ∈ L at ha
    change b ∈ L at hb
    change a / (h₀ / p) = b / (h₀ / p) at he
    rw [← prod_eq hh₀ ha, ← prod_eq hh₀ hb, he]
  have injg : Set.InjOn g (↑H : Set ℕ) := by
    intro a ha b hb he
    change a ∈ H at ha
    change b ∈ H at hb
    have pa : g a * (a / p) = l₀ := prod_eq ha hl₀
    have pb : g b * (b / p) = l₀ := prod_eq hb hl₀
    have hgpos : 0 < g a := (pair ha hl₀).2.2.2.1
    have hm : g a * (a / p) = g a * (b / p) := by rw [pa, he, pb]
    have hquot := Nat.eq_of_mul_eq_mul_left hgpos hm
    exact (fac ha).trans ((congrArg (fun d : ℕ => p * d) hquot).trans (fac hb).symm)
  have disj : Disjoint (L.image f) ((H.erase h₀).image g) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hz
    obtain ⟨h, hh, he'⟩ := Finset.mem_image.mp hz'
    obtain ⟨hne, hhH⟩ := Finset.mem_erase.mp hh
    have hlge : f l₀ ≤ f l := Nat.div_le_div_right (Finset.min'_le L l hl)
    have hhden : h₀ / p ≤ h / p := Nat.div_le_div_right (Finset.min'_le H h hhH)
    have hhle : g h ≤ g h₀ := Nat.div_le_div_left hhden denpos
    have corner : f l₀ = g h₀ := rfl
    have heq : g h = g h₀ := by omega
    exact hne (injg hhH hh₀ heq)
  let U := L.image f ∪ (H.erase h₀).image g
  let V := (Finset.Ico 1 A.card).erase p
  have into {h l : ℕ} (hh : h ∈ H) (hl : l ∈ L) : l / (h / p) ∈ V := by
    obtain ⟨_, _, _, hpos, hlt, hnd⟩ := pair hh hl
    exact Finset.mem_erase.mpr
      ⟨fun he => hnd (he.symm ▸ dvd_rfl), Finset.mem_Ico.mpr ⟨hpos, hlt⟩⟩
  have sub : U ⊆ V := by
    intro z hz
    rcases Finset.mem_union.mp hz with hf | hg
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hf
      exact into hh₀ hl
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
      exact into (Finset.mem_erase.mp hh).2 hl₀
  have part : L.card + H.card = A.card := by
    simpa only [L, H, not_le] using
      (Finset.card_filter_add_card_filter_not (s := A) (fun x : ℕ => x.factorization p ≤ t))
  have injg' : Set.InjOn g (↑(H.erase h₀) : Set ℕ) := by
    intro a ha b hb he
    exact injg (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 he
  have uc : U.card + 1 = A.card := by
    dsimp only [U]
    rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn injf,
      Finset.card_image_of_injOn injg', Finset.card_erase_of_mem hh₀]
    have hnH := Hne.card_pos
    omega
  have hpV : p ∈ Finset.Ico 1 A.card := Finset.mem_Ico.mpr ⟨hp.pos, hpN⟩
  have vc : V.card = A.card - 1 - 1 := by
    dsimp only [V]
    rw [Finset.card_erase_of_mem hpV, Nat.card_Ico]
  have leUV := Finset.card_le_card sub
  omega

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R3_H2_R1.H1 := by
  intro A p h0 hp hn hdiff
  obtain ⟨x, hx, y, hy, hxy⟩ := hdiff
  by_contra no
  have fail : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b := by
    intro a ha b hb
    exact lt_of_not_ge (fun h => no ⟨a, ha, b, hb, h⟩)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact cut_impossible h0 hp hn fail ⟨x, hx, le_rfl⟩ ⟨y, hy, hlt⟩
  · exact cut_impossible h0 hp hn fail ⟨y, hy, le_rfl⟩ ⟨x, hx, hgt⟩
