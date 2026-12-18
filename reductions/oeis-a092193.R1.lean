import OMAStatements.S_oeis_a092193

/-!
# Reduction oeis-a092193.R1: prove p = 2 (empty set); split odd primes mod 4

For every `k ≥ 1`, the numerator of the `k`-th S_oeis_a092193.harmonic number `H_k` is odd: if `e = ⌊log_2 k⌋ ≥ 1`
and `L = lcm(1, ..., k)`, then `2^e ∣ L` while `2^(e+1) ∤ L`, so `L / 2^e` is odd and `L / i` is even
for all other `i ∈ [1, k]`. Thus `L * H_k` is an odd integer, forcing `2 ∣ H_k.den` and hence
`2 ∤ H_k.num` by coprimality. Therefore the generation set for `p = 2` is empty (hence finite).
This is proved inline in `main`. What remains splits odd primes by residue mod 4:

* `H1`: primes `p ≡ 1 (mod 4)`;
* `H2`: primes `p ≡ 3 (mod 4)`.
-/

namespace OMA.R_oeis_a092193_R1

open OMA.S_oeis_a092193

/-- Finiteness of harmonic-numerator divisibility generations for primes p ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 4 = 1 →
    {m : ℕ | 1 ≤ m ∧ ∃ k : ℕ, p ^ (m - 1) ≤ k ∧ k < p ^ m ∧
      (p : ℤ) ∣ (S_oeis_a092193.harmonic k).num}.Finite

/-- Finiteness of harmonic-numerator divisibility generations for primes p ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 4 = 3 →
    {m : ℕ | 1 ≤ m ∧ ∃ k : ℕ, p ^ (m - 1) ≤ k ∧ k < p ^ m ∧
      (p : ℤ) ∣ (S_oeis_a092193.harmonic k).num}.Finite

theorem not_two_pow_dvd_lcm {s : Finset ℕ} {r : ℕ} (hr : 1 ≤ r)
    (h : ∀ x ∈ s, ¬ 2 ^ r ∣ x) : ¬ 2 ^ r ∣ s.lcm id := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.lcm_empty]
    intro hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have h2 : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  | @insert a s ha ih =>
    rw [Finset.lcm_insert]
    intro hdvd
    have hprime : Nat.Prime 2 := Nat.prime_two
    have ha_nd : ¬ 2 ^ r ∣ a := h a (Finset.mem_insert_self a s)
    have hs_nd : ¬ 2 ^ r ∣ s.lcm id := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hcop : 2 ^ r ∣ a ∨ 2 ^ r ∣ s.lcm id := by
      by_cases ha0 : a = 0
      · exact Or.inl (ha0 ▸ dvd_zero _)
      · by_cases hs0 : s.lcm id = 0
        · exact Or.inr (hs0 ▸ dvd_zero _)
        · have hlcm0 : Nat.lcm a (s.lcm id) ≠ 0 := Nat.lcm_ne_zero ha0 hs0
          have hdvd' : 2 ^ r ∣ Nat.lcm a (s.lcm id) := hdvd
          rw [hprime.pow_dvd_iff_le_factorization hlcm0, Nat.factorization_lcm ha0 hs0,
            Finsupp.sup_apply, le_sup_iff] at hdvd'
          exact hdvd'.imp (hprime.pow_dvd_iff_le_factorization ha0).mpr
            (hprime.pow_dvd_iff_le_factorization hs0).mpr
    exact hcop.elim ha_nd hs_nd

theorem harmonic_num_odd {k : ℕ} (hk : 1 ≤ k) : ¬ (2 : ℤ) ∣ (S_oeis_a092193.harmonic k).num := by
  by_cases hk1 : k = 1
  · subst hk1
    have : S_oeis_a092193.harmonic 1 = 1 := by simp [S_oeis_a092193.harmonic]
    rw [this]; norm_num
  · have hk2 : 2 ≤ k := by omega
    set e := Nat.log 2 k
    have he1 : 1 ≤ e := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk2)
    have hpow_le : 2 ^ e ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hpow_lt : k < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    set s := Finset.Icc 1 k
    set L := s.lcm id
    have h2e_mem : 2 ^ e ∈ s := Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by norm_num), hpow_le⟩
    have h2e_dvd_L : 2 ^ e ∣ L := Finset.dvd_lcm h2e_mem
    have h2e1_nd_L : ¬ 2 ^ (e + 1) ∣ L := by
      apply not_two_pow_dvd_lcm (by omega)
      intro x hx hdvd
      have hx_pos : 0 < x := (Finset.mem_Icc.mp hx).1
      have hx_le : x ≤ k := (Finset.mem_Icc.mp hx).2
      have := Nat.le_of_dvd hx_pos hdvd
      omega
    have hL_ne : L ≠ 0 := by
      intro h0
      exact h2e1_nd_L (h0 ▸ dvd_zero _)
    have h2_dvd_L : 2 ∣ L := dvd_trans (dvd_pow_self 2 (by omega)) h2e_dvd_L
    have hdiv_odd : Odd (L / 2 ^ e) := by
      rw [Nat.odd_iff]
      by_contra hne
      have heven : 2 ∣ L / 2 ^ e := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨t, ht⟩ := heven
      have : 2 ^ (e + 1) ∣ L := ⟨t, by
        have hmul := Nat.mul_div_cancel' h2e_dvd_L
        rw [ht] at hmul
        calc L = 2 ^ e * (2 * t) := hmul.symm
          _ = 2 ^ (e + 1) * t := by ring⟩
      exact h2e1_nd_L this
    have hother_even : ∀ i ∈ s.erase (2 ^ e), Even (L / i) := by
      intro i hi
      have hne : i ≠ 2 ^ e := (Finset.mem_erase.mp hi).1
      have hmem : i ∈ s := (Finset.mem_erase.mp hi).2
      have hi_pos : 0 < i := (Finset.mem_Icc.mp hmem).1
      have hi_le : i ≤ k := (Finset.mem_Icc.mp hmem).2
      have hi_dvd : i ∣ L := Finset.dvd_lcm hmem
      have hi_nd : ¬ 2 ^ e ∣ i := by
        intro hdvd
        obtain ⟨m, rfl⟩ := hdvd
        have hm1 : 1 ≤ m := Nat.pos_of_mul_pos_left hi_pos
        have hm2 : m < 2 := by
          by_contra hmge
          have : 2 ^ (e + 1) ≤ 2 ^ e * m := by
            calc 2 ^ (e + 1) = 2 ^ e * 2 := by ring
              _ ≤ 2 ^ e * m := Nat.mul_le_mul_left _ (by omega)
          omega
        have : m = 1 := by omega
        subst this; simp at hne
      by_contra hnot
      rw [Nat.not_even_iff_odd] at hnot
      have hcop : Nat.Coprime (2 ^ e) (L / i) := by
        apply Nat.Coprime.pow_left
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
          rw [← even_iff_two_dvd] at h2
          exact (Nat.not_even_iff_odd.mpr hnot) h2)
      have hmul : i * (L / i) = L := Nat.mul_div_cancel' hi_dvd
      have : 2 ^ e ∣ i * (L / i) := hmul.symm ▸ h2e_dvd_L
      exact hi_nd (hcop.dvd_of_dvd_mul_right this)
    set S : ℕ := ∑ i ∈ s, L / i
    have hS_odd : Odd S := by
      have hsplit : S = L / 2 ^ e + ∑ i ∈ s.erase (2 ^ e), L / i := by
        dsimp [S]
        exact (Finset.add_sum_erase s (fun i => L / i) h2e_mem).symm
      rw [hsplit]
      have hsum_even : Even (∑ i ∈ s.erase (2 ^ e), L / i) :=
        Finset.even_sum _ (fun i hi => hother_even i hi)
      exact hdiv_odd.add_even hsum_even
    have hq : (L : ℚ) * S_oeis_a092193.harmonic k = (S : ℚ) := by
      dsimp [S_oeis_a092193.harmonic, S]
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_pos : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
      have hi_dvd : i ∣ L := Finset.dvd_lcm hi
      rw [mul_one_div, div_eq_iff hi_pos]
      exact_mod_cast (Nat.div_mul_cancel hi_dvd).symm
    have hnum_eq : (S_oeis_a092193.harmonic k).num * (L : ℤ) = (S : ℤ) * ((S_oeis_a092193.harmonic k).den : ℤ) := by
      have hden_ne : ((S_oeis_a092193.harmonic k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S_oeis_a092193.harmonic k).den_nz
      have hrat := (S_oeis_a092193.harmonic k).num_div_den
      have h1 : ((S_oeis_a092193.harmonic k).num : ℚ) * (L : ℚ) = (S : ℚ) * ((S_oeis_a092193.harmonic k).den : ℚ) := by
        calc ((S_oeis_a092193.harmonic k).num : ℚ) * (L : ℚ)
            = ((S_oeis_a092193.harmonic k).num : ℚ) / ((S_oeis_a092193.harmonic k).den : ℚ) * (L : ℚ) * ((S_oeis_a092193.harmonic k).den : ℚ) := by
              field_simp
          _ = S_oeis_a092193.harmonic k * (L : ℚ) * ((S_oeis_a092193.harmonic k).den : ℚ) := by rw [hrat]
          _ = (L : ℚ) * S_oeis_a092193.harmonic k * ((S_oeis_a092193.harmonic k).den : ℚ) := by ring
          _ = (S : ℚ) * ((S_oeis_a092193.harmonic k).den : ℚ) := by rw [hq]
      exact_mod_cast h1
    have h2_dvd_den : 2 ∣ (S_oeis_a092193.harmonic k).den := by
      have h2z : (2 : ℤ) ∣ (S : ℤ) * ((S_oeis_a092193.harmonic k).den : ℤ) := by
        rw [← hnum_eq]
        exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h2_dvd_L) _
      have h2n : 2 ∣ S * (S_oeis_a092193.harmonic k).den := by
        exact_mod_cast h2z
      rcases Nat.prime_two.dvd_mul.mp h2n with h2S | h2d
      · exfalso
        rw [← even_iff_two_dvd] at h2S
        exact (Nat.not_even_iff_odd.mpr hS_odd) h2S
      · exact h2d
    intro h2num
    have h2abs : 2 ∣ (S_oeis_a092193.harmonic k).num.natAbs := by
      exact Int.natCast_dvd.mp h2num
    have hcop : Nat.Coprime (S_oeis_a092193.harmonic k).num.natAbs (S_oeis_a092193.harmonic k).den := (S_oeis_a092193.harmonic k).reduced
    have h21 : 2 ∣ 1 := by
      have := Nat.dvd_gcd h2abs h2_dvd_den
      rwa [hcop.gcd_eq_one] at this
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092193.main := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    have hemp : {m : ℕ | 1 ≤ m ∧ ∃ k : ℕ, 2 ^ (m - 1) ≤ k ∧ k < 2 ^ m ∧
        (2 : ℤ) ∣ (S_oeis_a092193.harmonic k).num} = ∅ := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hm k hlo _ hdvd
      have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (by norm_num)) hlo
      exact harmonic_num_odd hk1 hdvd
    norm_num only; rw [hemp]
    exact Set.finite_empty
  · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h41 | h43
    · exact h1 p hp h41
    · exact h2 p hp h43

end OMA.R_oeis_a092193_R1
