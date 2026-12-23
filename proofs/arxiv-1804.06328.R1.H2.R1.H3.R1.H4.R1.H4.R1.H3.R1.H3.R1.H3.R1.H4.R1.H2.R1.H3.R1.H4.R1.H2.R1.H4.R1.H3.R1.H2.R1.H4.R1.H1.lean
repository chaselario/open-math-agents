import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.Multiplicity

-- Credit: @chaselario

private lemma lift_exp {p q r b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr2 : 2 < r) (hc : 2 ≤ c) (hnq : ¬ r ∣ q - 1)
    (hnp : ¬ r ^ c ∣ p ^ (r - 1) - 1) :
    ∃ E d : ℕ, p ^ E = 1 + r ^ (c - 1) * d ∧ ¬ r ∣ d ∧ p ^ E ≡ 1 [MOD q ^ b] := by
  letI : Fact r.Prime := ⟨hr⟩
  let y := p ^ (r - 1)
  have hy : 1 < y := one_lt_pow₀ hp.one_lt (by omega : r - 1 ≠ 0)
  have hy0 : y - 1 ≠ 0 := by omega
  have hpr' : p.Coprime r := (Nat.coprime_primes hp hr).2 hpr
  have hdp : r ∣ y - 1 := (Nat.ModEq.pow_card_sub_one_eq_one hr hpr').symm.dvd'
  have hndp : ¬ r ∣ y := by
    intro hd
    exact hpr ((hp.dvd_iff_eq hr.ne_one).1 (hr.dvd_of_dvd_pow hd))
  let v := padicValNat r (y - 1)
  have hv : v < c := by
    by_contra! h
    exact hnp ((padicValNat_dvd_iff_le hy0).2 h)
  let s := c - 1 - v
  let u := (q ^ b).totient
  have hu : u ≠ 0 := (Nat.totient_pos.2 (pow_pos hq.pos _)).ne'
  have hndq : ¬ r ∣ q := fun hd => hqr ((hq.dvd_iff_eq hr.ne_one).1 hd)
  have hndu : ¬ r ∣ u := by
    dsimp [u]
    cases b with
    | zero => simpa using (show ¬ r ∣ 1 from fun h => hr.ne_one (Nat.dvd_one.mp h))
    | succ b =>
      rw [Nat.totient_prime_pow_succ hq]
      exact hr.not_dvd_mul (fun hd => hndq (hr.dvd_of_dvd_pow hd)) hnq
  let n := u * r ^ s
  have hrpow : r ^ s ≠ 0 := pow_ne_zero _ hr.ne_zero
  have hn : n ≠ 0 := mul_ne_zero hu hrpow
  have hvn : padicValNat r n = s := by
    change padicValNat r (u * r ^ s) = s
    rw [padicValNat.mul hu hrpow, padicValNat.eq_zero_of_not_dvd hndu,
      padicValNat.prime_pow, zero_add]
  let E := (r - 1) * n
  have hpow : p ^ E = y ^ n := by simp only [E, y, pow_mul]
  have hyn : 1 < y ^ n := one_lt_pow₀ hy hn
  have hEnz : p ^ E - 1 ≠ 0 := by rw [hpow]; omega
  have hval : padicValNat r (p ^ E - 1) = c - 1 := by
    rw [hpow]
    calc
      padicValNat r (y ^ n - 1) = v + s := by
        simpa only [one_pow, v, hvn] using
          (padicValNat.pow_sub_pow (hr.odd_of_ne_two (by omega)) hy hdp hndp hn)
      _ = c - 1 := by dsimp [s]; omega
  obtain ⟨d, hd⟩ : r ^ (c - 1) ∣ p ^ E - 1 := (padicValNat_dvd_iff_le hEnz).2 hval.ge
  refine ⟨E, d, ?_, ?_, ?_⟩
  · have hpos : 1 < p ^ E := by rw [hpow]; exact hyn
    omega
  · rintro ⟨e, he⟩
    have hd' : r ^ c ∣ p ^ E - 1 := by
      refine ⟨e, ?_⟩
      have hec : c = (c - 1) + 1 := by omega
      calc
        p ^ E - 1 = r ^ (c - 1) * d := hd
        _ = (r ^ (c - 1) * r) * e := by rw [he, mul_assoc]
        _ = r ^ c * e := by rw [← pow_succ, ← hec]
    have hh := (padicValNat_dvd_iff_le hEnz).1 hd'
    omega
  · have hcop : p.Coprime (q ^ b) := ((Nat.coprime_primes hp hq).2 hpq).pow_right _
    have hEE : E = u * ((r - 1) * r ^ s) := by dsimp [E, n]; ring
    rw [hEE, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hcop).pow ((r - 1) * r ^ s)

private lemma principal_linear {w m : ℕ} (hw : m ∣ w * w) (j : ℕ) :
    (1 + w) ^ j ≡ 1 + w * j [MOD m] := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    rw [pow_succ]
    calc
      (1 + w) ^ j * (1 + w) ≡ (1 + w * j) * (1 + w) [MOD m] := ih.mul (Nat.ModEq.refl _)
      _ = (1 + w * (j + 1)) + ((w * w) * j) := by ring
      _ ≡ (1 + w * (j + 1)) + 0 [MOD m] :=
        (Nat.ModEq.refl _).add (by simpa only [zero_mul] using hw.modEq_zero_nat.mul_right j)
      _ = 1 + w * (j + 1) := by simp

private lemma finish_term {p q r a b c E d : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (hc : 2 ≤ c) (hE : p ^ E = 1 + r ^ (c - 1) * d)
    (hd : ¬ r ∣ d) (hQ : p ^ E ≡ 1 [MOD q ^ b]) :
    ∃ k l j : ℕ, p ^ a * q ^ b * r ^ c = k * p ^ l ∧
      (1 + (p ^ a * q ^ b * r ^ c) / r) % k = p ^ j % k := by
  letI : Fact r.Prime := ⟨hr⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  let R : ℕ := r ^ (c - 1)
  let T : ℕ := p ^ a * q ^ b
  have hcPow : r ^ c = R * r := by
    dsimp [R]
    conv_lhs => rw [show c = c - 1 + 1 by omega, pow_succ]
  have hNdiv : (p ^ a * q ^ b * r ^ c) / r = T * R := by
    rw [hcPow, ← mul_assoc, Nat.mul_div_cancel _ hr.pos]
  have hd0 : (d : ZMod r) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  let m := ((T : ZMod r) / (d : ZMod r)).val
  have hm : m * d ≡ T [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd0]
  have hmul := hm.mul_left' R
  rw [← hcPow] at hmul
  have hs : r ^ c ∣ (R * d) * (R * d) := by
    have hdiv : r ^ c ∣ R ^ 2 := by
      dsimp [R]
      rw [← pow_mul]
      exact pow_dvd_pow r (show c ≤ (c - 1) * 2 by omega)
    rw [show (R * d) * (R * d) = R ^ 2 * d ^ 2 by ring]
    exact dvd_mul_of_dvd_left hdiv _
  have hexpand : (1 + R * d) ^ m ≡ 1 + R * (m * d) [MOD r ^ c] := by
    have hh := principal_linear hs m
    rwa [show R * d * m = R * (m * d) by ring] at hh
  have hR : p ^ (E * m) ≡ 1 + T * R [MOD r ^ c] := by
    rw [pow_mul, hE]
    have hh := hexpand.trans (hmul.add_left 1)
    simpa only [mul_comm R T] using hh
  have hqD : q ^ b ∣ T * R :=
    dvd_mul_of_dvd_left (dvd_mul_left (q ^ b) (p ^ a)) R
  have hqT : 1 + T * R ≡ 1 [MOD q ^ b] := by
    simpa only [add_zero] using ((Nat.modEq_zero_iff_dvd).2 hqD).add_left 1
  have hqP : p ^ (E * m) ≡ 1 [MOD q ^ b] := by
    simpa only [pow_mul, one_pow] using hQ.pow m
  have hcop : (q ^ b).Coprime (r ^ c) := ((Nat.coprime_primes hq hr).2 hqr).pow _ _
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hqP.trans hqT.symm, hR⟩
  refine ⟨q ^ b * r ^ c, a, E * m, ?_, ?_⟩
  · ac_rfl
  · rw [hNdiv]
    exact hh.symm

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro N p q r a b c hp hq hr hpq hpr hqr hr2 hc hN hnp hnq hvp hvq x hx hxN hxr
  rw [hN] at hxN ⊢
  rcases (hx.dvd_mul.mp hxN) with h | h
  · rcases (hx.dvd_mul.mp h) with h | h
    · have hxp : x = p := (Nat.prime_dvd_prime_iff_eq hx hp).1 (hx.dvd_of_dvd_pow h)
      subst x
      obtain ⟨E, d, hE, hd, hQ⟩ := lift_exp (b := b) hp hq hr hpq hpr hqr hr2 hc hnq hvp
      exact finish_term hq hr hqr hc hE hd hQ
    · have hxq : x = q := (Nat.prime_dvd_prime_iff_eq hx hq).1 (hx.dvd_of_dvd_pow h)
      subst x
      rw [mul_comm (p ^ a) (q ^ b)]
      obtain ⟨E, d, hE, hd, hQ⟩ := lift_exp (b := a) hq hp hr hpq.symm hqr hpr hr2 hc hnp hvq
      exact finish_term hp hr hpr hc hE hd hQ
  · exact (hxr ((Nat.prime_dvd_prime_iff_eq hx hr).1 (hx.dvd_of_dvd_pow h))).elim
