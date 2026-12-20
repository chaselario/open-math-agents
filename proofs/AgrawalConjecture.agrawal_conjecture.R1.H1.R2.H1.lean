import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R2
import Mathlib.RingTheory.AdjoinRoot

-- Credit: @chaselario
open Polynomial

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R2.H1 := by
  intro n p hn he _hnp hp _hpp hcop
  change ((X : Polynomial (ZMod n)) ^ p - 1) ^ 2 ∣
    (X - 1) ^ n - (X ^ n - 1) → p ∣ n ^ 2 - 1
  intro hdiv
  have : Fact (1 < n) := ⟨by omega⟩
  have hp0 : 0 < p := by omega
  let q : Polynomial (ZMod n) := X ^ p - 1
  let Q := AdjoinRoot q
  let z : Q := AdjoinRoot.mk q X
  have hzp : z ^ p = 1 := by
    apply sub_eq_zero.mp
    have hq0 : AdjoinRoot.mk q ((X : Polynomial (ZMod n)) ^ p - 1) = 0 :=
      AdjoinRoot.mk_self
    simpa only [map_sub, map_pow, map_one, z] using hq0
  have heval (w : Q) (hw : w ^ p = 1) : (w - 1) ^ n = w ^ n - 1 := by
    obtain ⟨c, hc⟩ := hdiv
    let e : Polynomial (ZMod n) →+* Q := Polynomial.eval₂RingHom (AdjoinRoot.of q) w
    have heX : e X = w := Polynomial.eval₂_X _ _
    have hh := congrArg e hc
    apply sub_eq_zero.mp
    simpa only [map_sub, map_pow, map_one, map_mul, heX, hw, sub_self,
      pow_two, zero_mul] using hh
  let v : Q := z ^ (p - 1)
  have hzv : z * v = 1 := by
    calc
      z * v = z ^ ((p - 1) + 1) := (pow_succ' z (p - 1)).symm
      _ = 1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), hzp]
  have hvp : v ^ p = 1 := by
    change (z ^ (p - 1)) ^ p = 1
    rw [← pow_mul, Nat.mul_comm (p - 1) p, pow_mul, hzp, one_pow]
  have hrec : (1 - z) ^ n = 1 - z ^ n := by
    calc
      (1 - z) ^ n = (z * (v - 1)) ^ n := by rw [mul_sub, hzv, mul_one]
      _ = z ^ n * (v - 1) ^ n := mul_pow z (v - 1) n
      _ = z ^ n * (v ^ n - 1) := by rw [heval v hvp]
      _ = 1 - z ^ n := by rw [mul_sub, ← mul_pow, hzv, one_pow, mul_one]
  have hsign : (1 - z) ^ n = (z - 1) ^ n := by
    rw [show (1 - z : Q) = -(z - 1) by ring, he.neg_pow]
  have htw : (2 : Q) * (z ^ n - 1) = 0 := by
    calc
      _ = (z ^ n - 1) - (1 - z ^ n) := by ring
      _ = 0 := sub_eq_zero.mpr ((heval z hzp).symm.trans (hsign.symm.trans hrec))
  have hr : 0 < n % p := by
    by_contra! hh
    have hpn : p ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have hpg : p ∣ n.gcd p := Nat.dvd_gcd hpn (dvd_refl p)
    have hcop' : n.gcd p = 1 := by
      first | exact hcop | simpa only [Nat.gcd_comm] using hcop
    rw [hcop'] at hpg
    have := Nat.le_of_dvd (by omega : 0 < 1) hpg
    omega
  have hmod : z ^ (n % p) = z ^ n := by
    calc
      _ = z ^ (n % p) * (z ^ p) ^ (n / p) := by rw [hzp, one_pow, mul_one]
      _ = z ^ (n % p + p * (n / p)) := by rw [pow_add, pow_mul]
      _ = _ := by rw [Nat.mod_add_div]
  let g : Polynomial (ZMod n) := C 2 * (X ^ (n % p) - 1)
  have htwo : (2 : ZMod n) ≠ 0 := by
    intro hzero
    have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using hzero)
    have := Nat.le_of_dvd (by omega : 0 < 2) hd
    omega
  have hg0 : g ≠ 0 := by
    intro hzero
    have hc : g.coeff 0 = -(2 : ZMod n) := by
      simp [g, Polynomial.coeff_X_pow, hr.ne]
    exact htwo (neg_eq_zero.mp (hc.symm.trans (by rw [hzero]; simp)))
  have heg : g.natDegree ≤ n % p := by
    calc
      _ ≤ (C (2 : ZMod n)).natDegree + (X ^ (n % p) - 1 : Polynomial (ZMod n)).natDegree :=
        Polynomial.natDegree_mul_le
      _ = n % p := by
        rw [Polynomial.natDegree_C, zero_add, ← Polynomial.C_1]
        exact Polynomial.natDegree_X_pow_sub_C
  have hqdeg : q.natDegree = p := by
    change (X ^ p - 1 : Polynomial (ZMod n)).natDegree = p
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_X_pow_sub_C
  have hmon : q.Monic := Polynomial.monic_X_pow_sub_C (1 : ZMod n) hp0.ne'
  have hglt : g.natDegree < q.natDegree := by
    rw [hqdeg]
    exact lt_of_le_of_lt heg (Nat.mod_lt _ hp0)
  have hgq : AdjoinRoot.mk q g = 0 := by
    calc
      _ = (2 : Q) * (z ^ (n % p) - 1) := by simp [g, z, map_ofNat]
      _ = 0 := by rw [hmod]; exact htw
  exact (AdjoinRoot.mk_ne_zero_of_natDegree_lt hmon hg0 hglt hgq).elim

