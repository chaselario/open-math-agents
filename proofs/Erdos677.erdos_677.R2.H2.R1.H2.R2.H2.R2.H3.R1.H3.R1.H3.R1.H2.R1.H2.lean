import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds

-- Credit: @chaselario
-- The parent reduction cites @Ethan-prog-netizen's existing linear-shift
-- result. Here the shift-window bound and binomial divisibility give
-- a direct Mathlib proof for the specialized exponent threshold.

namespace OMA.Erdos677LinearShift
open Finset
open OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1

private theorem small_lcm (m n k C : ℕ) (hmn : n+k ≤ m) (hC : m ≤ n+C*k)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    Finset.lcmInterval m k ≤ ((C+1)*k)^((C+1)*k) := by
  let B := (C+1)*k
  have hdvd : Finset.lcmInterval m k ∣ Finset.lcmInterval 0 B := by
    apply (Nat.factorization_le_iff_dvd (ne_of_gt (lcmInterval_pos m k))
      (ne_of_gt (lcmInterval_pos 0 B))).mp
    intro p
    by_cases hp : p.Prime
    · let e := (Finset.lcmInterval m k).factorization p
      change e ≤ (Finset.lcmInterval 0 B).factorization p
      by_cases h0 : e = 0
      · omega
      have hpow : p^e ∣ Finset.lcmInterval m k :=
        (hp.pow_dvd_iff_le_factorization (ne_of_gt (lcmInterval_pos m k))).mpr le_rfl
      obtain ⟨i,hi,hpi⟩ := ((prime_pow_dvd_lcmInterval_iff hp).mp hpow).resolve_left h0
      have hpow' : p^e ∣ Finset.lcmInterval n k := by
        rw [← heq]
        exact hpow
      obtain ⟨j,hj,hpj⟩ := ((prime_pow_dvd_lcmInterval_iff hp).mp hpow').resolve_left h0
      let d := (m+i)-(n+j)
      simp only [mem_Ioc] at hi hj
      have hd : d ∈ Ioc 0 B := by
        apply mem_Ioc.mpr
        dsimp [d,B]
        rw [Nat.add_mul,one_mul]
        omega
      have hdd : d ∣ Finset.lcmInterval 0 B := by
        change d ∣ (Ioc 0 (0+B)).lcm id
        rcases Finset.dvd_lcm (f:=id) hd with ⟨q, hq⟩; exact ⟨q, by simpa only [Nat.zero_add, id] using hq⟩
      exact (hp.pow_dvd_iff_le_factorization (ne_of_gt (lcmInterval_pos 0 B))).mp
        (dvd_trans (Nat.dvd_sub hpi hpj) hdd)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hprod : Finset.lcmInterval 0 B ∣ ∏ i ∈ Ioc 0 B,i := by
    change (Ioc 0 (0+B)).lcm id ∣ _
    rw [Nat.zero_add]
    exact Finset.lcm_dvd (fun i hi => Finset.dvd_prod_of_mem id hi)
  have hpos : 0 < ∏ i ∈ Ioc 0 B,i :=
    Finset.prod_pos (fun i hi => (mem_Ioc.mp hi).1)
  have hbound : (∏ i ∈ Ioc 0 B,i) ≤ B^B := by
    calc
      (∏ i ∈ Ioc 0 B,i) ≤ ∏ i ∈ Ioc 0 B,B :=
        Finset.prod_le_prod' (fun i hi => (mem_Ioc.mp hi).2)
      _ = B^B := by rw [Finset.prod_const,Nat.card_Ioc,Nat.sub_zero]
  exact (Nat.le_of_dvd (lcmInterval_pos 0 B) hdvd).trans
    ((Nat.le_of_dvd hpos hprod).trans hbound)

private theorem choose_dvd (m k L : ℕ) (hL : 0 < L)
    (hmem : ∀ j : ℕ, 0 < j → j ≤ k → m+j ∣ L) : (m+k).choose k ∣ L := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_pos (by omega : k ≤ m+k)).ne' hL.ne').mp
  intro p hp
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (m+k)))]
  calc
    _ ≤ (Finset.Icc 1 (L.factorization p)).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hi, hcarry⟩ := Finset.mem_filter.mp hi
      have hil := (Finset.mem_Ico.mp hi).1
      let q := p^i
      have hq : 0 < q := pow_pos hp.pos _
      change q ≤ k % q + m % q at hcarry
      let j := q - m%q
      have hm := Nat.mod_lt m hq
      have hj : 0 < j := by dsimp [j]; omega
      have hjk : j ≤ k := by dsimp [j]; have := Nat.mod_le k q; omega
      have hqdiv : q ∣ m+j := by
        refine ⟨m/q+1, ?_⟩
        rw [Nat.mul_add, Nat.mul_one]
        have hd := Nat.div_add_mod m q
        dsimp [j]
        omega
      exact Finset.mem_Icc.mpr ⟨hil,
        (hp.pow_dvd_iff_le_factorization hL.ne').mp (hqdiv.trans (hmem j hj hjk))⟩
    _ = _ := by simp [Nat.card_Icc]

private theorem large_lcm (m k : ℕ) :
    (m+1)^k ≤ Finset.lcmInterval m k * k^k := by
  have hmem : ∀ j : ℕ, 0 < j → j ≤ k → m+j ∣ Finset.lcmInterval m k := by
    intro j hj hjk
    change m+j ∣ (Ioc m (m+k)).lcm id
    exact Finset.dvd_lcm (mem_Ioc.mpr ⟨by omega,by omega⟩)
  have hc := Nat.pow_sub_le_descFactorial (m+k) k
  rw [show m+k+1-k=m+1 by omega, Nat.descFactorial_eq_factorial_mul_choose] at hc
  have hd := Nat.le_of_dvd (lcmInterval_pos m k)
    (choose_dvd m k (Finset.lcmInterval m k) (lcmInterval_pos m k) hmem)
  exact hc.trans (by
    rw [mul_comm k.factorial]
    exact Nat.mul_le_mul hd (Nat.factorial_le_pow k))

theorem linear (m n k C : ℕ) (hk : C+1 ≤ k) (hk2 : 2 ≤ k)
    (hmn : n+k ≤ m) (hshift : m ≤ n+C*k) (hlarge : k^(2*(C+1)+2) < m+k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  let t := C+1
  change k^(2*t+2) < m+k at hlarge
  have hL : Finset.lcmInterval m k ≤ (t*k)^(t*k) :=
    small_lcm m n k C hmn hshift heq
  have hsq : t*k ≤ k^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right k hk
  have hU : Finset.lcmInterval m k ≤ (k^2)^(t*k) :=
    hL.trans (Nat.pow_le_pow_left hsq _)
  have hkp : k ≤ k^(2*t+1) := by
    calc
      k = k^1 := (pow_one k).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : 2*k^(2*t+1) ≤ k^(2*t+1)*k := by
    rw [Nat.mul_comm 2 (k^(2*t+1))]
    exact Nat.mul_le_mul_left (k^(2*t+1)) hk2
  have hstep : k^(2*t+1)+k ≤ k^(2*t+2) := by
    rw [show 2*t+2=(2*t+1)+1 by omega, pow_succ k (2*t+1)]
    omega
  have hbig : k^(2*t+1) < m+1 := by omega
  have hstrict : (k^(2*t+1))^k < (m+1)^k :=
    Nat.pow_lt_pow_left hbig (by omega)
  have htotal : (m+1)^k ≤ (k^(2*t+1))^k := by
    calc
      (m+1)^k ≤ Finset.lcmInterval m k * k^k := large_lcm m k
      _ ≤ (k^2)^(t*k) * k^k := Nat.mul_le_mul_right _ hU
      _ = k^(2*(t*k)+k) := by rw [← pow_mul, ← pow_add]
      _ = k^((2*t+1)*k) := by congr 1; ring
      _ = (k^(2*t+1))^k := pow_mul _ _ _
  exact (not_lt_of_ge htotal) hstrict

end OMA.Erdos677LinearShift

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro m n k hk hn hmn hm hshift hlarge
  exact OMA.Erdos677LinearShift.linear m n k 3 (by omega) (by omega)
    hmn hshift (by simpa only [show (2:ℕ)*(3+1)+2 = 10 by decide] using hlarge)
