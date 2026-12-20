import OMAReductions.R_oeis_a245204_R1

-- Credit: @chaselario

open Finset

private def recip (r : ℕ) : ℚ := ∑ j ∈ Icc 1 r, 1 / (j : ℚ)^2
private def alt (r : ℕ) : ℚ := ∑ j ∈ Icc 1 r, (-1 : ℚ)^j / (j : ℚ)^2
private def bcoeff (p r : ℕ) : ℤ :=
  (-1 : ℤ)^r * ((p - 1).choose r : ℤ) * ((p + r).choose r : ℤ)

private theorem recip_step (r : ℕ) :
    recip (r + 1) = recip r + 1 / ((r + 1 : ℕ) : ℚ)^2 := by
  exact sum_Icc_succ_top (by omega : 1 ≤ r + 1) _

private theorem alt_step (r : ℕ) :
    alt (r + 1) = alt r + (-1 : ℚ)^(r + 1) / ((r + 1 : ℕ) : ℚ)^2 := by
  exact sum_Icc_succ_top (by omega : 1 ≤ r + 1) _

-- Only the even terms survive the sum of the two harmonic sums.
private theorem pair_recip (r : ℕ) : 2 * recip r + 2 * alt r = recip (r / 2) := by
  induction r with
  | zero => norm_num [recip, alt]
  | succ r ih =>
    rw [recip_step, alt_step]
    by_cases he : (r + 1) % 2 = 0
    · have hd : (r + 1) / 2 = r / 2 + 1 := by omega
      have heq : r + 1 = 2 * (r / 2 + 1) := by omega
      have hs : (-1 : ℚ)^(r + 1) = 1 := by rw [heq, pow_mul]; norm_num
      have heqQ : ((r + 1 : ℕ) : ℚ) = 2 * ((r / 2 + 1 : ℕ) : ℚ) := by
        exact_mod_cast heq
      have hc : 2 * (1 / ((r + 1 : ℕ) : ℚ)^2) +
          2 * (1 / ((r + 1 : ℕ) : ℚ)^2) = 1 / ((r / 2 + 1 : ℕ) : ℚ)^2 := by
        rw [heqQ]
        have hn : ((r / 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
        <;> ring
      rw [hs, hd, recip_step]
      linear_combination ih + hc
    · have hd : (r + 1) / 2 = r / 2 := by omega
      have heq : r + 1 = 2 * (r / 2) + 1 := by omega
      have hs : (-1 : ℚ)^(r + 1) = -1 := by rw [heq, pow_succ, pow_mul]; norm_num
      rw [hd, hs]
      linear_combination ih

private def localRat (p : ℤ) (hp : Prime p) : Subring ℚ where
  carrier := {q | ∃ a b : ℤ, ¬ p ∣ b ∧ q = (a : ℚ) / (b : ℚ)}
  zero_mem' := ⟨0, 1, hp.not_dvd_one, by norm_num⟩
  one_mem' := ⟨1, 1, hp.not_dvd_one, by norm_num⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by push_cast; ring⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast show b ≠ 0 from fun e => hb (by simp [e])
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast show d ≠ 0 from fun e => hd (by simp [e])
    refine ⟨a*d+c*b, b*d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
    push_cast
    field_simp <;> ring
  mul_mem' := by
    rintro x y ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a*c, b*d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
    push_cast
    exact div_mul_div_comm _ _ _ _

private theorem bcoeff_step (p r : ℕ) (hr : r + 1 < p) :
    (bcoeff p (r + 1) : ℚ) =
      (bcoeff p r : ℚ) * (1 - (p : ℚ)^2 / ((r + 1 : ℕ) : ℚ)^2) := by
  have h1N := Nat.choose_succ_right_eq (p-1) r
  have h2N : (p+r+1).choose (r+1) * (r+1) = (p+r).choose r * (p+r+1) :=
    (Nat.choose_succ_right_eq (p+r+1) r).trans (Nat.choose_mul_succ_eq (p+r) r).symm
  have h1 : ((p-1).choose (r+1) : ℚ) * ((r:ℚ)+1) =
      ((p-1).choose r : ℚ) * ((p:ℚ)-1-r) := by
    have h : ((p-1).choose (r+1) : ℚ) * ((r:ℚ)+1) =
        ((p-1).choose r : ℚ) * (((p-1-r : ℕ) : ℚ)) := by exact_mod_cast h1N
    rw [Nat.cast_sub (show r ≤ p-1 by omega), Nat.cast_sub (show 1 ≤ p by omega)] at h
    simpa using h
  have h2 : ((p+r+1).choose (r+1) : ℚ) * ((r:ℚ)+1) =
      ((p+r).choose r : ℚ) * ((p:ℚ)+r+1) := by exact_mod_cast h2N
  have hpos : (r : ℚ)+1 ≠ 0 := by positivity
  have hprod : ((p-1).choose (r+1) : ℚ) * ((p+r+1).choose (r+1) : ℚ) *
      ((r : ℚ) + 1)^2 =
      ((p-1).choose r : ℚ) * ((p+r).choose r : ℚ) *
        ((p : ℚ)^2 - ((r : ℚ) + 1)^2) := by
    have hh := congrArg₂ (· * ·) h1 h2
    linear_combination hh
  have hq := (eq_div_iff (pow_ne_zero 2 hpos)).2 hprod
  have hnorm :
      ((p : ℚ)^2 - ((r : ℚ) + 1)^2) / ((r : ℚ) + 1)^2 =
        (p : ℚ)^2 / ((r : ℚ) + 1)^2 - 1 := by
    rw [sub_div, div_self (pow_ne_zero 2 hpos)]
  simp only [bcoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  calc
    (-1 : ℚ)^(r+1) * ((p-1).choose (r+1) : ℚ) * ((p+r+1).choose (r+1) : ℚ) =
        -((-1 : ℚ)^r) * (((p-1).choose (r+1) : ℚ) * ((p+r+1).choose (r+1) : ℚ)) := by
      rw [pow_succ (-1 : ℚ) r]
      ring
    _ = _ := by
      rw [hq, mul_div_assoc, hnorm]
      ring

private theorem bcoeff_expansion {p : ℕ} (hp : p.Prime) (r : ℕ) (hr : r < p) :
    let R := localRat (p : ℤ) (Nat.prime_iff_prime_int.mp hp)
    recip r ∈ R ∧ ∃ c : ℚ, c ∈ R ∧
      (bcoeff p r : ℚ) = 1 - (p : ℚ)^2 * recip r + (p : ℚ)^4 * c := by
  let hP := Nat.prime_iff_prime_int.mp hp
  let R := localRat (p : ℤ) hP
  change recip r ∈ R ∧ ∃ c : ℚ, c ∈ R ∧ _
  have hPmem : (p : ℚ) ∈ R := natCast_mem R p
  induction r with
  | zero =>
    have hz : recip 0 = 0 := by norm_num [recip]
    refine ⟨hz.symm ▸ R.zero_mem, 0, R.zero_mem, ?_⟩
    simp [bcoeff, hz]
  | succ r ih =>
    obtain ⟨hh, c, hc, hb⟩ := ih (by omega)
    let t : ℚ := 1 / ((r + 1 : ℕ) : ℚ)^2
    have hn : ¬ (p : ℤ) ∣ ((r+1 : ℕ) : ℤ) := by
      intro hd
      have hd' : p ∣ r + 1 := by exact_mod_cast hd
      have := Nat.le_of_dvd (Nat.succ_pos r) hd'
      omega
    have ht : t ∈ R := by
      refine ⟨1, (((r+1 : ℕ) : ℤ)^2), ?_, ?_⟩
      · exact fun h => hn ((hP.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp h)
      · simp only [t, Int.cast_one, Int.cast_pow, Int.cast_natCast]
    have hr' : recip (r + 1) = recip r + t := recip_step r
    refine ⟨hr'.symm ▸ R.add_mem hh ht,
      c + recip r * t - (p : ℚ)^2 * c * t, ?_, ?_⟩
    · exact R.sub_mem (R.add_mem hc (R.mul_mem hh ht))
        (R.mul_mem (R.mul_mem (R.pow_mem hPmem 2) hc) ht)
    · rw [bcoeff_step p r hr, hb, hr']
      change (1 - (p : ℚ)^2 * recip r + (p : ℚ)^4 * c) * (1 - (p : ℚ)^2 / ((r + 1 : ℕ) : ℚ)^2) =
        1 - (p : ℚ)^2 * (recip r + t) + (p : ℚ)^4 * (c + recip r * t - (p : ℚ)^2 * c * t)
      dsimp [t]
      ring

theorem OMA.solution : OMA.R_oeis_a245204_R1.H2 := by
  intro p hp hp5
  let hP := Nat.prime_iff_prime_int.mp hp
  let R := localRat (p : ℤ) hP
  let P : ℚ := p
  let A := alt (p / 4)
  let z : ℤ := (bcoeff p (p / 8) - bcoeff p (p / 4)^2) * (A.den : ℤ) +
    (p : ℤ)^2 * (2 * A.num)
  change (p : ℤ)^3 ∣ z
  have hp4 : p / 4 < p := by omega
  have hp8 : p / 8 < p := by omega
  obtain ⟨h4, c4, hc4, hb4⟩ := bcoeff_expansion hp (p/4) hp4
  obtain ⟨_, c8, hc8, hb8⟩ := bcoeff_expansion hp (p/8) hp8
  have hPmem : P ∈ R := natCast_mem R p
  have htwo : (2 : ℚ) ∈ R := by simpa using natCast_mem R 2
  let E : ℚ := c8 - recip (p/4)^2 - 2*c4 + 2*P^2*recip (p/4)*c4 - P^4*c4^2
  have hE : E ∈ R := by
    exact R.sub_mem
      (R.add_mem
        (R.sub_mem (R.sub_mem hc8 (R.pow_mem h4 2)) (R.mul_mem htwo hc4))
        (R.mul_mem (R.mul_mem (R.mul_mem htwo (R.pow_mem hPmem 2)) h4) hc4))
      (R.mul_mem (R.pow_mem hPmem 4) (R.pow_mem hc4 2))
  have hPair : 2 * recip (p/4) + 2 * A = recip (p/8) := by
    simpa only [show (p / 4) / 2 = p / 8 by omega] using pair_recip (p/4)
  have hdiff : (bcoeff p (p/8) : ℚ) - (bcoeff p (p/4) : ℚ)^2 + P^2 * (2 * A) =
      P^4 * E := by
    rw [hb8, hb4]
    dsimp only [E, P]
    linear_combination ((p : ℚ)^2) * hPair
  have hden : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_nz
  have hnum : A * (A.den : ℚ) = (A.num : ℚ) := by
    have hcast : (A.num : ℚ) / (A.den : ℚ) = A := by
      simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.num_divInt_den A
    exact ((div_eq_iff hden).mp hcast).symm
  have hzQ : (z : ℚ) = P^4 * E * (A.den : ℚ) := by
    change ((z : ℤ) : ℚ) = _
    dsimp only [z, P]
    push_cast
    linear_combination (A.den : ℚ) * hdiff - (2 * (p : ℚ)^2) * hnum
  change ∃ c d : ℤ, ¬ (p : ℤ) ∣ d ∧ E = (c : ℚ) / (d : ℚ) at hE
  obtain ⟨c, d, hd, he⟩ := hE
  have hd0 : (d : ℚ) ≠ 0 := by
    exact_mod_cast show d ≠ 0 from fun e => hd (by simp [e])
  have hh : (z : ℚ) = ((p : ℚ)^4 * (c : ℚ) * (A.den : ℚ)) / (d : ℚ) := by
    rw [hzQ, he]
    dsimp only [P]
    ring
  have hZ : z*d = (p : ℤ)^4*c*(A.den : ℤ) := by
    exact_mod_cast (eq_div_iff hd0).mp hh
  apply hP.pow_dvd_of_dvd_mul_left 3 hd
  refine ⟨(p : ℤ)*c*(A.den : ℤ), ?_⟩
  rw [mul_comm d z, hZ]
  ring
