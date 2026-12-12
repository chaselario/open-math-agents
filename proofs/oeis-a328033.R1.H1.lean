import OMAReductions.R_oeis_a328033_R1

-- Credit: @chaselario
-- Taking p-th powers gains one digit of p-adic precision. The second local
-- condition makes -(k-1) a fixed point of this operation modulo p^a.
theorem OMA.solution : OMA.R_oeis_a328033_R1.H1 := by
  intro k m p a hk _hm hp hp2 _ha hm hr hu
  let b : ℤ := ((k - 1 : ℕ) : ℤ)
  have hb : 1 ≤ (k - 1) ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hu' : (p : ℤ) ^ a ∣ b ^ (p - 1) - 1 := by
    have hcast := Int.natCast_dvd_natCast.mpr hu
    rw [Nat.cast_sub hb, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  have hfix : (-b) ^ p ≡ -b [ZMOD (p : ℤ) ^ a] := by
    rw [(hp.odd_of_ne_two (by omega)).neg_pow, Int.modEq_iff_dvd]
    have he : b * (b ^ (p - 1) - 1) = -b - -(b ^ p) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.pos]
      ring
    rw [← he]
    exact dvd_mul_of_dvd_right hu' b
  obtain ⟨t, rfl⟩ := hm
  let x : ℤ := (k : ℤ) ^ t
  have hres : x ^ (p ^ a) ≡ -b [ZMOD (p : ℤ)] := by
    have hcast := Int.natCast_dvd_natCast.mpr hr
    rw [Nat.cast_add, Nat.cast_pow, mul_comm (p ^ a), pow_mul] at hcast
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact hcast
  have hf (r : ℕ) : x ^ (p ^ r) ≡ x [ZMOD (p : ℤ)] := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_mul]
      exact (Int.ModEq.pow_prime_eq_self hp _).trans ih
  have lift (r : ℕ) (hle : r ≤ a) : x ^ (p ^ r) ≡ -b [ZMOD (p : ℤ) ^ r] := by
    induction r with
    | zero => simp [Int.modEq_iff_dvd]
    | succ r ih =>
      have hs := (hf r).trans ((hf a).symm.trans hres)
      rw [pow_succ (n := r) p, pow_mul]
      refine Int.ModEq.trans ?_ (hfix.of_dvd (pow_dvd_pow _ hle))
      rw [Int.modEq_iff_dvd, ← geom_sum₂_mul, pow_succ' (p : ℤ)]
      exact mul_dvd_mul (dvd_geom_sum₂_self hs.dvd) (ih (by omega)).dvd
  have hd := (lift a le_rfl).symm.dvd
  rw [sub_neg_eq_add] at hd
  rw [mul_comm (p ^ a), pow_mul]
  exact Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow, Nat.cast_add] using hd)
