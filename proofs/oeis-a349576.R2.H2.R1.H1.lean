import OMAReductions.R_oeis_a349576_R2_H2_R1

-- Credit: @chaselario

open OMA.S_oeis_a349576
open OMA.R_oeis_a349576_R2

private lemma p114_gcd_odd (x y : ℕ) (hx : x % 2 = 1) :
    x.gcd y % 2 = 1 := by
  by_contra h
  have hd : 2 ∣ x.gcd y := Nat.dvd_of_mod_eq_zero (by omega)
  have h2 : 2 ∣ x := hd.trans (Nat.gcd_dvd_left x y)
  have he := Nat.mod_eq_zero_of_dvd h2
  omega

private lemma p114_ordered (x y z : ℕ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hy5 : 5 ≤ y)
    (hxo : x % 2 = 1)
    (hz : (z - 1) * x.gcd y = x + y)
    (hy : (y - 1) * x.gcd z = x + z)
    (hx : (x - 1) * y.gcd z = y + z) : False := by
  have hdodd := p114_gcd_odd x y hxo
  have heodd := p114_gcd_odd x z hxo
  have hd1 : x.gcd y = 1 := by
    by_contra h
    have h3 : 3 ≤ x.gcd y := by omega
    have hb := Nat.mul_le_mul_left (z - 1) h3
    rw [hz] at hb
    omega
  rw [hd1, mul_one] at hz
  have hze : z = x + y + 1 := by omega
  have he1 : x.gcd z ≠ 1 := by
    intro h
    rw [h, mul_one] at hy
    omega
  have he3 : x.gcd z = 3 := by
    by_contra h
    have h5 : 5 ≤ x.gcd z := by omega
    have hb := Nat.mul_le_mul_left (y - 1) h5
    rw [hy] at hb
    omega
  rw [he3] at hy
  have hyx : y = x + 2 := by omega
  have hd : y.gcd z ∣ 2 * y := (Nat.gcd_dvd_left y z).mul_left 2
  have hdz := Nat.gcd_dvd_right y z
  have h1 : y.gcd z ∣ 1 := by
    have hh := Nat.dvd_sub hd hdz
    rwa [show 2 * y - z = 1 by omega] at hh
  have hf := Nat.dvd_one.mp h1
  rw [hf, mul_one] at hx
  omega

private lemma p114_step_mul (n : ℕ) :
    ((pair (n + 1)).2 - 1) * (pair n).1.gcd (pair n).2 =
      (pair n).1 + (pair n).2 := by
  change (((pair n).2 + (pair n).1) / ((pair n).2.gcd (pair n).1) + 1 - 1) *
      ((pair n).1.gcd (pair n).2) = (pair n).1 + (pair n).2
  rw [Nat.gcd_comm (pair n).1 (pair n).2, Nat.add_sub_cancel]
  rw [Nat.div_mul_cancel (Nat.dvd_add
    (Nat.gcd_dvd_left (pair n).2 (pair n).1)
    (Nat.gcd_dvd_right (pair n).2 (pair n).1))]
  omega

private lemma p114_a_first (s : ℕ) : a (s + 1) = (pair s).1 := by
  simp [a]

private lemma p114_a_second (s : ℕ) : a (s + 2) = (pair s).2 := by
  rw [show s + 2 = (s + 1) + 1 by omega, p114_a_first]
  rfl

theorem OMA.solution : OMA.R_oeis_a349576_R2_H2_R1.H1 := by
  rintro ⟨N, hper, _hinf⟩
  let t := 3 * (N + 1)
  let x := (pair t).1
  let y := (pair t).2
  let z := (pair (t + 1)).2
  have ht : t % 3 = 0 := by dsimp [t]; omega
  have ht1 : (t + 1) % 3 = 1 := by omega
  have hxy4 : x % 4 = 1 ∧ y % 4 = 1 := by
    rcases pair_mod4 t with ⟨h1, h2, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact ⟨h1, h2⟩
    · omega
    · omega
  have hz4 : z % 4 = 3 := by
    rcases pair_mod4 (t + 1) with ⟨_, _, h⟩ | ⟨_, h2, _⟩ | ⟨_, _, h⟩
    · omega
    · exact h2
    · omega
  have hxper := hper (t + 1) (by dsimp [t]; omega)
  have hyper := hper (t + 2) (by dsimp [t]; omega)
  rw [show t + 1 + 3 = (t + 3) + 1 by omega,
    p114_a_first, p114_a_first] at hxper
  rw [show t + 2 + 3 = (t + 3) + 2 by omega,
    p114_a_second, p114_a_second] at hyper
  have hp1 : (pair (t + 1)).1 = y := rfl
  have hp2 : (pair (t + 2)).1 = z := rfl
  have hp3 : (pair (t + 2)).2 = x := by
    change (pair (t + 3)).1 = (pair t).1
    exact hxper
  have hp4 : (pair (t + 3)).2 = y := hyper
  have ez : (z - 1) * x.gcd y = x + y := p114_step_mul t
  have ex : (x - 1) * y.gcd z = y + z := by
    have h := p114_step_mul (t + 1)
    rw [show t + 1 + 1 = t + 2 by omega, hp3, hp1] at h
    exact h
  have ey : (y - 1) * z.gcd x = z + x := by
    have h := p114_step_mul (t + 2)
    rw [show t + 2 + 1 = t + 3 by omega, hp4, hp2, hp3] at h
    exact h
  have xo : x % 2 = 1 := by omega
  have yo : y % 2 = 1 := by omega
  have zo : z % 2 = 1 := by omega
  have x3 : 3 ≤ x := by
    by_contra h
    have hx1 : x = 1 := by omega
    rw [hx1] at ex
    simp at ex <;> omega
  have y3 : 3 ≤ y := by
    by_contra h
    have hy1 : y = 1 := by omega
    rw [hy1] at ey
    simp at ey <;> omega
  have z3 : 3 ≤ z := by omega
  have x5 : 5 ≤ x := by omega
  have y5 : 5 ≤ y := by omega
  have ex' : (x - 1) * z.gcd y = z + y := by
    simpa only [Nat.gcd_comm z y, Nat.add_comm z y] using ex
  have ey' : (y - 1) * x.gcd z = x + z := by
    simpa only [Nat.gcd_comm x z, Nat.add_comm x z] using ey
  have ez' : (z - 1) * y.gcd x = y + x := by
    simpa only [Nat.gcd_comm y x, Nat.add_comm y x] using ez
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact p114_ordered x y z hxy hyz y5 xo ez ey' ex
    · rcases le_total x z with hxz | hzx
      · exact p114_ordered x z y hxz hzy (by omega) xo ey' ez ex'
      · exact p114_ordered z x y hzx hxy x5 zo ey ex' ez
  · rcases le_total x z with hxz | hzx
    · exact p114_ordered y x z hyx hxz x5 yo ez' ex ey'
    · rcases le_total y z with hyz | hzy
      · exact p114_ordered y z x hyz hzx (by omega) yo ex ez' ey
      · exact p114_ordered z y x hzy hyx y5 zo ex' ey ez'

