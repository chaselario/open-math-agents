import OMAReductions.R_oeis_a287164_R1

-- Step oeis-a287164.R1.H2: a prime `p ≡ 1, 9, 11, 19 (mod 40)` has the form `x^2 + 10 y^2`.
-- Proof: `-10` is a square mod `p` (quadratic reciprocity), so Thue's lemma `thue` from the
-- reduction gives `x^2 + 10 y^2 = k p` with `0 < k < 11`. `k = 2, 3, 5, 6, 7, 8` are impossible
-- mod 80; `k = 4, 9, 10` force `2 ∣ x, y`, `3 ∣ x, y`, `10 ∣ x` and descend to `k = 1`.

namespace OMAa287164R1H2

open OMA.R_oeis_a287164_R1

theorem sqmod (x n : ℕ) : x ^ 2 % (4 * n) = (x % (2 * n)) ^ 2 % (4 * n) := by
  conv_lhs => rw [← Nat.div_add_mod x (2 * n)]
  rw [show (2 * n * (x / (2 * n)) + x % (2 * n)) ^ 2 = (x % (2 * n)) ^ 2 +
      4 * n * (n * (x / (2 * n)) ^ 2 + (x / (2 * n)) * (x % (2 * n))) by ring,
    Nat.add_mul_mod_self_left]

theorem neg_ten {p : ℕ} [Fact p.Prime]
    (h40 : p % 40 = 1 ∨ p % 40 = 9 ∨ p % 40 = 11 ∨ p % 40 = 19) :
    IsSquare ((-10 : ℤ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).one_lt.ne'
  have hp5 : p ≠ 5 := by omega
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hne : ((-10 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h5 : (p : ℤ) ∣ 10 := by simpa using h
    have h5' : p ∣ 10 := by exact_mod_cast h5
    have : p ≤ 10 := Nat.le_of_dvd (by norm_num) h5'
    have : p % 2 = 1 := by omega
    interval_cases p <;> simp_all
  rw [← legendreSym.eq_one_iff p hne]
  have e : (-10 : ℤ) = -2 * 5 := by norm_num
  have hq := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  have hm := legendreSym.mod 5 (p : ℤ)
  push_cast at hq hm
  rw [e, legendreSym.mul, legendreSym.at_neg_two hp2, ZMod.χ₈'_nat_eq_if_mod_eight, hq, hm]
  have h1 : p % 2 ≠ 0 := by omega
  have h8 : p % 8 = 1 ∨ p % 8 = 3 := by omega
  rw [if_neg h1, if_pos h8, one_mul]
  have h54 : (p : ℤ) % 5 = 1 ∨ (p : ℤ) % 5 = 4 := by omega
  rcases h54 with h3 | h3
  · rw [h3]
    exact legendreSym.at_one 5
  · rw [h3, show (4 : ℤ) = 2 ^ 2 by norm_num]
    refine legendreSym.sq_one' 5 ?_
    intro h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 5).1 h0
    norm_num at this

set_option maxHeartbeats 4000000 in
theorem key80 : ∀ a : Fin 40, ∀ b : Fin 4, ∀ r ∈ [1, 9, 11, 19, 41, 49, 51, 59],
    ∀ j ∈ [2, 3, 5, 6, 7, 8],
    ((a : ℕ) ^ 2 % 80 + 10 * ((b : ℕ) ^ 2 % 8)) % 80 ≠ j * r % 80 := by decide +kernel

theorem key3 : ∀ a : Fin 3, ((a : ℕ) ^ 2 % 3 = 0 ∧ (a : ℕ) = 0) ∨ (a : ℕ) ^ 2 % 3 = 1 := by
  decide

theorem rep (p : ℕ) (hp : p.Prime)
    (h40 : p % 40 = 1 ∨ p % 40 = 9 ∨ p % 40 = 11 ∨ p % 40 = 19) :
    ∃ x y : ℕ, x ^ 2 + 10 * y ^ 2 = p := by
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := neg_ten h40
  have hr : p ∣ c.val ^ 2 + 10 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at hc ⊢
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := thue hp hr
  have hpos : 0 < x ^ 2 + 10 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk11 : k < 11 := by nlinarith
  have key := key80
  have kx := sqmod x 20
  have ky := sqmod y 2
  have hr80 : p % 80 ∈ [1, 9, 11, 19, 41, 49, 51, 59] := by
    simp only [List.mem_cons, List.not_mem_nil]; omega
  have kk := key ⟨x % 40, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 4, Nat.mod_lt _ (by norm_num)⟩
    (p % 80) hr80
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp] at kk
  norm_num at kx ky
  interval_cases k
  · omega
  · exact ⟨x, y, by omega⟩
  · exfalso; omega
  · exfalso; omega
  · obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    have h1 : 2 * a ^ 2 + 5 * y ^ 2 = 2 * p := by nlinarith
    obtain ⟨b, rfl⟩ : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ y ^ 2 by omega)
    exact ⟨a, b, by nlinarith⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · have mx := Nat.pow_mod x 2 3
    have my := Nat.pow_mod y 2 3
    have k1 := key3 ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩
    have k2 := key3 ⟨y % 3, Nat.mod_lt _ (by norm_num)⟩
    simp only at k1 k2
    have hx3 : x % 3 = 0 ∧ y % 3 = 0 := by omega
    obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hx3.1
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hx3.2
    exact ⟨a, b, by nlinarith⟩
  · obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    have h1 : 2 * a ^ 2 + 5 * y ^ 2 = 5 * p := by nlinarith
    obtain ⟨b, rfl⟩ : 5 ∣ a := Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ a ^ 2 by omega)
    exact ⟨y, b, by nlinarith⟩

end OMAa287164R1H2

theorem OMA.solution : OMA.R_oeis_a287164_R1.H2 :=
  OMAa287164R1H2.rep
