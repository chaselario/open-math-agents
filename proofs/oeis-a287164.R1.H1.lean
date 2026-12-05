import OMAReductions.R_oeis_a287164_R1

-- Step oeis-a287164.R1.H1: a prime `p ≡ 1, 9 (mod 20)` has the form `x^2 + 5 y^2`.
-- Proof: `-5` is a square mod `p` (quadratic reciprocity), so Thue's lemma `thue` from the
-- reduction gives `x^2 + 5 y^2 = k p` with `0 < k < 6`. `k = 2, 3` are impossible mod 20,
-- `k = 4` forces `x, y` even and `k = 5` forces `5 ∣ x`, both descending to `k = 1`.

namespace OMAa287164R1H1

open OMA.R_oeis_a287164_R1

theorem sqmod (x n : ℕ) : x ^ 2 % (4 * n) = (x % (2 * n)) ^ 2 % (4 * n) := by
  conv_lhs => rw [← Nat.div_add_mod x (2 * n)]
  rw [show (2 * n * (x / (2 * n)) + x % (2 * n)) ^ 2 = (x % (2 * n)) ^ 2 +
      4 * n * (n * (x / (2 * n)) ^ 2 + (x / (2 * n)) * (x % (2 * n))) by ring,
    Nat.add_mul_mod_self_left]

theorem neg_five {p : ℕ} [Fact p.Prime] (h20 : p % 20 = 1 ∨ p % 20 = 9) :
    IsSquare ((-5 : ℤ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).one_lt.ne'
  have hp5 : p ≠ 5 := by omega
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hne : ((-5 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h5 : (p : ℤ) ∣ 5 := by simpa using h
    have h5' : p ∣ 5 := by exact_mod_cast h5
    rcases (Nat.dvd_prime (by norm_num)).1 h5' with h' | h'
    · exact hp1 h'
    · exact hp5 h'
  rw [← legendreSym.eq_one_iff p hne]
  have e : (-5 : ℤ) = -1 * 5 := by norm_num
  have hq := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  have hm := legendreSym.mod 5 (p : ℤ)
  push_cast at hq hm
  rw [e, legendreSym.mul, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four, hq, hm]
  have h1 : p % 2 ≠ 0 := by omega
  have h4 : p % 4 = 1 := by omega
  rw [if_neg h1, if_pos h4, one_mul]
  rcases h20 with h | h
  · have h3 : (p : ℤ) % 5 = 1 := by omega
    rw [h3]
    exact legendreSym.at_one 5
  · have h3 : (p : ℤ) % 5 = 4 := by omega
    rw [h3, show (4 : ℤ) = 2 ^ 2 by norm_num]
    refine legendreSym.sq_one' 5 ?_
    intro h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 5).1 h0
    norm_num at this

theorem rep (p : ℕ) (hp : p.Prime) (h20 : p % 20 = 1 ∨ p % 20 = 9) :
    ∃ x y : ℕ, x ^ 2 + 5 * y ^ 2 = p := by
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := neg_five h20
  have hr : p ∣ c.val ^ 2 + 5 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at hc ⊢
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := thue hp hr
  have hpos : 0 < x ^ 2 + 5 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk6 : k < 6 := by nlinarith
  have key : ∀ a : Fin 10, ∀ b : Fin 2, ∀ r ∈ [1, 9], ∀ j ∈ [2, 3],
      ((a : ℕ) ^ 2 % 20 + 5 * ((b : ℕ) ^ 2 % 4)) % 20 ≠ j * r % 20 := by decide +kernel
  have kx := sqmod x 5
  have ky := sqmod y 1
  have hr20 : p % 20 ∈ [1, 9] := by simp only [List.mem_cons, List.not_mem_nil]; omega
  have kk := key ⟨x % 10, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 2, Nat.mod_lt _ (by norm_num)⟩
    (p % 20) hr20
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp] at kk
  norm_num at kx ky
  interval_cases k
  · omega
  · exact ⟨x, y, by omega⟩
  · exfalso; omega
  · exfalso; omega
  · have kx2 := sqmod x 1
    have hx2 : x % 2 = 0 := by
      norm_num at kx2
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;>
        simp only [h, h'] at kx2 ky <;> omega
    have hy2 : y % 2 = 0 := by
      norm_num at kx2
      rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> simp only [hx2, h'] at kx2 ky <;> omega
    obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hx2
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hy2
    exact ⟨a, b, by nlinarith⟩
  · obtain ⟨a, rfl⟩ : 5 ∣ x := (Nat.prime_five).dvd_of_dvd_pow (show 5 ∣ x ^ 2 by omega)
    exact ⟨y, a, by nlinarith⟩

end OMAa287164R1H1

theorem OMA.solution : OMA.R_oeis_a287164_R1.H1 :=
  OMAa287164R1H1.rep
