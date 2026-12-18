import OMAStatements.S_oeis_a075789

/-!
# Reduction oeis-a075789.R1: eliminate all even-exponent pairs (2 ∣ i ∧ 2 ∣ j) mod 4; split remaining exponent parities

Every `n ∈ zeroIndices` satisfies `n % 4 = 2`. If both exponents `i = 2a` and `j = 2b` are even,
then `r^i = (r^a)^2` and `s^j = (s^b)^2` are both squares, whose difference modulo 4 lies in
`{0, 1, 3}`, never `2`. This eliminates the entire even-even case for all 14 indices inline in `main`.
What remains splits by which exponent is odd:

* `H1`: `i` is odd (`i % 2 = 1`);
* `H2`: `i` is even and `j` is odd (`i % 2 = 0 ∧ j % 2 = 1`).
-/

namespace OMA.R_oeis_a075789_R1

open OMA.S_oeis_a075789

/-- No n ∈ zeroIndices is r^i - s^j with i odd (and i, j > 1, r, s > 0). -/
def H1 : Prop :=
  ∀ n ∈ zeroIndices,
    ¬ ∃ r s i j : ℕ, 0 < r ∧ 0 < s ∧ 1 < i ∧ 1 < j ∧ i % 2 = 1 ∧ r ^ i = s ^ j + n

/-- No n ∈ zeroIndices is r^i - s^j with i even and j odd (and i, j > 1, r, s > 0). -/
def H2 : Prop :=
  ∀ n ∈ zeroIndices,
    ¬ ∃ r s i j : ℕ, 0 < r ∧ 0 < s ∧ 1 < i ∧ 1 < j ∧ i % 2 = 0 ∧ j % 2 = 1 ∧ r ^ i = s ^ j + n

theorem zeroIndices_mod_four : ∀ n ∈ zeroIndices, n % 4 = 2 := by
  decide

theorem sq_mod_four (x : ℕ) : (x ^ 2) % 4 = 0 ∨ (x ^ 2) % 4 = 1 := by
  have h : (x ^ 2) % 4 = ((x % 4) * (x % 4)) % 4 := by
    rw [Nat.pow_two, Nat.mul_mod]
  rw [h]
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hx with h0 | h1 | h2 | h3
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide

theorem no_even_even {n r s i j : ℕ} (hn : n % 4 = 2) (hi : i % 2 = 0) (hj : j % 2 = 0)
    (heq : r ^ i = s ^ j + n) : False := by
  have hi2 : r ^ i = (r ^ (i / 2)) ^ 2 := by
    rw [← Nat.pow_mul, show i / 2 * 2 = i by omega]
  have hj2 : s ^ j = (s ^ (j / 2)) ^ 2 := by
    rw [← Nat.pow_mul, show j / 2 * 2 = j by omega]
  rw [hi2, hj2] at heq
  have hr := sq_mod_four (r ^ (i / 2))
  have hs := sq_mod_four (s ^ (j / 2))
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075789.main := by
  intro h1 h2 n hn
  rintro ⟨r, s, i, j, hr, hs, hi, hj, heq⟩
  by_cases hi1 : i % 2 = 1
  · exact h1 n hn ⟨r, s, i, j, hr, hs, hi, hj, hi1, heq⟩
  · have hi0 : i % 2 = 0 := by omega
    by_cases hj1 : j % 2 = 1
    · exact h2 n hn ⟨r, s, i, j, hr, hs, hi, hj, hi0, hj1, heq⟩
    · have hj0 : j % 2 = 0 := by omega
      exact no_even_even (zeroIndices_mod_four n hn) hi0 hj0 heq

end OMA.R_oeis_a075789_R1
