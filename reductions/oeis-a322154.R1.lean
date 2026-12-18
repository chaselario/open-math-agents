import OMAStatements.S_oeis_a322154

/-!
# Reduction oeis-a322154.R1: rule out prime-power case n = 1 inline; split k = 5 vs. k ≥ 9

If `N = q^k * n^2` is an odd perfect number with `q ≡ k ≡ 1 (mod 4)`, then `n ≠ 0` (since `0 < N`),
`n` is odd (since `N` is odd), and `n ≠ 1` because no prime power `q^k` is perfect
(`σ(q^k) = (q^(k+1) - 1)/(q - 1) < 2 q^k` for `q ≥ 2`). Thus `3 ≤ n` is proved inline in `main`.
Since `k ≡ 1 (mod 4)`, either `k = 1` (done), `k = 5`, or `k ≥ 9`, splitting the open core into:

* `H1`: `k = 5` is impossible (for odd `n ≥ 3`);
* `H2`: `k ≥ 9` with `k ≡ 1 (mod 4)` is impossible (for odd `n ≥ 3`).
-/

namespace OMA.R_oeis_a322154_R1

open OMA.S_oeis_a322154

/-- No odd perfect number has Euler prime exponent k = 5. -/
def H1 : Prop :=
  ∀ N q n : ℕ, Nat.Perfect N → Odd N → q.Prime → q % 4 = 1 →
    3 ≤ n → Odd n → Nat.Coprime q n → N ≠ q ^ 5 * n ^ 2

/-- No odd perfect number has Euler prime exponent k ≥ 9 with k ≡ 1 (mod 4). -/
def H2 : Prop :=
  ∀ N q k n : ℕ, Nat.Perfect N → Odd N → q.Prime → q % 4 = 1 → 9 ≤ k → k % 4 = 1 →
    3 ≤ n → Odd n → Nat.Coprime q n → N ≠ q ^ k * n ^ 2

theorem not_perfect_prime_pow {q k : ℕ} (hq : q.Prime) : ¬ Nat.Perfect (q ^ k) := by
  intro hperf
  have hsig : ArithmeticFunction.sigma 1 (q ^ k) = 2 * q ^ k := by
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2] at hperf
    simpa [ArithmeticFunction.sigma_apply] using hperf
  have hsig_eq : (∑ i ∈ Finset.range (k + 1), (q : ℤ) ^ i) = 2 * (q : ℤ) ^ k := by
    have h1 := ArithmeticFunction.sigma_one_apply_prime_pow hq (i := k)
    rw [hsig] at h1
    exact_mod_cast h1.symm
  have hgeom : (∑ i ∈ Finset.range (k + 1), (q : ℤ) ^ i) * ((q : ℤ) - 1) = (q : ℤ) ^ (k + 1) - 1 :=
    geom_sum_mul (q : ℤ) (k + 1)
  rw [hsig_eq] at hgeom
  have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hpos : (1 : ℤ) ≤ (q : ℤ) ^ k := by exact_mod_cast Nat.one_le_pow k q hq.pos
  have hpow : (q : ℤ) ^ (k + 1) = (q : ℤ) * (q : ℤ) ^ k := by ring
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322154.main := by
  intro h1 h2 N q k n hperf hodd hq hq4 hk4 hcop hN
  by_cases hk1 : k = 1
  · exact hk1
  · exfalso
    have hn_odd : Odd n := by
      have hsq : Odd (n ^ 2) := by
        rw [hN] at hodd
        exact (Nat.odd_mul.mp hodd).2
      by_contra h; rw [Nat.not_odd_iff_even] at h
      exact (Nat.not_even_iff_odd.mpr hsq) (h.pow_of_ne_zero (by norm_num))
    have hn0 : n ≠ 0 := by
      intro h0; subst h0; simp at hN; subst hN; exact absurd hperf.2 (by omega)
    have hn1 : n ≠ 1 := by
      intro h1eq; subst h1eq; simp at hN; subst hN
      exact not_perfect_prime_pow hq hperf
    have hn3 : 3 ≤ n := by
      have := Nat.odd_iff.mp hn_odd
      omega
    by_cases hk5 : k = 5
    · subst hk5
      exact h1 N q n hperf hodd hq hq4 hn3 hn_odd hcop hN
    · have hk9 : 9 ≤ k := by omega
      exact h2 N q k n hperf hodd hq hq4 hk9 hk4 hn3 hn_odd hcop hN

end OMA.R_oeis_a322154_R1
