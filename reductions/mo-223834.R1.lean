import OMAStatements.S_mo_223834

/-!
# Reduction mo-223834.R1: rule out regular primes p = 3, 5 inline; split primes p ≥ 7 mod 4

For `p = 3`, there is no `i` with `1 ≤ i` and `2i ≤ p - 3 = 0`.
For `p = 5`, the only `i` is `i = 1`, and `B_2 = 1/6` has numerator `1`, not divisible by `5`.
Both cases are proved inline in `main`. What remains splits odd primes `p ≥ 7` by residue mod 4:

* `H1`: primes `p ≥ 7` with `p ≡ 1 (mod 4)`;
* `H2`: primes `p ≥ 7` with `p ≡ 3 (mod 4)`.
-/

namespace OMA.R_mo_223834_R1

open OMA.S_mo_223834 NumberField Polynomial

/-- Converse to Kummer's criterion for irregular pairs (p, 2i) with p ≥ 7 and p ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → p % 4 = 1 →
  ∀ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
  ∀ i : ℕ, 1 ≤ i → 2 * i ≤ p - 3 →
  (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num →
  ∃ f : ℤ[X], f.natDegree < p - 1 ∧
    let α := aeval ζ f
    ¬ (1 - ζ) ∣ α ∧
      (∃ J : Ideal (RingOfIntegers (CyclotomicField p ℚ)), Ideal.span {α} = J ^ p) ∧
      ¬ (p : ℤ) ∣ (kummerLog f (p - 2 * i)).num

/-- Converse to Kummer's criterion for irregular pairs (p, 2i) with p ≥ 7 and p ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → p % 4 = 3 →
  ∀ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
  ∀ i : ℕ, 1 ≤ i → 2 * i ≤ p - 3 →
  (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num →
  ∃ f : ℤ[X], f.natDegree < p - 1 ∧
    let α := aeval ζ f
    ¬ (1 - ζ) ∣ α ∧
      (∃ J : Ideal (RingOfIntegers (CyclotomicField p ℚ)), Ideal.span {α} = J ^ p) ∧
      ¬ (p : ℤ) ∣ (kummerLog f (p - 2 * i)).num

theorem main : H1 → H2 → type_of% @OMA.S_mo_223834.main := by
  intro h1 h2 p hp hodd ζ hζ i hi1 hi2 hdvd
  have hpr : p.Prime := hp.out
  by_cases hp3 : p = 3
  · omega
  · by_cases hp5 : p = 5
    · subst hp5
      have hi_eq : i = 1 := by omega
      subst hi_eq
      rw [show 2 * 1 = 2 by rfl, _root_.bernoulli_two] at hdvd
      norm_num at hdvd
    · have hp2 : p ≠ 2 := by
        intro h2eq; subst h2eq; exact (Nat.not_even_iff_odd.mpr hodd) ⟨1, rfl⟩
      have hp7 : 7 ≤ p := by
        have := hpr.two_le
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
        have hne6 : p ≠ 6 := fun h => by subst h; exact absurd hpr (by decide)
        omega
      have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h41 | h43
      · exact h1 p hp7 h41 ζ hζ i hi1 hi2 hdvd
      · exact h2 p hp7 h43 ζ hζ i hi1 hi2 hdvd

end OMA.R_mo_223834_R1
