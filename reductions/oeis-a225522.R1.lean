import OMAStatements.S_oeis_a225522

/-!
# Reduction oeis-a225522.R1: eliminate m with (m - 2^(n+1)) prime inline (q = 2); split n = 2, even n ≥ 4, odd n ≥ 3

Whenever `m > 2^(n+1) + 1` and `m - 2^(n+1)` is prime, taking `p = m - 2^(n+1)` and `q = 2`
gives `m = p + 2 * 2^n`, so `m` is not in the exceptional set. This infinite family is eliminated
inline in `main`. What remains splits `n > 1` into:

* `H1`: `n = 2` (representations `p + 4q` with `m - 8` composite);
* `H2`: even `n ≥ 4` (with `m - 2^(n+1)` composite);
* `H3`: odd `n ≥ 3` (with `m - 2^(n+1)` composite).
-/

namespace OMA.R_oeis_a225522_R1

open OMA.S_oeis_a225522

/-- Finiteness of exceptional odd m > 9 not of the form p + 4q (with m - 8 composite). -/
def H1 : Prop :=
  Set.Finite {m : ℕ | Odd m ∧ 9 < m ∧ ¬ (m - 8).Prime ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q * 4}

/-- Finiteness of exceptional odd m > 2^(n+1) + 1 for even n ≥ 4 (with m - 2^(n+1) composite). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    Set.Finite {m : ℕ | Odd m ∧ 2 ^ (n + 1) + 1 < m ∧ ¬ (m - 2 ^ (n + 1)).Prime ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q * 2 ^ n}

/-- Finiteness of exceptional odd m > 2^(n+1) + 1 for odd n ≥ 3 (with m - 2^(n+1) composite). -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n →
    Set.Finite {m : ℕ | Odd m ∧ 2 ^ (n + 1) + 1 < m ∧ ¬ (m - 2 ^ (n + 1)).Prime ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q * 2 ^ n}

theorem subset_comp (n : ℕ) :
    {m : ℕ | Odd m ∧ 2 ^ (n + 1) + 1 < m ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q * 2 ^ n} ⊆
    {m : ℕ | Odd m ∧ 2 ^ (n + 1) + 1 < m ∧ ¬ (m - 2 ^ (n + 1)).Prime ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q * 2 ^ n} := by
  intro m ⟨hodd, hgt, hnot⟩
  refine ⟨hodd, hgt, ?_, hnot⟩
  intro hp
  apply hnot
  refine ⟨m - 2 ^ (n + 1), 2, hp, Nat.prime_two, ?_⟩
  have h2 : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a225522.main := by
  intro h1 h2 h3 n hn
  apply Set.Finite.subset _ (subset_comp n)
  by_cases hn2 : n = 2
  · subst hn2
    norm_num only
    exact h1
  · rcases Nat.even_or_odd n with he | ho
    · exact h2 n (by have := Nat.even_iff.mp he; omega) he
    · exact h3 n (by have := Nat.odd_iff.mp ho; omega) ho

end OMA.R_oeis_a225522_R1
