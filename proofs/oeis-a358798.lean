import OMAStatements.S_oeis_a358798

namespace OMA.A358798Proof

open OMA.S_oeis_a358798

theorem solution :
    (∃ a : ℕ → ℕ, Runs a) →
    ∀ e : ℕ, 4 ≤ e → Even e → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = e := by
  rintro ⟨a, h1, h2, h3⟩
  choose E hE using h3
  -- every term is prime
  have hprime : ∀ i, 1 ≤ i → (a i).Prime := by
    intro i hi
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h
    · rw [h1]; exact Nat.prime_two
    · rw [h2]; exact Nat.prime_three
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show 3 + n = n + 3 by omega]
      exact (hE n).2.1.1
  -- coverage is monotone
  have hmono : ∀ n m e, n ≤ m → Covered a n e → Covered a m e := by
    rintro n m e hnm ⟨i, j, hi1, hi2, hj1, hj2, h⟩
    exact ⟨i, j, hi1, by omega, hj1, by omega, h⟩
  -- the least missing sum is covered at the next step
  have hcov : ∀ n, Covered a (n + 3) (E n) := by
    intro n
    rcases (hE n).2.1.2 with h | ⟨i, hi1, hi2, h⟩
    · exact ⟨n + 3, n + 3, by omega, le_rfl, by omega, le_rfl, h⟩
    · exact ⟨i, n + 3, hi1, by omega, by omega, le_rfl, h⟩
  have hinc : ∀ n, E n < E (n + 1) := by
    intro n
    have hm := (hE (n + 1)).1.1
    obtain ⟨h4, hev, hnc⟩ := hm
    have hle : E n ≤ E (n + 1) := (hE n).1.2 ⟨h4, hev, fun hc => hnc (hmono _ _ _ (by omega) hc)⟩
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hnc; rw [← h]; exact hcov n
  have hgrow : ∀ n, n + 4 ≤ E n := by
    intro n
    induction n with
    | zero => exact (hE 0).1.1.1
    | succ n ih => have := hinc n; omega
  intro e he hev
  have hcovd : Covered a (e + 2) e := by
    by_contra hc
    have := (hE e).1.2 ⟨he, hev, hc⟩
    have := hgrow e
    omega
  obtain ⟨i, j, hi1, -, hj1, -, h⟩ := hcovd
  exact ⟨a i, a j, hprime i hi1, hprime j hj1, h⟩

end OMA.A358798Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a358798.main :=
  OMA.A358798Proof.solution
