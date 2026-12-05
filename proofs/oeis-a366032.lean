import OMAStatements.S_oeis_a366032

namespace OMA.A366032Proof

open OMA.S_oeis_a366032

private theorem bottom3 (k : ℕ) : replacementBottom 3 k = Nat.dist 1 (Nat.dist 3 k) := by
  simp [replacementBottom, primePrefix, bottom, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.dist]

private theorem least7 : IsLeast (replacements 3) 7 := by
  have h3 : primeAt 2 = 3 := Nat.nth_prime_one_eq_three
  refine ⟨⟨by rw [h3]; norm_num, by decide, by rw [bottom3]; decide⟩, ?_⟩
  rintro k ⟨hk, hodd, hb⟩
  rw [h3] at hk
  rw [bottom3] at hb
  by_contra! h
  obtain ⟨j, rfl⟩ := hodd
  have : j = 2 := by omega
  subst this
  exact hb (by decide)

theorem solution :
    (∀ n : ℕ, 3 ≤ n → IsTerm n 0 → ¬ GilbreathConjecture) ∧
      IsLeast (replacements 3) 7 ∧ IsTerm 3 2 := by
  refine ⟨?_, least7, ⟨7, least7, ?_⟩⟩
  · rintro n hn ⟨k, ⟨⟨_, _, hb⟩, _⟩, hd⟩ hG
    have hk : k = primeAt n := by omega
    subst hk
    exact hb (hG n (by omega))
  · have h5 : primeAt 3 = 5 := Nat.nth_prime_two_eq_five
    rw [h5]; norm_num

end OMA.A366032Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a366032.main :=
  OMA.A366032Proof.solution
