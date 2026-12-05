import OMAStatements.S_oeis_a397307

namespace OMA.A397307Proof

open OMA.S_oeis_a397307

theorem solution : ∀ n : ℕ, 1 ≤ n → a n = (primeRepresentations n).card := by
  intro n _
  classical
  unfold a
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    simp only [exponents, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk1, hk2, hp⟩ := hk
    have hlt : 2 ^ k < n := by
      by_contra h
      rw [Nat.sub_eq_zero_of_le (by omega)] at hp
      exact Nat.not_prime_zero hp
    simp only [primeRepresentations, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.sub_le _ _), hp, k, by simpa using hk1, hk2, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [exponents, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have l1 : 2 ^ k₁ < n := by
      by_contra h'
      have := hk₁.2.2; rw [Nat.sub_eq_zero_of_le (by omega)] at this
      exact Nat.not_prime_zero this
    have l2 : 2 ^ k₂ < n := by
      by_contra h'
      have := hk₂.2.2; rw [Nat.sub_eq_zero_of_le (by omega)] at this
      exact Nat.not_prime_zero this
    have : 2 ^ k₁ = 2 ^ k₂ := by omega
    exact Nat.pow_right_injective le_rfl this
  · intro p hp
    simp only [primeRepresentations, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hpp, k, hk, hk1, hpk⟩ := hp
    refine ⟨k, ?_, ?_⟩
    · simp only [exponents, Finset.mem_filter, Finset.mem_range]
      refine ⟨by simpa using hk, hk1, ?_⟩
      rw [show n - 2 ^ k = p by omega]; exact hpp
    · omega

end OMA.A397307Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main :=
  OMA.A397307Proof.solution
