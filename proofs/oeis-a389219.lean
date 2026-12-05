import OMAStatements.S_oeis_a389219

namespace OMA.A389219Proof

open OMA.S_oeis_a389219

private theorem split (n : ℕ) (P : ℕ → Prop) :
    divisorSum n P + divisorSum n (fun d => ¬ P d) = ∑ d ∈ n.divisors, d := by
  classical
  unfold divisorSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : P d <;> simp [h]

theorem solution :
    (∀ n : ℕ, eulerForm n → a388986 n) →
    ∀ n : ℕ, a386427 n → a389219 n := by
  intro hyp n ⟨he, hs⟩
  refine ⟨he, ?_⟩
  have h1 := hyp n he
  unfold a388986 at h1
  have hu := split n (unitary n)
  have hq := split n Squarefree
  omega

end OMA.A389219Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a389219.main :=
  OMA.A389219Proof.solution
