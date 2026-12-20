import OMAReductions.R_oeis_a371904_R1

-- Credit: @chaselario
open OMA.S_oeis_a371904

private theorem a371904_substring_le {x y : ℕ} (h : IsSubstring x y) : x ≤ y := by
  change List.IsInfix (Nat.digits 10 x) (Nat.digits 10 y) at h
  obtain ⟨u, v, huv⟩ := h
  have hy : Nat.ofDigits 10 (u ++ (Nat.digits 10 x ++ v)) = y := by
    rw [← List.append_assoc, huv, Nat.ofDigits_digits]
  calc
    x ≤ Nat.ofDigits 10 (Nat.digits 10 x ++ v) := by
      rw [Nat.ofDigits_append, Nat.ofDigits_digits]
      omega
    _ ≤ Nat.ofDigits 10 (u ++ (Nat.digits 10 x ++ v)) := by
      conv_rhs => rw [Nat.ofDigits_append]
      have hp : 0 < (10 : ℕ) ^ u.length := by positivity
      have hm := Nat.le_mul_of_pos_left (Nat.ofDigits 10 (Nat.digits 10 x ++ v)) hp
      exact hm.trans (Nat.le_add_left _ _)
    _ = y := hy

private noncomputable def a371904_next (L : List ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ∉ L ∧ IsSubstring (L.getLast?.getD 1) (2 ^ k)}

private theorem a371904_terms_succ (n : ℕ) :
    terms (n + 1) = terms n ++ [a371904_next (terms n)] := rfl

theorem OMA.solution : OMA.R_oeis_a371904_R1.H1 := by
  intro m n hm
  induction n with
  | zero =>
      intro h
      change 2 ^ m ∈ ([1] : List ℕ) at h
      have he : (2 : ℕ) ^ m = 1 := List.mem_singleton.mp h
      have hp : (2 : ℕ) ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      rw [he] at hp
      norm_num at hp
  | succ n ih =>
      intro h
      rw [a371904_terms_succ] at h
      rcases List.mem_append.mp h with hold | hnew
      · exact ih hold
      have he : 2 ^ m = a371904_next (terms n) := List.mem_singleton.mp hnew
      have hlast : (terms (n + 1)).getLast?.getD 1 = 2 ^ m := by
        rw [a371904_terms_succ, ← he]
        simp
      by_cases hmold : m ∈ terms (n + 1)
      · exact ⟨n + 1, hmold⟩
      let C : Set ℕ := {k | 1 ≤ k ∧ k ∉ terms (n + 1) ∧
        IsSubstring ((terms (n + 1)).getLast?.getD 1) (2 ^ k)}
      have hmC : m ∈ C := by
        refine ⟨hm, hmold, ?_⟩
        rw [hlast]
        change List.IsInfix (Nat.digits 10 (2 ^ m)) (Nat.digits 10 (2 ^ m))
        exact ⟨[], [], by simp⟩
      have hInf : sInf C = m := by
        apply le_antisymm (Nat.sInf_le hmC)
        have hk : sInf C ∈ C := Nat.sInf_mem ⟨m, hmC⟩
        have hs : IsSubstring ((terms (n + 1)).getLast?.getD 1) (2 ^ sInf C) := hk.2.2
        rw [hlast] at hs
        have hle := a371904_substring_le hs
        by_contra! hsmall
        have hp : (2 : ℕ) ^ (sInf C + 1) ≤ 2 ^ m :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hp
        have hpos : 0 < (2 : ℕ) ^ sInf C := by positivity
        omega
      have hn : a371904_next (terms (n + 1)) = m := hInf
      refine ⟨n + 1 + 1, ?_⟩
      rw [a371904_terms_succ, hn]
      simp
