import OMAStatements.S_arxiv_2512_19421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q h0 h1 h2 h3
  have hc₂ : 0 < c₂ := by linarith
  obtain ⟨ξ, hξ1, hξ2, he⟩ : ∃ ξ, β ≤ ξ ∧ ξ ≤ α ∧ α ^ q - β ^ q = q * ξ ^ (q - 1) * (α - β) := by
    rcases h2.lt_or_eq with h | h
    · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ q) (fun x => q * x ^ (q - 1)) h
        (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by simp; linarith [hx.1]))
        (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
      exact ⟨c, hc.1.le, hc.2.le, by rw [hd]; field_simp [sub_ne_zero.2 h.ne']⟩
    · subst h; exact ⟨β, le_rfl, le_rfl, by ring⟩
  have hξ : 0 < ξ := by linarith
  have hab : 0 ≤ α - β := by linarith
  have e1 (c : ℝ) (hc : 0 < c) : c ^ q = c ^ (q - 1) * c := by
    rw [← Real.rpow_add_one hc.ne']; ring_nf
  have e2 (c : ℝ) (hc : 0 < c) : c / c ^ (2 - q) = c ^ (q - 1) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hc _).ne', ← Real.rpow_add hc]; norm_num
  rw [he]
  refine ⟨fun hq => ⟨?_, ?_⟩, fun hq0 hq1 => ⟨?_, ?_⟩⟩
  · have a : c₁ ^ (q - 1) ≤ ξ ^ (q - 1) := Real.rpow_le_rpow h0.le (by linarith) (by linarith)
    have b : c₁ ^ q / c₂ ≤ c₁ ^ (q - 1) := by
      rw [e1 c₁ h0, div_le_iff₀ hc₂]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg h0.le _)
    gcongr; linarith
  · have a : ξ ^ (q - 1) ≤ c₂ ^ (q - 1) := Real.rpow_le_rpow hξ.le (by linarith) (by linarith)
    have b : c₂ ^ (q - 1) ≤ c₂ ^ q / c₁ := by
      rw [e1 c₂ hc₂, le_div_iff₀ h0]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hc₂.le _)
    gcongr; linarith
  · have a : c₂ ^ (q - 1) ≤ ξ ^ (q - 1) := Real.rpow_le_rpow_of_nonpos hξ (by linarith) (by linarith)
    have b : c₁ / c₂ ^ (2 - q) ≤ c₂ / c₂ ^ (2 - q) :=
      div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hc₂.le _)
    rw [e2 c₂ hc₂] at b
    gcongr; linarith
  · have a : ξ ^ (q - 1) ≤ c₁ ^ (q - 1) := Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by linarith)
    have b : c₁ / c₁ ^ (2 - q) ≤ c₂ / c₁ ^ (2 - q) :=
      div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg h0.le _)
    rw [e2 c₁ h0] at b
    gcongr; linarith
