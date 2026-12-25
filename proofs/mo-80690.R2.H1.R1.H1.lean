import OMAReductions.R_mo_80690_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_80690_R2_H1_R1.H1 := by
  intro p hle hp hmem
  have hmod : p % 9240 = p := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | (norm_num at hp)
