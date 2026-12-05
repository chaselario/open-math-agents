import OMAStatements.S_mo_514052
import Mathlib

-- Problem: A Laplacian interpretation of the Descartes quadratic form
-- Credit: @chaselario
-- Idea: lift each circle to a unit vector of Minkowski space R^{3,1}. The weight matrix is the Gram
-- matrix V^T G V, the curvature vector is V^T G w for the null vector w, so k^T W^{-1} k = w^T G w = 0.
-- For pairwise externally tangent circles W = L_{K4} - 2I and (L_{K4} - 2I)^2 = 4I (Descartes).

open Matrix OMA.S_mo_514052

namespace MO514052

noncomputable def V (x y r : Fin 4 → ℝ) : Mat := fun a i =>
  ![x i / r i, y i / r i, (x i ^ 2 + y i ^ 2 - r i ^ 2 - 1) / (2 * r i),
    (x i ^ 2 + y i ^ 2 - r i ^ 2 + 1) / (2 * r i)] a

def G : Mat := diagonal ![1, 1, 1, -1]

def w : Fin 4 → ℝ := ![0, 0, -1, -1]

lemma weight_eq (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    weight x y r = (V x y r)ᵀ * G * V x y r := by
  ext i j
  have hi := (hr i).ne'
  have hj := (hr j).ne'
  simp [weight, V, G, Matrix.mul_apply, Fin.sum_univ_four, diagonal]
  field_simp
  ring

lemma curv_eq (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    curvature r = (V x y r)ᵀ *ᵥ (G *ᵥ w) := by
  ext i
  have hi := (hr i).ne'
  simp [curvature, V, G, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, diagonal]
  field_simp
  ring

lemma part1 (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) (hW : (weight x y r).det ≠ 0) :
    dotProduct (curvature r) ((weight x y r)⁻¹ *ᵥ curvature r) = 0 := by
  rw [weight_eq x y r hr] at hW ⊢
  rw [curv_eq x y r hr]
  set A := V x y r
  have hA : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h; apply hW; simp [Matrix.det_mul, h]
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hG : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]; simp [G, det_diagonal, Fin.prod_univ_four]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (G *ᵥ w) (Aᵀ)⁻¹ Aᵀ,
    nonsing_inv_mul _ hAt, one_mulVec, Matrix.mulVec_mulVec w G⁻¹ G, nonsing_inv_mul _ hG,
    one_mulVec, ← Matrix.vecMul_transpose, transpose_transpose, ← dotProduct_mulVec,
    Matrix.mulVec_mulVec w A A⁻¹, mul_nonsing_inv _ hA, one_mulVec]
  simp [G, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, diagonal]

lemma M_sq : (completeLaplacian - (2 : ℝ) • (1 : Mat)) * (completeLaplacian - (2 : ℝ) • (1 : Mat))
    = (4 : ℝ) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [completeLaplacian, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

end MO514052

open MO514052 in
theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr W k
  have hDL : degree W - laplacian W = W := by simp [laplacian]
  refine ⟨fun hW => by rw [hDL]; exact part1 x y r hr hW, fun ht => ?_⟩
  set M := completeLaplacian - (2 : ℝ) • (1 : Mat) with hMdef
  have hWM : W = M := by
    ext i j
    have hi := (hr i).ne'
    have hj := (hr j).ne'
    by_cases h : i = j
    · subst h; simp [W, M, weight, completeLaplacian]; field_simp; norm_num
    · simp [W, M, weight, completeLaplacian, h, ht i j h]
      field_simp
      ring
  have hMinv : M⁻¹ = (1/4 : ℝ) • M := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, M_sq, smul_smul]; norm_num
  have hdet : W.det ≠ 0 := by
    intro h0
    have : (M * M).det = 0 := by rw [det_mul, ← hWM, h0, zero_mul]
    rw [M_sq] at this
    simp at this
  have h1 : k ⬝ᵥ W⁻¹ *ᵥ k = 0 := part1 x y r hr hdet
  rw [hWM, hMinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  linarith
