import OMAReductions.R_mo_99300_R1_H2_R1
import Mathlib

-- Credit: @Stewasev
-- Credit: @chaselario
-- Machin's identity with alternating-series rational enclosures.

open Filter BigOperators
open scoped Topology
set_option maxRecDepth 4000 in
private lemma arctan_bounds (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (∑ i ∈ Finset.range (2*k), (-1:ℝ)^i * x^(2*i+1) / ↑(2*i+1)) ≤ Real.arctan x ∧
    Real.arctan x ≤ (∑ i ∈ Finset.range (2*k+1), (-1:ℝ)^i * x^(2*i+1) / ↑(2*i+1)) := by
  let f : ℕ → ℝ := fun i => x^(2*i+1) / ↑(2*i+1)
  have hs : HasSum (fun i => (-1:ℝ)^i * f i) (Real.arctan x) := by
    simpa only [f, mul_div_assoc] using
      (Real.hasSum_arctan (x := x) (by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hx1))
  have ht := hs.tendsto_sum_nat
  have hf : Antitone f := by
    intro i j hij
    dsimp [f]
    have hpow : x^(2*j+1) ≤ x^(2*i+1) :=
      by
        rw [show 2*j+1 = (2*i+1)+(2*j+1-(2*i+1)) by omega, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hx _) (pow_le_one₀ hx hx1.le)
    have hd : (↑(2*i+1) : ℝ) ≤ ↑(2*j+1) := by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
    exact div_le_div₀ (by positivity) hpow (by positivity) hd
  simpa only [f, mul_div_assoc] using
    And.intro (Antitone.alternating_series_le_tendsto ht hf k)
      (Antitone.tendsto_le_alternating_series ht hf k)

private def arctanSum (x : ℚ) (n : ℕ) : ℚ :=
    ∑ i ∈ Finset.range n, (-1:ℚ)^i * x^(2*i+1) / ↑(2*i+1)

private lemma cast_arctanSum (x : ℚ) (n : ℕ) :
    (arctanSum x n : ℝ) =
      ∑ i ∈ Finset.range n, (-1:ℝ)^i * (x:ℝ)^(2*i+1) / ↑(2*i+1) := by
  simp only [arctanSum]
  push_cast <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma pi_enclosure :
    ((16 * arctanSum (1/5) 320 - 4 * arctanSum (1/239) 97 : ℚ) : ℝ) ≤ Real.pi ∧
    Real.pi ≤ ((16 * arctanSum (1/5) 321 - 4 * arctanSum (1/239) 96 : ℚ) : ℝ) := by
  obtain ⟨h5L,h5U⟩ := arctan_bounds (1/5) (by norm_num) (by norm_num) 160
  obtain ⟨h239L,h239U⟩ := arctan_bounds (1/239) (by norm_num) (by norm_num) 48
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have h5L' : ((arctanSum (1/5) 320 : ℚ) : ℝ) ≤ Real.arctan (1/5) := by
    rw [cast_arctanSum]
    convert h5L using 1; simp
  have h5U' : Real.arctan (1/5) ≤ ((arctanSum (1/5) 321 : ℚ) : ℝ) := by
    rw [cast_arctanSum]
    convert h5U using 1; simp
  have h239L' : ((arctanSum (1/239) 96 : ℚ) : ℝ) ≤ Real.arctan (1/239) := by
    rw [cast_arctanSum]
    convert h239L using 1; simp
  have h239U' : Real.arctan (1/239) ≤ ((arctanSum (1/239) 97 : ℚ) : ℝ) := by
    rw [cast_arctanSum]
    convert h239U using 1; simp
  have hm' : 16 * Real.arctan (1/5) - 4 * Real.arctan (1/239) = Real.pi := by
    rw [one_div, one_div]
    linarith
  push_cast
  constructor <;> linarith only [h5L', h5U', h239L', h239U', hm']

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_99300_R1_H2_R1.H1 := by
  intro c hc _
  let p : ℤ := 1901870728566923076090143944714770339621590768313546337192526115562704339680963564320007808107929370299752345187688835741387003036853361285671158059867702399073227994426905220194699766118756059055619036488502928002591
  let q : ℤ := 605384255146420326102361023215940531716391478150345020739231253172134740688232476946000058713774549796561447468267746412874022717544100946587144148739626803435133473281606663121381125761746030151344353855924025288111
  refine ⟨p,q,by norm_num [q],?_⟩
  have hL : (p:ℚ)/(q:ℚ) - ((1:ℚ)/500)/(q:ℚ)^2 <
      16 * arctanSum (1/5) 320 - 4 * arctanSum (1/239) 97 := by
    dsimp [p,q,arctanSum]
    decide +kernel
  have hU : 16 * arctanSum (1/5) 321 - 4 * arctanSum (1/239) 96 <
      (p:ℚ)/(q:ℚ) + ((1:ℚ)/500)/(q:ℚ)^2 := by
    dsimp [p,q,arctanSum]
    decide +kernel
  have hL' : (p:ℝ)/(q:ℝ) - ((1:ℝ)/500)/(q:ℝ)^2 <
      ((16 * arctanSum (1/5) 320 - 4 * arctanSum (1/239) 97 : ℚ):ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 hL
    push_cast at h ⊢
    exact h
  have hU' : ((16 * arctanSum (1/5) 321 - 4 * arctanSum (1/239) 96 : ℚ):ℝ) <
      (p:ℝ)/(q:ℝ) + ((1:ℝ)/500)/(q:ℝ)^2 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hU
    push_cast at h ⊢
    exact h
  calc
    _ < ((1 : ℝ) / 500) / (q:ℝ)^2 := by
      rw [abs_lt]
      constructor
      · linarith [hL'.trans_le pi_enclosure.1]
      · linarith [pi_enclosure.2.trans_lt hU']
    _ ≤ c / (q:ℝ)^2 := div_le_div_of_nonneg_right hc (sq_nonneg _)