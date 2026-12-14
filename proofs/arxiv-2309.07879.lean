import OMAStatements.S_arxiv_2309_07879
import Mathlib

open OMA.S_arxiv_2309_07879

private lemma bounds (z : ℝ) (h : 0 ≤ z) (k : z ≤ 1) : 0 ≤ nextSilver z ∧ nextSilver z ≤ 1 ∧ 2*z ≤ nextSilver z * (1+z^2) := by
  let s := Real.sqrt (1+(1-z)^2)
  have hs : s^2 = 1+(1-z)^2 := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ s := Real.sqrt_nonneg _
  change 0 ≤ z*(1-z+s) ∧ z*(1-z+s) ≤ 1 ∧ _
  refine ⟨mul_nonneg h (by linarith), ?_, ?_⟩
  · have A : 0 ≤ 1-z*(1-z) := by nlinarith [sq_nonneg z]
    have B : (z*s)^2 ≤ (1-z*(1-z))^2 := by nlinarith [congrArg (fun x : ℝ => z^2*x) hs, sq_nonneg (1-z)]
    nlinarith [sq_nonneg (z*s-(1-z*(1-z)))]
  · have A : s ≤ (1-z)+(1+z^2)/2 := by
      have B : 0 ≤ (1-z)+(1+z^2)/2 := by nlinarith [sq_nonneg z]
      nlinarith [sq_nonneg ((1-z)^2), sq_nonneg (s-((1-z)+(1+z^2)/2))]
    have B := mul_le_mul_of_nonneg_right A (show 0 ≤ 1-z+s by linarith)
    unfold nextSilver
    apply le_trans (by rfl : 2*z ≤ 2*z)
    nlinarith [mul_nonneg h (show 0 ≤ (1-z+s)*(1+z^2)-2 by nlinarith)]

private lemma rangeS (κ : ℝ) (h : 1 ≤ κ) (i : ℕ) : 0 ≤ silver κ i ∧ silver κ i ≤ 1 := by
  induction i with
  | zero => change 0 ≤ 1/κ ∧ 1/κ ≤ 1; constructor <;> first | positivity | exact (div_le_one (by linarith)).2 h
  | succ i ih => exact ⟨(bounds _ ih.1 ih.2).1, (bounds _ ih.1 ih.2).2.1⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ h i
  obtain ⟨hz,hk⟩ := rangeS κ h i
  let z := silver κ i
  let y := nextSilver z
  obtain ⟨hy,hu,hb⟩ := bounds _ hz hk
  change ((1-y)/(1+y))^2 ≤ (((1-z)/(1+z))^2)^2
  apply pow_le_pow_left₀ (div_nonneg (by change 0 ≤ 1-nextSilver (silver κ i); linarith) (by change 0 ≤ 1+nextSilver (silver κ i); linarith)) _ 2
  rw [div_pow, div_le_div_iff₀ (by dsimp [y,z]; linarith) (by apply sq_pos_of_pos; dsimp [z]; linarith)]
  dsimp [y,z]
  nlinarith
