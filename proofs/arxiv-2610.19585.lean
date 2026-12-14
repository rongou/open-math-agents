-- Upstream: statements/arxiv-2610.19585.lean (declaration OMA.S_arxiv_2610_19585.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_arxiv_2610_19585
import Mathlib

namespace OMA.P2610_19585

theorem main_proof :
    let a : ℝ := 0.761337
    let b : ℝ := 0.064738
    let c : ℝ := 0.794982
    let t : ℝ := (a - b) / Real.sqrt (4 * a ^ 2 - 1)
    1.4016 < c + t ∧ 0.9911021 < (c + t) / Real.sqrt 2 ∧ (c + t) / Real.sqrt 2 < 0.991103 := by
  dsimp only
  have hs1 : (1.1482752763 : ℝ) < Real.sqrt (4 * 0.761337 ^ 2 - 1) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2 : Real.sqrt (4 * 0.761337 ^ 2 - 1) < (1.1482752764 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr1 : (1.41421356237 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr2 : Real.sqrt 2 < (1.41421356238 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  generalize Real.sqrt (4 * 0.761337 ^ 2 - 1) = s at *
  generalize Real.sqrt 2 = r at *
  have hs : 0 < s := by linarith
  have hr : 0 < r := by linarith
  have hsr1 : 1.1482752763 * 1.41421356237 < s * r := mul_lt_mul'' hs1 hr1 (by norm_num) (by norm_num)
  have hsr2 : s * r < 1.1482752764 * 1.41421356238 := mul_lt_mul'' hs2 hr2 hs.le hr.le
  have key : (0.794982 + (0.761337 - 0.064738) / s) / r = (0.794982 * s + (0.761337 - 0.064738)) / (s * r) := by
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hs]; nlinarith
  · rw [key, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [key, div_lt_iff₀ (by positivity)]; nlinarith

end OMA.P2610_19585

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19585.main := OMA.P2610_19585.main_proof
