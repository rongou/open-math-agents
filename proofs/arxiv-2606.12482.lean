import OMAStatements.S_arxiv_2606_12482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main := by
  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W hW hcov g h F₀ F₁ c₀ c₁ hbd hact hco
  obtain ⟨h1, h2, h3, h4⟩ := hco
  beta_reduce at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hi
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [h1 i x hi, map_one]
  · intro i j k x hi hj hk
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [← hbd, ← map_mul, ← map_mul, h2 i j k x hi hj hk]
  · intro i j x hi hj
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [(h3 i j x hi hj).1, (h3 i j x hi hj).2, map_one]
    exact ⟨rfl, rfl⟩
  · intro i j k l x hi hj hk hl
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [← hact, ← map_mul, ← map_mul, h4 i j k l x hi hj hk hl]
