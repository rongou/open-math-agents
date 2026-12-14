import OMAStatements.S_mo_414651
open OMA.S_mo_414651

-- Term-mode proof: the orthogonality claim is hK rewritten into hp, the root-part claim is one simp plus ring,
-- and the final equivalence is closed by a single simp that cancels the factor 3.
theorem OMA.solution : type_of% @OMA.S_mo_414651.main := fun F hK hp =>
  ⟨fun r => (hK ▸ hp r K).trans r.2, fun x => ⟨by simp [rootPart, pair, K, ← Finset.mul_sum]; ring,
    fun g hg y => by simp [hg, rootPart, hK, -zsmul_eq_mul]⟩⟩
