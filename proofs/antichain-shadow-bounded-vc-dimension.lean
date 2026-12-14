import OMAStatements.S_antichain_shadow_bounded_vc_dimension

-- Disproof of antichain-shadow-bounded-vc-dimension (as formalized)
-- Credit: @shingokmg
-- Method: the equality clause forces 𝒜 to be the full r-layer of [n] with r + d = n, but the full
-- r-layer of a proper Q ⊂ [n] with |Q| = r + d is also an equality case. Concretely n = 4, d = 1,
-- 𝒜 = {{0,1},{0,2},{1,2}}: an antichain of 2-sets with VC-dimension 1 and |𝒜| = 3 = |∂₁𝒜|, yet
-- 𝒜 is not the family of all 3-subsets of Fin 4. All checks are by `decide`.

namespace OMA.P_antichain_shadow_bounded_vc_dimension

open OMA.S_antichain_shadow_bounded_vc_dimension

def F : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2}}

lemma hvc : ∀ S, Shattered 4 F S → S.card ≤ 1 := by
  unfold Shattered; decide

end OMA.P_antichain_shadow_bounded_vc_dimension

open OMA.S_antichain_shadow_bounded_vc_dimension OMA.P_antichain_shadow_bounded_vc_dimension in
theorem OMA.disproof : ¬ (type_of% @OMA.S_antichain_shadow_bounded_vc_dimension.main) := by
  intro h
  obtain ⟨-, h2⟩ := h 4 1 le_rfl F (by decide) (by decide) hvc (by decide)
  obtain ⟨r, hr, -, hrn⟩ := h2 (by decide)
  obtain rfl : r = 3 := by omega
  revert hr; decide

