import Mathlib

namespace OMA.S_mo_278993

/-- For a Schur stem extension `1 → M → S → G → 1` (surjective `π : S →* G` with
`ker π ≤ Z(S) ∩ S'`) of a metabelian group `G` (meaning `G' = [G, G]` is abelian):
1. The abelianizations `S^{ab}` and `G^{ab}` are isomorphic;
2. The derived subgroup `[S', S']` of `S'` (the exterior square `G ∧ G`) is contained in `ker π`;
3. `S'` is nilpotent of class at most 2: all triple commutators in `S'` vanish. -/
theorem main :
    ∀ {G S : Type} [Group G] [Group S]
      (π : S →* G)
      (hsurj : Function.Surjective π)
      (hcent : π.ker ≤ Subgroup.center S)
      (hcomm : π.ker ≤ commutator S)
      (hmetab : ∀ a b : commutator G, a * b = b * a),
      Nonempty (Abelianization S ≃* Abelianization G) ∧
      (∀ a b : commutator S, (a : S) * (b : S) * (a : S)⁻¹ * (b : S)⁻¹ ∈ π.ker) ∧
      (∀ a b c : commutator S,
        let ab : S := (a : S) * (b : S) * (a : S)⁻¹ * (b : S)⁻¹
        ab * (c : S) * ab⁻¹ * (c : S)⁻¹ = 1) := by
  sorry

end OMA.S_mo_278993
