import FormalConjectures.ErdosProblems.«617»

/-! In the affine-plane construction of Erdős and Gyárfás, points with equal
intercept have the prescribed edge slope. The final step derives the slope
from the intercept equation and the distinctness of the two points together. -/

-- Original Lean proof: @Deldor14. Prior shortest version: @jacklarmer.
-- SPDX-License-Identifier: Apache-2.0

theorem OMA.solution : type_of% @Erdos617.erdos_617.variants.r2 := by
  refine Nat.infinite_setOfPred_prime.mono fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  let e := ZMod.finEquiv p
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, by simp [pow_two],
    Sym2.lift ⟨fun u v => e.symm ((u.2 - v.2) / (u.1 - v.1)), fun u v => by
      simp only [← neg_sub v.2, ← neg_sub v.1, neg_div_neg_eq]⟩, fun S hS k => ?_⟩
  obtain ⟨u, v, h, c⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : S => u.1.2 - e k * u.1.1) (by simp [hS])
  refine ⟨u, u.2, v, v.2, by grind, e.symm_apply_eq.2 ?_⟩
  grind [div_eq_iff, Prod.ext_iff, Subtype.ext_iff]
