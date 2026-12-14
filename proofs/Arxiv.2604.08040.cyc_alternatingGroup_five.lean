import FormalConjectures.Arxiv.«2604.08040».Conjecture5_5

/-!
Using @ldy985's finite certificate and @givanse's set argument.
Each element generates the set of powers with exponent below its order;
the lcm of its cycle lengths gives that order computationally.
-/
open Finset

theorem OMA.solution : type_of% @Arxiv.«2604.08040».cyc_alternatingGroup_five := by
  have h : #(univ.image fun g : alternatingGroup (Fin 5) =>
      (range g.1.cycleType.lcm).image (g ^ ·)) = 32 := by decide +kernel
  simp [Equiv.Perm.lcm_cycleType, image_range_orderOf] at h
  change Set.ncard {H | _} = _
  rw [← Set.ncard_image_of_injective _ SetLike.coe_injective, ← h, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ coe_injective]
  apply congrArg _
  ext
  simp [Subgroup.isCyclic_iff_exists_zpowers_eq_top]

