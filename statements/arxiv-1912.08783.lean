import Mathlib

/-!
# Adjoint invariants of a Hopf algebra are central

Anna Lachowska and You Qi, *Remarks on the derived center of small quantum
groups*, Lemma 2.3(ii).
https://arxiv.org/abs/1912.08783

An element of a Hopf algebra lies in its center exactly when the left
Hopf-adjoint action on it is given by the counit. The action on z is
written as convolution of right multiplication by z with the antipode.
-/

namespace OMA.S_arxiv_1912_08783

open Coalgebra HopfAlgebra WithConv

noncomputable def adjointAction {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (h z : H) : H :=
  (toConv (LinearMap.mulRight k z) * toConv (antipode k) : WithConv (H →ₗ[k] H)) h

theorem main :
    ∀ {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (z : H),
    (∀ h, adjointAction (k := k) h z = (counit (R := k) h) • z) ↔
      z ∈ Set.center H := by
  sorry

end OMA.S_arxiv_1912_08783
