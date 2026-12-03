import Mathlib

/-! Vik S., https://mathoverflow.net/questions/419265 (March 2022).
For an adjoint-stable left coideal subalgebra, modules of the smash product
are pairs of algebra representations satisfying the Sweedler compatibility
from the question. The two actions agree on every such module exactly when
A consists of scalars. Ehud Meir's comments address a related induced-module
argument and distinguish right from left coideals. -/

namespace OMA.S_mo_419265

open Coalgebra
open scoped TensorProduct BigOperators
universe u

noncomputable def adj {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (h a : H) : H :=
  let r := Repr.arbitrary k h
  ∑ i ∈ r.index, r.left i * a * HopfAlgebra.antipode k (r.right i)

theorem main : ∀ {k : Type*} {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (A : Subalgebra k H),
    (∀ a : A, ∃ t : H ⊗[k] A, TensorProduct.map (LinearMap.id (R := k) (M := H)) A.val.toLinearMap t = comul (a : H)) →
    ∀ stable : ∀ (h : H) (a : A), adj (k := k) h (a : H) ∈ A,
    (∀ (V : Type u) [AddCommGroup V] [Module k V]
       (p : A →ₐ[k] Module.End k V) (q : H →ₐ[k] Module.End k V),
       (∀ (h : H) (a : A) (v : V), q h (p a v) =
         ∑ i ∈ (Repr.arbitrary k h).index,
           p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩ (q ((Repr.arbitrary k h).right i) v)) →
       ∀ a : A, p a = q (a : H)) ↔ A = ⊥ := by sorry

end OMA.S_mo_419265
