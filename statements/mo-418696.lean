import Mathlib

/-! # Generalized commutator
https://mathoverflow.net/questions/418696

An application in the setting suggested by the question: two isometries with orthogonal ranges commute in the operator-valued sense for a self-adjoint involution Q, but no central parameter can do the same. This supplies a concrete reason the operator-valued version is interesting, without asserting a literature classification. -/
namespace OMA.S_mo_418696

theorem main : ∀ {R : Type*} [Ring R] [StarRing R] [Nontrivial R] (s t : R),
    star s * s = 1 → star t * t = 1 → star s * t = 0 →
    (∃ Q : R, star Q = Q ∧ Q * Q = 1 ∧ s*t - Q*(t*s) = 0) ∧
    ¬ ∃ q : R, (∀ x : R, q*x = x*q) ∧ s*t - q*(t*s) = 0 := by sorry
end OMA.S_mo_418696
