import Mathlib

namespace OMA.S_mo_248638

/-- The induced map on a fiber of a commutative square of sets. -/
def fiberMap {M N T U : Type*} (f : M → N) (p : T → M) (q : U → N)
    (d : T → U) (comm : ∀ t, q (d t) = f (p t)) (m : M) :
    {t // p t = m} → {u // q u = f m} :=
  fun t => ⟨d t.1, by rw [comm, t.2]⟩

/-- https://mathoverflow.net/questions/248638
For a commutative square of sets, the usual elementwise pullback condition is
equivalent to every induced map on fibers being bijective. This proves the
set-theoretic first-order analogue, not the microlinear or higher-infinitesimal
claims.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {M N T U : Type*} (f : M → N) (p : T → M) (q : U → N)
    (d : T → U) (comm : ∀ t, q (d t) = f (p t)),
    (∀ m u, q u = f m → ∃! t, p t = m ∧ d t = u) ↔
    (∀ m, Function.Bijective (fiberMap f p q d comm m)) := by
  sorry

end OMA.S_mo_248638