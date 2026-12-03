import Mathlib

namespace OMA.S_mo_352366

def div {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (w : E → ℝ) (v : V) : ℝ :=
  ((Finset.univ : Finset E).sum (fun e : E => if tgt e = v then w e else 0)) -
  ((Finset.univ : Finset E).sum (fun e : E => if src e = v then w e else 0))

def grad {V E : Type*} (src tgt : E → V) (φ : V → ℝ) : E → ℝ :=
  fun e => φ (tgt e) - φ (src e)

def DivFree {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (w : E → ℝ) : Prop :=
  ∀ v : V, div src tgt w v = 0

def CurlFree {V E : Type*} (src tgt : E → V) (w : E → ℝ) : Prop :=
  ∃ φ : V → ℝ, w = grad src tgt φ

theorem main :
    ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (src tgt : E → V) (w : E → ℝ),
      ∃ u v : E → ℝ, DivFree src tgt u ∧ CurlFree src tgt v ∧ w = u + v := by
  sorry

end OMA.S_mo_352366
