import Mathlib

/-!
https://mathoverflow.net/questions/233326

Prove that the time-one Hamiltonian map is the prescribed twist lift when
the action of each straight extremal is its endpoint generating function.
The coordinates on the covering plane are position and velocity for L,
and position and momentum for H. The positive twist and unit Jacobian
describe the lift, and the periodic generating function records exactness.
Straight extremals satisfy Euler–Lagrange on the closed time interval.
Regularity makes the spatial differential continuous, and the differentiable
inverse of the velocity-to-momentum map defines the associated Hamiltonian.
The time-one map records endpoints of solutions of Hamilton's equations.
The MathOverflow question had no posted answer when checked.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_233326

open Set MeasureTheory
open scoped Interval

abbrev State := ℝ × ℝ

noncomputable def qSlope (K : ℝ → State → ℝ) (t : ℝ) (z : State) : ℝ :=
  fderiv ℝ (K t) z (1, 0)

noncomputable def vSlope (K : ℝ → State → ℝ) (t : ℝ) (z : State) : ℝ :=
  fderiv ℝ (K t) z (0, 1)

def TwistLift (F : State → State) : Prop :=
  Function.Bijective F ∧ ContDiff ℝ 1 F ∧
  (∀ x y : ℝ, F (x + 1, y) = ((F (x,y)).1 + 1, (F (x,y)).2)) ∧
  ∀ z, let A := fderiv ℝ F z
       (A (1,0)).1 * (A (0,1)).2 - (A (1,0)).2 * (A (0,1)).1 = 1 ∧
         0 < (A (0,1)).1

def Generates (S : State → ℝ) (F : State → State) : Prop :=
  (∀ x X : ℝ, S (x+1,X+1) = S (x,X)) ∧
  ∀ z (u v : ℝ), HasDerivAt (fun s : ℝ => S (z.1+s*u,(F z).1+s*v))
    ((F z).2*v-z.2*u) 0

def Regular (L : ℝ → State → ℝ) : Prop :=
  Continuous (fun w : ℝ × State => L w.1 w.2) ∧
  (∀ t, Differentiable ℝ (L t)) ∧
  Continuous (fun w : ℝ × State => fderiv ℝ (L w.1) w.2)

def StraightExtremals (L : ℝ → State → ℝ) : Prop :=
  ∀ x d t : ℝ, t ∈ Icc 0 1 →
    HasDerivWithinAt (fun r => vSlope L r (x+r*d,d)) (qSlope L t (x+t*d,d)) (Icc 0 1) t

def InverseLegendre (L V : ℝ → State → ℝ) : Prop :=
  (∀ t, Differentiable ℝ (V t)) ∧
  (∀ t q v, V t (q,vSlope L t (q,v)) = v) ∧
  ∀ t q p, vSlope L t (q,V t (q,p)) = p

noncomputable def hamiltonian (L V : ℝ → State → ℝ) (t : ℝ) (z : State) : ℝ :=
  z.2 * V t z - L t (z.1,V t z)

def FlowsTo (H : ℝ → State → ℝ) (z Z : State) : Prop :=
  ∃ q p : ℝ → ℝ, (q 0,p 0) = z ∧ (q 1,p 1) = Z ∧
    ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt q (vSlope H t (q t,p t)) (Icc 0 1) t ∧
      HasDerivWithinAt p (-qSlope H t (q t,p t)) (Icc 0 1) t

def TimeOne (H : ℝ → State → ℝ) (Φ : State → State) : Prop :=
  ∀ z Z, FlowsTo H z Z ↔ Φ z = Z

theorem main : ∀ (F Φ : State → State) (S : State → ℝ) (L V : ℝ → State → ℝ),
    TwistLift F → Generates S F → Regular L → InverseLegendre L V → StraightExtremals L →
    (∀ x X : ℝ, S (x,X) = ∫ t in (0:ℝ)..1, L t (x+t*(X-x),X-x)) →
    TimeOne (hamiltonian L V) Φ → Φ = F := by
  sorry

end OMA.S_mo_233326
