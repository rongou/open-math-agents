import Mathlib.Data.Real.Basic

/-!
# Đào Thanh Oai's three-dimensional Pascal theorem

Source: https://mathoverflow.net/questions/304096 (2 July 2018).
Formalization and proof: LDJAI.

Use homogeneous coordinates (x,y,u,v) in real projective 3-space. The first two
basis vectors span the common line of the two conic planes, and the final two
represent the initial points A₁ and B₁. Restricting one ambient quadratic form
to v=0 and u=0 gives the same binary quadratic and two arbitrary linear forms.
Its mixed uv coefficient plays no role. We ask about the ordinary construction
in which the joins and second intersections exist as distinct points and the
opposite planes meet in lines. Equality below is equality of projective points.
-/

namespace OMA.S_mo_304096

/-- Homogeneous coordinates, also used for dual coordinates of a plane. -/
structure Four where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def val (p X : Four) : ℝ := p.x * X.x + p.y * X.y + p.u * X.u + p.v * X.v
def onPlane (p X : Four) : Prop := val p X = 0
def proper (p : Four) : Prop := ∃ X, val p X ≠ 0
def samePlane (p q : Four) : Prop := ∀ X, onPlane p X ↔ onPlane q X

/-- The unique plane through three noncollinear points, followed by incidence
of the fourth point. The uniqueness clause is the usual projective join. -/
def step (p A A' B B' : Four) : Prop :=
  onPlane p A ∧ onPlane p A' ∧ onPlane p B ∧ onPlane p B' ∧ proper p ∧
    ∀ H, proper H → onPlane H A → onPlane H A' → onPlane H B → samePlane p H

def binary (a b c x y : ℝ) := a*x^2+b*x*y+c*y^2

/-- Every point of the indicated three opposite-plane intersections is on H. -/
def oppositeLines (H P₁ P₂ P₃ P₄ P₅ P₆ : Four) : Prop :=
  ∀ X, ((onPlane P₁ X ∧ onPlane P₄ X) ∨ (onPlane P₂ X ∧ onPlane P₅ X) ∨
    (onPlane P₃ X ∧ onPlane P₆ X)) → onPlane H X

/-- Equality of projective points, expressed through plane incidence. -/
def samePoint (p q : Four) : Prop := ∀ L, onPlane L p ↔ onPlane L q

/-- The embedded projective planes u=0 and v=0. -/
def pack (side : Bool) (x y z : ℝ) : Four :=
  if side then ⟨x,y,0,z⟩ else ⟨x,y,z,0⟩

/-- Plane section of the single quadric
Q(x,y) + u(kx+ly) + v(mx+ny) + e*u*v = 0, using unrestricted common
binary quadratic and linear coefficients. -/
def conic (side : Bool) (A B C k l : ℝ) (P : Four) : Prop :=
  ∃ x y z : ℝ, P = pack side x y z ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    binary A B C x y + z*(k*x+l*y) = 0

/-- The tangent at the distinguished vertex is not a component of the conic.
Together with (k,l) nonzero, this is the nonsingularity condition. -/
def smoothSection (A B C k l : ℝ) : Prop := (k ≠ 0 ∨ l ≠ 0) ∧
  ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → k*x+l*y = 0 → binary A B C x y ≠ 0

theorem main : ∀ (A B C k l m n : ℝ) (A₂ A₃ A₄ A₅ A₆ B₂ B₃ B₄ B₅ B₆ B₇ : Four)
    (P₁ P₂ P₃ P₄ P₅ P₆ : Four)
    (smA : smoothSection A B C k l) (smB : smoothSection A B C m n)
    (as : ∀ p ∈ [A₂,A₃,A₄,A₅,A₆], conic false A B C k l p)
    (bs : ∀ p ∈ [B₂,B₃,B₄,B₅,B₆,B₇], conic true A B C m n p)
    (av : ¬samePoint A₃ ⟨0,0,1,0⟩) (axz : ¬samePoint A₂ A₆)
    (different : ¬samePoint ⟨0,0,0,1⟩ B₂ ∧ ¬samePoint B₂ B₃ ∧ ¬samePoint B₃ B₄ ∧
      ¬samePoint B₄ B₅ ∧ ¬samePoint B₅ B₆ ∧ ¬samePoint B₆ B₇)
    (distinctPlanes : ∃ X, onPlane P₁ X ∧ ¬ onPlane P₄ X)
    (e₁ : step P₁ ⟨0,0,1,0⟩ A₂ ⟨0,0,0,1⟩ B₂)
    (e₂ : step P₂ A₂ A₃ B₂ B₃) (e₃ : step P₃ A₃ A₄ B₃ B₄)
    (e₄ : step P₄ A₄ A₅ B₄ B₅) (e₅ : step P₅ A₅ A₆ B₅ B₆)
    (e₆ : step P₆ A₆ ⟨0,0,1,0⟩ B₆ B₇),
    samePoint B₇ ⟨0,0,0,1⟩ ∧ ∃ H, proper H ∧ oppositeLines H P₁ P₂ P₃ P₄ P₅ P₆ := by sorry

end OMA.S_mo_304096
