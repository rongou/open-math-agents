import Mathlib

/-!
# Spin frames and the two quaternionic conventions
https://mathoverflow.net/questions/374723

Work uniformly in the base point, hence also over the round three-sphere.
P is the spin frame fibre, E its projection to frames of the tangent space V,
and act the principal right action. We need only the covering law, so the
result applies without choosing a trivialization or a particular spin lift.
The lifted coframe uses the same spin label and the inverse frame. The two
quotients use Bryant's diagonal right actions from his comment. In local
spin gauges the resulting map is a fixed smooth real linear involution.

All forms below are evaluated on an arbitrary tangent vector. The entries
r,s,t are the components of rho. The columns of the frame connection are
the infinitesimal rotations of i,j,k. Differentiating the dual pairing
gives the negative transpose on dual basis elements. For the changing spin gauge q the
connection transforms to q⁻¹ (rho q + dq). The product rule for a q
then forces the cancellation of a dq in the right convention. The
minus sign comes from the inverse in the right representation, not
from replacing the principal connection by its negative.
-/
noncomputable section
namespace OMA.S_mo_374723
abbrev H := Quaternion ℝ
abbrev U := {q : H // star q * q = 1 ∧ q * star q = 1}
abbrev D := Fin 3 → ℝ
def imag (v : D) : H := ⟨0,v 0,v 1,v 2⟩
def vec (a : H) : D := ![a.imI,a.imJ,a.imK]
def rot (q : U) (v : D) : D := vec (q.val * imag v * star q.val)

variable {P : Type} (act : P → U → P)
def frameRel (a b : P × H) : Prop :=
  ∃ q : U, b = (act a.1 q, star q.val * a.2)
def coRel (a b : P × H) : Prop :=
  ∃ q : U, b = (act a.1 q, a.2 * q.val)

def I : H := ⟨0,1,0,0⟩
def J : H := ⟨0,0,1,0⟩
def K : H := ⟨0,0,0,1⟩
def rho (r s t : ℝ) : H := ⟨0,r,s,t⟩
def omega (r s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,-2*t,2*s; 2*t,0,-2*r; -2*s,2*r,0]

/-- The three ordered Clifford products in the question. -/
def spin (w : Matrix (Fin 3) (Fin 3) ℝ) (a : H) : H :=
  (-1/2 : ℝ) • (w 0 1 • (I * J * a) + w 0 2 • (I * K * a) + w 1 2 • (J * K * a))

def leftForm (r s t : ℝ) (a d : H) : H :=
  ⟨d.re-a.imI*r-a.imJ*s-a.imK*t, d.imI+a.re*r-a.imJ*t+a.imK*s,
   d.imJ+a.re*s+a.imI*t-a.imK*r, d.imK+a.re*t-a.imI*s+a.imJ*r⟩

def rightForm (r s t : ℝ) (a d : H) : H :=
  ⟨d.re+a.imI*r+a.imJ*s+a.imK*t, d.imI-a.re*r-a.imJ*t+a.imK*s,
   d.imJ-a.re*s+a.imI*t-a.imK*r, d.imK-a.re*t-a.imI*s+a.imJ*r⟩

theorem main :
    (∀ (P V : Type) [AddCommGroup V] [Module ℝ V]
      (act : P → U → P) (E : P → D ≃ₗ[ℝ] V),
      (∀ p q v, E (act p q) v = E p (rot q v)) →
      (∀ p q x, (E (act p q)).symm x =
        vec (star q.val * imag ((E p).symm x) * q.val)) ∧
      (∀ p, ((E p).symm).symm = E p) ∧
      (∃ F : Quot (frameRel act) ≃ Quot (coRel act),
        ∀ p a, F (Quot.mk _ (p,a)) = Quot.mk _ (p,star a))) ∧
    (∃ C : H ≃ₗ[ℝ] H, (∀ a, C a = star a) ∧ ContDiff ℝ ⊤ C ∧
      (∀ a d, fderiv ℝ C a d = star d) ∧
      ∀ (q : U) a, C (q.val * a) = C a * star q.val) ∧
    ∀ r s t : ℝ,
      let w := omega r s t
      let R := rho r s t
      (∀ v : D, imag (w.mulVec v) = R * imag v - imag v * R) ∧
      (∀ B : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i j, B j i + w i j = 0) ↔ B = w) ∧
      (∀ a d : H, d + spin w a = leftForm r s t a d ∧
        d + spin w a = d + R * a ∧
        d - a * R = rightForm r s t a d ∧
        star (leftForm r s t a d) = rightForm r s t (star a) (star d)) ∧
      (∀ (q : U) (dq a d : H),
        (d * q.val + a * dq) - (a * q.val) * (star q.val * (R * q.val + dq)) =
          rightForm r s t a d * q.val) ∧
      (∀ φ : H, (∀ a d : H, star (d + spin w a) = star d - star a * φ) ↔ φ = R) ∧
      ((∀ a d : H, leftForm r s t a d = rightForm (-r) (-s) (-t) a d) ↔ R = 0) := by sorry

end OMA.S_mo_374723
