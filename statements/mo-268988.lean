import Mathlib

/-!
# Simple elliptic surface singularity
https://mathoverflow.net/questions/268988
See Jason Starr's comment https://mathoverflow.net/questions/268988#comment665198_268988

We use complex analytic coordinates. A torus is given with its standard
degree-one theta data (a choice of origin for the theta divisor). In the
usual elliptic Picard parametrization a line bundle of nonzero degree d
is O(d[p]) for a variable point p, since multiplication by d on the
torus is onto. We use the translate theta(z-p) for that point.
Degree zero uses an arbitrary unitary character. The weight is the
reciprocal norm of the theta frame, normalized to be at least one.
For example on C/(Z+τZ), Im τ > 0, use the odd Jacobi theta with
periods 1 and τ, with multiplier (-1)^(a+b) exp(-πi b²τ - 2πi b z)
for a+bτ and weight exp(π (Im z)² / Im τ). No ampleness, embedding
or contraction is part of the theta data.

We express the blow-down in local embedded analytic coordinates, with
the image understood with its normalization. The existence assertion
constructs a proper holomorphic map to finite-dimensional affine space,
with local holomorphic left inverses off the exceptional fiber. The
necessity assertion even works in a single chart around the image point.
-/

namespace OMA.S_mo_268988
open Set Filter Topology

structure Torus where
  Γ : AddSubgroup ℂ
  count : (Γ : Set ℂ).Countable
  discrete : IsDiscrete (Γ : Set ℂ)
  K : Set ℂ
  compact : IsCompact K
  reps : ∀ z : ℂ, ∃ w ∈ K, z - w ∈ Γ
  θ : ℂ → ℂ
  entire : Differentiable ℂ θ
  zeros : ∀ z, θ z = 0 ↔ z ∈ Γ
  simple : deriv θ 0 ≠ 0
  j : ℂ → ℂ → ℂ
  unit : ∀ l z, j l z ≠ 0
  hol : ∀ l, Differentiable ℂ (j l)
  cocycle : ∀ l ∈ Γ, ∀ k ∈ Γ, ∀ z, j (l+k) z = j l (z+k) * j k z
  law : ∀ l ∈ Γ, ∀ z, θ (z+l) = j l z * θ z
  affineExp : ∀ l ∈ Γ, ∃ a b : ℂ, ∀ z, j l z = a * Complex.exp (b*z)
  m : ℂ → ℝ
  cont : Continuous m
  lower : ∀ z, 1 ≤ m z
  metric : ∀ l ∈ Γ, ∀ z, m (z+l) = ‖j l z‖ * m z

abbrev Factor := ℂ → ℂ → ℂ

/-- Factor for the point divisor [p]. -/
def point (T : Torus) (p : ℂ) : Factor := fun l z => T.j l (z-p)

/-- The fiber coordinate changes by multiplication by A l z. -/
def Line (T : Torus) (A : Factor) : Prop :=
  (∃ d : ℕ, ∃ p : ℂ, 0 < d ∧ (A = point T p ^ d ∨ A = (point T p ^ d)⁻¹)) ∨
  (∃ χ : ℂ → ℂ, (∀ l ∈ T.Γ, ‖χ l‖ = 1) ∧
    (∀ l ∈ T.Γ, ∀ k ∈ T.Γ, χ (l+k) = χ l * χ k) ∧ A = fun l _ => χ l)

def Sect (T : Torus) (A : Factor) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ l ∈ T.Γ, ∀ z, f (z+l) = A l z * f z

/-- A positive tensor power has a base-point-free finite linear system
separating points and tangent vectors, in projective coordinates. -/
def Ample (T : Torus) (A : Factor) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ S : Finset (ℂ → ℂ),
    (∀ f ∈ S, Sect T (A ^ n) f) ∧
    (∀ z, ∃ f ∈ S, f z ≠ 0) ∧
    (∀ z w, (∀ f ∈ S, ∀ g ∈ S, f z * g w = f w * g z) → z-w ∈ T.Γ) ∧
    (∀ z, ∃ f ∈ S, ∃ g ∈ S, g z ≠ 0 ∧ deriv (f / g) z ≠ 0)

abbrev Plane := ℂ × ℂ

def Same (T : Torus) (A : Factor) (p q : Plane) : Prop :=
  ∃ l ∈ T.Γ, q.1 = p.1 + l ∧ q.2 = A l p.1 * p.2

def zeroSection : Set Plane := {p | p.2 = 0}

/-- Embedded elliptic curve in covering coordinates. The period condition
is equivariance of the lift for the deck actions. We impose immersion
and injectivity on the quotient, without specifying the base map. -/
def Elliptic (T : Torus) (A : Factor) (E : Set Plane) : Prop :=
  ∃ B : Torus, ∃ f v : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ v ∧
    (∀ x, deriv f x ≠ 0 ∨ deriv v x ≠ 0) ∧
    (∀ l ∈ B.Γ, ∃ m ∈ T.Γ, ∀ x, f (x+l) = f x+m ∧ v (x+l) = A m (f x)*v x) ∧
    (∀ x y, Same T A (f x,v x) (f y,v y) → y-x ∈ B.Γ) ∧
    E = {p | ∃ x, Same T A (f x,v x) p}

/-- A holomorphic chart separating points away from the collapsed fiber. -/
def LocalCollapse (T : Torus) (A : Factor) (E : Set Plane) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ E ⊆ U ∧ ∃ I : Type, ∃ _inst : Fintype I, ∃ F : Plane → I → ℂ,
    (∀ p ∈ U, DifferentiableAt ℂ F p) ∧
    (∀ p ∈ U, ∀ q, Same T A p q → q ∈ U ∧ F q = F p) ∧
    (∀ p ∈ U, F p = 0 ↔ p ∈ E) ∧
    (∀ p ∈ U, ∀ q ∈ U, F p = F q → F p ≠ 0 → Same T A p q)

/-- Properness is required on the actual quotient total space.
The local inverses are in the covering coordinates, hence give immersions. -/
def Blowdown (T : Torus) (A : Factor) (E : Set Plane) : Prop :=
  ∃ I : Type, ∃ _inst : Fintype I, ∃ F : Plane → I → ℂ, Differentiable ℂ F ∧
    (∀ p q, Same T A p q → F q = F p) ∧
    (∀ p, F p = 0 ↔ p ∈ E) ∧
    (∀ p q, F p = F q → F p ≠ 0 → Same T A p q) ∧
    (∃ π : Quot (Same T A) → I → ℂ, IsProperMap π ∧ ∀ p, π (Quot.mk _ p) = F p) ∧
    (∀ p ∉ E, ∃ G : (I → ℂ) → Plane,
      DifferentiableAt ℂ G (F p) ∧ ∀ᶠ q in 𝓝 p, G (F q) = q)

/-- Derivative in the transverse direction at the zero section. -/
noncomputable def normal (A : Factor) : Factor :=
  fun l z => deriv (fun t : ℂ => A l z * t) 0

/-- The Jacobian determinant of the coordinate change (z,t) ↦ (z+l,A(l,z)t). -/
noncomputable def jac (A : Factor) (l z t : ℂ) :=
  deriv (fun x => x+l) z * deriv (fun y => A l z * y) t -
  deriv (fun _ : ℂ => z+l) t * deriv (fun x => A l x * t) z

/-- A nowhere vanishing two-form off the exceptional divisor, with
a simple pole there. In these coordinates it is b(z,t) dz ∧ dt / t.
On the resolution this represents discrepancy -1. -/
def LogVolume (T : Torus) (A : Factor) : Prop :=
  ∃ b : Plane → ℂ, Differentiable ℂ b ∧ (∀ p, b p ≠ 0) ∧
    ∀ l ∈ T.Γ, ∀ z t, t ≠ 0 →
      b (z+l,A l z*t) / (A l z*t) * jac A l z t = b (z,t) / t

theorem main : ∀ (T : Torus) (A : Factor), Line T A →
    (∀ p q, Quot.mk (Same T A) p = Quot.mk _ q ↔ Same T A p q) ∧
    (∀ p, ∃ f, Sect T (point T p) f ∧ (∀ z, f z = 0 ↔ z-p ∈ T.Γ) ∧ deriv f p ≠ 0) ∧
    normal A = A ∧ LogVolume T A ∧
    (∀ E, (Elliptic T A E ∧ LocalCollapse T A E) ↔
      E = zeroSection ∧ Ample T A⁻¹ ∧ ¬ Ample T A) ∧
    (Ample T A⁻¹ ↔ Blowdown T A zeroSection) ∧
    (Ample T A⁻¹ ↔ ∃ d : ℕ, ∃ p : ℂ, 0 < d ∧ A = (point T p ^ d)⁻¹) := by
  sorry

end OMA.S_mo_268988
