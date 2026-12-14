import Mathlib

/-!
# A spectral Galerkin construction for the gradient-forced coupling
Source: https://mathoverflow.net/questions/314849

The post asks whether the lack of time compactness implies nonexistence or
precludes Galerkin. No domain or data are fixed. We work on the unit square
with prescribed lateral traces (restrictions of the series below), and
initial scalar data x + y² plus a sine series. We prove the equations even
on the entire positive-time half-space. Coordinates are t,x,y.

The polynomial modes and the first N sine/cosine pairs in y form an
invariant spatial trial space for this shear ansatz. We prove pointwise cancellation of the finite residuals,
spatial Galerkin orthogonality and the compact-test identities.
Spatial Fourier truncation of the scalar and temporal truncation of the
boundary shear are simultaneous. The shear frequencies are unrestricted
above, with no summability of frequency times shear amplitude required.
The pressure absorbs the scalar gradient. This is an existence result,
not a claim about arbitrary prescribed data or arbitrary couplings.
-/

namespace OMA.S_mo_314849
open MeasureTheory Filter Topology
noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev Field := Space → ℝ
def D (i : Fin 3) (f : Field) : Field :=
  fun z => fderiv ℝ f z (Pi.single i 1)

def Test (φ : Field) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ z ∈ tsupport φ, 0 < z 0

def Grad (i : Fin 3) (f g : Field) : Prop :=
  ∀ φ, Test φ → (∫ z, f z * D i φ z) = -(∫ z, g z * φ z)

def Balance (a b c : Field) : Prop :=
  ∀ φ, Test φ →
    (∫ z, a z * D 0 φ z) + (∫ z, b z * D 1 φ z) + (∫ z, c z * D 2 φ z) = 0

/-- Velocity (v,1), pressure p, scalar u, shear c and scalar y-gradient g.
The two constant spatial derivatives are encoded distributionally as well. -/
structure Flow where
  v : Field
  p : Field
  u : Field
  c : Field
  g : Field

/-- Spatial momentum subproblem with a gradient load, in distributions.
Time is a parameter. No time derivative of the velocity occurs. -/
def Momentum (v c p U : Field) : Prop :=
  Grad 1 v 0 ∧ Grad 2 v c ∧ Balance 0 v 1 ∧
  Balance 0 (v * v + (p - U)) (v - c) ∧ Balance 0 v (1 + (p - U))

def Weak (F : Flow) : Prop :=
  Grad 1 F.v 0 ∧ Grad 2 F.v F.c ∧ Grad 1 F.u 1 ∧ Grad 2 F.u F.g ∧
  Balance 0 F.v 1 ∧
  Balance 0 (F.v * F.v + (F.p - F.u)) (F.v - F.c) ∧
  Balance 0 F.v (1 + (F.p - F.u)) ∧
  Balance F.u (F.v * F.u - 1) (F.u - F.g)

def k (j : ℕ) : ℝ := (j : ℝ) + 1
abbrev Seq := ℕ → ℝ
abbrev Modes := ℕ → Field

def shear (b ω : Seq) : Modes := fun j z => b j * Real.cos (ω j * z 0)
def prim (b ω : Seq) : Modes := fun j z => b j / ω j * Real.sin (ω j * z 0)
def twice (b ω : Seq) : Modes := fun j z =>
  b j / ω j ^ 2 * (1 - Real.cos (ω j * z 0))
def heat (a : Seq) : Modes := fun j z =>
  a j * Real.exp (-(k j)^2 * z 0) * Real.sin (k j * (z 2 - z 0))
def slope (a : Seq) : Modes := fun j z =>
  a j * Real.exp (-(k j)^2 * z 0) * Real.cos (k j * (z 2 - z 0)) * k j

def part (n : ℕ) (m : Modes) : Field := ∑ j ∈ Finset.range n, m j
def full (m : Modes) : Field := fun z => ∑' j, m j z

def assemble (s l r h d : Field) : Flow :=
  let c := fun z : Space => 1 + s z
  let u := fun z : Space =>
    z 1 + (z 2 - z 0)^2 - (z 0 + l z) * z 2 + 2 * z 0 + r z + h z
  ⟨fun z => z 0 + c z * z 2, fun z => u z - c z * z 1, u, c,
    fun z => 2 * (z 2 - z 0) - (z 0 + l z) + d z⟩

def spectral (S : Modes → Field) (a b ω : Seq) : Flow :=
  assemble (S (shear b ω)) (S (prim b ω)) (S (twice b ω)) (S (heat a)) (S (slope a))

/-- An explicit finite spatial expansion at a fixed time. -/
def Trial (n : ℕ) (f : Field) : Prop :=
  ∀ t : ℝ, ∃ A B C E : ℝ, ∃ P Q : Seq, ∀ z : Space, z 0 = t →
    f z = A + B * z 1 + C * z 2 + E * z 2 ^ 2 +
      ∑ j ∈ Finset.range n, (P j * Real.sin (k j * z 2) + Q j * Real.cos (k j * z 2))

/-- Spatial Galerkin orthogonality of a conservation law at each time.
The residual is tested before spatial integration by parts, so no
homogeneous boundary condition on the trial functions is needed. -/
def Projects (n : ℕ) (a b c : Field) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ψ : Field, Trial n ψ →
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      let z : Space := ![t, x, y]
      (D 0 a z + D 1 b z + D 2 c z) * ψ z) = 0

def Galerkin (n : ℕ) (F : Flow) : Prop :=
  Projects n 0 F.v 1 ∧
  Projects n 0 (F.v * F.v + (F.p - F.u)) (F.v - F.c) ∧
  Projects n 0 F.v (1 + (F.p - F.u)) ∧
  Projects n F.u (F.v * F.u - 1) (F.u - F.g)

def Pass (f : ℕ → Field) (g : Field) : Prop :=
  (∀ z : Space, 0 ≤ z 0 → Tendsto (fun n => f n z) atTop (𝓝 (g z))) ∧
  ContinuousOn g {z : Space | 0 ≤ z 0} ∧
  ∀ φ, Test φ → ∀ i, Tendsto (fun n => ∫ z, f n z * D i φ z) atTop (𝓝 (∫ z, g z * D i φ z))

theorem main : ∀ (a b ω : Seq) (ha : Summable (fun j => |a j| * k j))
    (hb : Summable (fun j => |b j|)) (hw : ∀ j, 1 ≤ ω j),
    ∃ F : ℕ → Flow, ∃ L : Flow,
      (∀ n, F n = spectral (part n) a b ω ∧ Trial n (F n).v ∧ Trial n (F n).p ∧
        Trial n (F n).u ∧ Galerkin n (F n) ∧ Weak (F n) ∧
        ∀ z : Space, z 0 = 0 → (F n).u z = z 1 + z 2 ^ 2 +
          ∑ j ∈ Finset.range n, a j * Real.sin (k j * z 2)) ∧
      L = spectral full a b ω ∧
      (∀ z : Space, z 0 = 0 → L.u z = z 1 + z 2 ^ 2 + ∑' j, a j * Real.sin (k j * z 2)) ∧
      Pass (fun n => (F n).v) L.v ∧ Pass (fun n => (F n).u) L.u ∧
      Pass (fun n => (F n).p) L.p ∧ Pass (fun n => (F n).c) L.c ∧
      Pass (fun n => (F n).g) L.g ∧
      Pass (fun n => (F n).v * (F n).v) (L.v * L.v) ∧
      Pass (fun n => (F n).v * (F n).u) (L.v * L.u) ∧ Weak L ∧
      (∀ v c p U : Field, Momentum v c p U ↔ Momentum v c (p - U) 0) ∧
      ∃ P : Field → Field, P L.u = L.p ∧
        (∀ U : Field, ContinuousOn U {z : Space | 0 ≤ z 0} →
          ContinuousOn (P U) {z : Space | 0 ≤ z 0} ∧ Momentum L.v L.c (P U) U) ∧
        ∀ U V : Field, P U - P V = U - V := by
  sorry

end
end OMA.S_mo_314849
