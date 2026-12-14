import Mathlib

namespace OMA.S_mo_300722

open scoped Manifold ContDiff

universe u u₁ u₂

abbrev Coordinates (dimension : ℕ) := EuclideanSpace ℝ (Fin dimension)

noncomputable abbrev Model (dimension : ℕ) := 𝓘(ℝ, Coordinates dimension)

structure SymplecticManifold (dimension : ℕ) where
  Point : Type u
  [topology : TopologicalSpace Point]
  [hausdorff : T2Space Point]
  [secondCountable : SecondCountableTopology Point]
  [charts : ChartedSpace (Coordinates dimension) Point]
  [smoothCharts : IsManifold (Model dimension) ∞ Point]
  form : (x : Point) → TangentSpace (Model dimension) x [⋀^Fin 2]→L[ℝ] ℝ
  nondegenerate : ∀ (x : Point) (v : TangentSpace (Model dimension) x),
    (∀ w, form x ![v, w] = 0) → v = 0
  smoothClosed : ∀ x : Point,
    let chart := chartAt (Coordinates dimension) x
    let coordinateForm : Coordinates dimension → Coordinates dimension [⋀^Fin 2]→L[ℝ] ℝ :=
      fun y => (form (chart.symm y)).compContinuousLinearMap
        ((mfderiv (Model dimension) (Model dimension) chart.symm y).comp
          (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)
    ContDiffOn ℝ ∞ coordinateForm chart.target ∧
      ∀ y ∈ chart.target, extDerivWithin coordinateForm chart.target y = 0

variable {d m : ℕ}

instance (M : SymplecticManifold d) : TopologicalSpace M.Point := M.topology
instance (M : SymplecticManifold d) : T2Space M.Point := M.hausdorff
instance (M : SymplecticManifold d) : SecondCountableTopology M.Point := M.secondCountable
instance (M : SymplecticManifold d) : ChartedSpace (Coordinates d) M.Point := M.charts
instance (M : SymplecticManifold d) : IsManifold (Model d) ∞ M.Point := M.smoothCharts

def IsHamiltonianVector (M : SymplecticManifold d) (f : M.Point → ℝ)
    (x : M.Point) (v : TangentSpace (Model d) x) : Prop :=
  ∀ w, M.form x ![v, w] =
    NormedSpace.fromTangentSpace (f x) (mfderiv (Model d) 𝓘(ℝ) f x w)

structure HamiltonianCircleAction (M : SymplecticManifold d) where
  act : ℝ → M.Point → M.Point
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ s t x, act (s + t) x = act s (act t x)
  act_one : ∀ x, act 1 x = x
  smoothAct : ContMDiff (𝓘(ℝ).prod (Model d)) (Model d) ∞
    (fun p : ℝ × M.Point => act p.1 p.2)
  preservesForm : ∀ t x,
    (M.form (act t x)).compContinuousLinearMap
      (mfderiv (Model d) (Model d) (act t) x) = M.form x
  hamiltonian : M.Point → ℝ
  smoothHamiltonian : ContMDiff (Model d) 𝓘(ℝ) ∞ hamiltonian
  invariantHamiltonian : ∀ t x, hamiltonian (act t x) = hamiltonian x
  generates : ∀ x, IsHamiltonianVector M hamiltonian x
    (mfderiv 𝓘(ℝ) (Model d) (fun t : ℝ => act t x) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1))

variable {Y : SymplecticManifold d}

def FreeAt (A : HamiltonianCircleAction Y) (x : Y.Point) : Prop :=
  ∀ t, A.act t x = x → ∃ k : ℤ, t = (k : ℝ)

def Semifree (A : HamiltonianCircleAction Y) : Prop :=
  ∀ x, (∀ t, A.act t x = x) ∨ FreeAt A x

abbrev Level (A : HamiltonianCircleAction Y) (c : ℝ) :=
  {x : Y.Point // A.hamiltonian x = c}

def FreeOnLevel (A : HamiltonianCircleAction Y) (c : ℝ) : Prop :=
  ∀ x : Level A c, FreeAt A x.val

def SmoothInvariantLift (A : HamiltonianCircleAction Y) {c : ℝ}
    {M : SymplecticManifold m} (π : Level A c → M.Point)
    (f : M.Point → ℝ) (F : Y.Point → ℝ) (U : Set Y.Point) : Prop :=
  IsOpen U ∧ ContMDiffOn (Model d) 𝓘(ℝ) ∞ F U ∧
    (∀ t x, x ∈ U → A.act t x ∈ U ∧ F (A.act t x) = F x) ∧
    ∀ x : Level A c, x.val ∈ U → F x.val = f (π x)

def IsSymplecticReduction (A : HamiltonianCircleAction Y) (c : ℝ)
    (M : SymplecticManifold m) : Prop :=
  Nonempty (Level A c) ∧
    ∃ π : Level A c → M.Point,
      Topology.IsQuotientMap π ∧
      (∀ x y, π x = π y ↔ ∃ t, A.act t x.val = y.val) ∧
      (∀ f : M.Point → ℝ, ContMDiff (Model m) 𝓘(ℝ) ∞ f ↔
        ∀ x : Level A c, ∃ U F, x.val ∈ U ∧ SmoothInvariantLift A π f F U) ∧
      ∀ (f g : M.Point → ℝ) (F G : Y.Point → ℝ) (U : Set Y.Point),
        SmoothInvariantLift A π f F U → SmoothInvariantLift A π g G U →
        ∀ (x : Level A c), x.val ∈ U →
        ∀ (v w : TangentSpace (Model d) x.val)
          (v' w' : TangentSpace (Model m) (π x)),
          IsHamiltonianVector Y F x.val v → IsHamiltonianVector Y G x.val w →
          IsHamiltonianVector M f (π x) v' → IsHamiltonianVector M g (π x) w' →
          Y.form x.val ![v, w] = M.form (π x) ![v', w']

/--
Nick L, https://mathoverflow.net/questions/300722

Suppose two compact symplectic manifolds of dimension 2n are reductions at free levels
of a connected Hamiltonian circle manifold of dimension 2n+2. Both should be reductions
of a single connected Hamiltonian circle manifold of the same dimension with a semifree
action.

The opening sentence specifies compact endpoints and one connected ambient manifold in
the conclusion. The question specifies connectedness for the input and freeness on
each entire input level. The levels are nonempty as they are in the Hamiltonian image.
The ambient manifolds and Hamiltonians have the scope stated in those sentences,
with no compactness or properness condition. The two levels may coincide.
The last sentence identifies semifreeness with trivial or full stabilizers.

The circle is modeled as real time modulo the integers, with generator given by
differentiation at time zero. The sign convention is contraction of the form with
the generator equal to the Hamiltonian differential. Manifolds are smooth, Hausdorff,
second countable and without boundary. A reduction identified with a symplectic
manifold has the quotient topology on the orbits, smooth functions given locally
by smooth invariant lifts on invariant open sets, and the induced Poisson bracket
(Sjamaar and Lerman, https://annals.math.princeton.edu/1991/134-2/p05).
This encodes the symplectomorphism in the opening sentence and allows any level
whose reduction has that structure.

Not stated here: ease of finding counterexamples, which is an informal follow-up.

Controls: in the linear action of weights 1 and 2, sampled twelve times per period
at a free point, a point of order-two stabilizer and a fixed point. Compared the
contraction with a finite difference of the Hamiltonian. In the torus times cylinder
model, compared the ambient and reduced brackets of the sine functions of the two
torus coordinates at levels -2, 0 and 3. Checked that the conclusion uses the single
ambient manifold specified by Nick L. Li and Ruan define a finite chain in
https://arxiv.org/abs/0906.3265 .
-/
theorem main :
    ∀ (n : ℕ) (M₁ : SymplecticManifold.{u₁} (2 * n)) (M₂ : SymplecticManifold.{u₂} (2 * n)),
      CompactSpace M₁.Point → CompactSpace M₂.Point →
      ∀ (Y' : SymplecticManifold.{u} (2 * n + 2)) (A' : HamiltonianCircleAction Y'),
        ConnectedSpace Y'.Point →
        ∀ c₁ c₂ : ℝ,
          FreeOnLevel A' c₁ → FreeOnLevel A' c₂ →
          IsSymplecticReduction A' c₁ M₁ → IsSymplecticReduction A' c₂ M₂ →
          ∃ (Y : SymplecticManifold.{u} (2 * n + 2)) (A : HamiltonianCircleAction Y),
            ConnectedSpace Y.Point ∧ Semifree A ∧
              ∃ c₁' c₂' : ℝ, IsSymplecticReduction A c₁' M₁ ∧ IsSymplecticReduction A c₂' M₂ := by
  sorry

end OMA.S_mo_300722
