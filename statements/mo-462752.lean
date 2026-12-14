import Mathlib

namespace OMA.S_mo_462752

open scoped Manifold ContDiff BigOperators
open Set TopologicalSpace MeasureTheory

abbrev ComplexSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

def UnitDisc (n : ℕ) : Opens (ComplexSpace n) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

abbrev CubeSpace (k : ℕ) := Fin k → ℝ

def unitCube (k : ℕ) : Set (CubeSpace k) := Icc 0 1

/-- A smooth singular cube, represented as a map on the closed unit cube. -/
def SmoothCube {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace F] [ChartedSpace G F] (k : ℕ) :=
  {q : unitCube k → F //
    ∃ g : CubeSpace k → F,
      ContMDiffOn 𝓘(ℝ, CubeSpace k) 𝓘(ℝ, G) ∞ g (unitCube k) ∧
        ∀ t : unitCube k, g t = q t}

instance {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace F] [ChartedSpace G F] (k : ℕ) :
    CoeFun (SmoothCube (G := G) (F := F) k) (fun _ ↦ unitCube k → F) :=
  ⟨Subtype.val⟩

def facePoint {k : ℕ} (j : Fin (k + 1)) (b : Bool) (t : unitCube k) :
    unitCube (k + 1) :=
  ⟨j.insertNth (if b then (1 : ℝ) else 0) (↑t : CubeSpace k), by
    have hl : (0 : CubeSpace k) ≤ t.val := t.property.1
    have hu : t.val ≤ (1 : CubeSpace k) := t.property.2
    constructor <;> intro a
    · refine Fin.succAboveCases j ?_ (fun i ↦ ?_) a
      · cases b <;> simp
      · simpa using hl i
    · refine Fin.succAboveCases j ?_ (fun i ↦ ?_) a
      · cases b <;> simp
      · simpa using hu i⟩

section Cohomology

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace F] [ChartedSpace G F]

/-- Compose with the face that fixes coordinate j to zero or one. -/
def cubeFace {k : ℕ} (q : SmoothCube (G := G) (F := F) (k + 1))
    (j : Fin (k + 1)) (b : Bool) : SmoothCube (G := G) (F := F) k := by
  refine ⟨fun t ↦ q (facePoint j b t), ?_⟩
  rcases q.property with ⟨g, hg, heq⟩
  let h : CubeSpace k → CubeSpace (k + 1) :=
    fun t ↦ j.insertNth (if b then (1 : ℝ) else 0) t
  have hh : ContDiff ℝ ∞ h := by
    apply contDiff_pi.mpr
    intro a
    refine Fin.succAboveCases j ?_ (fun i ↦ ?_) a
    · simpa [h] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : CubeSpace k ↦ if b then (1 : ℝ) else 0))
    · simpa [h] using (contDiff_apply ℝ ℝ i : ContDiff ℝ ∞ (fun t : CubeSpace k ↦ t i))
  exact ⟨g ∘ h,
    hg.comp hh.contMDiff.contMDiffOn (fun t ht ↦ (facePoint j b ⟨t, ht⟩).property),
    fun t ↦ heq (facePoint j b t)⟩

abbrev CubicalChain (G F : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace F] [ChartedSpace G F] (k : ℕ) :=
  SmoothCube (G := G) (F := F) k →₀ ℂ

noncomputable def cubicalBoundary (k : ℕ) :
    CubicalChain G F (k + 1) →ₗ[ℂ] CubicalChain G F k :=
  Finsupp.lift (CubicalChain G F k) ℂ _ fun q ↦ ∑ j : Fin (k + 1), (-1 : ℂ) ^ j.val •
    (Finsupp.single (cubeFace q j true) (1 : ℂ) - Finsupp.single (cubeFace q j false) 1)

noncomputable def degenerateChains (k : ℕ) : Submodule ℂ (CubicalChain G F k) :=
  Submodule.span ℂ
    {c | ∃ q : SmoothCube (G := G) (F := F) k, c = Finsupp.single q 1 ∧
      ∃ j : Fin k, ∀ s t : unitCube k, (∀ a : Fin k, a ≠ j → s.val a = t.val a) →
        q s = q t}

/-- Representatives of cycles in the cubical complex modulo degenerate cubes. -/
noncomputable def cubicalCycles (G F : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace F] [ChartedSpace G F] :
    (k : ℕ) → Submodule ℂ (CubicalChain G F k)
  | 0 => ⊤
  | k + 1 => (degenerateChains k).comap (cubicalBoundary k)

/-- Smooth singular cohomology, as functionals on cycles that vanish on boundaries
and degenerate chains. -/
noncomputable def cubicalCohomology (G F : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace F] [ChartedSpace G F] (k : ℕ) :
    Submodule ℂ (Module.Dual ℂ (cubicalCycles G F k)) :=
  ((LinearMap.range (cubicalBoundary k) ⊔ degenerateChains k).comap
    (cubicalCycles G F k).subtype).dualAnnihilator

end Cohomology

section Forms

variable {m k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]

abbrev ComplexForm (m : ℕ) (X : Type*) (k : ℕ) :=
  X → (ComplexSpace m) [⋀^Fin k]→L[ℂ] ℂ

/-- Coefficients in the chart at x of a form specified on the tangent spaces of X. -/
noncomputable def formInChart (η : ComplexForm m X k) (x : X) (z : ComplexSpace m) :
    (ComplexSpace m) [⋀^Fin k]→L[ℂ] ℂ :=
  let I := 𝓘(ℂ, ComplexSpace m)
  let e := extChartAt I x
  (η (e.symm z)).compContinuousLinearMap (mfderiv I I e.symm z)

def IsHolomorphicFormOn (η : ComplexForm m X k) (s : Set X) : Prop :=
  ∀ x : X, let e := extChartAt 𝓘(ℂ, ComplexSpace m) x
    AnalyticOnNhd ℂ (formInChart η x) (e.target ∩ e.symm ⁻¹' s)

/-- Closedness after restriction to the fibers, tested on vertical tangent vectors. -/
def IsFiberwiseClosed {n : ℕ} (f : X → UnitDisc n) (η : ComplexForm m X k)
    (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ v : Fin (k + 1) → ComplexSpace m,
    (∀ j, mfderiv 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) f x (v j) = 0) →
    extDeriv (formInChart η x) (extChartAt 𝓘(ℂ, ComplexSpace m) x x) v = 0

/-- Extend outside the cube so that manifold derivatives within the cube can be used. -/
noncomputable def extendCube {Y : Type*} (g : unitCube k → Y) (t : CubeSpace k) : Y := by
  classical
  exact if ht : t ∈ unitCube k then g ⟨t, ht⟩ else g ⟨0, by simp [unitCube]⟩

/-- Integrate a pullback to the ordered coordinate cube. -/
noncomputable def integrateCube (η : ComplexForm m X k) (g : unitCube k → X) : ℂ :=
  ∫ t in unitCube k,
    (η (extendCube g t)).restrictScalars ℝ
      (fun j ↦ mfderivWithin 𝓘(ℝ, CubeSpace k) 𝓘(ℝ, ComplexSpace m)
        (extendCube g) (unitCube k) t ((Pi.basisFun ℝ (Fin k)) j))

noncomputable def period {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace F] [ChartedSpace G F]
    (η : ComplexForm m X k) (ι : F → X) : CubicalChain G F k →ₗ[ℂ] ℂ :=
  Finsupp.lift ℂ ℂ _ fun q ↦ integrateCube η (ι ∘ q)

end Forms

/--
MathOverflow question by Vik78. https://mathoverflow.net/questions/462752
Lean statement credit @evnsnclr.

For a proper surjective holomorphic submersion to the unit disc, smoothly
trivial with connected fiber, take a holomorphic form on the inverse image of
an open subset. If the form restricts to a closed form on every fiber there,
its fiberwise cohomology coordinates in a flat frame are holomorphic.

The opening sentence's unit disc in complex n-space is taken to be the
Euclidean open unit ball. That sentence also supplies the global smooth
trivialization. The complex atlas gives the real smooth structure used for
it. The complex manifold X and the smooth reference fiber use Hausdorff,
second-countable, finite-dimensional manifold conventions.
The sentence taking the fiberwise class in H^i fixes the form degree to i.
The symbol r in the expansion gives the frame size. The title and the
sentence placing the smooth form on f⁻¹(U) fix the domain of the holomorphic
form to f⁻¹(U). The total function representing the form only has regularity
and closedness conditions on this open subset. Fiber closedness is expressed
by the exterior derivative in a chart evaluated on vertical tangent vectors.

The given smooth trivialization identifies the local system with the
cohomology of the reference fiber. The sections e_i in the first paragraph
are therefore a locally constant family of bases. Cohomology is represented
by the dual of normalized smooth cubical homology with complex coefficients.
The sentence defining the fiberwise class and the expansion is expressed by
evaluating that expansion on every smooth cubical cycle, using integration
of the restricted form for the class pairing.

Controls. On the product with the square elliptic curve, midpoint quadrature
with 2048 samples gave the periods of (1 + z) dw along the two lattice
generators, using smooth translations and reparametrizations of the loops.
At 0, 0.2 + 0.1i, -0.4 + 0.5i and 0.7 - 0.3i these agreed to within 10⁻¹²
with 1 + z and i(1 + z), respectively. The form is closed on each fiber and
has nonzero exterior derivative on the total space. Lean and lint were
checked with lean-try-statement.

Not stated here: The final follow-up imposing closedness on all of X is a
separate stronger hypothesis. This statement treats the title question.
-/
theorem main :
    ∀ {n m d k r : ℕ} {X F : Type*}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (ComplexSpace m) X]
    [IsManifold 𝓘(ℂ, ComplexSpace m) ω X] [IsManifold 𝓘(ℝ, ComplexSpace m) ∞ X]
    [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [ConnectedSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) F]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ F]
    (f : X → UnitDisc n) (_ : IsProperMap f) (_ : Function.Surjective f)
    (_ : ContMDiff 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) ω f)
    (_ : ∀ x : X, Function.Surjective
      (mfderiv 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) f x))
    (τ : (UnitDisc n × F) ≃ₘ⟮
      (𝓘(ℝ, ComplexSpace n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)),
      𝓘(ℝ, ComplexSpace m)⟯ X)
    (_ : ∀ p : UnitDisc n × F, f (τ p) = p.1)
    (U : Opens (UnitDisc n))
    (e : U → Module.Basis (Fin r) ℂ (cubicalCohomology (EuclideanSpace ℝ (Fin d)) F k))
    (_ : IsLocallyConstant e)
    (η : ComplexForm m X k) (_ : IsHolomorphicFormOn η (f ⁻¹' (U : Set (UnitDisc n))))
    (_ : IsFiberwiseClosed f η (f ⁻¹' (U : Set (UnitDisc n))))
    (c : Fin r → U → ℂ)
    (_ : ∀ z : U, ∀ a : cubicalCycles (EuclideanSpace ℝ (Fin d)) F k,
      period η (fun y ↦ τ (z.val, y)) a.val =
        ∑ j : Fin r, c j z * (e z j).val a),
    ∀ j, MDifferentiable 𝓘(ℂ, ComplexSpace n) 𝓘(ℂ, ℂ) (c j) := by
  sorry

end OMA.S_mo_462752
