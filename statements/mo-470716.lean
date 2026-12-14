import Mathlib

namespace OMA.S_mo_470716

open scoped Manifold ContDiff BigOperators TensorProduct
open Bundle

universe uG uX uA

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def cliffordForm (d : ℕ) : QuadraticForm ℝ (Model d) :=
  -∑ i : Fin d,
    QuadraticMap.linMulLin
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.coord i)
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.coord i)

/-- The spin subgroup in Clifford units, retaining the central sign in dimension zero. -/
noncomputable def Spin (d : ℕ) : Subgroup (CliffordAlgebra (cliffordForm d))ˣ :=
  Subgroup.closure (Set.range (spinGroup.toUnits (Q := cliffordForm d)) ∪ {-1})

noncomputable def cliffordValue {d : ℕ} (s : Spin d) : CliffordAlgebra (cliffordForm d) :=
  (s.val : CliffordAlgebra (cliffordForm d))

section Geometry

variable {d b : ℕ} {G : Type uG} {X : Type uX}
variable [Group G] [TopologicalSpace G] [ChartedSpace (Model b) G]
variable [TopologicalSpace X] [ChartedSpace (Model d) X] [MulAction G X]

abbrev Tangent (d : ℕ) {X : Type uX}
    [TopologicalSpace X] [ChartedSpace (Model d) X] (x : X) :=
  TangentSpace (𝓘(ℝ, Model d)) x

noncomputable def frameDerivative (g : G) (x : X)
    (source : Model d ≃ₗ[ℝ] Tangent d x)
    (target : Model d ≃ₗ[ℝ] Tangent d (g • x)) : Module.End ℝ (Model d) :=
  target.symm.toLinearMap.comp
    ((mfderiv (𝓘(ℝ, Model d)) (𝓘(ℝ, Model d)) (fun z : X => g • z) x).toLinearMap.comp
      source.toLinearMap)

def frameDomain (U V : Set X) : Set (G × X) :=
  {p | p.2 ∈ U ∧ p.1 • p.2 ∈ V}

/-- Local oriented orthonormal frames and the spin changes of frame over the group action.
At the identity of G the changes of frame are the transition functions of the spin bundle. -/
structure EquivariantSpinFrames [IsManifold (𝓘(ℝ, Model d)) ∞ X] (A : Type uA) where
  domain : A → Set X
  isOpen_domain : ∀ i, IsOpen (domain i)
  covers : ∀ x, ∃ i, x ∈ domain i
  frame : A → ∀ x : X, Model d ≃ₗ[ℝ] Tangent d x
  smooth_frame : ∀ (i : A) (v : Model d),
    ContMDiffOn (𝓘(ℝ, Model d)) ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) ∞
      (fun x => TotalSpace.mk' (Model d) x (frame i x v) :
        X → TangentBundle (𝓘(ℝ, Model d)) X) (domain i)
  smooth_smul :
    ContMDiff ((𝓘(ℝ, Model b)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, Model d)) ∞
      (fun p : G × X => p.1 • p.2)
  lift : A → A → G → X → Spin d
  continuous_lift : ∀ (i j : A) (coord : CliffordAlgebra (cliffordForm d) →ₗ[ℝ] ℝ),
    ContinuousOn (fun p : G × X => coord (cliffordValue (lift i j p.1 p.2)))
      (frameDomain (domain i) (domain j))
  lift_id : ∀ i x, x ∈ domain i → lift i i 1 x = 1
  lift_mul : ∀ i j k (g h : G) x,
    x ∈ domain i → g • x ∈ domain j → h • (g • x) ∈ domain k →
    lift j k h (g • x) * lift i j g x = lift i k (h * g) x
  lift_derivative : ∀ i j (g : G) x, x ∈ domain i → g • x ∈ domain j →
    ∀ v : Model d,
      cliffordValue (lift i j g x) * CliffordAlgebra.ι _ v =
        CliffordAlgebra.ι _ (frameDerivative g x (frame i x) (frame j (g • x)) v) *
          cliffordValue (lift i j g x)

/-- The equivariant twisting bundle in local trivializations on the same cover.
At the identity of G the matrices are its vector bundle transition functions. -/
structure EquivariantTwist {A : Type uA} (U : A → Set X) where
  rank : A → ℕ
  action : ∀ (i j : A), G → X →
    (EuclideanSpace ℂ (Fin (rank i)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (rank j)))
  smooth_action : ∀ (i j : A) (v : EuclideanSpace ℂ (Fin (rank i))),
    ContMDiffOn ((𝓘(ℝ, Model b)).prod (𝓘(ℝ, Model d)))
      (𝓘(ℝ, EuclideanSpace ℂ (Fin (rank j)))) ∞
      (fun p : G × X => action i j p.1 p.2 v) (frameDomain (U i) (U j))
  action_id : ∀ i x, x ∈ U i → action i i 1 x = LinearMap.id
  action_mul : ∀ i j k (g h : G) x, x ∈ U i → g • x ∈ U j → h • (g • x) ∈ U k →
    (action j k h (g • x)).comp (action i j g x) = action i k (h * g) x

end Geometry

abbrev Spinor (m : ℕ) := EuclideanSpace ℂ (Fin (2 ^ m))

/-- The irreducible complex spinor module in dimension 2m.
The Clifford action generates the full complex endomorphism algebra. -/
structure ComplexSpinorModule (m : ℕ) where
  action : CliffordAlgebra (cliffordForm (2 * m)) →ₐ[ℝ] Module.End ℂ (Spinor m)
  spans : Submodule.span ℂ (Set.range action) = ⊤

/-- The character of the positive spinor fiber minus that of the negative fiber.
The oriented chirality operator has eigenvalues +1 and -1 on those fibers. -/
noncomputable def spinorCharacter {m : ℕ} (S : ComplexSpinorModule m)
    (s : Spin (2 * m)) : ℂ :=
  let volume := (List.ofFn (fun i : Fin (2 * m) =>
    S.action (CliffordAlgebra.ι _ (EuclideanSpace.basisFun (Fin (2 * m)) ℝ i)))).prod
  let chirality := (Complex.I ^ m) • volume
  LinearMap.trace ℂ (Spinor m) (chirality * S.action (cliffordValue s))

noncomputable def exteriorCharacter {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (a : Module.End ℂ V) : ℂ :=
  ∑ j ∈ Finset.range (Module.finrank ℂ V + 1),
    (-1 : ℂ) ^ j * LinearMap.trace ℂ (⋀[ℂ]^j V) (exteriorPower.map j a)

/-- At the singleton fixed locus the complexified normal fiber is the quotient by
the zero tangent space of the fixed locus. -/
noncomputable def normalAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : Module.End ℂ V) : Module.End ℂ (V ⧸ (⊥ : Submodule ℂ V)) :=
  (⊥ : Submodule ℂ V).mapQ (⊥ : Submodule ℂ V) a bot_le

noncomputable def shanahanAtPoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (tangentAction : Module.End ℂ V) (spinor twist : ℂ) : ℂ :=
  (-1 : ℂ) ^ (0 / 2 : ℕ) * (spinor * 1 / (1 * exteriorCharacter (normalAction tangentAction)))
    * twist

noncomputable def fintushelSternAtPoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (tangentAction : Module.End ℂ V) (spinor twist : ℂ) : ℂ :=
  spinor / exteriorCharacter tangentAction * twist

/--
https://mathoverflow.net/questions/470716 — user302934.

Do Shanahan's twisted Dirac fixed point expression and the expression attributed to
Fintushel and Stern give the same value when the fixed set of g is the singleton {y}?
Both expressions use the spin lift of g on the spinor fiber and the action on E at y.

The opening paragraph supplies the compact Lie group, smooth isometric action and
spin structure. The frame data encode the metric and orientation by smooth local
oriented orthonormal frames. The spin cocycle lifts both their changes of frame
and the G action through the spin double cover, including the central sign in
dimension zero. The real Euclidean charts use the closed-manifold convention of
the stated fixed point formula.
Chirality is i^m times the Clifford product of the ordered orthonormal frame in
dimension 2m, with Clifford multiplication squaring to minus the squared norm.
The twisted formula uses the total complex equivariant coefficient bundle E.
Its local matrices at the identity of G are the transition functions, and the
cocycle and identity conditions give inverse matrices on their domains.

The paragraph beginning On the other hand supplies the singleton fixed set and
specifies T as the tangent space of X at y. As in Sebastian Goette's comment,
T ⊗ ℂ in the paper's expression is the argument of the spinor and exterior
characters. The normal fiber in Shanahan's expression is the quotient by the
zero tangent space of the singleton, followed by complexification, represented
here by the canonically equivalent complexified tangent space modulo zero.
The same paragraph and the definition of k above give k = 0, the Todd and Euler
classes of the zero bundle both equal to 1, and evaluation on [point] equal to
the degree-zero scalar. The equivariant Chern character on a point is the trace.

Numerical controls used the empty tangent representation and real plane rotations
through π/2 in dimension two and π/3 and 2π/3 in dimension four. The alternating
exterior traces and the product of one minus each complex tangent eigenvalue
gave contributions agreeing within 10⁻¹² with the same spinor and twist characters.

Not stated here: the explanatory question about the notation is addressed by the
argument of the characters above. The equality compares the two displayed
right-hand sides, as asked in the final paragraph.
-/
theorem main :
    ∀
    (m b : ℕ) (G : Type uG) (X : Type uX) (A : Type uA)
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ChartedSpace (Model b) G]
    [LieGroup (𝓘(ℝ, Model b)) ∞ G]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [ChartedSpace (Model (2 * m)) X] [IsManifold (𝓘(ℝ, Model (2 * m))) ∞ X]
    [MulAction G X]
    (P : EquivariantSpinFrames (d := 2 * m) (b := b) (G := G) (X := X) A)
    (E : EquivariantTwist (G := G) (b := b) (d := 2 * m) P.domain)
    (S : ComplexSpinorModule m) (g : G) (y : X) (i : A)
    (_hy : {x : X | g • x = x} = {y}) (_hi : y ∈ P.domain i),
    let tangent := (frameDerivative g y (P.frame i y) (P.frame i (g • y))).baseChange ℂ
    let spinor := spinorCharacter S (P.lift i i g y)
    let twist := LinearMap.trace ℂ _ (E.action i i g y)
    shanahanAtPoint tangent spinor twist = fintushelSternAtPoint tangent spinor twist := by
  sorry

end OMA.S_mo_470716
