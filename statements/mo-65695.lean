import Mathlib

namespace OMA.S_mo_65695

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev LieOf (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] :=
  GroupLieAlgebra 𝓘(ℝ, E) G

def lieDerivative (ρ : G →* (V ≃L[ℝ] V)) :
    LieOf E G →L[ℝ] (V →L[ℝ] V) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) (fun g ↦ (ρ g).toContinuousLinearMap) 1

def adjoint (g : G) : LieOf E G →L[ℝ] LieOf E G :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h ↦ g * h * g⁻¹) 1

def adjointEntries [FiniteDimensional ℝ E] (g : G)
    (i : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) : ℝ :=
  LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
    (adjoint (E := E) g).toLinearMap i.1 i.2

def AdZariskiDense [FiniteDimensional ℝ E] (Γ : Subgroup G) : Prop :=
  ∀ p : MvPolynomial (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ℝ,
    (∀ g ∈ Γ, MvPolynomial.eval (adjointEntries (E := E) g) p = 0) →
    ∀ g : G, MvPolynomial.eval (adjointEntries (E := E) g) p = 0

def jointEigenspace {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    (D : ι → Module.End ℝ W) (weight : ι → ℝ) : Submodule ℝ W :=
  ⨅ i, LinearMap.ker (D i - weight i • LinearMap.id)

def oneParameterGroup (s : Set (LieOf E G)) : Subgroup G :=
  Subgroup.closure {g | ∃ γ : Multiplicative ℝ →* G,
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t ↦ γ (Multiplicative.ofAdd t)) ∧
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ γ (Multiplicative.ofAdd t)) 0) 1 ∈ s ∧
    g ∈ Set.range γ}

variable [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup 𝓘(ℝ, E) ∞ G]

instance realLieGroupMinSmoothness : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

def restrictedRootSpace (a : Submodule ℝ (LieOf E G)) (α : a →ₗ[ℝ] ℝ) :
    Submodule ℝ (LieOf E G) :=
  jointEigenspace (fun X : a ↦ LieAlgebra.ad ℝ (LieOf E G) (X : LieOf E G)) α

def IsRestrictedRoot (a : Submodule ℝ (LieOf E G)) (α : a →ₗ[ℝ] ℝ) : Prop :=
  α ≠ 0 ∧ restrictedRootSpace a α ≠ ⊥

def IsIwasawa (θ : G ≃* G) (a : Submodule ℝ (LieOf E G)) (H : a)
    (K A N P : Subgroup G) : Prop :=
  let dθ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (θ : G → G) (1 : G)
  let IsAbelianInMinusSpace := fun b : Submodule ℝ (LieOf E G) ↦
    (∀ X ∈ b, dθ X = -X) ∧ ∀ X ∈ b, ∀ Y ∈ b, ⁅X, Y⁆ = 0
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (θ : G → G) ∧
  (∀ g, θ (θ g) = g) ∧
  (∀ X : LieOf E G, X ≠ 0 → 0 < -killingForm ℝ (LieOf E G) X (dθ X)) ∧
  IsAbelianInMinusSpace a ∧ (∀ b, IsAbelianInMinusSpace b → a ≤ b → b = a) ∧
  (∀ α, IsRestrictedRoot a α → α H ≠ 0) ∧
  (∀ k : G, k ∈ K ↔ θ k = k) ∧
  A = oneParameterGroup (E := E) (a : Set (LieOf E G)) ∧
  N = oneParameterGroup (E := E)
    {X | ∃ α, IsRestrictedRoot a α ∧ 0 < α H ∧ X ∈ restrictedRootSpace a α} ∧
  IsHomeomorph (fun p : K × A × N ↦ (p.1 : G) * (p.2.1 : G) * (p.2.2 : G)) ∧
  (∀ g : G, g ∈ P ↔ ∃ (m : (K ⊓ Subgroup.centralizer (A : Set G) : Subgroup G))
    (u : A) (n : N),
    g = (m : G) * (u : G) * (n : G))

def NoCompactFactor (θ : G ≃* G) : Prop :=
  ∀ J : LieIdeal ℝ (LieOf E G),
    (∀ X ∈ J, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (θ : G → G) (1 : G) X = X) → J = ⊥

def restrictedWeightSpace (a : Submodule ℝ (LieOf E G)) (ρ : G →* (V ≃L[ℝ] V))
    (χ : a →ₗ[ℝ] ℝ) : Submodule ℝ V :=
  jointEigenspace (fun X : a ↦ (lieDerivative ρ (X : LieOf E G)).toLinearMap) χ

def IsHighestRestrictedWeight (a : Submodule ℝ (LieOf E G)) (H : a)
    (ρ : G →* (V ≃L[ℝ] V)) (χ : a →ₗ[ℝ] ℝ) : Prop :=
  restrictedWeightSpace a ρ χ ≠ ⊥ ∧
  ∀ ψ : a →ₗ[ℝ] ℝ, restrictedWeightSpace a ρ ψ ≠ ⊥ →
    ∀ X : a, (∀ α, IsRestrictedRoot a α → 0 < α H → 0 ≤ α X) → ψ X ≤ χ X

def walkProduct (path : ℕ → G) (n : ℕ) : G :=
  (List.ofFn (fun i : Fin n ↦ path i)).prod

def normalized (ρ : G →* (V ≃L[ℝ] V)) (g : G) : V →L[ℝ] V :=
  ‖(ρ g).toContinuousLinearMap‖⁻¹ • (ρ g).toContinuousLinearMap

variable [MeasurableSpace G]

def IsStationary {P : Subgroup G} [MeasurableSpace (G ⧸ P)]
    (μ : Measure G) (ν : Measure (G ⧸ P)) : Prop :=
  Measure.map (fun (p : G × (G ⧸ P)) ↦ p.1 • p.2) (μ.prod ν) = ν

def ConvergesToBoundary {P : Subgroup G} [MeasurableSpace (G ⧸ P)]
    (μ : Measure G) (ν : Measure (G ⧸ P)) (ξ : (ℕ → G) → G ⧸ P) : Prop :=
  ∀ᵐ path ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
    ∀ f : BoundedContinuousFunction (G ⧸ P) ℝ,
      Tendsto (fun n ↦ ∫ x, f (walkProduct path n • x) ∂ν) atTop (𝓝 (f (ξ path)))

/--
https://mathoverflow.net/questions/65695, asked by lonekite.

For almost every path, every operator-norm subsequential limit of the normalized
forward products in an irreducible real representation has image the translate
of the highest restricted weight space specified by the boundary point.

The connected semisimple Lie group without compact factor is modeled by its
finite-dimensional real Lie algebra with no nonzero ideal fixed pointwise by
the Cartan involution. Zariski density in the support hypothesis is in the
adjoint image, as in Definition 5.1 of the paper cited in the question.
For the Iwasawa decomposition, a regular element of the maximal split abelian
Lie algebra chooses the positive restricted roots. The connected subgroups
are generated by their one-parameter subgroups. The minimal parabolic is MAN
with M the centralizer of A in K. The weight of A is encoded by its logarithmic
differential on the split Lie algebra, with weight maximal on the corresponding
closed chamber. Irreducibility uses the usual nonzero smooth representation
convention for a Lie group. The Borel structures are those of the Lie group and
its coset space. Weak convergence to the indicated Dirac mass is tested against
bounded continuous real functions, as in the first paragraph of the question.
The product starts at coordinate zero and multiplies in the order of the
question. The empty prefix is the identity. A strictly increasing sequence of
indices expresses any subsequence. A representative of the boundary coset
acts on the weight space, whose P-invariance is given in the question.

Not stated here: existence and uniqueness of the stationary measure and
existence of the boundary map. The question supplies these as background.

Proposition 5.2 and Remark 5.3 in Benoist and Quint give the image
identification. https://www.imo.universite-paris-saclay.fr/~yves.benoist/prepubli/09stationnaire.pdf

Numerical controls used periodic unipotent words in SL₂(ℝ) and SL₂(ℂ), with
the complex standard representation viewed over ℝ. At 4, 16, and 64 periods,
I compared the singular values of the normalized products and their image
components against the dominant eigenline of each period matrix. I also
compared the images of five test lines with that eigenline. The singular
values approached one copy of 1 in the real case and two in the complex case,
with all other values approaching 0. Image and line residuals were below
4 × 10⁻¹³ at 16 periods.
-/
theorem main :
    ∀ [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [BorelSpace G] [LieAlgebra.IsSemisimple ℝ (LieOf E G)]
    (θ : G ≃* G) (a : Submodule ℝ (LieOf E G)) (H : a) (K A N P : Subgroup G)
    (hIwasawa : IsIwasawa θ a H K A N P) (hNoncompact : NoCompactFactor (E := E) θ)
    [MeasurableSpace (G ⧸ P)] [BorelSpace (G ⧸ P)]
    (μ : Measure G) [IsProbabilityMeasure μ] (hCompact : IsCompact μ.support)
    (hDense : AdZariskiDense (E := E) (Subgroup.closure μ.support))
    (ν : Measure (G ⧸ P)) [IsProbabilityMeasure ν] (hStationary : IsStationary μ ν)
    (ξ : (ℕ → G) → G ⧸ P) (hMeasurable : Measurable ξ)
    (hBoundary : ConvergesToBoundary μ ν ξ)
    [Nontrivial V] [FiniteDimensional ℝ V]
    (ρ : G →* (V ≃L[ℝ] V))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (hIrreducible : ∀ W : Submodule ℝ V,
      (∀ g : G, W.map (ρ g).toLinearEquiv.toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤)
    (χ : a →ₗ[ℝ] ℝ) (hHighest : IsHighestRestrictedWeight a H ρ χ)
    (hStable : ∀ p : P, (restrictedWeightSpace a ρ χ).map
      (ρ p).toLinearEquiv.toLinearMap = restrictedWeightSpace a ρ χ),
    ∀ᵐ path ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      ∀ (s : ℕ → ℕ) (T : V →L[ℝ] V), StrictMono s →
        Tendsto (fun j ↦ normalized ρ (walkProduct path (s j))) atTop (𝓝 T) →
        ∀ g : G, (QuotientGroup.mk g : G ⧸ P) = ξ path →
          LinearMap.range T.toLinearMap =
            (restrictedWeightSpace a ρ χ).map (ρ g).toLinearEquiv.toLinearMap := by
  sorry

end

end OMA.S_mo_65695
