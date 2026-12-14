import Mathlib

namespace OMA.S_mo_301469

open scoped ContDiff

universe u v

abbrev initialTopology {X : Type u} (D : Set (X → ℝ)) : TopologicalSpace X :=
  ⨅ g : D, TopologicalSpace.induced g.val inferInstance

def locallyFrom {X : Type u} (D : Set (X → ℝ)) (W : Set X) (f : W → ℝ) : Prop :=
  letI := initialTopology D
  ∀ x : W, ∃ (V : Set X) (hVW : V ⊆ W) (g : X → ℝ),
    IsOpen V ∧ x.val ∈ V ∧ g ∈ D ∧
      ∀ y : V, f ⟨y.val, hVW y.property⟩ = g y.val

def IsDifferentialStructure {X : Type u} (D : Set (X → ℝ)) : Prop :=
  (∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ g →
    ∀ f : Fin n → D, (fun x => g (fun i => (f i).val x)) ∈ D) ∧
  ∀ f : X → ℝ, locallyFrom D Set.univ (fun x => f x.val) → f ∈ D

abbrev OpenDomain {X : Type u} (D : Set (X → ℝ)) :=
  @TopologicalSpace.Opens X (initialTopology D)

def Section {X : Type u} (D : Set (X → ℝ)) (U : OpenDomain D) :=
  {f : ↥(U : Set X) → ℝ // locallyFrom D (U : Set X) f}

structure AdditiveSheafEndomorphism {X : Type u} (D : Set (X → ℝ)) where
  app : ∀ U : OpenDomain D, Section D U → Section D U
  map_add : ∀ (U : OpenDomain D) (f g h : Section D U),
    (∀ x : ↥(U : Set X), h.val x = f.val x + g.val x) →
      ∀ x : ↥(U : Set X), (app U h).val x = (app U f).val x + (app U g).val x
  commute_restriction : ∀ (V U : OpenDomain D) (hVU : V ≤ U)
    (f : Section D U) (g : Section D V),
    (∀ x : ↥(V : Set X), g.val x = f.val ⟨x.val, hVU x.property⟩) →
      ∀ x : ↥(V : Set X), (app V g).val x = (app U f).val ⟨x.val, hVU x.property⟩

def IsFine {X : Type u} (D : Set (X → ℝ)) : Prop :=
  letI := initialTopology D
  ∀ (ι : Type v) (U : ι → OpenDomain D), LocallyFinite (fun i => (U i : Set X)) →
    (∀ x : X, ∃ i, x ∈ (U i : Set X)) →
    ∃ (K : ι → Set X) (φ : ι → AdditiveSheafEndomorphism D),
      (∀ i, IsClosed (K i) ∧ K i ⊆ (U i : Set X)) ∧
      (∀ (i : ι) (V : OpenDomain D) (s : Section D V) (x : ↥(V : Set X)),
        x.val ∉ K i → ((φ i).app V s).val x = 0) ∧
      ∀ (V : OpenDomain D) (s : Section D V) (x : ↥(V : Set X)),
        (∑ᶠ i, ((φ i).app V s).val x) = s.val x

/--
Christophe Wacheux asked whether the sheaf associated to a differential structure
has one of the standard local-to-global properties.
https://mathoverflow.net/questions/301469

His answer states that this sheaf is fine when the initial topology is locally
compact, second countable, and Hausdorff. Those are the three topological
hypotheses below. https://mathoverflow.net/a/302280

The question specifies the coarsest topology making every function in D
continuous. The restriction f|V in the definition of P_W requires V ⊆ W.
The smooth superposition axiom uses all finite arities, including zero
(the constant operations), with the usual smooth structure on ℝⁿ.
The sections are the real-valued functions satisfying P_U as in the question.
Addition and restriction of sections are specified by their pointwise formulas.

In the question and answer, fine refers to the underlying sheaf of abelian
groups. For each locally finite open cover the additive sheaf endomorphisms
sum to the identity and each has support in a closed subset of its cover
member. Vanishing outside this closed subset is expressed by zero values
there on every section. Since the complement is open and sections are
functions, this is equivalent to vanishing of the endomorphism on stalks
there. The sum is pointwise finite by local finiteness of the cover.

Controls run in Python on discrete spaces of one to three points with all
real-valued functions as the differential structure. Across all 399 ordered
three-member covers, assigning each point to its first cover member gave
closed supports inside the cover members. On integer-valued sample sections,
the resulting maps vanished off their supports, preserved sums, and summed
pointwise to the original section. All 29169 restriction comparisons agreed.

Not stated here: The other sheaf properties and the proposed characterization
by sheaves are outside the fine-sheaf conclusion of the answer.
-/
theorem main :
    ∀ {X : Type u} (D : Set (X → ℝ)), IsDifferentialStructure D →
      @LocallyCompactSpace X (initialTopology D) →
      @SecondCountableTopology X (initialTopology D) →
      @T2Space X (initialTopology D) → IsFine.{u, v} D := by
  sorry

end OMA.S_mo_301469
