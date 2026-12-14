import Mathlib

/-!
# When are fiber bundles reversible?

Source: https://mathoverflow.net/questions/20971 (Jason DeVito)
Credit: @Eloitor

The question allows a choice of category. We take the author's preferred
smooth closed manifolds and smooth locally trivial bundles. The first
criterion uses Ehresmann's fibration theorem (Dundas, *A Short Course in
Differential Topology*, Thm. 8.5.10). Compactness gives properness.

For the focused question, compare the two types of bundle by composing
E' → X → M. The fiber of this composite over m is the total space of the
restriction of E' → X to the copy of M over m. This need not be the same
M-bundle as X → M. Only its diffeomorphism type as a manifold matters.

For the question about the examples, see the author's subsequent paper
https://arxiv.org/abs/1403.6087v3, Prop. 4.23 and the discussion on p. 40.
We use its order of the three factors, reversing the order in the MO comment.
The parameters a, b, c are the exponents ℓ₁, m₁, m₂ respectively. Matching
parities of a and c give the same four-manifold up to diffeomorphism in
the two presentations. This only compares these particular projections.
-/

namespace OMA.S_mo_20971

open scoped Manifold ContDiff

/-- Finite dimensional, without boundary. Connectedness is not assumed. -/
structure ClosedManifold where
  dim : ℕ
  space : Type
  [top : TopologicalSpace space]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin dim)) space]
  smooth : IsManifold (𝓡 dim) ∞ space
  hausdorff : T2Space space
  countableBase : SecondCountableTopology space
  compact : CompactSpace space

instance (M : ClosedManifold) : TopologicalSpace M.space := M.top

instance (M : ClosedManifold) :
    ChartedSpace (EuclideanSpace ℝ (Fin M.dim)) M.space := M.charts

/-- Smooth local products over neighborhoods of all base points. -/
structure BundleAtlas (F E B : ClosedManifold) (p : E.space → B.space) where
  onto : Function.Surjective p
  U : B.space → Set B.space
  isOpen : ∀ b, IsOpen (U b)
  covers : ∀ b, b ∈ U b
  chart : B.space → PartialDiffeomorph (𝓡 E.dim) ((𝓡 B.dim).prod (𝓡 F.dim))
    E.space (B.space × F.space) ∞
  source : ∀ b, (chart b).source = p ⁻¹' U b
  target : ∀ b, (chart b).target = U b ×ˢ Set.univ
  overBase : ∀ b e, p e ∈ U b → (chart b e).1 = p e

def SmoothBundle (F E B : ClosedManifold) (p : E.space → B.space) : Prop :=
  Nonempty (BundleAtlas F E B p)

/-- A smooth parametrization of the entire level set as an embedded copy of F. -/
def ModelsFiber (F E B : ClosedManifold) (p : E.space → B.space) (b : B.space)
    (i : F.space → E.space) : Prop :=
  Manifold.IsSmoothEmbedding (𝓡 F.dim) (𝓡 E.dim) ∞ i ∧
    Set.range i = p ⁻¹' {b}

/-- Test one fiber in each component, with no local product assumption on q. -/
def SubmersionCriterion (B E F : ClosedManifold) (q : E.space → F.space) : Prop :=
  Function.Surjective q ∧ Manifold.IsSubmersion (𝓡 E.dim) (𝓡 F.dim) ∞ q ∧
    ∀ x : F.space, ∃ y ∈ connectedComponent x,
      ∃ i : B.space → E.space, ModelsFiber B E F q y i

/-- The restricted bundle over the fiber of r has total space diffeomorphic to X.
The square with horizontal embeddings j and i is a pullback. -/
def RestrictionHasTypeX (M X E' : ClosedManifold) (r : X.space → M.space)
    (p : E'.space → X.space) (m : M.space) : Prop :=
  ∃ (i : M.space → X.space) (j : X.space → E'.space) (s : X.space → M.space),
    ModelsFiber M X M r m i ∧ ModelsFiber X E' M (r ∘ p) m j ∧
    SmoothBundle M X M s ∧ p ∘ j = i ∘ s

/-- Reduction of the structure group to a smoothly acting circle.
The transition from chart b to chart c acts by g b c on the fiber. -/
def CircleStructure (F E B : ClosedManifold) (p : E.space → B.space) : Prop :=
  ∃ (A : BundleAtlas F E B p) (act : Circle → F.space → F.space)
      (g : B.space → B.space → B.space → Circle),
    ContMDiff ((𝓡 1).prod (𝓡 F.dim)) (𝓡 F.dim) ∞ (Function.uncurry act) ∧
    (∀ x, act 1 x = x) ∧ (∀ z w x, act (z * w) x = act z (act w x)) ∧
    (∀ b c, ContMDiffOn (𝓡 B.dim) (𝓡 1) ∞ (g b c) (A.U b ∩ A.U c)) ∧
    (∀ b c d t, t ∈ A.U b → t ∈ A.U c → t ∈ A.U d →
      g b d t = g c d t * g b c t) ∧
    ∀ b c e, p e ∈ A.U b → p e ∈ A.U c →
      (A.chart c e).2 = act (g b c (p e)) (A.chart b e).2

abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Write a point of the real unit 3-sphere as a pair of complex numbers. -/
def Rotated (x y : S3) (z w : Circle) : Prop :=
  Complex.mk (y.val 0) (y.val 1) = (z : ℂ) * Complex.mk (x.val 0) (x.val 1) ∧
  Complex.mk (y.val 2) (y.val 3) = (w : ℂ) * Complex.mk (x.val 2) (x.val 3)

/-- The orbit relation for the triangular family T(a,b,c) in Prop. 4.23. -/
def SameOrbit (a b c : ℤ) (x y : S3 × S3 × S3) : Prop :=
  ∃ u v w : Circle, Rotated x.1 y.1 u u ∧
    Rotated x.2.1 y.2.1 v (u ^ a * v) ∧
    Rotated x.2.2 y.2.2 w (u ^ b * v ^ c * w)

/-- The quotient smooth structure is specified by the surjective submersion Q
whose fibers are precisely the torus orbits. -/
def TorusQuotient (a b c : ℤ) (E : ClosedManifold) (Q : S3 × S3 × S3 → E.space) : Prop :=
  Function.Surjective Q ∧
  Manifold.IsSubmersion ((𝓡 3).prod ((𝓡 3).prod (𝓡 3))) (𝓡 E.dim) ∞ Q ∧
  ∀ x y, Q x = Q y ↔ SameOrbit a b c x y

/-- S is a 2-sphere. For even k the total space is S² × S².
For odd k it is the nontrivial S²-bundle over S², i.e. ℂP² # −ℂP². -/
def RuledSurface (S X : ClosedManifold) (k : ℤ) (r : X.space → S.space) : Prop :=
  SmoothBundle S X S r ∧
    (Nonempty (Diffeomorph (𝓡 X.dim) ((𝓡 S.dim).prod (𝓡 S.dim))
      X.space (S.space × S.space) ∞) ↔ Even k)

/-- Both bundle maps descend from coordinate projections. The first two
factors give the base X, and retaining only the first gives the base S.
The fiber Y of the latter projection is itself a sphere bundle over S. -/
def TwoPresentations (a c : ℤ) (E : ClosedManifold) (Q : S3 × S3 × S3 → E.space) : Prop :=
  ∃ (S X Y : ClosedManifold) (p : E.space → X.space) (r : X.space → S.space)
      (s : Y.space → S.space),
    Nonempty (Diffeomorph (𝓡 S.dim) (𝓡 2) S.space
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) ∧
    RuledSurface S X a r ∧ RuledSurface S Y c s ∧
    (Nonempty (Diffeomorph (𝓡 X.dim) (𝓡 Y.dim) X.space Y.space ∞) ↔
      (Even a ↔ Even c)) ∧
    CircleStructure S E X p ∧ CircleStructure Y E S (r ∘ p) ∧
    (∀ x y, p (Q x) = p (Q y) ↔ ∃ u v : Circle,
      Rotated x.1 y.1 u u ∧ Rotated x.2.1 y.2.1 v (u ^ a * v)) ∧
    (∀ x y, r (p (Q x)) = r (p (Q y)) ↔ ∃ u : Circle, Rotated x.1 y.1 u u)

theorem main :
    (∀ (F E B : ClosedManifold) (p : E.space → B.space), SmoothBundle F E B p →
      ((∃ q : E.space → F.space, SmoothBundle B E F q) ↔
       ∃ q : E.space → F.space, SubmersionCriterion B E F q)) ∧
    (∀ (M X E' : ClosedManifold) (r : X.space → M.space) (p : E'.space → X.space),
      SmoothBundle M X M r → SmoothBundle M E' X p →
      (SmoothBundle X E' M (r ∘ p) ↔
        ∀ m : M.space, ∃ n ∈ connectedComponent m, RestrictionHasTypeX M X E' r p n)) ∧
    (∀ a b c : ℤ, ∃ (E : ClosedManifold) (Q : S3 × S3 × S3 → E.space),
      TorusQuotient a b c E Q ∧ TwoPresentations a c E Q) := by
  sorry

end OMA.S_mo_20971
