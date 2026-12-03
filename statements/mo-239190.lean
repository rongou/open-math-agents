import Mathlib

/-!
# Group actions on principal groupoids

Source: https://mathoverflow.net/questions/239190 (asked by Ola Gornoslaska, 2016-05-18)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

Question (verbatim): "Suppose that $\mathcal{G}$ is etale principal groupoid and that $G$ is a
discrete (or finite) group acting freely on the locally compact unit space $\mathcal{G}^0$ (or
assuming compactness, if necessary). Then there is induced action of $G$ on $\mathcal{G}$ and we
can form the semidirect product groupoid $\mathcal{G} \rtimes G$. Will $\mathcal{G} \rtimes G$
ever be principal or essentially principal groupoid?
Edit: I believe that for $\mathcal{G} \rtimes G$ to be principal, we must have that for every
$g \in G$ there is no $\gamma \in \mathcal{G}$ with the $r(\gamma) = s(\gamma).g$, ..."
Terminology: Renault, "A groupoid approach to C*-algebras".

How the notions are read:
* a groupoid is `GroupoidData A X` (arrows `A`, unit space `X = 𝒢⁰`) satisfying `IsGroupoid`;
  étale = continuous structure maps, `unit` a topological embedding, `r` a local homeomorphism;
* principal = all isotropy groups trivial (equivalent, for groupoids, to `(r, s)` injective);
  essentially principal = Renault's Def. II.4.3 (density of trivial-isotropy points in every
  closed invariant set);
* `G` is a discrete group (plain `Group G`, no topology needed) acting on the right on `𝒢⁰`
  (`x.g` is `MulOpposite.op g • x`); "induced action on `𝒢`" = an extension to `𝒢` by groupoid
  automorphisms and homeomorphisms (`IsGroupoidAction`); free = `x.g = x → g = e`;
* `𝒢 ⋊ G` is Renault's semidirect product, `r(γ,g) = r(γ)`, `s(γ,g) = s(γ).g`.
* "ever principal?" is read as: some instance satisfying all hypotheses (with `G` nontrivial)
  has `𝒢 ⋊ G` principal and essentially principal; the asker's criterion is read with
  `g ≠ e` (for `g = e` it fails trivially at units) and is stated as an iff for `𝒢` principal.
-/

namespace OMA.S_mo_239190

/-- The data of a groupoid with arrow space `A` and unit space `X` (Renault's `G` and `G⁰`):
range `r`, source `s`, the unit embedding `unit : X → A`, a multiplication `mul`
(only meaningful on composable pairs `s a = r b`) and an inversion `inv`. -/
structure GroupoidData (A X : Type*) where
  r : A → X
  s : A → X
  unit : X → A
  mul : A → A → A
  inv : A → A

namespace GroupoidData

variable {A X : Type*}

/-- The groupoid axioms. -/
def IsGroupoid (𝒢 : GroupoidData A X) : Prop :=
  (∀ x, 𝒢.r (𝒢.unit x) = x) ∧ (∀ x, 𝒢.s (𝒢.unit x) = x) ∧
  (∀ a b, 𝒢.s a = 𝒢.r b → 𝒢.r (𝒢.mul a b) = 𝒢.r a ∧ 𝒢.s (𝒢.mul a b) = 𝒢.s b) ∧
  (∀ a b c, 𝒢.s a = 𝒢.r b → 𝒢.s b = 𝒢.r c →
    𝒢.mul (𝒢.mul a b) c = 𝒢.mul a (𝒢.mul b c)) ∧
  (∀ a, 𝒢.mul (𝒢.unit (𝒢.r a)) a = a) ∧ (∀ a, 𝒢.mul a (𝒢.unit (𝒢.s a)) = a) ∧
  (∀ a, 𝒢.r (𝒢.inv a) = 𝒢.s a ∧ 𝒢.s (𝒢.inv a) = 𝒢.r a) ∧
  (∀ a, 𝒢.mul a (𝒢.inv a) = 𝒢.unit (𝒢.r a)) ∧ (∀ a, 𝒢.mul (𝒢.inv a) a = 𝒢.unit (𝒢.s a))

/-- An étale (topological) groupoid: a groupoid whose structure maps are continuous
(multiplication on the space of composable pairs), whose unit space carries the subspace
topology, and whose range map is a local homeomorphism. -/
def IsEtaleGroupoid [TopologicalSpace A] [TopologicalSpace X] (𝒢 : GroupoidData A X) : Prop :=
  𝒢.IsGroupoid ∧ Continuous 𝒢.r ∧ Continuous 𝒢.s ∧ Continuous 𝒢.inv ∧
  Topology.IsEmbedding 𝒢.unit ∧
  ContinuousOn (fun p : A × A => 𝒢.mul p.1 p.2) {p | 𝒢.s p.1 = 𝒢.r p.2} ∧
  IsLocalHomeomorph 𝒢.r

/-- Principal: every isotropy group `𝒢(x) = {a | r a = x = s a}` is trivial (for a groupoid
this is equivalent to Renault's "`(r, s)` is one-to-one"). -/
def Principal (𝒢 : GroupoidData A X) : Prop :=
  ∀ a : A, 𝒢.r a = 𝒢.s a → a = 𝒢.unit (𝒢.r a)

/-- Essentially principal (Renault, *A groupoid approach to C*-algebras*, Def. II.4.3):
in every closed invariant subset `F ⊆ G⁰` the points with trivial isotropy are dense. -/
def EssentiallyPrincipal [TopologicalSpace X] (𝒢 : GroupoidData A X) : Prop :=
  ∀ F : Set X, IsClosed F → (∀ a, 𝒢.s a ∈ F → 𝒢.r a ∈ F) →
    F ⊆ closure {x ∈ F | ∀ a, 𝒢.r a = x → 𝒢.s a = x → a = 𝒢.unit x}

/-- A right action `x ↦ x.g` (written `MulOpposite.op g • x`) of `G` on `G⁰` that extends to
an action of `G` on `𝒢` by (homeomorphic) groupoid automorphisms: `r(γ.g) = r(γ).g`,
`s(γ.g) = s(γ).g`, etc.  This is the "induced action of `G` on `𝒢`" of the question. -/
def IsGroupoidAction (G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A]
    [TopologicalSpace A] [TopologicalSpace X] (𝒢 : GroupoidData A X) : Prop :=
  ∀ g : G,
    Continuous (fun a : A => MulOpposite.op g • a) ∧
    Continuous (fun x : X => MulOpposite.op g • x) ∧
    (∀ a, 𝒢.r (MulOpposite.op g • a) = MulOpposite.op g • 𝒢.r a) ∧
    (∀ a, 𝒢.s (MulOpposite.op g • a) = MulOpposite.op g • 𝒢.s a) ∧
    (∀ x, 𝒢.unit (MulOpposite.op g • x) = MulOpposite.op g • 𝒢.unit x) ∧
    (∀ a, 𝒢.inv (MulOpposite.op g • a) = MulOpposite.op g • 𝒢.inv a) ∧
    (∀ a b, 𝒢.s a = 𝒢.r b →
      𝒢.mul (MulOpposite.op g • a) (MulOpposite.op g • b) = MulOpposite.op g • 𝒢.mul a b)

/-- The action of `G` on `G⁰` is free: `x.g = x` forces `g = e`. -/
def FreeAction (G X : Type*) [Group G] [MulAction Gᵐᵒᵖ X] : Prop :=
  ∀ (g : G) (x : X), MulOpposite.op g • x = x → g = 1

/-- The semidirect product groupoid `𝒢 ⋊ G` (Renault, Def. I.1.7): arrows are pairs
`(γ, g)`, with `r(γ, g) = r(γ)`, `s(γ, g) = s(γ).g`, units `(x, e)`,
`(γ, g)(γ', g') = (γ (γ'.g⁻¹), g g')` and `(γ, g)⁻¹ = (γ⁻¹.g, g⁻¹)`. -/
def semidirect (G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A]
    (𝒢 : GroupoidData A X) : GroupoidData (A × G) X where
  r p := 𝒢.r p.1
  s p := MulOpposite.op p.2 • 𝒢.s p.1
  unit x := (𝒢.unit x, 1)
  mul p q := (𝒢.mul p.1 (MulOpposite.op p.2⁻¹ • q.1), p.2 * q.2)
  inv p := (MulOpposite.op p.2 • 𝒢.inv p.1, p.2⁻¹)

end GroupoidData

open GroupoidData

/-- **Answer: yes.**
(a) There is an étale principal groupoid `𝒢` with locally compact Hausdorff unit space and a
nontrivial discrete group `G` acting freely on `𝒢⁰` (extended to `𝒢` by groupoid
automorphisms) such that `𝒢 ⋊ G` is principal (hence also essentially principal).
(b) The asker's criterion: for such `𝒢` principal, `𝒢 ⋊ G` is principal iff for every
`g ≠ e` there is no `γ ∈ 𝒢` with `r(γ) = s(γ).g`. -/
theorem main :
    (∃ (X A G : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace A) (_ : Group G)
        (_ : MulAction Gᵐᵒᵖ X) (_ : MulAction Gᵐᵒᵖ A) (𝒢 : GroupoidData A X),
        Nontrivial G ∧ 𝒢.IsEtaleGroupoid ∧ LocallyCompactSpace X ∧ T2Space X ∧
        𝒢.Principal ∧ FreeAction G X ∧ IsGroupoidAction G 𝒢 ∧
        (semidirect G 𝒢).Principal ∧ (semidirect G 𝒢).EssentiallyPrincipal) ∧
    (∀ (X A G : Type) [TopologicalSpace X] [TopologicalSpace A] [Group G]
        [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A] (𝒢 : GroupoidData A X),
        𝒢.IsEtaleGroupoid → LocallyCompactSpace X → 𝒢.Principal → FreeAction G X →
        IsGroupoidAction G 𝒢 →
        ((semidirect G 𝒢).Principal ↔
          ∀ g : G, g ≠ 1 → ∀ γ : A, 𝒢.r γ ≠ MulOpposite.op g • 𝒢.s γ)) :=
  by sorry

end OMA.S_mo_239190
