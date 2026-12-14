import Mathlib.Topology.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
# A subsheaf of a locally constant sheaf need not be locally constant

Source: https://mathoverflow.net/questions/359947

Credit: @yhay81

In the question (asking why Deligne's Weil II Corollary 1.8.11 is not a tautology), the
asker asserts that a subsheaf or quotient of a lisse (locally constant) sheaf is again
lisse. As pointed out in the comment, this is false: for an open immersion `j : U ↪ X`
with closed complement `i : Z ↪ X`, the extension-by-zero subsheaf `j_! A_U` of the
constant sheaf `A_X` is not locally constant.

We formalize sheaves of abelian groups on an arbitrary topological space `X`, subsheaves,
and locally constant sheaves (locally isomorphic to the sheaf of locally constant
`A`-valued functions, i.e., continuous maps to a discrete abelian group `A`). The
statement asserts that every subsheaf of a locally constant sheaf is locally constant,
which is refuted by `j_! ℤ_U ⊆ ℤ_X` on the Sierpinski space `X = Bool` (the underlying
topological space of the spectrum of a discrete valuation ring) with open generic point
`U = {true}`.
-/

namespace OMA.S_mo_359947

/-- A presheaf of abelian groups on a topological space `X`. -/
structure AbPresheaf (X : Type) [TopologicalSpace X] where
  sect : Set X → Type
  instAddCommGroup : ∀ U : Set X, AddCommGroup (sect U)
  res : ∀ {U V : Set X}, V ⊆ U → sect U →+ sect V
  res_id : ∀ (U : Set X) (s : sect U), res (Set.Subset.refl U) s = s
  res_comp : ∀ {U V W : Set X} (hVU : V ⊆ U) (hWV : W ⊆ V) (s : sect U),
    res hWV (res hVU s) = res (hWV.trans hVU) s

instance (X : Type) [TopologicalSpace X] (F : AbPresheaf X) (U : Set X) :
    AddCommGroup (F.sect U) :=
  F.instAddCommGroup U

/-- The sheaf condition (locality and gluing) for an `AbPresheaf`. -/
def IsSheaf {X : Type} [TopologicalSpace X] (F : AbPresheaf X) : Prop :=
  ∀ (U : Set X) (_hU : IsOpen U) (ι : Type) (V : ι → Set X)
    (_hV : ∀ i, IsOpen (V i)) (hcov : (⋃ i, V i) = U),
    (∀ s t : F.sect U,
      (∀ i, F.res (hcov ▸ Set.subset_iUnion V i) s = F.res (hcov ▸ Set.subset_iUnion V i) t) →
      s = t) ∧
    (∀ s : ∀ i, F.sect (V i),
      (∀ i j, F.res Set.inter_subset_left (s i) = F.res Set.inter_subset_right (s j)) →
      ∃ t : F.sect U, ∀ i, F.res (hcov ▸ Set.subset_iUnion V i) t = s i)

/-- `G` is a subsheaf of `F` if both are sheaves and there is a morphism of presheaves
that is injective on sections over every open set. -/
def IsSubsheaf {X : Type} [TopologicalSpace X] (G F : AbPresheaf X) : Prop :=
  IsSheaf G ∧ IsSheaf F ∧
    ∃ emb : ∀ U : Set X, G.sect U →+ F.sect U,
      (∀ U : Set X, IsOpen U → Function.Injective (emb U)) ∧
      (∀ (U V : Set X) (h : V ⊆ U) (s : G.sect U),
        F.res h (emb U s) = emb V (G.res h s))

/-- Locally constant functions `U → A` into an abelian group `A`. -/
def LocConst (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] (U : Set X) : Type :=
  {f : U → A // ∀ x : U, ∃ O : Set X, IsOpen O ∧ x.1 ∈ O ∧ ∀ y : U, y.1 ∈ O → f y = f x}

/-- A sheaf `F` is locally constant if every point has an open neighborhood `W` on which
`F` is isomorphic to the constant sheaf `LocConst X A` for some abelian group `A`. -/
def IsLocallyConstant {X : Type} [TopologicalSpace X] (F : AbPresheaf X) : Prop :=
  ∀ x : X, ∃ (W : Set X), IsOpen W ∧ x ∈ W ∧
    ∃ (A : Type) (_ : AddCommGroup A)
      (e : ∀ V : Set X, V ⊆ W → IsOpen V → F.sect V ≃ LocConst X A V),
      ∀ (U V : Set X) (hUW : U ⊆ W) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
        (s : F.sect U) (y : V),
        (e V (hVU.trans hUW) hV (F.res hVU s)).1 y = (e U hUW hU s).1 ⟨y.1, hVU y.2⟩

theorem main :
    ∀ (X : Type) [TopologicalSpace X] (G F : AbPresheaf X),
      IsSubsheaf G F → IsLocallyConstant F → IsLocallyConstant G := by
  sorry

end OMA.S_mo_359947
