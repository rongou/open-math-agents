import Mathlib

namespace OMA.S_mo_306899

/-- A rational representation of a group `G` (modeling an Artin motive over a
characteristic-zero field via the equivalence with Galois representations). -/
structure ArtinRep (G : Type) [Group G] where
  V : Type
  addCommGroup : AddCommGroup V
  module : Module ℚ V
  ρ : Representation ℚ G V

instance {G : Type} [Group G] (A : ArtinRep G) : AddCommGroup A.V := A.addCommGroup
instance {G : Type} [Group G] (A : ArtinRep G) : Module ℚ A.V := A.module

/-- A `G`-equivariant `ℚ`-linear map between rational `G`-representations. -/
structure ArtinHom {G : Type} [Group G] (A B : ArtinRep G) where
  toLinearMap : A.V →ₗ[ℚ] B.V
  comm : ∀ g v, toLinearMap (A.ρ g v) = B.ρ g (toLinearMap v)

def ArtinHom.id {G : Type} [Group G] (A : ArtinRep G) : ArtinHom A A :=
  ⟨LinearMap.id, fun _ _ => rfl⟩

def ArtinHom.comp {G : Type} [Group G] {A B C : ArtinRep G}
    (g : ArtinHom B C) (f : ArtinHom A B) : ArtinHom A C :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun x v => by
    simp only [LinearMap.comp_apply, f.comm, g.comm]⟩

def ArtinHom.zero {G : Type} [Group G] (A B : ArtinRep G) : ArtinHom A B :=
  ⟨0, fun _ _ => by simp⟩

def ArtinHom.add {G : Type} [Group G] {A B : ArtinRep G}
    (f g : ArtinHom A B) : ArtinHom A B :=
  ⟨f.toLinearMap + g.toLinearMap, fun x v => by
    simp only [LinearMap.add_apply, map_add, f.comm, g.comm]⟩

instance {G : Type} [Group G] (A B : ArtinRep G) : Zero (ArtinHom A B) :=
  ⟨ArtinHom.zero A B⟩

instance {G : Type} [Group G] (A B : ArtinRep G) : Add (ArtinHom A B) :=
  ⟨ArtinHom.add⟩

/-- A pure effective Artin-Tate motive: a finite formal direct sum of Tate twists
`M_i(-n_i)` of Artin motives. -/
structure ArtinTate (G : Type) [Group G] where
  summands : List (ArtinRep G × ℕ)

/-- A morphism of pure effective Artin-Tate motives: a block matrix of equivariant
maps vanishing between distinct Tate weights (reflecting `CH^{n-m}(X × Y)_ℚ = 0`
for `m ≠ n` when `dim X = dim Y = 0`). -/
structure ArtinTateHom {G : Type} [Group G] (A B : ArtinTate G) where
  entry : ∀ (i : Fin A.summands.length) (j : Fin B.summands.length),
    ArtinHom (A.summands.get i).1 (B.summands.get j).1
  deg_eq : ∀ i j, (A.summands.get i).2 ≠ (B.summands.get j).2 → entry i j = 0

/-- A finitely supported `ℕ`-graded rational `G`-representation. -/
structure GradedRep (G : Type) [Group G] where
  deg : ℕ → ArtinRep G
  finiteSupport : ∃ N, ∀ n ≥ N, Subsingleton (deg n).V

/-- A morphism of `ℕ`-graded rational `G`-representations. -/
structure GradedHom {G : Type} [Group G] (A B : GradedRep G) where
  hom : ∀ n, ArtinHom (A.deg n) (B.deg n)

/-- The category of pure effective Artin-Tate motives is equivalent to the category
of finitely supported `ℕ`-graded Galois representations: there exist mutually
quasi-inverse functors between `ArtinTate G` and `GradedRep G`. -/
theorem main :
    ∀ (G : Type) [Group G],
      ∃ (F_obj : ArtinTate G → GradedRep G)
        (G_obj : GradedRep G → ArtinTate G)
        (F_map : ∀ {A B}, ArtinTateHom A B → GradedHom (F_obj A) (F_obj B))
        (G_map : ∀ {X Y}, GradedHom X Y → ArtinTateHom (G_obj X) (G_obj Y)),
        (∀ A B, Function.Bijective (@F_map A B)) ∧
        (∀ X Y, Function.Bijective (@G_map X Y)) ∧
        (∀ X, ∃ (e : GradedHom (F_obj (G_obj X)) X) (eInv : GradedHom X (F_obj (G_obj X))),
          (∀ n, (e.hom n).comp (eInv.hom n) = ArtinHom.id (X.deg n)) ∧
          (∀ n, (eInv.hom n).comp (e.hom n) = ArtinHom.id ((F_obj (G_obj X)).deg n))) := by
  sorry

end OMA.S_mo_306899
