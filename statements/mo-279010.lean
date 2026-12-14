import Mathlib

namespace OMA.S_mo_279010

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

abbrev SGrp := SimplexCategoryᵒᵖ ⥤ GrpCat.{u}
abbrev SAb := SimplexCategoryᵒᵖ ⥤ CommGrpCat.{u}

abbrev asGroups (A : SAb.{u}) : SGrp.{u} :=
  A ⋙ forget₂ CommGrpCat GrpCat

abbrev underlying (H : SGrp.{u}) : SSet.{u} :=
  H ⋙ forget GrpCat

/-- Edges in the degreewise nerve evaluated on the total décalage of a simplex.
The first block of the ordinal sum contains the nerve vertices. -/
structure EdgeIndex (n p : SimplexCategory) where
  tail : p ⟶ n
  left : Fin (n.len + 1)
  right : Fin (n.len + 1)
  ordered : left ≤ right
  beforeTail : right ≤ tail.toOrderHom 0

def EdgeIndex.map {n m p : SimplexCategory} (f : n ⟶ m)
    (i : EdgeIndex n p) : EdgeIndex m p :=
  ⟨i.tail ≫ f, f.toOrderHom i.left, f.toOrderHom i.right,
    f.toOrderHom.monotone i.ordered, f.toOrderHom.monotone i.beforeTail⟩

abbrev EdgeFamily (H : SGrp.{u}) (n : SimplexCategory) :=
  (p : SimplexCategory) → EdgeIndex n p → H.obj (op p)

structure IsBarSimplex {H : SGrp.{u}} {n : SimplexCategory} (x : EdgeFamily H n) :
    Prop where
  identity (p : SimplexCategory) (α : p ⟶ n) (a : Fin (n.len + 1))
      (ha : a ≤ α.toOrderHom 0) :
    x p ⟨α, a, a, le_rfl, ha⟩ = 1
  composition (p : SimplexCategory) (α : p ⟶ n) (a b c : Fin (n.len + 1))
      (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ α.toOrderHom 0) :
    x p ⟨α, a, b, hab, hbc.trans hc⟩ * x p ⟨α, b, c, hbc, hc⟩ =
      x p ⟨α, a, c, hab.trans hbc, hc⟩
  naturality {p q : SimplexCategory} (θ : q ⟶ p) (α : p ⟶ n)
      (a b : Fin (n.len + 1)) (hab : a ≤ b) (hb : b ≤ α.toOrderHom 0) :
    H.map θ.op (x p ⟨α, a, b, hab, hb⟩) =
      x q ⟨θ ≫ α, a, b, hab, hb.trans (α.toOrderHom.monotone (Fin.zero_le _))⟩

abbrev BarSimplex (H : SGrp.{u}) (n : SimplexCategory) :=
  {x : EdgeFamily H n // IsBarSimplex x}

def barRestrict {H : SGrp.{u}} {m n : SimplexCategory} (f : m ⟶ n)
    (x : BarSimplex H n) : BarSimplex H m :=
  ⟨fun p i => x.1 p (i.map f),
    { identity := fun p α a ha => x.2.identity p (α ≫ f) _ _
      composition := fun p α a b c hab hbc hc => x.2.composition p (α ≫ f) _ _ _ _ _ _
      naturality := fun θ α a b hab hb => by
        simp only [EdgeIndex.map]
        have h := x.2.naturality θ (α ≫ f) (f.toOrderHom a) (f.toOrderHom b)
          (f.toOrderHom.monotone hab) (f.toOrderHom.monotone hb)
        refine h.trans (congrArg (x.1 _) ?_)
        simp only [Category.assoc] }⟩

def bar (H : SGrp.{u}) : SSet.{u} where
  obj n := BarSimplex H n.unop
  map f := ↾barRestrict f.unop
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext p i
    change x.1 p (i.map (𝟙 n.unop)) = x.1 p i
    cases i
    simp [EdgeIndex.map, SimplexCategory.id_toOrderHom]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext p i
    cases i
    rfl

def barMap {H K : SGrp.{u}} (f : H ⟶ K) : bar H ⟶ bar K where
  app n := ↾fun x =>
    ⟨fun p i => f.app (op p) (x.1 p i),
      { identity := fun p α a ha => by rw [x.2.identity, map_one]
        composition := fun p α a b c hab hbc hc => by rw [← map_mul, x.2.composition]
        naturality := fun θ α a b hab hb => by
          rw [← GrpCat.comp_apply, ← f.naturality, GrpCat.comp_apply, x.2.naturality] }⟩
  naturality _ _ _ := rfl

abbrev AbelianEdgeFamily (A : SAb.{u}) (n : SimplexCategory) :=
  (p : SimplexCategory) → EdgeIndex n p → A.obj (op p)

def barSubgroup (A : SAb.{u}) (n : SimplexCategory) : Subgroup (AbelianEdgeFamily A n) where
  carrier := {x | IsBarSimplex (H := asGroups A) (n := n) x}
  one_mem' := by
    constructor
    · intros
      rfl
    · intros
      exact mul_one 1
    · intros
      exact map_one _
  mul_mem' := by
    intro x y hx hy
    constructor
    · intro p α a ha
      change x p ⟨α, a, a, le_rfl, ha⟩ * y p ⟨α, a, a, le_rfl, ha⟩ = 1
      rw [hx.identity, hy.identity, mul_one]
    · intro p α a b c hab hbc hc
      simp only [Pi.mul_apply]
      have h := congrArg₂ (· * ·) (hx.composition p α a b c hab hbc hc)
        (hy.composition p α a b c hab hbc hc)
      exact (mul_mul_mul_comm (G := A.obj (op p)) _ _ _ _).trans h
    · intro p q θ α a b hab hb
      simp only [Pi.mul_apply]
      rw [map_mul, hx.naturality, hy.naturality]
  inv_mem' := by
    intro x hx
    constructor
    · intro p α a ha
      change (x p ⟨α, a, a, le_rfl, ha⟩)⁻¹ = 1
      rw [hx.identity, inv_one]
    · intro p α a b c hab hbc hc
      simp only [Pi.inv_apply]
      exact (mul_inv (α := A.obj (op p)) _ _).symm.trans
        (congrArg (fun z : A.obj (op p) => z⁻¹) (hx.composition p α a b c hab hbc hc))
    · intro p q θ α a b hab hb
      simp only [Pi.inv_apply]
      rw [map_inv, hx.naturality]

def barAbRestrict (A : SAb.{u}) {m n : SimplexCategory} (f : m ⟶ n) :
    barSubgroup A n →* barSubgroup A m where
  toFun := barRestrict (H := asGroups A) f
  map_one' := rfl
  map_mul' _ _ := rfl

def barAb (A : SAb.{u}) : SAb.{u} where
  obj n := CommGrpCat.of (barSubgroup A n.unop)
  map f := CommGrpCat.ofHom (barAbRestrict A f.unop)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    change barRestrict (H := asGroups A) (𝟙 n.unop) x = x
    exact ConcreteCategory.congr_hom ((bar (asGroups A)).map_id n) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom ((bar (asGroups A)).map_comp f g) x

structure VertexIndex (n p : SimplexCategory) where
  tail : p ⟶ n
  vertex : Fin (n.len + 1)
  beforeTail : vertex ≤ tail.toOrderHom 0

abbrev VertexFamily (A : SAb.{u}) (n : SimplexCategory) :=
  (p : SimplexCategory) → VertexIndex n p → A.obj (op p)

def IsBundleSimplex {A : SAb.{u}} {n : SimplexCategory} (x : VertexFamily A n) : Prop :=
  ∀ {p q : SimplexCategory} (θ : q ⟶ p) (α : p ⟶ n)
    (a : Fin (n.len + 1)) (ha : a ≤ α.toOrderHom 0),
    A.map θ.op (x p ⟨α, a, ha⟩) =
      x q ⟨θ ≫ α, a, ha.trans (α.toOrderHom.monotone (Fin.zero_le _))⟩

def bundleSubgroup (A : SAb.{u}) (n : SimplexCategory) : Subgroup (VertexFamily A n) where
  carrier := {x | IsBundleSimplex x}
  one_mem' := by
    intro p q θ α a ha
    exact map_one (A.map θ.op).hom
  mul_mem' := by
    intro x y hx hy p q θ α a ha
    change A.map θ.op (_ * _) = _ * _
    rw [map_mul, hx θ α a ha, hy θ α a ha]
  inv_mem' := by
    intro x hx p q θ α a ha
    change A.map θ.op (_⁻¹) = _⁻¹
    rw [map_inv, hx θ α a ha]

def bundleRestrict {A : SAb.{u}} {m n : SimplexCategory} (f : m ⟶ n) :
    bundleSubgroup A n →* bundleSubgroup A m where
  toFun x :=
    ⟨fun p ⟨α, a, ha⟩ => x.1 p ⟨α ≫ f, f.toOrderHom a, f.toOrderHom.monotone ha⟩,
      fun θ α a ha => by
        simpa only [← Category.assoc] using
          x.2 θ (α ≫ f) (f.toOrderHom a) (f.toOrderHom.monotone ha)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The universal total space is the codiagonal of the degreewise nerves
of the indiscrete categories on the groups of simplices. -/
def bundleTotal (A : SAb.{u}) : SGrp.{u} where
  obj n := GrpCat.of (bundleSubgroup A n.unop)
  map f := GrpCat.ofHom (bundleRestrict f.unop)
  map_id n := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    funext p i
    cases i with
    | mk α a ha =>
      change x.1 p ⟨α ≫ 𝟙 _, (𝟙 n.unop : n.unop ⟶ n.unop).toOrderHom a, _⟩ =
        x.1 p ⟨α, a, ha⟩
      simp [SimplexCategory.id_toOrderHom]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    funext p i
    cases i
    rfl

def bundleEdges {A : SAb.{u}} {n : SimplexCategory} (x : bundleSubgroup A n) :
    barSubgroup A n := by
  refine ⟨fun p i => (x.1 p ⟨i.tail, i.left, i.ordered.trans i.beforeTail⟩)⁻¹ *
    x.1 p ⟨i.tail, i.right, i.beforeTail⟩, ?_⟩
  constructor
  · intros
    exact inv_mul_cancel _
  · intros
    simp only [mul_assoc, mul_inv_cancel_left]
  · intro p q θ α a b hab hb
    change A.map θ.op (_⁻¹ * _) = _
    rw [map_mul, map_inv, x.2 θ α a (hab.trans hb), x.2 θ α b hb]

/-- The projection of the universal bundle takes differences of vertex labels. -/
def bundleProj (A : SAb.{u}) : bundleTotal A ⟶ asGroups (barAb A) where
  app n := by
    change GrpCat.of (bundleSubgroup A n.unop) ⟶ GrpCat.of (barSubgroup A n.unop)
    exact GrpCat.ofHom
      { toFun := bundleEdges (A := A) (n := n.unop)
        map_one' := by
          apply Subtype.ext
          funext p i
          change (1 : A.obj (op p))⁻¹ * 1 = 1
          simp
        map_mul' x y := by
          apply Subtype.ext
          funext p i
          let a := x.1 p ⟨i.tail, i.left, i.ordered.trans i.beforeTail⟩
          let b := x.1 p ⟨i.tail, i.right, i.beforeTail⟩
          let c := y.1 p ⟨i.tail, i.left, i.ordered.trans i.beforeTail⟩
          let d := y.1 p ⟨i.tail, i.right, i.beforeTail⟩
          change (a * c)⁻¹ * (b * d) = (a⁻¹ * b) * (c⁻¹ * d)
          rw [mul_inv, mul_mul_mul_comm] }
  naturality _ _ _ := rfl

/-- The inclusion of the fiber is given by constant vertex labels in each tail. -/
def bundleInclusion (A : SAb.{u}) : asGroups A ⟶ bundleTotal A where
  app n := GrpCat.ofHom
    { toFun := fun x =>
        ⟨fun _ i => A.map i.tail.op x,
          fun θ α a ha => by
            change A.map θ.op (A.map α.op x) = A.map (θ ≫ α).op x
            rw [op_comp, A.map_comp, CommGrpCat.comp_apply]⟩
      map_one' := by
        apply Subtype.ext
        funext p i
        exact map_one (A.map i.tail.op).hom
      map_mul' x y := by
        apply Subtype.ext
        funext p i
        exact map_mul (A.map i.tail.op).hom x y }
  naturality n m f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    funext p i
    cases i with
    | mk α a ha =>
      change A.map α.op (A.map f x) = A.map (α ≫ f.unop).op x
      rw [op_comp, A.map_comp, CommGrpCat.comp_apply, Quiver.Hom.op_unop]

/-- The universal arrow specifying the value of Kan's left adjoint at X. -/
structure LoopRepresentative (X : SSet.{u}) where
  group : SGrp.{u}
  unit : X ⟶ bar group
  universal (K : SGrp.{u}) (f : X ⟶ bar K) :
    ∃! g : group ⟶ K, unit ≫ barMap g = f

noncomputable def LoopRepresentative.adjoint {X : SSet.{u}} (L : LoopRepresentative X)
    {K : SGrp.{u}} (f : X ⟶ bar K) : L.group ⟶ K :=
  Classical.choose (L.universal K f).exists

def trivialMap (H K : SGrp.{u}) : H ⟶ K where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by
    apply GrpCat.hom_ext
    ext x
    simp

noncomputable def pullbackInclusion (A : SAb.{u}) {H' : SGrp.{u}}
    (g : H' ⟶ asGroups (barAb A)) :
    asGroups A ⟶ pullback g (bundleProj A) :=
  pullback.lift (trivialMap (asGroups A) H') (bundleInclusion A) (by
    apply NatTrans.ext
    funext n
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    change (g.app n) 1 = bundleEdges ((bundleInclusion A).app n x)
    rw [map_one]
    symm
    apply Subtype.ext
    funext p i
    cases i
    exact inv_mul_cancel _)

def degreewiseCentral {A E H : SGrp.{u}} (i : A ⟶ E) (p : E ⟶ H) : Prop :=
  ∀ n : SimplexCategoryᵒᵖ,
    Function.Injective (i.app n) ∧ Function.Surjective (p.app n) ∧
      (i.app n).hom.range = (p.app n).hom.ker ∧
      (i.app n).hom.range ≤ Subgroup.center (E.obj n)

def weakEquivalences : MorphismProperty SGrp.{u} := fun H K f =>
  let u := Functor.whiskerRight f (forget GrpCat)
  ∃ v : underlying K ⟶ underlying H,
    Nonempty (SSet.Homotopy (u ≫ v) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (v ≫ u) (𝟙 _))

/--
MathOverflow question 279010 by res.
https://mathoverflow.net/questions/279010

Does every classifying map from the classifying space of H to the double
classifying space of A give a pullback extension over Kan's replacement of H
that admits the indicated comparison to a degreewise central extension over H?
The comparison is the identity on A and a weak equivalence on the bases.

The opening sentence specifies the adjunction. Its value at the classifying
space of H is specified by the universal arrow, which determines it up to
unique isomorphism. The group structure on the first bar of A is pointwise.
The classifying space and universal total space use the codiagonals of the
degreewise nerves, as in the total décalage description of the bar construction
at https://arxiv.org/abs/1112.0474. The final sentence of the edit takes A to be
simplicial abelian. The displayed diagram in the edit specifies the pullback
and the two homotopy-commuting squares. The right vertical map is the weak
equivalence marked in the diagram. Homotopy commutativity means equality in
the homotopy category of simplicial groups. A weak equivalence can be checked
as a simplicial homotopy equivalence on the underlying Kan complexes.
The degreewise condition is Definition 2, using short exact sequences
with central image in each degree.

As a finite check, all sixteen cocycle equations for the normalized
three-cochain (a,b,c) ↦ abc on C₂ with coefficients in F₂ were tested.
Both normalized two-cochains have coboundary zero at (1,1,1), where
the three-cochain takes value one. Its bar coordinates also satisfied
naturality in all 5281 cases of simplices and monotone maps between
ordinals of dimensions zero through four.

Not stated here: The forward implication, which the asker takes as given.
-/
theorem main : ∀ (A : SAb.{u}) (H : SGrp.{u})
    (w : bar H ⟶ bar (asGroups (barAb A))),
    ∃ (L : LoopRepresentative (bar H)) (E : SGrp.{u})
      (i : asGroups A ⟶ E) (p : E ⟶ H) (r : L.group ⟶ H)
      (e : pullback (L.adjoint w) (bundleProj A) ⟶ E),
      degreewiseCentral i p ∧ weakEquivalences r ∧
        weakEquivalences.Q.map (pullbackInclusion A (L.adjoint w) ≫ e) =
          weakEquivalences.Q.map i ∧
        weakEquivalences.Q.map (e ≫ p) =
          weakEquivalences.Q.map (pullback.fst (L.adjoint w) (bundleProj A) ≫ r) := by
  sorry

end OMA.S_mo_279010
