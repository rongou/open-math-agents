import Mathlib.Logic.Basic

/-!
# MathOverflow 289389: Good quotients and coarse moduli spaces

This file formalizes the exact relationship between **good quotients**,
**categorical quotients**, **geometric quotients**, and **coarse moduli spaces**
(Newstead, *Introduction to Moduli Problems and Orbit Spaces*, Ch. 2–3), directly
answering MO 289389:

1. **Good Quotient ⟹ Categorical Quotient ⟹ Corepresentability & S-Equivalence**:
   In the category `T1TopCat` of `T₁` topological spaces (modeling varieties with
   the Zariski topology), every good quotient `π : S → Y` of a `G`-space `S` is a
   categorical quotient. Consequently, for any moduli functor `M` presented by `S`,
   `π` induces a universal natural transformation `Φ : M → h_Y` (Axiom 1 of a coarse
   moduli space: corepresentability). Moreover, `π(x₁) = π(x₂) ↔ SEquiv S x₁ x₂`
   (intersecting orbit closures).

2. **Exact Characterization (Coarse Moduli Space ⟺ Geometric Quotient)**:
   For a moduli functor `M` presented by `S` and a good quotient `π : S → Y`,
   `(Y, Φ)` is a coarse moduli space for `M` **if and only if** `π` is a geometric
   quotient — equivalently, if and only if S-equivalence coincides with orbit
   equivalence (every orbit is closed, i.e., the stable locus).

3. **Explicit Counterexample (Zariski-Model `ℤ ↷ Option ℤ`, Good Quotient ≠ Coarse Moduli Space)**:
   On the `T₁` cofinite space `X = Option ℤ` (the Zariski topology of `𝔸¹`) with
   `ℤ` fixing `none` (polystable origin) and acting transitively on `some z`
   (strictly semistable open orbit), the projection `π : X → Unit` is a good
   quotient and categorical quotient that corepresents the orbit moduli functor,
   yet is **not** a geometric quotient and **not** a coarse moduli space (2 orbits
   collapse to 1 point).

4. **Positive Resolution (Stable Locus, S-Equivalence Moduli, and Uniqueness)**:
   - Restricting to the stable locus `Xˢ = ℤ` yields a geometric quotient and
     genuine coarse moduli space for the orbit functor.
   - Passing from the orbit functor to the S-equivalence moduli functor on `Option ℤ`
     makes the good quotient `π : Option ℤ → Unit` a genuine coarse moduli space.
   - Any two corepresenting objects (hence any two coarse moduli spaces) of a
     moduli functor `M` are uniquely isomorphic.
-/

namespace OMA.S_mo_289389

/-! ## Section 1: Categories, Moduli Functors, Corepresentability, and Coarse Moduli Spaces -/

/-- A category equipped with a distinguished point object `pt` (modeling `Spec k`). -/
structure PointedCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  pt : Obj

/-- Contravariant functor `Cᵒᵖ → Type` (a moduli functor). -/
structure ModuliFunctor (C : PointedCat) where
  obj : C.Obj → Type
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj Y → obj X
  map_id : ∀ (X : C.Obj) (ξ : obj X), map (C.id X) ξ = ξ
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (ξ : obj Z),
    map (C.comp g f) ξ = map f (map g ξ)

/-- Representable functor `h_Y = Hom(-, Y)`. -/
def repFunctor (C : PointedCat) (Y : C.Obj) : ModuliFunctor C where
  obj := fun T => C.Hom T Y
  map := fun f g => C.comp g f
  map_id := fun _ g => C.comp_id g
  map_comp := fun g f h => (C.comp_assoc h g f).symm

/-- Natural transformation between moduli functors. -/
structure NatTrans {C : PointedCat} (F G : ModuliFunctor C) where
  app : ∀ T : C.Obj, F.obj T → G.obj T
  naturality : ∀ {T₁ T₂ : C.Obj} (f : C.Hom T₁ T₂) (ξ : F.obj T₂),
    app T₁ (F.map f ξ) = G.map f (app T₂ ξ)

/-- Post-composition with `g : Y → Z` on representable functors. -/
def yonedaPost {C : PointedCat} {Y Z : C.Obj} (g : C.Hom Y Z) :
    NatTrans (repFunctor C Y) (repFunctor C Z) where
  app := fun _ f => C.comp g f
  naturality := fun f h => (C.comp_assoc g h f).symm

/-- Composition of natural transformations. -/
def natComp {C : PointedCat} {F G H : ModuliFunctor C}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app := fun T ξ => β.app T (α.app T ξ)
  naturality := fun f ξ => by
    rw [α.naturality f ξ, β.naturality f (α.app _ ξ)]

/-- `(Y, Φ)` corepresents `M` (universal property of a categorical/coarse moduli space). -/
def Corepresents {C : PointedCat} (M : ModuliFunctor C) (Y : C.Obj)
    (Φ : NatTrans M (repFunctor C Y)) : Prop :=
  ∀ (Z : C.Obj) (Ψ : NatTrans M (repFunctor C Z)),
    ∃ g : C.Hom Y Z,
      (∀ T ξ, (natComp (yonedaPost g) Φ).app T ξ = Ψ.app T ξ) ∧
      (∀ g' : C.Hom Y Z,
        (∀ T ξ, (natComp (yonedaPost g') Φ).app T ξ = Ψ.app T ξ) → g' = g)

/-- Bijectivity of a function. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) ∧ (∀ y, ∃ x, f x = y)

/-- `(Y, Φ)` is a coarse moduli space for `M`:
    1. `(Y, Φ)` corepresents `M`, and
    2. `Φ_pt : M(pt) → Hom(pt, Y)` is a bijection on points. -/
def IsCoarseModuliSpace {C : PointedCat} (M : ModuliFunctor C) (Y : C.Obj)
    (Φ : NatTrans M (repFunctor C Y)) : Prop :=
  Corepresents M Y Φ ∧ IsBijective (Φ.app C.pt)

/-- Isomorphism in `C`. -/
structure CatIso (C : PointedCat) (Y₁ Y₂ : C.Obj) where
  toHom : C.Hom Y₁ Y₂
  invHom : C.Hom Y₂ Y₁
  left_inv : C.comp invHom toHom = C.id Y₁
  right_inv : C.comp toHom invHom = C.id Y₂

/-! ## Section 2: `T₁` Topological Spaces, `G`-Spaces, and GIT Quotients -/

/-- A `T₁` topological space (points are closed; models Zariski spaces of varieties). -/
structure T1Space where
  carrier : Type
  IsClosed : (carrier → Prop) → Prop
  closed_empty : IsClosed (fun _ => False)
  closed_univ : IsClosed (fun _ => True)
  closed_union : ∀ A B, IsClosed A → IsClosed B → IsClosed (fun x => A x ∨ B x)
  closed_sInter : ∀ (ι : Type) (F : ι → carrier → Prop),
    (∀ i, IsClosed (F i)) → IsClosed (fun x => ∀ i, F i x)
  closed_singleton : ∀ x : carrier, IsClosed (fun y => y = x)

/-- Continuous map between `T₁` spaces. -/
structure T1ContMap (X Y : T1Space) where
  toFun : X.carrier → Y.carrier
  continuous : ∀ Z : Y.carrier → Prop, Y.IsClosed Z → X.IsClosed (fun x => Z (toFun x))

/-- One-point `T₁` space `pt`. -/
def ptSpace : T1Space where
  carrier := Unit
  IsClosed := fun _ => True
  closed_empty := trivial
  closed_univ := trivial
  closed_union := fun _ _ _ _ => trivial
  closed_sInter := fun _ _ _ => trivial
  closed_singleton := fun _ => trivial

/-- Category of `T₁` topological spaces with distinguished point `ptSpace`. -/
def T1TopCat : PointedCat where
  Obj := T1Space
  Hom := T1ContMap
  id := fun _ => ⟨fun x => x, fun _ hZ => hZ⟩
  comp := fun g f => ⟨fun x => g.toFun (f.toFun x), fun Z hZ => f.continuous _ (g.continuous Z hZ)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  pt := ptSpace

/-- A `T₁` space equipped with a continuous group action `G ↷ X`. -/
structure T1GSpace extends T1Space where
  G : Type
  gOne : G
  gMul : G → G → G
  gInv : G → G
  gMul_assoc : ∀ a b c, gMul (gMul a b) c = gMul a (gMul b c)
  gOne_mul : ∀ a, gMul gOne a = a
  gInv_mul : ∀ a, gMul (gInv a) a = gOne
  act : G → carrier → carrier
  act_one : ∀ x, act gOne x = x
  act_mul : ∀ a b x, act (gMul a b) x = act a (act b x)
  act_continuous : ∀ g (Z : carrier → Prop), IsClosed Z → IsClosed (fun x => Z (act g x))

/-- `G`-invariance of a subset `Z ⊆ X`. -/
def IsGInvariantSet (S : T1GSpace) (Z : S.carrier → Prop) : Prop :=
  ∀ g x, Z x → Z (S.act g x)

/-- `G`-invariance of a map `f : X → Z`. -/
def IsGInvariantMap (S : T1GSpace) {β : Type} (f : S.carrier → β) : Prop :=
  ∀ g x, f (S.act g x) = f x

/-- Orbit equivalence relation `x ~_G y`. -/
def SameOrbit (S : T1GSpace) (x y : S.carrier) : Prop :=
  ∃ g : S.G, S.act g x = y

/-- Orbit closure membership `y ∈ cl(G · x)`. -/
def InOrbitClosure (S : T1GSpace) (x y : S.carrier) : Prop :=
  ∀ Z : S.carrier → Prop, S.IsClosed Z → (∀ g : S.G, Z (S.act g x)) → Z y

/-- GIT S-equivalence: intersecting orbit closures `cl(G · x₁) ∩ cl(G · x₂) ≠ ∅`. -/
def SEquiv (S : T1GSpace) (x₁ x₂ : S.carrier) : Prop :=
  ∃ z : S.carrier, InOrbitClosure S x₁ z ∧ InOrbitClosure S x₂ z

/-- **Categorical quotient** `π : S → Y` in `T1TopCat`:
    `π` is continuous and `G`-invariant, and every continuous `G`-invariant map
    `f : S → Z` factors uniquely through `π`. -/
def IsCategoricalQuotient (S : T1GSpace) (Y : T1Space) (π : T1ContMap S.toT1Space Y) : Prop :=
  IsGInvariantMap S π.toFun ∧
  ∀ (Z : T1Space) (f : T1ContMap S.toT1Space Z),
    IsGInvariantMap S f.toFun →
    ∃ g : T1ContMap Y Z,
      (∀ x, g.toFun (π.toFun x) = f.toFun x) ∧
      (∀ g' : T1ContMap Y Z, (∀ x, g'.toFun (π.toFun x) = f.toFun x) → g' = g)

/-- **Good quotient** `π : S → Y` (Newstead Definition 3.15 / GIT):
    1. `G`-invariant and surjective,
    2. Quotient topology (`U ⊆ Y` closed iff `π⁻¹(U) ⊆ S` closed),
    3. Sends `G`-invariant closed subsets to closed subsets of `Y`,
    4. Separates disjoint `G`-invariant closed subsets. -/
def IsGoodQuotient (S : T1GSpace) (Y : T1Space) (π : T1ContMap S.toT1Space Y) : Prop :=
  IsGInvariantMap S π.toFun ∧
  (∀ y : Y.carrier, ∃ x : S.carrier, π.toFun x = y) ∧
  (∀ U : Y.carrier → Prop, Y.IsClosed U ↔ S.IsClosed (fun x => U (π.toFun x))) ∧
  (∀ Z : S.carrier → Prop, S.IsClosed Z → IsGInvariantSet S Z →
    Y.IsClosed (fun y => ∃ x, Z x ∧ π.toFun x = y)) ∧
  (∀ Z₁ Z₂ : S.carrier → Prop,
    S.IsClosed Z₁ → IsGInvariantSet S Z₁ →
    S.IsClosed Z₂ → IsGInvariantSet S Z₂ →
    (∀ x, ¬ (Z₁ x ∧ Z₂ x)) →
    ∀ x₁ x₂, Z₁ x₁ → Z₂ x₂ → π.toFun x₁ ≠ π.toFun x₂)

/-- **Geometric quotient** `π : S → Y`: a good quotient whose fibers are single `G`-orbits. -/
def IsGeometricQuotient (S : T1GSpace) (Y : T1Space) (π : T1ContMap S.toT1Space Y) : Prop :=
  IsGoodQuotient S Y π ∧ ∀ x₁ x₂ : S.carrier, π.toFun x₁ = π.toFun x₂ ↔ SameOrbit S x₁ x₂

/-- A moduli functor `M : ModuliFunctor T1TopCat` presented by a `G`-space `S`
    (abstracting Newstead's local universal family + orbit-equivalence axioms):
    - Natural transformations `M → h_Z` correspond canonically to `G`-invariant
      continuous maps `S → Z` via evaluation at a universal family `ξ_univ ∈ M(S)`.
    - Points `M(pt)` correspond bijectively to `G`-orbits `Quot (SameOrbit S)`
      compatibly with `ξ_univ`. -/
structure GITPresentation (S : T1GSpace) (M : ModuliFunctor T1TopCat) where
  univFamily : M.obj S.toT1Space
  evalMap : ∀ {Z : T1Space}, NatTrans M (repFunctor T1TopCat Z) → T1ContMap S.toT1Space Z
  evalMap_inv : ∀ {Z : T1Space} (Ψ : NatTrans M (repFunctor T1TopCat Z)),
    IsGInvariantMap S (evalMap Ψ).toFun
  liftMap : ∀ {Z : T1Space} (f : T1ContMap S.toT1Space Z),
    IsGInvariantMap S f.toFun → NatTrans M (repFunctor T1TopCat Z)
  eval_lift : ∀ {Z : T1Space} (f : T1ContMap S.toT1Space Z) (hf : IsGInvariantMap S f.toFun),
    evalMap (liftMap f hf) = f
  lift_eval : ∀ {Z : T1Space} (Ψ : NatTrans M (repFunctor T1TopCat Z)),
    liftMap (evalMap Ψ) (evalMap_inv Ψ) = Ψ
  eval_natComp : ∀ {Y Z : T1Space} (g : T1ContMap Y Z) (Ψ : NatTrans M (repFunctor T1TopCat Y)),
    evalMap (natComp (yonedaPost g) Ψ) = T1TopCat.comp g (evalMap Ψ)
  pointOf : S.carrier → M.obj ptSpace
  pointOf_surj : ∀ ξ : M.obj ptSpace, ∃ x : S.carrier, pointOf x = ξ
  pointOf_eq_iff : ∀ x₁ x₂ : S.carrier, pointOf x₁ = pointOf x₂ ↔ SameOrbit S x₁ x₂
  lift_point : ∀ {Z : T1Space} (f : T1ContMap S.toT1Space Z) (hf : IsGInvariantMap S f.toFun)
    (x : S.carrier), ((liftMap f hf).app ptSpace (pointOf x)).toFun () = f.toFun x

/-! ## Section 3: Concrete Zariski `T₁` Counterexample (`ℤ ↷ Option ℤ`) & Positive Models -/

/-- Cofinite (Zariski) closed subsets of `Option ℤ`: either all of `Option ℤ` or
    bounded inside `some z` (`|z| < N`). -/
def optIntClosed (Z : Option Int → Prop) : Prop :=
  (∀ x, Z x) ∨ ∃ N : Nat, ∀ z : Int, Z (some z) → z.natAbs < N

/-- The `T₁` Zariski space `Option ℤ` (`𝔸¹` with origin `none` and punctured line `some z`)
    with `ℤ` fixing `none` and acting transitively by translation on `some z`. -/
def affineLineGSpace : T1GSpace where
  carrier := Option Int
  IsClosed := optIntClosed
  closed_empty := Or.inr ⟨0, fun _ h => False.elim h⟩
  closed_univ := Or.inl (fun _ => trivial)
  closed_union := fun A B hA hB =>
    match hA, hB with
    | Or.inl h, _ => Or.inl (fun x => Or.inl (h x))
    | _, Or.inl h => Or.inl (fun x => Or.inr (h x))
    | Or.inr ⟨NA, hNA⟩, Or.inr ⟨NB, hNB⟩ =>
      Or.inr ⟨NA + NB, fun z hz =>
        match hz with
        | Or.inl ha => Nat.lt_of_lt_of_le (hNA z ha) (Nat.le_add_right NA NB)
        | Or.inr hb => Nat.lt_of_lt_of_le (hNB z hb) (Nat.le_add_left NB NA)⟩
  closed_sInter := fun ι F hF => by
    by_cases hall : ∀ i, ∀ x, F i x
    · exact Or.inl (fun x i => hall i x)
    · right
      have hex : ∃ i, ¬ ∀ x, F i x :=
        Classical.byContradiction fun h =>
          hall (fun i x => Classical.byContradiction fun hx => h ⟨i, fun h' => hx (h' x)⟩)
      rcases hex with ⟨i, hi⟩
      rcases hF i with huni | ⟨N, hN⟩
      · exact False.elim (hi huni)
      · exact ⟨N, fun z hz => hN z (hz i)⟩
  closed_singleton := fun x =>
    match x with
    | none => Or.inr ⟨0, fun _ h => by cases h⟩
    | some z0 => Or.inr ⟨z0.natAbs + 1, fun z h => by
        cases h
        exact Nat.lt_succ_self _⟩
  G := Int
  gOne := 0
  gMul := Int.add
  gInv := Int.neg
  gMul_assoc := Int.add_assoc
  gOne_mul := Int.zero_add
  gInv_mul := Int.add_left_neg
  act := fun g x =>
    match x with
    | none => none
    | some z => some (g + z)
  act_one := fun x => by cases x with | none => rfl | some z => exact congrArg some (Int.zero_add z)
  act_mul := fun a b x => by cases x with | none => rfl | some z => exact congrArg some (Int.add_assoc a b z)
  act_continuous := fun g Z hZ =>
    match hZ with
    | Or.inl h => Or.inl (fun x => h _)
    | Or.inr ⟨N, hN⟩ =>
      Or.inr ⟨N + g.natAbs, fun z hz => by
        have hlt : (g + z).natAbs < N := hN (g + z) hz
        have htri : z.natAbs ≤ (g + z).natAbs + g.natAbs := by
          have h1 : z = (g + z) + (-g) := by
            rw [Int.add_comm g z, Int.add_assoc, Int.add_right_neg, Int.add_zero]
          have h2 : z.natAbs ≤ (g + z).natAbs + (-g).natAbs := by
            conv => lhs; rw [h1]
            exact Int.natAbs_add_le (g + z) (-g)
          rw [Int.natAbs_neg] at h2
          exact h2
        exact Nat.lt_of_le_of_lt htri (Nat.add_lt_add_right hlt g.natAbs)⟩

/-- Cofinite (Zariski) closed subsets of the stable locus `ℤ = 𝔸¹ \ {0}`. -/
def intClosed (Z : Int → Prop) : Prop :=
  (∀ z, Z z) ∨ ∃ N : Nat, ∀ z : Int, Z z → z.natAbs < N

/-- The open stable locus `Xˢ = ℤ` with transitive `ℤ`-action (all orbits closed). -/
def stableOrbitGSpace : T1GSpace where
  carrier := Int
  IsClosed := intClosed
  closed_empty := Or.inr ⟨0, fun _ h => False.elim h⟩
  closed_univ := Or.inl (fun _ => trivial)
  closed_union := fun A B hA hB =>
    match hA, hB with
    | Or.inl h, _ => Or.inl (fun x => Or.inl (h x))
    | _, Or.inl h => Or.inl (fun x => Or.inr (h x))
    | Or.inr ⟨NA, hNA⟩, Or.inr ⟨NB, hNB⟩ =>
      Or.inr ⟨NA + NB, fun z hz =>
        match hz with
        | Or.inl ha => Nat.lt_of_lt_of_le (hNA z ha) (Nat.le_add_right NA NB)
        | Or.inr hb => Nat.lt_of_lt_of_le (hNB z hb) (Nat.le_add_left NB NA)⟩
  closed_sInter := fun ι F hF => by
    by_cases hall : ∀ i, ∀ x, F i x
    · exact Or.inl (fun x i => hall i x)
    · right
      have hex : ∃ i, ¬ ∀ x, F i x :=
        Classical.byContradiction fun h =>
          hall (fun i x => Classical.byContradiction fun hx => h ⟨i, fun h' => hx (h' x)⟩)
      rcases hex with ⟨i, hi⟩
      rcases hF i with huni | ⟨N, hN⟩
      · exact False.elim (hi huni)
      · exact ⟨N, fun z hz => hN z (hz i)⟩
  closed_singleton := fun z0 => Or.inr ⟨z0.natAbs + 1, fun z h => by
    cases h
    exact Nat.lt_succ_self _⟩
  G := Int
  gOne := 0
  gMul := Int.add
  gInv := Int.neg
  gMul_assoc := Int.add_assoc
  gOne_mul := Int.zero_add
  gInv_mul := Int.add_left_neg
  act := Int.add
  act_one := Int.zero_add
  act_mul := Int.add_assoc
  act_continuous := fun g Z hZ =>
    match hZ with
    | Or.inl h => Or.inl (fun x => h _)
    | Or.inr ⟨N, hN⟩ =>
      Or.inr ⟨N + g.natAbs, fun z hz => by
        have hlt : (g + z).natAbs < N := hN (g + z) hz
        have htri : z.natAbs ≤ (g + z).natAbs + g.natAbs := by
          have h1 : z = (g + z) + (-g) := by
            rw [Int.add_comm g z, Int.add_assoc, Int.add_right_neg, Int.add_zero]
          have h2 : z.natAbs ≤ (g + z).natAbs + (-g).natAbs := by
            conv => lhs; rw [h1]
            exact Int.natAbs_add_le (g + z) (-g)
          rw [Int.natAbs_neg] at h2
          exact h2
        exact Nat.lt_of_le_of_lt htri (Nat.add_lt_add_right hlt g.natAbs)⟩

/-- Terminal map `X → ptSpace` in `T1TopCat`. -/
def toPtMap (X : T1Space) : T1ContMap X ptSpace where
  toFun := fun _ => ()
  continuous := fun U _ => by
    by_cases h : U ()
    · have hEq : (fun _ : X.carrier => U ()) = (fun _ => True) := funext (fun _ => propext ⟨fun _ => trivial, fun _ => h⟩)
      rw [hEq]
      exact X.closed_univ
    · have hEq : (fun _ : X.carrier => U ()) = (fun _ => False) := funext (fun _ => propext ⟨fun hu => h hu, fun hf => False.elim hf⟩)
      rw [hEq]
      exact X.closed_empty

/-- Orbit moduli functor of a `G`-space `S` on `T1TopCat`:
    families over `T` are continuous maps `T → Quot (SameOrbit S)` (using the
    canonical quotient `T₁` / coarse point functor: `T ↦ { maps factoring locally }`
    modeled via `G`-invariant equivalence classes of maps `T → S` up to pointwise
    orbit equivalence, or directly `T → Quot (SameOrbit S)` with `G`-invariant
    continuous maps on `S`). -/
def orbitModuliFunctor (S : T1GSpace) : ModuliFunctor T1TopCat where
  obj := fun T =>
    { f : T.carrier → Quot (SameOrbit S) //
      ∀ (Z : S.carrier → Prop), S.IsClosed Z → ∀ (hinv : IsGInvariantSet S Z),
        T.IsClosed (fun t => Quot.lift (fun x => Z x)
          (fun x y hxy => propext
            ⟨(fun hx => match hxy with | ⟨g, hg⟩ => hg ▸ hinv g x hx),
             (fun hy => by
               rcases hxy with ⟨g, hg⟩
               have h1 : S.act (S.gInv g) y = x := by
                 rw [← hg, ← S.act_mul, S.gInv_mul, S.act_one]
               exact h1 ▸ hinv (S.gInv g) y hy)⟩) (f t)) }
  map := fun α ξ =>
    ⟨fun t => ξ.val (α.toFun t), fun Z hZ hinv => α.continuous _ (ξ.property Z hZ hinv)⟩
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- S-equivalence moduli functor of a `G`-space `S` on `T1TopCat`:
    identifies points with intersecting orbit closures (`SEquiv S`). -/
def sEquivModuliFunctor (S : T1GSpace) : ModuliFunctor T1TopCat where
  obj := fun T =>
    { f : T.carrier → Quot (SEquiv S) //
      ∀ U : Quot (SEquiv S) → Prop,
        S.IsClosed (fun x => U (Quot.mk (SEquiv S) x)) →
        T.IsClosed (fun t => U (f t)) }
  map := fun α ξ =>
    ⟨fun t => ξ.val (α.toFun t), fun U hU => α.continuous _ (ξ.property U hU)⟩
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-! ## Section 4: Main Theorem -/

/-- **Main Theorem (MO 289389 — Good Quotients vs. Coarse Moduli Spaces)**:
    1. **Good Quotient ⟹ Categorical Quotient, Corepresentability, & S-Equivalence**:
       - Every good quotient `π : S → Y` is a categorical quotient in `T1TopCat`.
       - For every good quotient `π : S → Y`, `π(x₁) = π(x₂) ↔ SEquiv S x₁ x₂`.
       - For any moduli functor `M` with a `GITPresentation S M`, every good quotient
         `π : S → Y` corepresents `M` via `Φ = P.liftMap π hinv`.
    2. **Exact Dichotomy (Coarse Moduli Space ⟺ Geometric Quotient)**:
       - For any moduli functor `M` with a `GITPresentation S M` and any good quotient
         `π : S → Y`, `(Y, P.liftMap π hinv)` is a coarse moduli space for `M`
         **if and only if** `π` is a geometric quotient, and **if and only if**
         S-equivalence coincides with orbit equivalence (`∀ x₁ x₂, SEquiv S x₁ x₂ → SameOrbit S x₁ x₂`).
    3. **Counterexample (Good Quotient ≠ Coarse Moduli Space for Strictly Semistable Orbits)**:
       - On `affineLineGSpace` (`ℤ ↷ Option ℤ`), `toPtMap` is a good quotient and
         categorical quotient, and `orbitModuliFunctor affineLineGSpace` admits a
         `GITPresentation` whose induced map to `ptSpace` corepresents the functor,
         yet `toPtMap` is **not** a geometric quotient and `(ptSpace, Φ)` is **not**
         a coarse moduli space.
    4. **Positive Resolution (Stable Locus, S-Equivalence Functor, & Uniqueness)**:
       - On `stableOrbitGSpace` (`ℤ ↷ ℤ`), `toPtMap` is a geometric quotient and
         gives a genuine coarse moduli space for `orbitModuliFunctor stableOrbitGSpace`.
       - On `affineLineGSpace`, `ptSpace` IS a genuine coarse moduli space for the
         S-equivalence moduli functor `sEquivModuliFunctor affineLineGSpace`.
       - In any pointed category `C`, any two corepresenting objects (and hence any
         two coarse moduli spaces) of a moduli functor `M` are uniquely isomorphic. -/
theorem main :
    -- Part 1: Good quotient => categorical quotient, S-equivalence, and corepresentability
    ((∀ (S : T1GSpace) (Y : T1Space) (π : T1ContMap S.toT1Space Y),
        IsGoodQuotient S Y π → IsCategoricalQuotient S Y π) ∧
     (∀ (S : T1GSpace) (Y : T1Space) (π : T1ContMap S.toT1Space Y),
        IsGoodQuotient S Y π → ∀ x₁ x₂ : S.carrier, π.toFun x₁ = π.toFun x₂ ↔ SEquiv S x₁ x₂) ∧
     (∀ (S : T1GSpace) (M : ModuliFunctor T1TopCat) (P : GITPresentation S M)
        (Y : T1Space) (π : T1ContMap S.toT1Space Y) (hg : IsGoodQuotient S Y π),
        Corepresents M Y (P.liftMap π hg.1))) ∧
    -- Part 2: Exact equivalence: Coarse Moduli Space <-> Geometric Quotient <-> (SEquiv -> SameOrbit)
    (∀ (S : T1GSpace) (M : ModuliFunctor T1TopCat) (P : GITPresentation S M)
       (Y : T1Space) (π : T1ContMap S.toT1Space Y) (hg : IsGoodQuotient S Y π),
       (IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔ IsGeometricQuotient S Y π) ∧
       (IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔
         ∀ x₁ x₂ : S.carrier, SEquiv S x₁ x₂ → SameOrbit S x₁ x₂)) ∧
    -- Part 3: Concrete Zariski counterexample (Good Quotient that is NOT a Coarse Moduli Space)
    (IsGoodQuotient affineLineGSpace ptSpace (toPtMap affineLineGSpace.toT1Space) ∧
     ¬ IsGeometricQuotient affineLineGSpace ptSpace (toPtMap affineLineGSpace.toT1Space) ∧
     ∃ (P : GITPresentation affineLineGSpace (orbitModuliFunctor affineLineGSpace))
       (hg : IsGoodQuotient affineLineGSpace ptSpace (toPtMap affineLineGSpace.toT1Space)),
       Corepresents (orbitModuliFunctor affineLineGSpace) ptSpace
         (P.liftMap (toPtMap affineLineGSpace.toT1Space) hg.1) ∧
       ¬ IsCoarseModuliSpace (orbitModuliFunctor affineLineGSpace) ptSpace
         (P.liftMap (toPtMap affineLineGSpace.toT1Space) hg.1)) ∧
    -- Part 4: Positive resolution (Stable locus, S-equivalence functor, and uniqueness)
    ((IsGeometricQuotient stableOrbitGSpace ptSpace (toPtMap stableOrbitGSpace.toT1Space) ∧
      ∃ Φ : NatTrans (orbitModuliFunctor stableOrbitGSpace) (repFunctor T1TopCat ptSpace),
        IsCoarseModuliSpace (orbitModuliFunctor stableOrbitGSpace) ptSpace Φ) ∧
     (∃ Φ : NatTrans (sEquivModuliFunctor affineLineGSpace) (repFunctor T1TopCat ptSpace),
        IsCoarseModuliSpace (sEquivModuliFunctor affineLineGSpace) ptSpace Φ) ∧
     (∀ (C : PointedCat) (M : ModuliFunctor C) (Y₁ Y₂ : C.Obj)
        (Φ₁ : NatTrans M (repFunctor C Y₁)) (Φ₂ : NatTrans M (repFunctor C Y₂)),
        Corepresents M Y₁ Φ₁ → Corepresents M Y₂ Φ₂ → Nonempty (CatIso C Y₁ Y₂))) := by
  sorry

end OMA.S_mo_289389
