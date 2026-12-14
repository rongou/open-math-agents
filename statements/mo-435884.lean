import Mathlib.Algebra.Group.Hom.Defs

namespace OMA.S_mo_435884

universe u

/-- A small-hom category structure on objects in `Type (u + 1)` with morphisms in `Type u`. -/
structure Cat.{v} where
  Obj : Type (v + 1)
  Hom : Obj → Obj → Type v
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a category `C`. -/
def IsIso (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A monomorphism in a category `C`. -/
def IsMono (C : Cat.{u}) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {W : C.Obj} (a b : C.Hom W X), C.comp a m = C.comp b m → a = b

/-- A zero object (both initial and terminal) in a category `C`. -/
def IsZero (C : Cat.{u}) (Z : C.Obj) : Prop :=
  (∀ X : C.Obj, Nonempty (C.Hom Z X) ∧ ∀ f g : C.Hom Z X, f = g) ∧
  (∀ X : C.Obj, Nonempty (C.Hom X Z) ∧ ∀ f g : C.Hom X Z, f = g)

/-- A morphism factoring through a zero object `Z`. -/
def IsZeroMorph (C : Cat.{u}) (Z : C.Obj) {X Y : C.Obj} (h : C.Hom X Y) : Prop :=
  ∃ (a : C.Hom X Z) (b : C.Hom Z Y), h = C.comp a b

/-- `k : K → X` is a kernel of `f : X → Y` relative to a zero object `Z`. -/
def IsKernel (C : Cat.{u}) (Z : C.Obj) {K X Y : C.Obj}
    (f : C.Hom X Y) (k : C.Hom K X) : Prop :=
  IsZeroMorph C Z (C.comp k f) ∧
  ∀ {W : C.Obj} (h : C.Hom W X), IsZeroMorph C Z (C.comp h f) →
    (∃ u : C.Hom W K, C.comp u k = h) ∧
    (∀ u₁ u₂ : C.Hom W K, C.comp u₁ k = h → C.comp u₂ k = h → u₁ = u₂)

/-- `(P, π₁, π₂)` is a binary product of `X` and `Y` in `C`. -/
def IsProduct (C : Cat.{u}) (X Y P : C.Obj)
    (π₁ : C.Hom P X) (π₂ : C.Hom P Y) : Prop :=
  ∀ {W : C.Obj} (a : C.Hom W X) (b : C.Hom W Y),
    (∃ u : C.Hom W P, C.comp u π₁ = a ∧ C.comp u π₂ = b) ∧
    (∀ u₁ u₂ : C.Hom W P,
      C.comp u₁ π₁ = a → C.comp u₁ π₂ = b →
      C.comp u₂ π₁ = a → C.comp u₂ π₂ = b → u₁ = u₂)

/-- `(P, p₁, p₂)` is a pullback of `f : X → W` and `g : Y → W` in `C`. -/
def IsPullback (C : Cat.{u}) {X Y W P : C.Obj}
    (f : C.Hom X W) (g : C.Hom Y W) (p₁ : C.Hom P X) (p₂ : C.Hom P Y) : Prop :=
  C.comp p₁ f = C.comp p₂ g ∧
  ∀ {T : C.Obj} (a : C.Hom T X) (b : C.Hom T Y), C.comp a f = C.comp b g →
    (∃ u : C.Hom T P, C.comp u p₁ = a ∧ C.comp u p₂ = b) ∧
    (∀ u₁ u₂ : C.Hom T P,
      C.comp u₁ p₁ = a → C.comp u₁ p₂ = b →
      C.comp u₂ p₁ = a → C.comp u₂ p₂ = b → u₁ = u₂)

/-- `q : Y → Q` is a coequalizer of the parallel pair `u, v : X → Y` in `C`. -/
def IsCoequalizer (C : Cat.{u}) {X Y Q : C.Obj}
    (u v : C.Hom X Y) (q : C.Hom Y Q) : Prop :=
  C.comp u q = C.comp v q ∧
  ∀ {W : C.Obj} (h : C.Hom Y W), C.comp u h = C.comp v h →
    (∃ t : C.Hom Q W, C.comp q t = h) ∧
    (∀ t₁ t₂ : C.Hom Q W, C.comp q t₁ = h → C.comp q t₂ = h → t₁ = t₂)

/-- `e : X → Y` is a regular epimorphism (coequalizer of its kernel pair) in `C`. -/
def IsRegularEpi (C : Cat.{u}) {X Y : C.Obj} (e : C.Hom X Y) : Prop :=
  ∃ (P : C.Obj) (p₁ p₂ : C.Hom P X),
    IsPullback C e e p₁ p₂ ∧ IsCoequalizer C p₁ p₂ e

/-- The Split Short Five Lemma (Bourn protomodularity for pointed finitely complete categories). -/
def SatisfiesSplitShortFiveLemma (C : Cat.{u}) (Z : C.Obj) : Prop :=
  ∀ {K E B K' E' B' : C.Obj}
    (k : C.Hom K E) (p : C.Hom E B) (s : C.Hom B E)
    (k' : C.Hom K' E') (p' : C.Hom E' B') (s' : C.Hom B' E')
    (α : C.Hom K K') (β : C.Hom E E') (γ : C.Hom B B'),
    IsKernel C Z p k → C.comp s p = C.id B →
    IsKernel C Z p' k' → C.comp s' p' = C.id B' →
    C.comp k β = C.comp α k' →
    C.comp β p' = C.comp p γ →
    C.comp s β = C.comp γ s' →
    IsIso C α → IsIso C γ → IsIso C β

/-- A Borceux–Bourn homological category: pointed, finitely complete (binary products and pullbacks),
protomodular (Split Short Five Lemma), and regular (regular-epi/mono factorizations with
pullback-stable regular epimorphisms). -/
def IsHomological (C : Cat.{u}) : Prop :=
  ∃ Z : C.Obj, IsZero C Z ∧
    (∀ X Y : C.Obj, ∃ (P : C.Obj) (π₁ : C.Hom P X) (π₂ : C.Hom P Y), IsProduct C X Y P π₁ π₂) ∧
    (∀ {X Y W : C.Obj} (f : C.Hom X W) (g : C.Hom Y W),
      ∃ (P : C.Obj) (p₁ : C.Hom P X) (p₂ : C.Hom P Y), IsPullback C f g p₁ p₂) ∧
    SatisfiesSplitShortFiveLemma C Z ∧
    (∀ {X Y : C.Obj} (f : C.Hom X Y),
      ∃ (I : C.Obj) (e : C.Hom X I) (m : C.Hom I Y),
        IsRegularEpi C e ∧ IsMono C m ∧ C.comp e m = f) ∧
    (∀ {X Y W P : C.Obj} (e : C.Hom X W) (g : C.Hom Y W)
      (p₁ : C.Hom P X) (p₂ : C.Hom P Y),
      IsRegularEpi C e → IsPullback C e g p₁ p₂ → IsRegularEpi C p₂)

/-- Existence of a preadditive (additive-enrichment) structure on `C`: a binary operation and zero
on each hom-set that is unital and preserved by precomposition. Any additive or abelian category
admits such a structure. -/
def HasPreadditiveStruct (C : Cat.{u}) : Prop :=
  ∃ (add : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom X Y → C.Hom X Y)
    (zero : ∀ X Y : C.Obj, C.Hom X Y),
    (∀ {X Y : C.Obj} (f : C.Hom X Y), add f (zero X Y) = f ∧ add (zero X Y) f = f) ∧
    (∀ {W X Y : C.Obj} (h : C.Hom W X) (f g : C.Hom X Y),
      C.comp h (add f g) = add (C.comp h f) (C.comp h g) ∧
      C.comp h (zero X Y) = zero W Y)

/-- An object `(G, M)` of `GrpMod` or `GrpMod*`: a group `G` and an abelian group `M`
equipped with a left `ℤ[G]`-module structure (a group action by automorphisms of `M`). -/
structure GrpModObj.{v} where
  G : Type v
  grp : Group G
  M : Type v
  mod : AddCommGroup M
  act : G → M → M
  act_one : ∀ m : M, act (letI := grp; 1) m = m
  act_mul : ∀ (g₁ g₂ : G) (m : M), act (letI := grp; g₁ * g₂) m = act g₁ (act g₂ m)
  act_add : ∀ (g : G) (m₁ m₂ : M), act g (letI := mod; m₁ + m₂) = (letI := mod; act g m₁ + act g m₂)

instance (X : GrpModObj.{u}) : Group X.G := X.grp
instance (X : GrpModObj.{u}) : AddCommGroup X.M := X.mod

/-- A covariant morphism `(φ, f) : (G, M) → (H, N)` in `GrpMod`:
`φ : G →* H` and `f : M →+ N` satisfying `f (g · m) = φ(g) · f(m)`. -/
structure GrpModHom (X Y : GrpModObj.{u}) where
  φ : X.G →* Y.G
  f : X.M →+ Y.M
  map_act : ∀ (g : X.G) (m : X.M), f (X.act g m) = Y.act (φ g) (f m)

/-- A compatible-pair morphism `(φ, f) : (G, M) → (H, N)` in `GrpMod*`:
`φ : G →* H` and `f : N →+ M` satisfying `f (φ(g) · n) = g · f(n)`. -/
structure GrpModStarHom (X Y : GrpModObj.{u}) where
  φ : X.G →* Y.G
  f : Y.M →+ X.M
  map_act : ∀ (g : X.G) (n : Y.M), f (Y.act (φ g) n) = X.act g (f n)

/-- The category `GrpMod` of pairs `(G, M)` with covariant module maps. -/
def grpModCat : Cat.{u} where
  Obj := GrpModObj.{u}
  Hom := GrpModHom
  id X :=
    { φ := MonoidHom.id X.G
      f := AddMonoidHom.id X.M
      map_act := fun _ _ => rfl }
  comp {X _ Z} α β :=
    { φ := β.φ.comp α.φ
      f := β.f.comp α.f
      map_act := fun g m => by
        show β.f (α.f (X.act g m)) = Z.act (β.φ (α.φ g)) (β.f (α.f m))
        rw [α.map_act, β.map_act] }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The category `GrpMod*` of pairs `(G, M)` with contravariant module maps (compatible pairs). -/
def grpModStarCat : Cat.{u} where
  Obj := GrpModObj.{u}
  Hom := GrpModStarHom
  id X :=
    { φ := MonoidHom.id X.G
      f := AddMonoidHom.id X.M
      map_act := fun _ _ => rfl }
  comp {X _ Z} α β :=
    { φ := β.φ.comp α.φ
      f := α.f.comp β.f
      map_act := fun g n => by
        show α.f (β.f (Z.act (β.φ (α.φ g)) n)) = X.act g (α.f (β.f n))
        rw [β.map_act, α.map_act] }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The `G`-invariants subgroup `H⁰(G, M) = M^G` of a pair `(G, M)`. -/
def Invariants (X : GrpModObj.{u}) : Type u :=
  { m : X.M // ∀ g : X.G, X.act g m = m }

/-- The contravariant induced map `H⁰(φ, f) : H⁰(H, N) → H⁰(G, M)` for `(φ, f) : (G, M) → (H, N)`
in `GrpMod*`. -/
def invariantsMap {X Y : GrpModObj.{u}} (α : GrpModStarHom X Y) :
    Invariants Y → Invariants X :=
  fun n => ⟨α.f n.1, fun g => by rw [← α.map_act, n.2 (α.φ g)]⟩

/-- Main theorem answering MathOverflow 435884:
Both `GrpMod` and `GrpMod*` are homological (pointed, finitely complete, protomodular, and regular)
categories, so non-abelian homological algebra (exact sequences, Snake Lemma, Five Lemma, etc.)
holds in both; however, neither category is preadditive (hence neither is additive or abelian),
and both admit non-normal monomorphisms (monomorphisms that are not kernels). Moreover, the
degree-0 cohomology invariants construction `H⁰(G, M) = M^G` is contravariantly functorial on
`GrpMod*`. -/
theorem main :
    IsHomological grpModCat.{u} ∧
    IsHomological grpModStarCat.{u} ∧
    ¬ HasPreadditiveStruct grpModCat.{u} ∧
    ¬ HasPreadditiveStruct grpModStarCat.{u} ∧
    (∃ (X Y : GrpModObj.{u}) (m : grpModCat.{u}.Hom X Y),
      IsMono grpModCat.{u} m ∧
      ∀ Z : GrpModObj.{u}, IsZero grpModCat.{u} Z →
        ∀ (W : GrpModObj.{u}) (f : grpModCat.{u}.Hom Y W),
          ¬ IsKernel grpModCat.{u} Z f m) ∧
    (∃ (X Y : GrpModObj.{u}) (m : grpModStarCat.{u}.Hom X Y),
      IsMono grpModStarCat.{u} m ∧
      ∀ Z : GrpModObj.{u}, IsZero grpModStarCat.{u} Z →
        ∀ (W : GrpModObj.{u}) (f : grpModStarCat.{u}.Hom Y W),
          ¬ IsKernel grpModStarCat.{u} Z f m) ∧
    ((∀ (X : GrpModObj.{u}) (m : Invariants X),
        invariantsMap (grpModStarCat.{u}.id X) m = m) ∧
     (∀ {X Y Z : GrpModObj.{u}} (α : GrpModStarHom X Y) (β : GrpModStarHom Y Z)
        (m : Invariants Z),
        invariantsMap (grpModStarCat.{u}.comp α β) m =
          invariantsMap α (invariantsMap β m))) := by
  sorry

end OMA.S_mo_435884
