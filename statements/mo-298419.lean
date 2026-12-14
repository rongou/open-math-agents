import Mathlib.Logic.Basic

/-!
# Direct Sum and Rig-Category Structure on TQFTs (MO 298419)

We formalize the MathOverflow question *How to define the direct sum of TQFTs
$(\infty,1)$-categorically?* (`mo-298419`):

Given a symmetric monoidal category $\mathcal{B}$ equipped with a connected-component
decomposition (abstracting the bordism category $\mathrm{Bord}_d$, where every object
$M$ decomposes into connected components $\pi_0(M)$, every morphism $W : M \to N$
decomposes into connected components $\pi_0(W)$, and $\pi_0(V \circ W)$ is the pushout
$\pi_0(W) \amalg_{\pi_0(N)} \pi_0(V)$) and a semiadditive symmetric monoidal category
(rig category) $\mathcal{C}$ with finite biproducts and bilinear tensor product:

1. There exists a rig-category structure $(\oplus, 0_{\mathrm{TQFT}}, \otimes, \mathbf{1}_{\mathrm{TQFT}})$
   on the category $\mathrm{Fun}^\otimes(\mathcal{B}, \mathcal{C})$ of strong symmetric
   monoidal functors, whose multiplicative part is the pointwise tensor product, whose
   additive part satisfies the connected-component direct-sum formula
   $$(F \oplus G)(M) \cong \bigoplus_{\chi : \pi_0(M) \to \mathrm{Bool}}
     F(M|_{\neg \chi}) \otimes G(M|_{\chi}),$$
   and whose evaluation functor $\mathrm{ev}_M : \mathrm{Fun}^\otimes(\mathcal{B}, \mathcal{C}) \to \mathcal{C}$
   is a rig homomorphism for every connected object $M$ ($\pi_0(M) = 1$) and symmetric
   monoidal with respect to $\otimes$ for every object $M$.
2. The framework is non-vacuous and connectedness is necessary: there exist
   $\mathcal{B}_0, \mathcal{C}_0$ such that for any such rig structure,
   $\mathrm{ev}_\emptyset(0_{\mathrm{TQFT}}) \not\cong 0_{\mathcal{C}_0}$.
-/

namespace OMA.S_mo_298419

/-! ### 1. Basic Category Isomorphisms and Finite Sums -/

/-- A category with objects and morphisms in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism in a category `C`. -/
structure CatIso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp inv hom = C.id X
  inv_hom : C.comp hom inv = C.id Y

/-- Transport a morphism along equalities of its domain and codomain. -/
def homCast {C : SmallCat} {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ :=
  hX ▸ hY ▸ f

/-- Finite sum in a commutative-monoid-enriched hom-type. -/
def monFinSum {α : Type} (z : α) (add : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => z
  | _ + 1, f => add (monFinSum z add (fun i => f i.castSucc)) (f (Fin.last _))

/-- Two-element family `Fin 2 → α`. -/
def twoVec {α : Type} (x y : α) : Fin 2 → α :=
  fun i => match i.1 with | 0 => x | _ => y

/-! ### 2. Symmetric Monoidal Categories and Semiadditive (Rig) Symmetric Monoidal Categories -/

/-- A symmetric monoidal category (non-strict, with explicit coherence isomorphisms). -/
structure SymMonCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  unitObj : Obj
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  assocIso : ∀ X Y Z, CatIso toSmallCat (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃}
    (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃),
    comp (assocIso Y₁ Y₂ Y₃).hom (tensorHom (tensorHom f₁ f₂) f₃) =
      comp (tensorHom f₁ (tensorHom f₂ f₃)) (assocIso X₁ X₂ X₃).hom
  leftUnitor : ∀ X, CatIso toSmallCat (tensorObj unitObj X) X
  leftUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (leftUnitor Y).hom (tensorHom (id unitObj) f) = comp f (leftUnitor X).hom
  rightUnitor : ∀ X, CatIso toSmallCat (tensorObj X unitObj) X
  rightUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (rightUnitor Y).hom (tensorHom f (id unitObj)) = comp f (rightUnitor X).hom
  braiding : ∀ X Y, CatIso toSmallCat (tensorObj X Y) (tensorObj Y X)
  braiding_nat : ∀ {X₁ Y₁ X₂ Y₂} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    comp (braiding Y₁ Y₂).hom (tensorHom f g) = comp (tensorHom g f) (braiding X₁ X₂).hom
  braiding_inv : ∀ X Y, comp (braiding Y X).hom (braiding X Y).hom = id (tensorObj X Y)
  triangle : ∀ X Y,
    comp (tensorHom (id X) (leftUnitor Y).hom) (assocIso X unitObj Y).hom =
      tensorHom (rightUnitor X).hom (id Y)
  pentagon : ∀ W X Y Z,
    comp (assocIso W X (tensorObj Y Z)).hom (assocIso (tensorObj W X) Y Z).hom =
      comp (tensorHom (id W) (assocIso X Y Z).hom)
        (comp (assocIso W (tensorObj X Y) Z).hom (tensorHom (assocIso W X Y).hom (id Z)))
  hexagon : ∀ X Y Z,
    comp (assocIso Y Z X).hom (comp (braiding X (tensorObj Y Z)).hom (assocIso X Y Z).hom) =
      comp (tensorHom (id Y) (braiding X Z).hom)
        (comp (assocIso Y X Z).hom (tensorHom (braiding X Y).hom (id Z)))

/-- A semiadditive symmetric monoidal category (rig category): a symmetric monoidal category
enriched in commutative monoids with finite biproducts and bilinear tensor product. -/
structure SemiAddSymMonCat extends SymMonCat where
  zeroHom : ∀ X Y, Hom X Y
  addHom : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), addHom (addHom f g) h = addHom f (addHom g h)
  zero_add : ∀ {X Y} (f : Hom X Y), addHom (zeroHom X Y) f = f
  add_comm : ∀ {X Y} (f g : Hom X Y), addHom f g = addHom g f
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zeroHom X Y) = zeroHom X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zeroHom Y Z) f = zeroHom X Z
  comp_add : ∀ {X Y Z} (h : Hom Y Z) (f g : Hom X Y),
    comp h (addHom f g) = addHom (comp h f) (comp h g)
  add_comp : ∀ {X Y Z} (h₁ h₂ : Hom Y Z) (f : Hom X Y),
    comp (addHom h₁ h₂) f = addHom (comp h₁ f) (comp h₂ f)
  tensor_zero_left : ∀ {X₁ Y₁ X₂ Y₂} (g : Hom X₂ Y₂),
    tensorHom (zeroHom X₁ Y₁) g = zeroHom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_zero_right : ∀ {X₁ Y₁ X₂ Y₂} (f : Hom X₁ Y₁),
    tensorHom f (zeroHom X₂ Y₂) = zeroHom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_add_left : ∀ {X₁ Y₁ X₂ Y₂} (f₁ f₂ : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    tensorHom (addHom f₁ f₂) g = addHom (tensorHom f₁ g) (tensorHom f₂ g)
  tensor_add_right : ∀ {X₁ Y₁ X₂ Y₂} (f : Hom X₁ Y₁) (g₁ g₂ : Hom X₂ Y₂),
    tensorHom f (addHom g₁ g₂) = addHom (tensorHom f g₁) (tensorHom f g₂)
  biproduct : (n : Nat) → (Fin n → Obj) → Obj
  inj : ∀ {n : Nat} (X : Fin n → Obj) (i : Fin n), Hom (X i) (biproduct n X)
  proj : ∀ {n : Nat} (X : Fin n → Obj) (i : Fin n), Hom (biproduct n X) (X i)
  proj_inj_eq : ∀ {n : Nat} (X : Fin n → Obj) (i : Fin n),
    comp (proj X i) (inj X i) = id (X i)
  proj_inj_ne : ∀ {n : Nat} (X : Fin n → Obj) (i j : Fin n), i ≠ j →
    comp (proj X i) (inj X j) = zeroHom (X j) (X i)
  sum_inj_proj : ∀ {n : Nat} (X : Fin n → Obj),
    monFinSum (zeroHom (biproduct n X) (biproduct n X)) addHom
      (fun i => comp (inj X i) (proj X i)) = id (biproduct n X)

/-- The zero object `0 = ⨁_{i ∈ ∅}` in a semiadditive symmetric monoidal category. -/
def SemiAddSymMonCat.zeroObj (C : SemiAddSymMonCat) : C.Obj :=
  C.biproduct 0 Fin.elim0

/-- The binary direct sum `X ⊕ Y` in a semiadditive symmetric monoidal category. -/
def SemiAddSymMonCat.dirSum (C : SemiAddSymMonCat) (X Y : C.Obj) : C.Obj :=
  C.biproduct 2 (twoVec X Y)

/-! ### 3. Component-Decomposable Symmetric Monoidal Categories (Abstracting `Bord_d`) -/

/-- Decoding an index `k : Nat` to a coloring `Fin n → Bool` via binary digits. -/
def natToColor (n : Nat) (k : Nat) : Fin n → Bool :=
  fun i => ((k / 2 ^ i.1) % 2) == 1

/-- Left half of a coloring on `Fin k` transported along `h : k = m + n`. -/
def splitColorCastL {k m n : Nat} (h : k = m + n) (P : Fin k → Bool) : Fin m → Bool :=
  fun i => P ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)) h.symm⟩

/-- Right half of a coloring on `Fin k` transported along `h : k = m + n`. -/
def splitColorCastR {k m n : Nat} (h : k = m + n) (P : Fin k → Bool) : Fin n → Bool :=
  fun j => P ⟨m + j.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.2 m) h.symm⟩

/-- A symmetric monoidal category equipped with a connected-component decomposition
(abstracting `Bord_d`), where every object and morphism decomposes along `Bool`-colorings
of its connected components, and composition glues components by pushout in `FinSet`. -/
structure CompDecompSMC extends SymMonCat where
  pi0Obj : Obj → Nat
  pi0Obj_unit : pi0Obj unitObj = 0
  pi0Obj_tensor : ∀ M N, pi0Obj (tensorObj M N) = pi0Obj M + pi0Obj N
  pi0Mor : ∀ {M N}, Hom M N → Nat
  srcMap : ∀ {M N} (W : Hom M N), Fin (pi0Obj M) → Fin (pi0Mor W)
  tgtMap : ∀ {M N} (W : Hom M N), Fin (pi0Obj N) → Fin (pi0Mor W)
  restrictObj : (M : Obj) → (Fin (pi0Obj M) → Bool) → Obj
  restrictMor : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool),
    Hom (restrictObj M (fun i => Q (srcMap W i))) (restrictObj N (fun j => Q (tgtMap W j)))
  -- Behavior on identities
  pi0Mor_id : ∀ M, pi0Mor (id M) = pi0Obj M
  srcMap_id : ∀ M (i : Fin (pi0Obj M)), (srcMap (id M) i).1 = i.1
  tgtMap_id : ∀ M (i : Fin (pi0Obj M)), (tgtMap (id M) i).1 = i.1
  restrictMor_id : ∀ M (Q : Fin (pi0Mor (id M)) → Bool),
    restrictMor (id M) Q =
      homCast (C := toSmallCat) rfl
        (congrArg (restrictObj M) (funext fun i => congrArg Q (Fin.ext ((srcMap_id M i).trans (tgtMap_id M i).symm))))
        (id (restrictObj M (fun i => Q (srcMap (id M) i))))
  -- Pushout gluing of connected components under composition
  compInL : ∀ {M N P} (W : Hom M N) (V : Hom N P), Fin (pi0Mor W) → Fin (pi0Mor (comp V W))
  compInR : ∀ {M N P} (W : Hom M N) (V : Hom N P), Fin (pi0Mor V) → Fin (pi0Mor (comp V W))
  comp_gluing : ∀ {M N P} (W : Hom M N) (V : Hom N P) (j : Fin (pi0Obj N)),
    compInL W V (tgtMap W j) = compInR W V (srcMap V j)
  srcMap_comp : ∀ {M N P} (W : Hom M N) (V : Hom N P) (i : Fin (pi0Obj M)),
    srcMap (comp V W) i = compInL W V (srcMap W i)
  tgtMap_comp : ∀ {M N P} (W : Hom M N) (V : Hom N P) (k : Fin (pi0Obj P)),
    tgtMap (comp V W) k = compInR W V (tgtMap V k)
  compGlueColor : ∀ {M N P} (W : Hom M N) (V : Hom N P)
    (Q₁ : Fin (pi0Mor W) → Bool) (Q₂ : Fin (pi0Mor V) → Bool),
    (∀ j, Q₁ (tgtMap W j) = Q₂ (srcMap V j)) → (Fin (pi0Mor (comp V W)) → Bool)
  compGlueColor_inL : ∀ {M N P} (W : Hom M N) (V : Hom N P)
    (Q₁ : Fin (pi0Mor W) → Bool) (Q₂ : Fin (pi0Mor V) → Bool)
    (h : ∀ j, Q₁ (tgtMap W j) = Q₂ (srcMap V j)) (c : Fin (pi0Mor W)),
    compGlueColor W V Q₁ Q₂ h (compInL W V c) = Q₁ c
  compGlueColor_inR : ∀ {M N P} (W : Hom M N) (V : Hom N P)
    (Q₁ : Fin (pi0Mor W) → Bool) (Q₂ : Fin (pi0Mor V) → Bool)
    (h : ∀ j, Q₁ (tgtMap W j) = Q₂ (srcMap V j)) (d : Fin (pi0Mor V)),
    compGlueColor W V Q₁ Q₂ h (compInR W V d) = Q₂ d
  compGlueColor_uniq : ∀ {M N P} (W : Hom M N) (V : Hom N P)
    (Q₁ : Fin (pi0Mor W) → Bool) (Q₂ : Fin (pi0Mor V) → Bool)
    (h : ∀ j, Q₁ (tgtMap W j) = Q₂ (srcMap V j))
    (Q : Fin (pi0Mor (comp V W)) → Bool),
    (∀ c, Q (compInL W V c) = Q₁ c) → (∀ d, Q (compInR W V d) = Q₂ d) →
    Q = compGlueColor W V Q₁ Q₂ h
  restrictMor_comp : ∀ {M N P} (W : Hom M N) (V : Hom N P)
    (Q : Fin (pi0Mor (comp V W)) → Bool),
    let hM : (fun i => Q (srcMap (comp V W) i)) = (fun i => Q (compInL W V (srcMap W i))) :=
      funext fun i => congrArg Q (srcMap_comp W V i)
    let hN : (fun j => Q (compInL W V (tgtMap W j))) = (fun j => Q (compInR W V (srcMap V j))) :=
      funext fun j => congrArg Q (comp_gluing W V j)
    let hP : (fun k => Q (tgtMap (comp V W) k)) = (fun k => Q (compInR W V (tgtMap V k))) :=
      funext fun k => congrArg Q (tgtMap_comp W V k)
    restrictMor (comp V W) Q =
      homCast (C := toSmallCat) (congrArg (restrictObj M) hM.symm) (congrArg (restrictObj P) hP.symm)
        (comp (restrictMor V (fun d => Q (compInR W V d)))
          (homCast (C := toSmallCat) rfl (congrArg (restrictObj N) hN)
            (restrictMor W (fun c => Q (compInL W V c)))))
  -- Behavior on disjoint union (tensor product)
  pi0Mor_tensor : ∀ {M₁ N₁ M₂ N₂} (W₁ : Hom M₁ N₁) (W₂ : Hom M₂ N₂),
    pi0Mor (tensorHom W₁ W₂) = pi0Mor W₁ + pi0Mor W₂
  srcMap_tensor_left : ∀ {M₁ N₁ M₂ N₂} (W₁ : Hom M₁ N₁) (W₂ : Hom M₂ N₂) (i : Fin (pi0Obj M₁)),
    (srcMap (tensorHom W₁ W₂)
      ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)) (pi0Obj_tensor M₁ M₂).symm⟩).1 =
      (srcMap W₁ i).1
  srcMap_tensor_right : ∀ {M₁ N₁ M₂ N₂} (W₁ : Hom M₁ N₁) (W₂ : Hom M₂ N₂) (j : Fin (pi0Obj M₂)),
    (srcMap (tensorHom W₁ W₂)
      ⟨pi0Obj M₁ + j.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.2 _) (pi0Obj_tensor M₁ M₂).symm⟩).1 =
      pi0Mor W₁ + (srcMap W₂ j).1
  tgtMap_tensor_left : ∀ {M₁ N₁ M₂ N₂} (W₁ : Hom M₁ N₁) (W₂ : Hom M₂ N₂) (i : Fin (pi0Obj N₁)),
    (tgtMap (tensorHom W₁ W₂)
      ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)) (pi0Obj_tensor N₁ N₂).symm⟩).1 =
      (tgtMap W₁ i).1
  tgtMap_tensor_right : ∀ {M₁ N₁ M₂ N₂} (W₁ : Hom M₁ N₁) (W₂ : Hom M₂ N₂) (j : Fin (pi0Obj N₂)),
    (tgtMap (tensorHom W₁ W₂)
      ⟨pi0Obj N₁ + j.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.2 _) (pi0Obj_tensor N₁ N₂).symm⟩).1 =
      pi0Mor W₁ + (tgtMap W₂ j).1
  restrictTensorIso : ∀ (M N : Obj) (P : Fin (pi0Obj (tensorObj M N)) → Bool),
    CatIso toSmallCat (restrictObj (tensorObj M N) P)
      (tensorObj (restrictObj M (splitColorCastL (pi0Obj_tensor M N) P))
        (restrictObj N (splitColorCastR (pi0Obj_tensor M N) P)))
  restrictTensorIso_nat : ∀ {M₁ N₁ M₂ N₂} (W₁ : Hom M₁ N₁) (W₂ : Hom M₂ N₂)
    (Q : Fin (pi0Mor (tensorHom W₁ W₂)) → Bool),
    let Q₁ := splitColorCastL (pi0Mor_tensor W₁ W₂) Q
    let Q₂ := splitColorCastR (pi0Mor_tensor W₁ W₂) Q
    let hM₁ : splitColorCastL (pi0Obj_tensor M₁ M₂) (fun i => Q (srcMap (tensorHom W₁ W₂) i)) =
        (fun i => Q₁ (srcMap W₁ i)) :=
      funext fun i => congrArg Q (Fin.ext (srcMap_tensor_left W₁ W₂ i))
    let hM₂ : splitColorCastR (pi0Obj_tensor M₁ M₂) (fun i => Q (srcMap (tensorHom W₁ W₂) i)) =
        (fun j => Q₂ (srcMap W₂ j)) :=
      funext fun j => congrArg Q (Fin.ext (srcMap_tensor_right W₁ W₂ j))
    let hN₁ : splitColorCastL (pi0Obj_tensor N₁ N₂) (fun i => Q (tgtMap (tensorHom W₁ W₂) i)) =
        (fun i => Q₁ (tgtMap W₁ i)) :=
      funext fun i => congrArg Q (Fin.ext (tgtMap_tensor_left W₁ W₂ i))
    let hN₂ : splitColorCastR (pi0Obj_tensor N₁ N₂) (fun i => Q (tgtMap (tensorHom W₁ W₂) i)) =
        (fun j => Q₂ (tgtMap W₂ j)) :=
      funext fun j => congrArg Q (Fin.ext (tgtMap_tensor_right W₁ W₂ j))
    comp (restrictTensorIso N₁ N₂ (fun i => Q (tgtMap (tensorHom W₁ W₂) i))).hom
        (restrictMor (tensorHom W₁ W₂) Q) =
      comp (tensorHom
          (homCast (C := toSmallCat) (congrArg (restrictObj M₁) hM₁.symm)
            (congrArg (restrictObj N₁) hN₁.symm) (restrictMor W₁ Q₁))
          (homCast (C := toSmallCat) (congrArg (restrictObj M₂) hM₂.symm)
            (congrArg (restrictObj N₂) hN₂.symm) (restrictMor W₂ Q₂)))
        (restrictTensorIso M₁ M₂ (fun i => Q (srcMap (tensorHom W₁ W₂) i))).hom
  -- Trivial colorings and unit object
  restrictUnitIso : ∀ (P : Fin (pi0Obj unitObj) → Bool),
    CatIso toSmallCat (restrictObj unitObj P) unitObj
  restrictFalseIso : ∀ (M : Obj),
    CatIso toSmallCat (restrictObj M (fun _ => false)) unitObj
  restrictFalseIso_nat : ∀ {M N} (W : Hom M N),
    comp (restrictFalseIso N).hom (restrictMor W (fun _ => false)) = (restrictFalseIso M).hom
  restrictFalse_unit : (restrictFalseIso unitObj).hom = (restrictUnitIso (fun _ => false)).hom
  restrictFalse_tensor : ∀ M N,
    comp (leftUnitor unitObj).hom
      (comp (tensorHom (restrictFalseIso M).hom (restrictFalseIso N).hom)
        (restrictTensorIso M N (fun _ => false)).hom) =
      (restrictFalseIso (tensorObj M N)).hom
  restrictTrueIso : ∀ (M : Obj),
    CatIso toSmallCat (restrictObj M (fun _ => true)) M
  restrictTrueIso_nat : ∀ {M N} (W : Hom M N),
    comp (restrictTrueIso N).hom (restrictMor W (fun _ => true)) = comp W (restrictTrueIso M).hom
  restrictTrue_unit : (restrictTrueIso unitObj).hom = (restrictUnitIso (fun _ => true)).hom
  restrictTrue_tensor : ∀ M N,
    comp (tensorHom (restrictTrueIso M).hom (restrictTrueIso N).hom)
      (restrictTensorIso M N (fun _ => true)).hom =
      (restrictTrueIso (tensorObj M N)).hom
  -- Binary splitting into complementary subsets of components
  restrictSplitIso : ∀ (M : Obj) (P : Fin (pi0Obj M) → Bool),
    CatIso toSmallCat M (tensorObj (restrictObj M (fun i => !(P i))) (restrictObj M P))
  restrictSplitIso_nat : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool),
    comp (restrictSplitIso N (fun j => Q (tgtMap W j))).hom W =
      comp (tensorHom (restrictMor W (fun c => !(Q c))) (restrictMor W Q))
        (restrictSplitIso M (fun i => Q (srcMap W i))).hom
  restrictSplit_unit : ∀ (P : Fin (pi0Obj unitObj) → Bool),
    comp (leftUnitor unitObj).hom
      (comp (tensorHom (restrictUnitIso (fun i => !(P i))).hom (restrictUnitIso P).hom)
        (restrictSplitIso unitObj P).hom) = id unitObj
  restrictSplit_tensor : ∀ (M N : Obj) (P : Fin (pi0Obj (tensorObj M N)) → Bool),
    let PL := splitColorCastL (pi0Obj_tensor M N) P
    let PR := splitColorCastR (pi0Obj_tensor M N) P
    let M0 := restrictObj M (fun i => !(PL i))
    let M1 := restrictObj M PL
    let N0 := restrictObj N (fun j => !(PR j))
    let N1 := restrictObj N PR
    let midSwap : Hom (tensorObj (tensorObj M0 M1) (tensorObj N0 N1))
        (tensorObj (tensorObj M0 N0) (tensorObj M1 N1)) :=
      comp (assocIso M0 N0 (tensorObj M1 N1)).inv
        (comp (tensorHom (id M0)
            (comp (assocIso N0 M1 N1).hom
              (comp (tensorHom (braiding M1 N0).hom (id N1))
                (assocIso M1 N0 N1).inv)))
          (assocIso M0 M1 (tensorObj N0 N1)).hom)
    comp (tensorHom (restrictTensorIso M N (fun i => !(P i))).hom (restrictTensorIso M N P).hom)
      (restrictSplitIso (tensorObj M N) P).hom =
      comp midSwap (tensorHom (restrictSplitIso M PL).hom (restrictSplitIso N PR).hom)
  -- Nested restriction on objects and morphisms (for associativity of direct sum and zero TQFT)
  restrictInc : ∀ (M : Obj) (P : Fin (pi0Obj M) → Bool),
    Fin (pi0Obj (restrictObj M P)) → Fin (pi0Obj M)
  restrictPre : ∀ (M : Obj) (P : Fin (pi0Obj M) → Bool) (i : Fin (pi0Obj M)),
    P i = true → Fin (pi0Obj (restrictObj M P))
  restrictInc_mem : ∀ (M : Obj) (P : Fin (pi0Obj M) → Bool) (k : Fin (pi0Obj (restrictObj M P))),
    P (restrictInc M P k) = true
  restrictInc_pre : ∀ (M : Obj) (P : Fin (pi0Obj M) → Bool) (i : Fin (pi0Obj M)) (hi : P i = true),
    restrictInc M P (restrictPre M P i hi) = i
  restrictPre_inc : ∀ (M : Obj) (P : Fin (pi0Obj M) → Bool) (k : Fin (pi0Obj (restrictObj M P))),
    restrictPre M P (restrictInc M P k) (restrictInc_mem M P k) = k
  restrictMorInc : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool),
    Fin (pi0Mor (restrictMor W Q)) → Fin (pi0Mor W)
  restrictMorPre : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool) (c : Fin (pi0Mor W)),
    Q c = true → Fin (pi0Mor (restrictMor W Q))
  restrictMorInc_mem : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool)
    (k : Fin (pi0Mor (restrictMor W Q))), Q (restrictMorInc W Q k) = true
  restrictMorInc_pre : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool)
    (c : Fin (pi0Mor W)) (hc : Q c = true),
    restrictMorInc W Q (restrictMorPre W Q c hc) = c
  restrictMorPre_inc : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool)
    (k : Fin (pi0Mor (restrictMor W Q))),
    restrictMorPre W Q (restrictMorInc W Q k) (restrictMorInc_mem W Q k) = k
  restrictMorInc_src : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool)
    (k : Fin (pi0Obj (restrictObj M (fun i => Q (srcMap W i))))),
    restrictMorInc W Q (srcMap (restrictMor W Q) k) =
      srcMap W (restrictInc M (fun i => Q (srcMap W i)) k)
  restrictMorInc_tgt : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool)
    (k : Fin (pi0Obj (restrictObj N (fun j => Q (tgtMap W j))))),
    restrictMorInc W Q (tgtMap (restrictMor W Q) k) =
      tgtMap W (restrictInc N (fun j => Q (tgtMap W j)) k)
  restrictCompIso : ∀ (M : Obj) (P : Fin (pi0Obj M) → Bool) (R : Fin (pi0Obj (restrictObj M P)) → Bool),
    CatIso toSmallCat (restrictObj (restrictObj M P) R)
      (restrictObj M (fun i => match h : P i with | true => R (restrictPre M P i h) | false => false))
  restrictCompIso_nat : ∀ {M N} (W : Hom M N) (Q : Fin (pi0Mor W) → Bool)
    (R : Fin (pi0Mor (restrictMor W Q)) → Bool)
    (Q' : Fin (pi0Mor W) → Bool)
    (hsrc : ∀ i, (match h : Q (srcMap W i) with
      | true => R (srcMap (restrictMor W Q) (restrictPre M (fun i => Q (srcMap W i)) i h))
      | false => false) = Q' (srcMap W i))
    (htgt : ∀ j, (match h : Q (tgtMap W j) with
      | true => R (tgtMap (restrictMor W Q) (restrictPre N (fun j => Q (tgtMap W j)) j h))
      | false => false) = Q' (tgtMap W j)),
    comp (restrictCompIso N (fun j => Q (tgtMap W j)) (fun j => R (tgtMap (restrictMor W Q) j))).hom
        (restrictMor (restrictMor W Q) R) =
      comp (homCast (C := toSmallCat) (congrArg (restrictObj M) (funext hsrc).symm)
              (congrArg (restrictObj N) (funext htgt).symm) (restrictMor W Q'))
        (restrictCompIso M (fun i => Q (srcMap W i)) (fun i => R (srcMap (restrictMor W Q) i))).hom
  pi0Mor_restrictUnit : ∀ (P : Fin (pi0Obj unitObj) → Bool),
    pi0Mor (restrictUnitIso P).hom = 0
  pi0Mor_restrictTensor : ∀ (M N : Obj) (P : Fin (pi0Obj (tensorObj M N)) → Bool),
    pi0Mor (restrictTensorIso M N P).hom = pi0Obj (restrictObj (tensorObj M N) P)
  srcMap_restrictTensor : ∀ (M N : Obj) (P : Fin (pi0Obj (tensorObj M N)) → Bool)
    (i : Fin (pi0Obj (restrictObj (tensorObj M N) P))),
    (srcMap (restrictTensorIso M N P).hom i).1 = i.1
  restrictComp_unit : ∀ (P : Fin (pi0Obj unitObj) → Bool)
    (R : Fin (pi0Obj (restrictObj unitObj P)) → Bool)
    (Q : Fin (pi0Mor (restrictUnitIso P).hom) → Bool),
    comp (restrictUnitIso (fun i => match h : P i with | true => R (restrictPre unitObj P i h) | false => false)).hom
      (restrictCompIso unitObj P R).hom =
      comp (restrictUnitIso (fun j => Q (tgtMap (restrictUnitIso P).hom j))).hom
        (homCast (C := toSmallCat)
          (congrArg (restrictObj (restrictObj unitObj P))
            (funext fun k => Fin.elim0 (pi0Obj_unit ▸ restrictInc unitObj P k))) rfl
          (restrictMor (restrictUnitIso P).hom Q))
  restrictComp_tensor : ∀ (M N : Obj) (P : Fin (pi0Obj (tensorObj M N)) → Bool)
    (R : Fin (pi0Obj (restrictObj (tensorObj M N) P)) → Bool)
    (RL : Fin (pi0Obj (restrictObj M (splitColorCastL (pi0Obj_tensor M N) P))) → Bool)
    (RR : Fin (pi0Obj (restrictObj N (splitColorCastR (pi0Obj_tensor M N) P))) → Bool),
    let PL := splitColorCastL (pi0Obj_tensor M N) P
    let PR := splitColorCastR (pi0Obj_tensor M N) P
    let extP := fun i => match h : P i with | true => R (restrictPre (tensorObj M N) P i h) | false => false
    let extL := fun i => match h : PL i with | true => RL (restrictPre M PL i h) | false => false
    let extR := fun j => match h : PR j with | true => RR (restrictPre N PR j h) | false => false
    ∀ (Q : Fin (pi0Mor (restrictTensorIso M N P).hom) → Bool)
      (hQs : ∀ i, Q (srcMap (restrictTensorIso M N P).hom i) = R i)
      (hQL : splitColorCastL (pi0Obj_tensor _ _) (fun j => Q (tgtMap (restrictTensorIso M N P).hom j)) = RL)
      (hQR : splitColorCastR (pi0Obj_tensor _ _) (fun j => Q (tgtMap (restrictTensorIso M N P).hom j)) = RR),
    ∃ (hL : splitColorCastL (pi0Obj_tensor M N) extP = extL)
      (hR : splitColorCastR (pi0Obj_tensor M N) extP = extR),
    comp (tensorHom
        (homCast (C := toSmallCat) rfl (congrArg (restrictObj M) hL.symm) (restrictCompIso M PL RL).hom)
        (homCast (C := toSmallCat) rfl (congrArg (restrictObj N) hR.symm) (restrictCompIso N PR RR).hom))
      (comp (tensorHom
          (homCast (C := toSmallCat) rfl (congrArg (restrictObj (restrictObj M PL)) hQL) (id _))
          (homCast (C := toSmallCat) rfl (congrArg (restrictObj (restrictObj N PR)) hQR) (id _)))
        (comp (restrictTensorIso (restrictObj M PL) (restrictObj N PR) (fun j => Q (tgtMap (restrictTensorIso M N P).hom j))).hom
          (homCast (C := toSmallCat) (congrArg (restrictObj (restrictObj (tensorObj M N) P)) (funext hQs)) rfl
            (restrictMor (restrictTensorIso M N P).hom Q)))) =
      comp (restrictTensorIso M N extP).hom (restrictCompIso (tensorObj M N) P R).hom
  -- Connected-component bijections on SMC structural isomorphisms
  pi0Mor_assoc : ∀ X Y Z, pi0Mor (assocIso X Y Z).hom = pi0Obj (tensorObj (tensorObj X Y) Z)
  srcMap_assoc : ∀ X Y Z i, (srcMap (assocIso X Y Z).hom i).1 = i.1
  pi0Mor_leftUnitor : ∀ X, pi0Mor (leftUnitor X).hom = pi0Obj (tensorObj unitObj X)
  srcMap_leftUnitor : ∀ X i, (srcMap (leftUnitor X).hom i).1 = i.1
  pi0Mor_rightUnitor : ∀ X, pi0Mor (rightUnitor X).hom = pi0Obj (tensorObj X unitObj)
  srcMap_rightUnitor : ∀ X i, (srcMap (rightUnitor X).hom i).1 = i.1
  pi0Mor_braiding : ∀ X Y, pi0Mor (braiding X Y).hom = pi0Obj (tensorObj X Y)
  srcMap_braiding : ∀ X Y i, (srcMap (braiding X Y).hom i).1 = i.1
  -- Coherence of `restrictTensorIso` with SMC structural isomorphisms
  restrict_assoc : ∀ (X Y Z : Obj) (P : Fin (pi0Obj (tensorObj (tensorObj X Y) Z)) → Bool)
    (Q : Fin (pi0Mor (assocIso X Y Z).hom) → Bool)
    (hP : ∀ i, Q (srcMap (assocIso X Y Z).hom i) = P i),
    let PXY := splitColorCastL (pi0Obj_tensor (tensorObj X Y) Z) P
    let PX := splitColorCastL (pi0Obj_tensor X Y) PXY
    let PY := splitColorCastR (pi0Obj_tensor X Y) PXY
    let PZ := splitColorCastR (pi0Obj_tensor (tensorObj X Y) Z) P
    let P' := fun j => Q (tgtMap (assocIso X Y Z).hom j)
    let PX' := splitColorCastL (pi0Obj_tensor X (tensorObj Y Z)) P'
    let PYZ' := splitColorCastR (pi0Obj_tensor X (tensorObj Y Z)) P'
    let PY' := splitColorCastL (pi0Obj_tensor Y Z) PYZ'
    let PZ' := splitColorCastR (pi0Obj_tensor Y Z) PYZ'
    ∃ (hX : PX = PX') (hY : PY = PY') (hZ : PZ = PZ'),
      comp (tensorHom (id (restrictObj X PX')) (restrictTensorIso Y Z PYZ').hom)
        (comp (restrictTensorIso X (tensorObj Y Z) P').hom
          (homCast (C := toSmallCat) (congrArg (restrictObj (tensorObj (tensorObj X Y) Z)) (funext hP)) rfl
            (restrictMor (assocIso X Y Z).hom Q))) =
      comp (assocIso (restrictObj X PX') (restrictObj Y PY') (restrictObj Z PZ')).hom
        (comp (tensorHom
            (tensorHom (homCast (C := toSmallCat) rfl (congrArg (restrictObj X) hX) (id (restrictObj X PX)))
              (homCast (C := toSmallCat) rfl (congrArg (restrictObj Y) hY) (id (restrictObj Y PY))))
            (homCast (C := toSmallCat) rfl (congrArg (restrictObj Z) hZ) (id (restrictObj Z PZ))))
          (comp (tensorHom (restrictTensorIso X Y PXY).hom (id (restrictObj Z PZ)))
            (restrictTensorIso (tensorObj X Y) Z P).hom))
  restrict_leftUnitor : ∀ (X : Obj) (P : Fin (pi0Obj (tensorObj unitObj X)) → Bool)
    (Q : Fin (pi0Mor (leftUnitor X).hom) → Bool)
    (hP : ∀ i, Q (srcMap (leftUnitor X).hom i) = P i),
    let P0 := splitColorCastL (pi0Obj_tensor unitObj X) P
    let PX := splitColorCastR (pi0Obj_tensor unitObj X) P
    let PX' := fun j => Q (tgtMap (leftUnitor X).hom j)
    ∃ (hX : PX = PX'),
      homCast (C := toSmallCat) (congrArg (restrictObj (tensorObj unitObj X)) (funext hP)) rfl
        (restrictMor (leftUnitor X).hom Q) =
      comp (homCast (C := toSmallCat) rfl (congrArg (restrictObj X) hX) (id (restrictObj X PX)))
        (comp (leftUnitor (restrictObj X PX)).hom
          (comp (tensorHom (restrictUnitIso P0).hom (id (restrictObj X PX)))
            (restrictTensorIso unitObj X P).hom))
  restrict_rightUnitor : ∀ (X : Obj) (P : Fin (pi0Obj (tensorObj X unitObj)) → Bool)
    (Q : Fin (pi0Mor (rightUnitor X).hom) → Bool)
    (hP : ∀ i, Q (srcMap (rightUnitor X).hom i) = P i),
    let PX := splitColorCastL (pi0Obj_tensor X unitObj) P
    let P0 := splitColorCastR (pi0Obj_tensor X unitObj) P
    let PX' := fun j => Q (tgtMap (rightUnitor X).hom j)
    ∃ (hX : PX = PX'),
      homCast (C := toSmallCat) (congrArg (restrictObj (tensorObj X unitObj)) (funext hP)) rfl
        (restrictMor (rightUnitor X).hom Q) =
      comp (homCast (C := toSmallCat) rfl (congrArg (restrictObj X) hX) (id (restrictObj X PX)))
        (comp (rightUnitor (restrictObj X PX)).hom
          (comp (tensorHom (id (restrictObj X PX)) (restrictUnitIso P0).hom)
            (restrictTensorIso X unitObj P).hom))
  restrict_braiding : ∀ (X Y : Obj) (P : Fin (pi0Obj (tensorObj X Y)) → Bool)
    (Q : Fin (pi0Mor (braiding X Y).hom) → Bool)
    (hP : ∀ i, Q (srcMap (braiding X Y).hom i) = P i),
    let PX := splitColorCastL (pi0Obj_tensor X Y) P
    let PY := splitColorCastR (pi0Obj_tensor X Y) P
    let P' := fun j => Q (tgtMap (braiding X Y).hom j)
    let PY' := splitColorCastL (pi0Obj_tensor Y X) P'
    let PX' := splitColorCastR (pi0Obj_tensor Y X) P'
    ∃ (hX : PX = PX') (hY : PY = PY'),
      comp (restrictTensorIso Y X P').hom
        (homCast (C := toSmallCat) (congrArg (restrictObj (tensorObj X Y)) (funext hP)) rfl
          (restrictMor (braiding X Y).hom Q)) =
      comp (braiding (restrictObj X PX') (restrictObj Y PY')).hom
        (comp (tensorHom
            (homCast (C := toSmallCat) rfl (congrArg (restrictObj X) hX) (id (restrictObj X PX)))
            (homCast (C := toSmallCat) rfl (congrArg (restrictObj Y) hY) (id (restrictObj Y PY))))
          (restrictTensorIso X Y P).hom)

/-! ### 4. Strong Symmetric Monoidal Functors (`TQFT(B, C)`) and Rig-Category Structure -/

/-- A strong symmetric monoidal functor `F : B → C` (an object of `TQFT(B, C)`). -/
structure SymMonFun (B C : SymMonCat) where
  obj : B.Obj → C.Obj
  map : ∀ {M N}, B.Hom M N → C.Hom (obj M) (obj N)
  map_id : ∀ M, map (B.id M) = C.id (obj M)
  map_comp : ∀ {M N P} (g : B.Hom N P) (f : B.Hom M N),
    map (B.comp g f) = C.comp (map g) (map f)
  unitIso : CatIso C.toSmallCat C.unitObj (obj B.unitObj)
  tensorIso : ∀ M N, CatIso C.toSmallCat (C.tensorObj (obj M) (obj N)) (obj (B.tensorObj M N))
  tensorIso_nat : ∀ {M₁ N₁ M₂ N₂} (f : B.Hom M₁ N₁) (g : B.Hom M₂ N₂),
    C.comp (map (B.tensorHom f g)) (tensorIso M₁ M₂).hom =
      C.comp (tensorIso N₁ N₂).hom (C.tensorHom (map f) (map g))
  map_assoc : ∀ X Y Z,
    C.comp (map (B.assocIso X Y Z).hom)
        (C.comp (tensorIso (B.tensorObj X Y) Z).hom
          (C.tensorHom (tensorIso X Y).hom (C.id (obj Z)))) =
      C.comp (tensorIso X (B.tensorObj Y Z)).hom
        (C.comp (C.tensorHom (C.id (obj X)) (tensorIso Y Z).hom)
          (C.assocIso (obj X) (obj Y) (obj Z)).hom)
  map_leftUnitor : ∀ X,
    C.comp (map (B.leftUnitor X).hom)
        (C.comp (tensorIso B.unitObj X).hom (C.tensorHom unitIso.hom (C.id (obj X)))) =
      (C.leftUnitor (obj X)).hom
  map_rightUnitor : ∀ X,
    C.comp (map (B.rightUnitor X).hom)
        (C.comp (tensorIso X B.unitObj).hom (C.tensorHom (C.id (obj X)) unitIso.hom)) =
      (C.rightUnitor (obj X)).hom
  map_braiding : ∀ X Y,
    C.comp (map (B.braiding X Y).hom) (tensorIso X Y).hom =
      C.comp (tensorIso Y X).hom (C.braiding (obj X) (obj Y)).hom

/-- A monoidal natural transformation between strong symmetric monoidal functors. -/
structure SymMonNat {B C : SymMonCat} (F G : SymMonFun B C) where
  app : ∀ M, C.Hom (F.obj M) (G.obj M)
  naturality : ∀ {M N} (W : B.Hom M N), C.comp (G.map W) (app M) = C.comp (app N) (F.map W)
  app_unit : C.comp (app B.unitObj) F.unitIso.hom = G.unitIso.hom
  app_tensor : ∀ M N,
    C.comp (app (B.tensorObj M N)) (F.tensorIso M N).hom =
      C.comp (G.tensorIso M N).hom (C.tensorHom (app M) (app N))

/-- A monoidal natural isomorphism between strong symmetric monoidal functors. -/
structure SymMonIso {B C : SymMonCat} (F G : SymMonFun B C) where
  hom : SymMonNat F G
  inv : SymMonNat G F
  hom_inv : ∀ M, C.comp (inv.app M) (hom.app M) = C.id (F.obj M)
  inv_hom : ∀ M, C.comp (hom.app M) (inv.app M) = C.id (G.obj M)

/-- Pointwise tensor product of two strong symmetric monoidal functors `F ⊗ G`. -/
def pointwiseTensorObj {B C : SymMonCat} (F G : SymMonFun B C) (M : B.Obj) : C.Obj :=
  C.tensorObj (F.obj M) (G.obj M)

/-- Specification of a rig-category structure on `TQFT(B, C) = Fun^⊗(B, C)` satisfying
all requirements of MO 298419:
- Additive symmetric monoidal structure `(⊕, 0_TQFT)` realizing the connected-component
  direct-sum formula `(F ⊕ G)(M) ≅ ⨁_{χ : π_0(M) → Bool} F(M|_{¬χ}) ⊗ G(M|_χ)`;
- Multiplicative symmetric monoidal structure `(⊗, 1_TQFT)` realizing pointwise tensor product;
- Distributivity and absorber isomorphisms;
- Evaluation `ev_M` is a rig homomorphism for connected `M` (`π_0(M) = 1`), and symmetric
  monoidal with respect to `⊗` for all `M`. -/
structure RigStructOnTQFT (B : CompDecompSMC) (C : SemiAddSymMonCat) where
  zeroTQFT : SymMonFun B.toSymMonCat C.toSymMonCat
  addTQFT : SymMonFun B.toSymMonCat C.toSymMonCat →
    SymMonFun B.toSymMonCat C.toSymMonCat → SymMonFun B.toSymMonCat C.toSymMonCat
  addTQFT_map : ∀ {F₁ G₁ F₂ G₂},
    SymMonNat F₁ G₁ → SymMonNat F₂ G₂ → SymMonNat (addTQFT F₁ F₂) (addTQFT G₁ G₂)
  oneTQFT : SymMonFun B.toSymMonCat C.toSymMonCat
  mulTQFT : SymMonFun B.toSymMonCat C.toSymMonCat →
    SymMonFun B.toSymMonCat C.toSymMonCat → SymMonFun B.toSymMonCat C.toSymMonCat
  mulTQFT_map : ∀ {F₁ G₁ F₂ G₂},
    SymMonNat F₁ G₁ → SymMonNat F₂ G₂ → SymMonNat (mulTQFT F₁ F₂) (mulTQFT G₁ G₂)
  -- Explicit formula for `addTQFT` on objects via connected-component partitions
  addTQFT_obj_iso : ∀ (F G : SymMonFun B.toSymMonCat C.toSymMonCat) (M : B.Obj),
    CatIso C.toSmallCat ((addTQFT F G).obj M)
      (C.biproduct (2 ^ B.pi0Obj M) (fun k =>
        let χ := natToColor (B.pi0Obj M) k.1
        C.tensorObj (F.obj (B.restrictObj M (fun i => !(χ i))))
          (G.obj (B.restrictObj M χ))))
  -- Explicit pointwise formula for `mulTQFT` and `oneTQFT`
  mulTQFT_obj_iso : ∀ (F G : SymMonFun B.toSymMonCat C.toSymMonCat) (M : B.Obj),
    CatIso C.toSmallCat ((mulTQFT F G).obj M) (pointwiseTensorObj F G M)
  oneTQFT_obj_iso : ∀ (M : B.Obj),
    CatIso C.toSmallCat (oneTQFT.obj M) C.unitObj
  -- Additive symmetric monoidal laws
  add_assoc : ∀ F G H, SymMonIso (addTQFT (addTQFT F G) H) (addTQFT F (addTQFT G H))
  add_left_unit : ∀ F, SymMonIso (addTQFT zeroTQFT F) F
  add_right_unit : ∀ F, SymMonIso (addTQFT F zeroTQFT) F
  add_comm : ∀ F G, SymMonIso (addTQFT F G) (addTQFT G F)
  -- Multiplicative symmetric monoidal laws
  mul_assoc : ∀ F G H, SymMonIso (mulTQFT (mulTQFT F G) H) (mulTQFT F (mulTQFT G H))
  mul_left_unit : ∀ F, SymMonIso (mulTQFT oneTQFT F) F
  mul_right_unit : ∀ F, SymMonIso (mulTQFT F oneTQFT) F
  mul_comm : ∀ F G, SymMonIso (mulTQFT F G) (mulTQFT G F)
  -- Distributivity and absorbers
  distrib_left : ∀ F G H,
    SymMonIso (mulTQFT F (addTQFT G H)) (addTQFT (mulTQFT F G) (mulTQFT F H))
  distrib_right : ∀ F G H,
    SymMonIso (mulTQFT (addTQFT F G) H) (addTQFT (mulTQFT F H) (mulTQFT G H))
  absorb_left : ∀ F, SymMonIso (mulTQFT zeroTQFT F) zeroTQFT
  absorb_right : ∀ F, SymMonIso (mulTQFT F zeroTQFT) zeroTQFT
  -- Evaluation `ev_M` is a rig homomorphism for connected `M` (`π_0(M) = 1`)
  ev_connected_zero : ∀ M, B.pi0Obj M = 1 →
    CatIso C.toSmallCat (zeroTQFT.obj M) C.zeroObj
  ev_connected_add : ∀ M, B.pi0Obj M = 1 →
    ∀ F G, CatIso C.toSmallCat ((addTQFT F G).obj M) (C.dirSum (F.obj M) (G.obj M))
  ev_connected_add_nat : ∀ M (hM : B.pi0Obj M = 1) {F₁ G₁ F₂ G₂}
    (α : SymMonNat F₁ G₁) (β : SymMonNat F₂ G₂),
    C.comp (ev_connected_add M hM G₁ G₂).hom ((addTQFT_map α β).app M) =
      C.comp
        (C.addHom
          (C.comp (C.inj (twoVec (G₁.obj M) (G₂.obj M)) ⟨0, by omega⟩)
            (C.comp (α.app M) (C.proj (twoVec (F₁.obj M) (F₂.obj M)) ⟨0, by omega⟩)))
          (C.comp (C.inj (twoVec (G₁.obj M) (G₂.obj M)) ⟨1, by omega⟩)
            (C.comp (β.app M) (C.proj (twoVec (F₁.obj M) (F₂.obj M)) ⟨1, by omega⟩))))
        (ev_connected_add M hM F₁ F₂).hom
  -- Evaluation `ev_M` is symmetric monoidal w.r.t. `⊗` for general `M`
  ev_mul_nat : ∀ M {F₁ G₁ F₂ G₂} (α : SymMonNat F₁ G₁) (β : SymMonNat F₂ G₂),
    C.comp (mulTQFT_obj_iso G₁ G₂ M).hom ((mulTQFT_map α β).app M) =
      C.comp (C.tensorHom (α.app M) (β.app M)) (mulTQFT_obj_iso F₁ F₂ M).hom

/-! ### 5. Main Theorem -/

/-- Main theorem for MO 298419:
1. For every component-decomposable symmetric monoidal category `B` (abstracting `Bord_d`)
   and every semiadditive symmetric monoidal (rig) category `C`, the category
   `TQFT(B, C) = Fun^⊗(B, C)` admits a rig-category structure `(⊕, 0_TQFT, ⊗, 1_TQFT)`
   satisfying the connected-component direct-sum formula, pointwise tensor product,
   distributivity, absorbers, and evaluation compatibility (`ev_M` is a rig homomorphism
   for connected `M` and symmetric monoidal w.r.t. `⊗` for general `M`).
2. Non-vacuity and necessity of connectedness: there exist `B₀` and `C₀` such that for
   every rig structure `R` on `TQFT(B₀, C₀)`, `ev_∅(R.zeroTQFT)` is not isomorphic to `0_{C₀}`. -/
theorem main :
    (∀ (B : CompDecompSMC) (C : SemiAddSymMonCat), Nonempty (RigStructOnTQFT B C)) ∧
    (∃ (B₀ : CompDecompSMC) (C₀ : SemiAddSymMonCat),
      ∀ (R : RigStructOnTQFT B₀ C₀), CatIso C₀.toSmallCat (R.zeroTQFT.obj B₀.unitObj) C₀.zeroObj → False) := by
  sorry

end OMA.S_mo_298419
