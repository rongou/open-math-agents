import Mathlib.Logic.Basic

/-!
# Generalization of Monoidal Categories to n-ary Tensor Products and Their Braidings (mo-348286)

Formalizes the vertical categorification of n-ary semigroups (for n ≥ 2) and their braidings:
1. Biased n-ary semigroupal categories (`NArySemigroupalCat C n hn`): an n-ary tensor functor
   `C^n → C` with `n - 1` natural associator isomorphisms satisfying the generalized
   `(n + 3)`-gon coherence axiom, recovering ordinary semigroupal categories (with the
   Mac Lane pentagon) at `n = 2`.
2. Unbiased operadic n-ary semigroupal categories (`UnbiasedNAryCat C n hn`): pseudo-algebras
   for the free n-ary semigroup operad (partial compositions `compIso` and `unitIso` with
   left/right unit and nested/parallel associativity coherence), together with:
   - canonical extraction of a biased `NArySemigroupalCat C n hn`, and
   - the Coherence / Strictification Theorem: every `UnbiasedNAryCat C n hn` is strongly
     equivalent to a strict one.
3. Braided n-ary semigroupal categories (`BraidedNAryCat C n hn`): `n - 1` adjacent-swap
   natural isomorphisms satisfying the Artin braid relations (far commutativity and
   Yang–Baxter) and both generalized n-ary hexagon axioms, recovering ordinary braided
   semigroupal categories at `n = 2` and admitting explicit genuinely non-symmetric
   braided examples for every `n ≥ 2`.
-/

namespace OMA.S_mo_348286

/-! ## 1. Categories, Isomorphisms, and Equivalences -/

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure SmallCat.Iso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp inv hom = C.id X
  inv_hom : C.comp hom inv = C.id Y

def SmallCat.isoRefl (C : SmallCat) (X : C.Obj) : C.Iso X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.comp_id (C.id X)
  inv_hom := C.comp_id (C.id X)

def SmallCat.isoTrans {C : SmallCat} {X Y Z : C.Obj}
    (e₁ : C.Iso X Y) (e₂ : C.Iso Y Z) : C.Iso X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.inv, e₂.hom_inv, C.id_comp, e₁.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.hom, e₁.inv_hom, C.id_comp, e₂.inv_hom]

def SmallCat.eqToHom (C : SmallCat) {X Y : C.Obj} (h : X = Y) : C.Hom X Y :=
  h ▸ C.id X

def SmallCat.eqToIso (C : SmallCat) {X Y : C.Obj} (h : X = Y) : C.Iso X Y where
  hom := C.eqToHom h
  inv := C.eqToHom h.symm
  hom_inv := by cases h; exact C.id_comp (C.id X)
  inv_hom := by cases h; exact C.id_comp (C.id X)

structure CatEquiv (C D : SmallCat) where
  toObj : C.Obj → D.Obj
  toMap : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (toObj X) (toObj Y)
  to_id : ∀ X : C.Obj, toMap (C.id X) = D.id (toObj X)
  to_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    toMap (C.comp g f) = D.comp (toMap g) (toMap f)
  invObj : D.Obj → C.Obj
  invMap : ∀ {X Y : D.Obj}, D.Hom X Y → C.Hom (invObj X) (invObj Y)
  inv_id : ∀ X : D.Obj, invMap (D.id X) = C.id (invObj X)
  inv_comp : ∀ {X Y Z : D.Obj} (g : D.Hom Y Z) (f : D.Hom X Y),
    invMap (D.comp g f) = C.comp (invMap g) (invMap f)
  unitIso : ∀ X : C.Obj, C.Iso X (invObj (toObj X))
  unit_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (unitIso Y).hom f = C.comp (invMap (toMap f)) (unitIso X).hom
  counitIso : ∀ Y : D.Obj, D.Iso (toObj (invObj Y)) Y
  counit_nat : ∀ {X Y : D.Obj} (f : D.Hom X Y),
    D.comp (counitIso Y).hom (toMap (invMap f)) = D.comp f (counitIso X).hom

/-! ## 2. Ordinary (n = 2) Semigroupal and Braided Semigroupal Categories -/

structure SemigroupalCat (C : SmallCat) where
  tensor : C.Obj → C.Obj → C.Obj
  tensorMap : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj},
    C.Hom X₁ Y₁ → C.Hom X₂ Y₂ → C.Hom (tensor X₁ X₂) (tensor Y₁ Y₂)
  tensor_id : ∀ X Y : C.Obj, tensorMap (C.id X) (C.id Y) = C.id (tensor X Y)
  tensor_comp : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (g₁ : C.Hom Y₁ Z₁) (g₂ : C.Hom Y₂ Z₂) (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂),
    tensorMap (C.comp g₁ f₁) (C.comp g₂ f₂) =
      C.comp (tensorMap g₁ g₂) (tensorMap f₁ f₂)
  assoc : ∀ X Y Z : C.Obj, C.Iso (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  assoc_nat : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂) (f₃ : C.Hom X₃ Y₃),
    C.comp (assoc Y₁ Y₂ Y₃).hom (tensorMap (tensorMap f₁ f₂) f₃) =
      C.comp (tensorMap f₁ (tensorMap f₂ f₃)) (assoc X₁ X₂ X₃).hom
  pentagon : ∀ W X Y Z : C.Obj,
    C.comp (assoc W X (tensor Y Z)).hom (assoc (tensor W X) Y Z).hom =
      C.comp (tensorMap (C.id W) (assoc X Y Z).hom)
        (C.comp (assoc W (tensor X Y) Z).hom
          (tensorMap (assoc W X Y).hom (C.id Z)))

structure BraidedSemigroupalCat (C : SmallCat) extends SemigroupalCat C where
  braid : ∀ X Y : C.Obj, C.Iso (tensor X Y) (tensor Y X)
  braid_nat : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj} (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂),
    C.comp (braid Y₁ Y₂).hom (tensorMap f₁ f₂) =
      C.comp (tensorMap f₂ f₁) (braid X₁ X₂).hom
  hexagon_right : ∀ X Y Z : C.Obj,
    (braid X (tensor Y Z)).hom =
      C.comp (assoc Y Z X).inv
        (C.comp (tensorMap (C.id Y) (braid X Z).hom)
          (C.comp (assoc Y X Z).hom
            (C.comp (tensorMap (braid X Y).hom (C.id Z)) (assoc X Y Z).inv)))
  hexagon_left : ∀ X Y Z : C.Obj,
    (braid (tensor Y Z) X).hom =
      C.comp (assoc X Y Z).hom
        (C.comp (tensorMap (braid Y X).hom (C.id Z))
          (C.comp (assoc Y X Z).inv
            (C.comp (tensorMap (C.id Y) (braid Z X).hom) (assoc Y Z X).hom)))

/-! ## 3. Tuple Combinators for n-ary Operations -/

def arity (n k : Nat) : Nat := k * (n - 1) + 1

def subBlock {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) : Fin (arity n k₂) → α :=
  fun j => x ⟨i.val + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    unfold arity at hi hj ⊢
    rw [Nat.add_mul]
    omega⟩

def spliceAt {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) (v : α) : Fin (arity n k₁) → α :=
  fun j =>
    if hj : j.val < i.val then
      x ⟨j.val, by
        have hi := i.isLt
        unfold arity at hi ⊢
        rw [Nat.add_mul]
        omega⟩
    else if hjeq : j.val = i.val then
      v
    else
      x ⟨j.val + k₂ * (n - 1), by
        have hjlt := j.isLt
        unfold arity at hjlt ⊢
        rw [Nat.add_mul]
        omega⟩

def spliceAtMap {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w) :
    ∀ j : Fin (arity n k₁),
      C.Hom (spliceAt n k₁ k₂ i x v j) (spliceAt n k₁ k₂ i y w j) :=
  fun j => by
    unfold spliceAt
    split
    · exact f ⟨j.val, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩
    · split
      · exact g
      · exact f ⟨j.val + k₂ * (n - 1), by have hjlt := j.isLt; unfold arity at hjlt ⊢; rw [Nat.add_mul]; omega⟩

def swapAdj {α : Type} {n : Nat} (i : Fin (n - 1)) (x : Fin n → α) : Fin n → α :=
  fun j =>
    if hj1 : j.val = i.val then x ⟨i.val + 1, by omega⟩
    else if hj2 : j.val = i.val + 1 then x ⟨i.val, by omega⟩
    else x j

def swapAdjMap {C : SmallCat} {n : Nat} (i : Fin (n - 1))
    {x y : Fin n → C.Obj} (f : ∀ j : Fin n, C.Hom (x j) (y j)) :
    ∀ j : Fin n, C.Hom (swapAdj i x j) (swapAdj i y j) :=
  fun j => by
    unfold swapAdj
    split
    · exact f ⟨i.val + 1, by omega⟩
    · split
      · exact f ⟨i.val, by omega⟩
      · exact f j

def insertBlock {α : Type} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    (x : Fin (2 * n - 1) → α) (v : α) : Fin n → α :=
  fun j =>
    if hj1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if hj2 : j.val = i.val then v
    else x ⟨j.val + (n - 1), by omega⟩

def sliceBlock {α : Type} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    (x : Fin (2 * n - 1) → α) : Fin n → α :=
  fun j => x ⟨i.val + j.val, by omega⟩

def insertBlockMap {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) (g : C.Hom v w) :
    ∀ j : Fin n, C.Hom (insertBlock n hn i x v j) (insertBlock n hn i y w j) :=
  fun j => by
    unfold insertBlock
    split
    · exact f ⟨j.val, by omega⟩
    · split
      · exact g
      · exact f ⟨j.val + (n - 1), by omega⟩

/-! ## 4. Biased n-ary Semigroupal Categories -/

structure NArySemigroupalCat (C : SmallCat) (n : Nat) (hn : 2 ≤ n) where
  tensor : (Fin n → C.Obj) → C.Obj
  tensorMap : ∀ {x y : Fin n → C.Obj},
    (∀ i : Fin n, C.Hom (x i) (y i)) → C.Hom (tensor x) (tensor y)
  tensor_id : ∀ x : Fin n → C.Obj,
    tensorMap (fun i => C.id (x i)) = C.id (tensor x)
  tensor_comp : ∀ {x y z : Fin n → C.Obj}
    (g : ∀ i : Fin n, C.Hom (y i) (z i)) (f : ∀ i : Fin n, C.Hom (x i) (y i)),
    tensorMap (fun i => C.comp (g i) (f i)) = C.comp (tensorMap g) (tensorMap f)
  assoc : ∀ (i : Fin (n - 1)) (x : Fin (2 * n - 1) → C.Obj),
    C.Iso
      (tensor (insertBlock n hn ⟨i.val, by omega⟩ x (tensor (sliceBlock n hn ⟨i.val, by omega⟩ x))))
      (tensor (insertBlock n hn ⟨i.val + 1, by omega⟩ x (tensor (sliceBlock n hn ⟨i.val + 1, by omega⟩ x))))
  assoc_nat : ∀ (i : Fin (n - 1)) {x y : Fin (2 * n - 1) → C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)),
    C.comp (assoc i y).hom
      (tensorMap (insertBlockMap n hn ⟨i.val, by omega⟩ f
        (tensorMap (fun m => f ⟨i.val + m.val, by omega⟩)))) =
    C.comp
      (tensorMap (insertBlockMap n hn ⟨i.val + 1, by omega⟩ f
        (tensorMap (fun m => f ⟨i.val + 1 + m.val, by omega⟩))))
      (assoc i x).hom

/-- Stepwise shift of an inner `n`-block from slot `0` to slot `r` (`r ≤ n - 1`)
    inside an outer `n`-ary tensor product on a `(2 * n - 1)`-tuple. -/
def NArySemigroupalCat.assocChain {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (M : NArySemigroupalCat C n hn) (x : Fin (2 * n - 1) → C.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1),
      C.Iso
        (M.tensor (insertBlock n hn ⟨0, by omega⟩ x (M.tensor (sliceBlock n hn ⟨0, by omega⟩ x))))
        (M.tensor (insertBlock n hn ⟨r, by omega⟩ x (M.tensor (sliceBlock n hn ⟨r, by omega⟩ x))))
  | 0, _ => C.isoRefl _
  | r + 1, hr =>
      C.isoTrans (M.assocChain x r (by omega)) (M.assoc ⟨r, by omega⟩ x)

/-- Generalized `(n + 3)`-gon coherence axiom (the Mac Lane pentagon at `n = 2`)
    for a biased `n`-ary semigroupal category. -/
def NArySemigroupalCat.Coherent {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (M : NArySemigroupalCat C n hn) : Prop :=
  ∀ (x : Fin (3 * n - 2) → C.Obj),
    let t0 : C.Obj := M.tensor (fun j => x ⟨j.val, by omega⟩)
    let tMid : C.Obj := M.tensor (fun j => x ⟨n + j.val, by omega⟩)
    let outerTop : Fin (2 * n - 1) → C.Obj := fun j =>
      if hj : j.val = 0 then t0 else x ⟨j.val + (n - 1), by omega⟩
    let innerTop : Fin (2 * n - 1) → C.Obj := fun j =>
      if hj1 : j.val < n then x ⟨j.val, by omega⟩
      else if hj2 : j.val = n then tMid
      else x ⟨j.val + (n - 1), by omega⟩
    let left2 : Fin (2 * n - 1) → C.Obj := fun j => x ⟨j.val, by omega⟩
    let right2 : Fin (2 * n - 1) → C.Obj := fun j => x ⟨1 + j.val, by omega⟩
    let midOuter : Fin (2 * n - 1) → C.Obj := fun j =>
      if hj0 : j.val = 0 then x ⟨0, by omega⟩
      else if hj1 : j.val = 1 then M.tensor (sliceBlock n hn ⟨1, by omega⟩ left2)
      else x ⟨j.val + (n - 1), by omega⟩
    let hStart :
        insertBlock n hn ⟨0, by omega⟩ outerTop (M.tensor (sliceBlock n hn ⟨0, by omega⟩ outerTop)) =
        insertBlock n hn ⟨0, by omega⟩ outerTop
          (M.tensor (insertBlock n hn ⟨0, by omega⟩ left2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ left2)))) := by
      funext j; dsimp only [insertBlock]
      by_cases hj0 : j.val = 0
      · rw [dif_neg (by omega), dif_pos hj0, dif_neg (by omega), dif_pos hj0]
        congr 1; funext m; dsimp only [insertBlock, sliceBlock, outerTop, left2, t0]
        by_cases hm0 : m.val = 0
        · rw [dif_pos (by omega), dif_neg (by omega), dif_pos hm0]
          congr 1; funext t; dsimp only [sliceBlock, left2]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg (by omega), dif_neg hm0]
          congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg (by omega), dif_neg hj0, dif_neg (by omega), dif_neg hj0]
    let hTopMid :
        insertBlock n hn ⟨1, by omega⟩ outerTop (M.tensor (sliceBlock n hn ⟨1, by omega⟩ outerTop)) =
        insertBlock n hn ⟨0, by omega⟩ innerTop (M.tensor (sliceBlock n hn ⟨0, by omega⟩ innerTop)) := by
      funext j; dsimp only [insertBlock, sliceBlock, outerTop, innerTop, t0, tMid]
      by_cases hj0 : j.val = 0
      · rw [dif_pos (by omega), dif_pos hj0, dif_neg (by omega), dif_pos hj0]
        congr 1; funext m; dsimp only [sliceBlock, innerTop]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      · by_cases hj1 : j.val = 1
        · rw [dif_neg (by omega), dif_pos hj1, dif_neg (by omega), dif_neg hj0,
              dif_neg (by omega), dif_pos (by omega)]
          congr 1; funext m; dsimp only [sliceBlock, outerTop]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg hj1, dif_neg (by omega),
              dif_neg (by omega), dif_neg hj0, dif_neg (by omega), dif_neg (by omega)]
    let hBot1 :
        insertBlock n hn ⟨0, by omega⟩ outerTop
          (M.tensor (insertBlock n hn ⟨1, by omega⟩ left2 (M.tensor (sliceBlock n hn ⟨1, by omega⟩ left2)))) =
        insertBlock n hn ⟨0, by omega⟩ midOuter (M.tensor (sliceBlock n hn ⟨0, by omega⟩ midOuter)) := by
      funext j; dsimp only [insertBlock, sliceBlock, outerTop, midOuter, left2]
      by_cases hj0 : j.val = 0
      · rw [dif_neg (by omega), dif_pos hj0, dif_neg (by omega), dif_pos hj0]
        congr 1; funext m; dsimp only [insertBlock, sliceBlock, outerTop, midOuter, left2]
        by_cases hm0 : m.val = 0
        · rw [dif_pos (by omega), dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
        · by_cases hm1 : m.val = 1
          · rw [dif_neg (by omega), dif_pos hm1, dif_neg (by omega), dif_pos (by omega)]
          · rw [dif_neg (by omega), dif_neg hm1, dif_neg (by omega), dif_neg (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg (by omega), dif_neg hj0, dif_neg (by omega), dif_neg (by omega),
            dif_neg hj0, dif_neg (by omega), dif_neg (by omega)]
    let hBot2 :
        insertBlock n hn ⟨1, by omega⟩ midOuter (M.tensor (sliceBlock n hn ⟨1, by omega⟩ midOuter)) =
        insertBlock n hn ⟨1, by omega⟩ midOuter
          (M.tensor (insertBlock n hn ⟨0, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨0, by omega⟩ right2)))) := by
      funext j; dsimp only [insertBlock]
      by_cases hj0 : j.val = 0
      · rw [dif_pos (by omega), dif_pos (by omega)]
      · by_cases hj1 : j.val = 1
        · rw [dif_neg (by omega), dif_pos hj1, dif_neg (by omega), dif_pos hj1]
          congr 1; funext m; dsimp only [insertBlock, sliceBlock, midOuter, right2, left2]
          by_cases hm0 : m.val = 0
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos hm0]
            congr 1; funext t; dsimp only [sliceBlock, left2, right2]; congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg hm0]
            congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg hj1, dif_neg (by omega), dif_neg hj1]
    let hEnd :
        insertBlock n hn ⟨1, by omega⟩ midOuter
          (M.tensor (insertBlock n hn ⟨n - 1, by omega⟩ right2 (M.tensor (sliceBlock n hn ⟨n - 1, by omega⟩ right2)))) =
        insertBlock n hn ⟨1, by omega⟩ innerTop (M.tensor (sliceBlock n hn ⟨1, by omega⟩ innerTop)) := by
      funext j; dsimp only [insertBlock, sliceBlock, midOuter, innerTop, right2, tMid]
      by_cases hj0 : j.val = 0
      · rw [dif_pos (by omega), dif_pos hj0, dif_pos (by omega), dif_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · by_cases hj1 : j.val = 1
        · rw [dif_neg (by omega), dif_pos hj1, dif_neg (by omega), dif_pos hj1]
          congr 1; funext m; dsimp only [insertBlock, sliceBlock, midOuter, innerTop, right2, tMid]
          by_cases hmlt : m.val < n - 1
          · rw [dif_pos hmlt, dif_pos (by omega)]
          · rw [dif_neg hmlt, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            congr 1; funext t; dsimp only [sliceBlock, right2]; congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by omega), dif_neg hj1, dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg hj1, dif_neg (by omega), dif_neg (by omega)]
    C.comp (M.assoc ⟨0, by omega⟩ innerTop).hom
      (C.comp (C.eqToHom (congrArg M.tensor hTopMid))
        (M.assoc ⟨0, by omega⟩ outerTop).hom) =
    C.comp (C.eqToHom (congrArg M.tensor hEnd))
      (C.comp
        (M.tensorMap (insertBlockMap n hn ⟨1, by omega⟩ (fun _ => C.id _)
          (M.assocChain right2 (n - 1) (Nat.le_refl _)).hom))
        (C.comp (C.eqToHom (congrArg M.tensor hBot2))
          (C.comp (M.assoc ⟨0, by omega⟩ midOuter).hom
            (C.comp (C.eqToHom (congrArg M.tensor hBot1))
              (C.comp
                (M.tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun _ => C.id _)
                  (M.assoc ⟨0, by omega⟩ left2).hom))
                (C.eqToHom (congrArg M.tensor hStart)))))))

/-! ## 5. Unbiased Operadic n-ary Semigroupal Categories and Strictification -/

structure UnbiasedNAryCat (C : SmallCat) (n : Nat) (hn : 2 ≤ n) where
  prod : ∀ (k : Nat), (Fin (arity n k) → C.Obj) → C.Obj
  prodMap : ∀ (k : Nat) {x y : Fin (arity n k) → C.Obj},
    (∀ i : Fin (arity n k), C.Hom (x i) (y i)) → C.Hom (prod k x) (prod k y)
  prod_id : ∀ (k : Nat) (x : Fin (arity n k) → C.Obj),
    prodMap k (fun i => C.id (x i)) = C.id (prod k x)
  prod_comp : ∀ (k : Nat) {x y z : Fin (arity n k) → C.Obj}
    (g : ∀ i, C.Hom (y i) (z i)) (f : ∀ i, C.Hom (x i) (y i)),
    prodMap k (fun i => C.comp (g i) (f i)) = C.comp (prodMap k g) (prodMap k f)
  unitIso : ∀ X : C.Obj, C.Iso (prod 0 (fun _ => X)) X
  unit_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (unitIso Y).hom (prodMap 0 (fun _ => f)) = C.comp f (unitIso X).hom
  compIso : ∀ (k₁ k₂ : Nat) (i : Fin (arity n k₁)) (x : Fin (arity n (k₁ + k₂)) → C.Obj),
    C.Iso (prod k₁ (spliceAt n k₁ k₂ i x (prod k₂ (subBlock n k₁ k₂ i x)))) (prod (k₁ + k₂) x)
  comp_nat : ∀ (k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)),
    C.comp (compIso k₁ k₂ i y).hom
      (prodMap k₁ (spliceAtMap n k₁ k₂ i f
        (prodMap k₂ (fun m => f ⟨i.val + m.val, by
          have hi := i.isLt; have hm := m.isLt; unfold arity at hi hm ⊢; rw [Nat.add_mul]; omega⟩)))) =
    C.comp (prodMap (k₁ + k₂) f) (compIso k₁ k₂ i x).hom
  comp_unit_left : ∀ (k : Nat) (x : Fin (arity n (0 + k)) → C.Obj),
    (compIso 0 k ⟨0, by unfold arity; omega⟩ x).hom =
      C.comp (C.eqToHom (by
        have h : ∀ (m : Nat) (hm : m = k) (y : Fin (arity n m) → C.Obj),
            prod k (fun j => y ⟨0 + j.val, by subst hm; rw [Nat.zero_add]; exact j.isLt⟩) = prod m y := by
          intro m hm y; subst hm; congr 1; funext j; congr 1; exact Fin.ext (Nat.zero_add j.val)
        exact h (0 + k) (Nat.zero_add k) x))
        (C.comp (unitIso (prod k (subBlock n 0 k ⟨0, by unfold arity; omega⟩ x))).hom
          (C.eqToHom (congrArg (prod 0) (by
            funext j; dsimp only [spliceAt]
            have hj := j.isLt; unfold arity at hj
            rw [dif_neg (by omega), dif_pos (by omega)]))))
  comp_unit_right : ∀ (k : Nat) (i : Fin (arity n k)) (x : Fin (arity n (k + 0)) → C.Obj),
    (compIso k 0 i x).hom =
      C.comp (C.eqToHom (congrArg (prod k) (by
        funext j; dsimp only [spliceAt]
        by_cases h1 : j.val < i.val
        · rw [dif_pos h1]; congr 1
        · by_cases h2 : j.val = i.val
          · rw [dif_neg h1, dif_pos h2]; congr 1; exact Fin.ext h2.symm
          · rw [dif_neg h1, dif_neg h2]; congr 1; exact Fin.ext (by dsimp only; omega))))
        (prodMap k (spliceAtMap n k 0 i (fun j => C.id (x j))
          (C.comp (unitIso (x i)).hom
            (C.eqToHom (congrArg (prod 0) (by
              funext m; have hm := m.isLt; unfold arity at hm
              dsimp only [subBlock]; congr 1; exact Fin.ext (by dsimp only; omega)))))))
  comp_assoc_nested : ∀ (k₁ k₂ k₃ : Nat) (i : Fin (arity n k₁)) (j : Fin (arity n k₂))
    (x : Fin (arity n (k₁ + (k₂ + k₃))) → C.Obj),
    let x' : Fin (arity n ((k₁ + k₂) + k₃)) → C.Obj :=
      fun m => x ⟨m.val, by have hm : m.val < (k₁ + k₂ + k₃) * (n - 1) + 1 := m.isLt; unfold arity; rw [← Nat.add_assoc]; exact hm⟩
    let ij : Fin (arity n (k₁ + k₂)) :=
      ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; unfold arity at hi hj ⊢; rw [Nat.add_mul]; omega⟩
    let inner : Fin (arity n (k₂ + k₃)) → C.Obj := subBlock n k₁ (k₂ + k₃) i x
    let hSub : prod k₂ (subBlock n k₁ k₂ i (spliceAt n (k₁ + k₂) k₃ ij x' (prod k₃ (subBlock n (k₁ + k₂) k₃ ij x')))) =
        prod k₂ (spliceAt n k₂ k₃ j inner (prod k₃ (subBlock n k₂ k₃ j inner))) :=
      congrArg (prod k₂) (by
        funext t; dsimp only [subBlock, spliceAt, ij, x', inner]
        by_cases h1 : t.val < j.val
        · rw [dif_pos (by omega), dif_pos h1]
        · by_cases h2 : t.val = j.val
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg h1, dif_pos h2]
            congr 1; funext s; dsimp only [subBlock, ij, x', inner]; congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg h1, dif_neg h2]
            congr 1; exact Fin.ext (by dsimp only; omega))
    let hOut : prod k₁ (spliceAt n k₁ k₂ i (spliceAt n (k₁ + k₂) k₃ ij x' (prod k₃ (subBlock n (k₁ + k₂) k₃ ij x')))
          (prod k₂ (subBlock n k₁ k₂ i (spliceAt n (k₁ + k₂) k₃ ij x' (prod k₃ (subBlock n (k₁ + k₂) k₃ ij x')))))) =
        prod k₁ (spliceAt n k₁ (k₂ + k₃) i x (prod k₂ (spliceAt n k₂ k₃ j inner (prod k₃ (subBlock n k₂ k₃ j inner))))) :=
      congrArg (prod k₁) (by
        funext m; dsimp only [spliceAt, ij, x']
        by_cases h1 : m.val < i.val
        · rw [dif_pos h1, dif_pos (by omega), dif_pos h1]
        · by_cases h2 : m.val = i.val
          · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]; exact hSub
          · have hgt : ¬ (m.val + k₂ * (n - 1) < i.val + j.val) := by
              have hj := j.isLt; unfold arity at hj; omega
            have hne : ¬ (m.val + k₂ * (n - 1) = i.val + j.val) := by
              have hj := j.isLt; unfold arity at hj; omega
            rw [dif_neg h1, dif_neg h2, dif_neg hgt, dif_neg hne, dif_neg h1, dif_neg h2]
            congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_mul]; omega))
    C.comp (compIso k₁ (k₂ + k₃) i x).hom
      (C.comp (prodMap k₁ (spliceAtMap n k₁ (k₂ + k₃) i (fun m => C.id (x m)) (compIso k₂ k₃ j inner).hom))
        (C.eqToHom hOut)) =
    C.comp (C.eqToHom (by
      have h : ∀ (a b : Nat) (hab : a = b) (y : Fin (arity n b) → C.Obj),
          prod a (fun m => y ⟨m.val, by subst hab; exact m.isLt⟩) = prod b y := by
        intro a b hab y; subst hab; rfl
      exact h ((k₁ + k₂) + k₃) (k₁ + (k₂ + k₃)) (Nat.add_assoc k₁ k₂ k₃) x))
      (C.comp (compIso (k₁ + k₂) k₃ ij x').hom
        (compIso k₁ k₂ i (spliceAt n (k₁ + k₂) k₃ ij x' (prod k₃ (subBlock n (k₁ + k₂) k₃ ij x')))).hom)
  comp_assoc_parallel : ∀ (k₁ k₂ k₃ : Nat) (i j : Fin (arity n k₁)) (hij : i.val < j.val)
    (x : Fin (arity n (k₁ + k₂ + k₃)) → C.Obj),
    let j' : Fin (arity n (k₁ + k₂)) :=
      ⟨j.val + k₂ * (n - 1), by have hj := j.isLt; unfold arity at hj ⊢; rw [Nat.add_mul]; omega⟩
    let xSwapped : Fin (arity n (k₁ + k₃ + k₂)) → C.Obj :=
      fun m => x ⟨m.val, by have hm : m.val < (k₁ + k₃ + k₂) * (n - 1) + 1 := m.isLt; unfold arity; have hk : k₁ + k₃ + k₂ = k₁ + k₂ + k₃ := (by omega); rw [← hk]; exact hm⟩
    let i' : Fin (arity n (k₁ + k₃)) :=
      ⟨i.val, by have hi := i.isLt; unfold arity at hi ⊢; rw [Nat.add_mul]; omega⟩
    let hPar :
        prod k₁ (spliceAt n k₁ k₃ j (spliceAt n (k₁ + k₃) k₂ i' xSwapped (prod k₂ (subBlock n (k₁ + k₃) k₂ i' xSwapped)))
          (prod k₃ (subBlock n k₁ k₃ j (spliceAt n (k₁ + k₃) k₂ i' xSwapped (prod k₂ (subBlock n (k₁ + k₃) k₂ i' xSwapped)))))) =
        prod k₁ (spliceAt n k₁ k₂ i (spliceAt n (k₁ + k₂) k₃ j' x (prod k₃ (subBlock n (k₁ + k₂) k₃ j' x)))
          (prod k₂ (subBlock n k₁ k₂ i (spliceAt n (k₁ + k₂) k₃ j' x (prod k₃ (subBlock n (k₁ + k₂) k₃ j' x)))))) :=
      congrArg (prod k₁) (by
        funext m; dsimp only [spliceAt, i', j', xSwapped]
        by_cases h1 : m.val < i.val
        · rw [dif_pos (by omega), dif_pos h1, dif_pos h1, dif_pos (by omega)]
        · by_cases h2 : m.val = i.val
          · rw [dif_pos (by omega), dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
            congr 1; funext t; dsimp only [subBlock, spliceAt, i', j', xSwapped]
            have ht : i.val + t.val < j.val + k₂ * (n - 1) := by
              have htlt := t.isLt; unfold arity at htlt; omega
            rw [dif_pos ht]
          · by_cases h3 : m.val < j.val
            · rw [dif_pos h3, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, dif_pos (by omega)]
            · by_cases h4 : m.val = j.val
              · rw [dif_neg h3, dif_pos h4, dif_neg h1, dif_neg h2, dif_neg (by omega), dif_pos (by omega)]
                congr 1; funext t; dsimp only [subBlock, spliceAt, i', j', xSwapped]
                rw [dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
              · rw [dif_neg h3, dif_neg h4, dif_neg (by omega), dif_neg (by omega),
                    dif_neg h1, dif_neg h2, dif_neg (by omega), dif_neg (by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega))
    C.comp (compIso (k₁ + k₂) k₃ j' x).hom
      (C.comp (compIso k₁ k₂ i (spliceAt n (k₁ + k₂) k₃ j' x (prod k₃ (subBlock n (k₁ + k₂) k₃ j' x)))).hom
        (C.eqToHom hPar)) =
    C.comp (C.eqToHom (by
      have h : ∀ (a b : Nat) (hab : a = b) (y : Fin (arity n b) → C.Obj),
          prod a (fun m => y ⟨m.val, by subst hab; exact m.isLt⟩) = prod b y := by
        intro a b hab y; subst hab; rfl
      exact h (k₁ + k₃ + k₂) (k₁ + k₂ + k₃) (by omega) x))
      (C.comp (compIso (k₁ + k₃) k₂ i' xSwapped).hom
        (compIso k₁ k₃ j (spliceAt n (k₁ + k₃) k₂ i' xSwapped (prod k₂ (subBlock n (k₁ + k₃) k₂ i' xSwapped)))).hom)

def UnbiasedNAryCat.IsStrict {C : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (M : UnbiasedNAryCat C n hn) : Prop :=
  (∀ X : C.Obj, ∃ h : M.prod 0 (fun _ => X) = X, (M.unitIso X).hom = C.eqToHom h) ∧
  (∀ (k₁ k₂ : Nat) (i : Fin (arity n k₁)) (x : Fin (arity n (k₁ + k₂)) → C.Obj),
    ∃ h : M.prod k₁ (spliceAt n k₁ k₂ i x (M.prod k₂ (subBlock n k₁ k₂ i x))) = M.prod (k₁ + k₂) x,
      (M.compIso k₁ k₂ i x).hom = C.eqToHom h)

structure StrongNAryEquiv {C D : SmallCat} {n : Nat} {hn : 2 ≤ n}
    (M : UnbiasedNAryCat C n hn) (N : UnbiasedNAryCat D n hn) where
  equiv : CatEquiv C D
  prodIso : ∀ (k : Nat) (x : Fin (arity n k) → C.Obj),
    D.Iso (N.prod k (fun i => equiv.toObj (x i))) (equiv.toObj (M.prod k x))
  prodIso_nat : ∀ (k : Nat) {x y : Fin (arity n k) → C.Obj}
    (f : ∀ i : Fin (arity n k), C.Hom (x i) (y i)),
    D.comp (prodIso k y).hom (N.prodMap k (fun i => equiv.toMap (f i))) =
      D.comp (equiv.toMap (M.prodMap k f)) (prodIso k x).hom

/-! ## 6. Braided n-ary Semigroupal Categories (Question 2) -/

/-- Sequentially braid coordinate `0` rightward across `r` adjacent coordinates
    (`r ≤ n - 1`) inside `M.tensor`. -/
def slideRightChain {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (M : NArySemigroupalCat C n hn)
    (braid : ∀ (i : Fin (n - 1)) (x : Fin n → C.Obj),
      C.Iso (M.tensor x) (M.tensor (swapAdj i x)))
    (x : Fin n → C.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1),
      C.Iso (M.tensor x)
        (M.tensor (fun j =>
          if hj1 : j.val < r then x ⟨j.val + 1, by omega⟩
          else if _hj2 : j.val = r then x ⟨0, by omega⟩
          else x j))
  | 0, _ =>
      C.eqToIso (congrArg M.tensor (by
        funext j
        by_cases hj0 : j.val = 0
        · rw [dif_neg (Nat.not_lt_zero _), dif_pos hj0]
          exact congrArg x (Fin.ext hj0)
        · rw [dif_neg (Nat.not_lt_zero _), dif_neg hj0]))
  | r + 1, hr =>
      let prev := slideRightChain M braid x r (by omega)
      let mid : Fin n → C.Obj := fun j =>
        if hj1 : j.val < r then x ⟨j.val + 1, by omega⟩
        else if _hj2 : j.val = r then x ⟨0, by omega⟩
        else x j
      let step := braid ⟨r, by omega⟩ mid
      let hfin : swapAdj ⟨r, by omega⟩ mid =
          (fun j => if hj1 : j.val < r + 1 then x ⟨j.val + 1, by omega⟩
                    else if hj2 : j.val = r + 1 then x ⟨0, by omega⟩
                    else x j) := by
        funext j; dsimp only [swapAdj, mid]
        by_cases h1 : j.val = r
        · rw [dif_pos h1, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · by_cases h2 : j.val = r + 1
          · rw [dif_neg h1, dif_pos h2, dif_neg (by omega), dif_pos rfl,
                dif_neg (by omega), dif_pos h2]
          · by_cases h3 : j.val < r
            · rw [dif_neg h1, dif_neg h2, dif_pos h3, dif_pos (by omega)]
            · rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h1, dif_neg (by omega), dif_neg h2]
      C.isoTrans (C.isoTrans prev step) (C.eqToIso (congrArg M.tensor hfin))

/-- Sequentially braid coordinate `r` leftward to coordinate `0` (`r ≤ n - 1`)
    inside `M.tensor`. -/
def slideLeftChain {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (M : NArySemigroupalCat C n hn)
    (braid : ∀ (i : Fin (n - 1)) (x : Fin n → C.Obj),
      C.Iso (M.tensor x) (M.tensor (swapAdj i x)))
    (x : Fin n → C.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1),
      C.Iso
        (M.tensor (fun j =>
          if hj1 : j.val < r then x ⟨j.val + 1, by omega⟩
          else if _hj2 : j.val = r then x ⟨0, by omega⟩
          else x j))
        (M.tensor x)
  | 0, _ =>
      C.eqToIso (congrArg M.tensor (by
        funext j
        by_cases hj0 : j.val = 0
        · rw [dif_neg (Nat.not_lt_zero _), dif_pos hj0]
          exact congrArg x (Fin.ext hj0.symm)
        · rw [dif_neg (Nat.not_lt_zero _), dif_neg hj0]))
  | r + 1, hr =>
      let cur : Fin n → C.Obj := fun j =>
        if hj1 : j.val < r + 1 then x ⟨j.val + 1, by omega⟩
        else if hj2 : j.val = r + 1 then x ⟨0, by omega⟩
        else x j
      let step := braid ⟨r, by omega⟩ cur
      let hmid : swapAdj ⟨r, by omega⟩ cur =
          (fun j => if hj1 : j.val < r then x ⟨j.val + 1, by omega⟩
                    else if _hj2 : j.val = r then x ⟨0, by omega⟩
                    else x j) := by
        funext j; dsimp only [swapAdj, cur]
        by_cases h1 : j.val = r
        · rw [dif_pos h1, dif_neg (by omega), dif_pos rfl, dif_neg (by omega), dif_pos h1]
        · by_cases h2 : j.val = r + 1
          · rw [dif_neg h1, dif_pos h2, dif_pos (Nat.lt_succ_self r), dif_neg (by omega), dif_neg h1]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · by_cases h3 : j.val < r
            · rw [dif_neg h1, dif_neg h2, dif_pos (by omega), dif_pos h3]
            · rw [dif_neg h1, dif_neg h2, dif_neg (by omega), dif_neg h2, dif_neg h3, dif_neg h1]
      let rest := slideLeftChain M braid x r (by omega)
      C.isoTrans (C.isoTrans step (C.eqToIso (congrArg M.tensor hmid))) rest

def hexRhsTuple {α : Type} (n : Nat) (hn : 2 ≤ n) (x : Fin (2 * n - 1) → α) :
    Fin (2 * n - 1) → α :=
  fun j =>
    if hj1 : j.val < n then x ⟨j.val + 1, by omega⟩
    else if hj2 : j.val = n then x ⟨0, by omega⟩
    else x j

def hexMidTuple {α : Type} (n : Nat) (hn : 2 ≤ n) (x : Fin (2 * n - 1) → α) :
    Fin (2 * n - 1) → α :=
  fun j =>
    if hj1 : j.val < n - 1 then x ⟨j.val + 1, by omega⟩
    else if hj2 : j.val = n - 1 then x ⟨0, by omega⟩
    else x j

structure BraidedNAryCat (C : SmallCat) (n : Nat) (hn : 2 ≤ n) extends NArySemigroupalCat C n hn where
  coherent : toNArySemigroupalCat.Coherent
  braid : ∀ (i : Fin (n - 1)) (x : Fin n → C.Obj),
    C.Iso (tensor x) (tensor (swapAdj i x))
  braid_nat : ∀ (i : Fin (n - 1)) {x y : Fin n → C.Obj}
    (f : ∀ j : Fin n, C.Hom (x j) (y j)),
    C.comp (braid i y).hom (tensorMap f) =
      C.comp (tensorMap (swapAdjMap i f)) (braid i x).hom
  -- Artin braid relation 1: far commutativity
  braid_far_comm : ∀ (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) (x : Fin n → C.Obj),
    C.comp (braid j (swapAdj i x)).hom (braid i x).hom =
      C.comp (C.eqToHom (congrArg tensor (by
        funext m; dsimp only [swapAdj]
        by_cases hm1 : m.val = j.val
        · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)])
        · by_cases hm2 : m.val = j.val + 1
          · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)])
          · by_cases hm3 : m.val = i.val
            · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)])
            · by_cases hm4 : m.val = i.val + 1
              · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)])
              · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)]))))
        (C.comp (braid i (swapAdj j x)).hom (braid j x).hom)
  -- Artin braid relation 2: Yang–Baxter
  braid_yang_baxter : ∀ (i : Fin (n - 1)) (hi : i.val + 1 < n - 1) (x : Fin n → C.Obj),
    let i1 : Fin (n - 1) := ⟨i.val + 1, hi⟩
    C.comp (braid i (swapAdj i1 (swapAdj i x))).hom
      (C.comp (braid i1 (swapAdj i x)).hom (braid i x).hom) =
    C.comp (C.eqToHom (congrArg tensor (by
        funext m; dsimp only [swapAdj, i1]
        by_cases h0 : m.val = i.val
        · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)])
        · by_cases h1 : m.val = i.val + 1
          · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)])
          · by_cases h2 : m.val = i.val + 2
            · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)])
            · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)]))))
      (C.comp (braid i1 (swapAdj i (swapAdj i1 x))).hom
        (C.comp (braid i (swapAdj i1 x)).hom (braid i1 x).hom))
  -- Generalized n-ary hexagon 1: sliding x_0 right over T(y_0, ..., y_{n-1})
  hexagon_right : ∀ (x : Fin (2 * n - 1) → C.Obj),
    (braid ⟨0, by omega⟩ (insertBlock n hn ⟨1, by omega⟩ x (tensor (sliceBlock n hn ⟨1, by omega⟩ x)))).hom =
      C.comp (C.eqToHom (congrArg tensor (by
          funext j; dsimp only [insertBlock, sliceBlock, swapAdj, hexRhsTuple]
          by_cases h0 : j.val = 0
          · rw [dif_neg (by omega), dif_pos h0, dif_pos h0, dif_neg (by omega), dif_pos rfl]
            congr 1; funext m; dsimp only [sliceBlock, hexRhsTuple]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
          · by_cases h1 : j.val = 1
            · rw [dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_pos (by omega),
                  dif_neg h0, dif_pos h1, dif_pos (by omega)]
            · rw [dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_neg (by omega),
                  dif_neg h0, dif_neg h1, dif_neg (by omega), dif_neg h1])))
        (C.comp (assoc ⟨0, by omega⟩ (hexRhsTuple n hn x)).inv
          (C.comp (C.eqToHom (congrArg tensor (by
          funext j; dsimp only [insertBlock, hexMidTuple, hexRhsTuple]
          by_cases h0 : j.val = 0
          · rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
          · by_cases h1 : j.val = 1
            · rw [dif_neg (by omega), dif_pos h1, dif_neg (by omega), dif_pos h1]
            · rw [dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega),
                  dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega)])))
            (C.comp
              (tensorMap (insertBlockMap n hn ⟨1, by omega⟩ (fun _ => C.id _)
                (C.comp (C.eqToHom (congrArg tensor (by
          funext m; dsimp only [swapAdj, sliceBlock, hexMidTuple, hexRhsTuple]
          by_cases hm1 : m.val = n - 2
          · rw [dif_pos hm1, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · by_cases hm2 : m.val = n - 1
            · rw [dif_neg hm1, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega),
                  dif_neg (by omega), dif_pos (by omega)]
            · rw [dif_neg hm1, dif_neg (by omega), dif_pos (by omega), dif_pos (by omega)])))
                  (braid ⟨n - 2, by omega⟩ (sliceBlock n hn ⟨1, by omega⟩ (hexMidTuple n hn x))).hom)))
              (C.comp (assoc ⟨0, by omega⟩ (hexMidTuple n hn x)).hom
                (C.comp (C.eqToHom (congrArg tensor (by
          funext j; dsimp only [insertBlock, hexMidTuple]
          by_cases h0 : j.val = 0
          · rw [dif_neg (by omega), dif_pos h0, dif_neg (by omega), dif_pos h0]
          · rw [dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_neg h0,
                dif_neg (by omega), dif_neg (by omega)])))
                  (C.comp
                    (tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun _ => C.id _)
                      (C.comp (C.eqToHom (congrArg tensor (by
          funext m; dsimp only [sliceBlock, hexMidTuple]
          by_cases hm1 : m.val < n - 1
          · rw [dif_pos hm1, dif_pos (by omega)]; congr 1
          · rw [dif_neg hm1, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)])))
                        (slideRightChain toNArySemigroupalCat braid (sliceBlock n hn ⟨0, by omega⟩ x) (n - 1) (Nat.le_refl _)).hom)))
                    (assoc ⟨0, by omega⟩ x).inv))))))
  -- Generalized n-ary hexagon 2: sliding T(y_0, ..., y_{n-1}) right over x_0
  hexagon_left : ∀ (x : Fin (2 * n - 1) → C.Obj),
    (braid ⟨0, by omega⟩ (insertBlock n hn ⟨0, by omega⟩ (hexRhsTuple n hn x) (tensor (sliceBlock n hn ⟨0, by omega⟩ (hexRhsTuple n hn x))))).hom =
      C.comp (C.eqToHom (congrArg tensor (by
          funext j; dsimp only [insertBlock, sliceBlock, swapAdj, hexRhsTuple]
          by_cases h0 : j.val = 0
          · rw [dif_pos (by omega), dif_pos h0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · by_cases h1 : j.val = 1
            · rw [dif_neg (by omega), dif_pos h1, dif_neg h0, dif_pos h1, dif_neg (by omega), dif_pos rfl]
              congr 1; funext m; dsimp only [sliceBlock, hexRhsTuple]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
            · rw [dif_neg (by omega), dif_neg h1, dif_neg h0, dif_neg h1, dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_neg (by omega)])))
        (C.comp (assoc ⟨0, by omega⟩ x).hom
          (C.comp (C.eqToHom (congrArg tensor (Eq.symm (by
          funext j; dsimp only [insertBlock, hexMidTuple]
          by_cases h0 : j.val = 0
          · rw [dif_neg (by omega), dif_pos h0, dif_neg (by omega), dif_pos h0]
          · rw [dif_neg (by omega), dif_neg h0, dif_neg (by omega), dif_neg h0,
                dif_neg (by omega), dif_neg (by omega)]))))
            (C.comp
              (tensorMap (insertBlockMap n hn ⟨0, by omega⟩ (fun _ => C.id _)
                (C.comp (slideLeftChain toNArySemigroupalCat braid (sliceBlock n hn ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_two) hn⟩ x) (n - 1) (Nat.le_refl _)).hom
                  (C.eqToHom (congrArg tensor (Eq.symm (by
          funext m; dsimp only [sliceBlock, hexMidTuple]
          by_cases hm1 : m.val < n - 1
          · rw [dif_pos hm1, dif_pos (by omega)]; congr 1
          · repeat (first | rw [dif_pos (by omega)] | rw [dif_neg (by omega)]))))))))
              (C.comp (assoc ⟨0, by omega⟩ (hexMidTuple n hn x)).inv
                (C.comp (C.eqToHom (congrArg tensor (Eq.symm (by
          funext j; dsimp only [insertBlock, hexMidTuple, hexRhsTuple]
          by_cases h0 : j.val = 0
          · rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
          · by_cases h1 : j.val = 1
            · rw [dif_neg (by omega), dif_pos h1, dif_neg (by omega), dif_pos h1]
            · rw [dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega),
                  dif_neg (by omega), dif_neg h1, dif_neg (by omega), dif_neg (by omega)]))))
                  (C.comp
                    (tensorMap (insertBlockMap n hn ⟨1, by omega⟩ (fun _ => C.id _)
                      (C.comp (C.eqToHom (congrArg tensor (by
          funext m; dsimp only [swapAdj, sliceBlock, hexMidTuple, hexRhsTuple]
          by_cases hm1 : m.val = n - 2
          · rw [dif_pos hm1, dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          · by_cases hm2 : m.val = n - 1
            · rw [dif_neg hm1, dif_pos (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            · rw [dif_neg hm1, dif_neg (by omega), dif_pos (by omega), dif_pos (by omega)])))
                        (braid ⟨n - 2, by omega⟩ (sliceBlock n hn ⟨1, by omega⟩ (hexRhsTuple n hn x))).hom)))
                    (assoc ⟨0, by omega⟩ (hexRhsTuple n hn x)).hom))))))

/-! ## 7. Main Theorem Answering Both Questions of mo-348286 -/

theorem main :
    -- (1) Exact n = 2 recovery: SemigroupalCat C ↔ Coherent NArySemigroupalCat C 2
    (∀ (C : SmallCat) (M : SemigroupalCat C),
      ∃ N : NArySemigroupalCat C 2 (Nat.le_refl 2),
        N.Coherent ∧
        ∀ X Y : C.Obj, N.tensor (fun i => if i.val = 0 then X else Y) = M.tensor X Y) ∧
    (∀ (C : SmallCat) (N : NArySemigroupalCat C 2 (Nat.le_refl 2)), N.Coherent →
      ∃ M : SemigroupalCat C,
        ∀ X Y : C.Obj, M.tensor X Y = N.tensor (fun i => if i.val = 0 then X else Y)) ∧
    -- (2) Unbiased operadic n-ary category → coherent biased n-ary semigroupal category (all n ≥ 2)
    (∀ (C : SmallCat) (n : Nat) (hn : 2 ≤ n) (U : UnbiasedNAryCat C n hn),
      ∃ M : NArySemigroupalCat C n hn, M.Coherent) ∧
    -- (3) Coherence / Strictification Theorem (all n ≥ 2)
    (∀ (C : SmallCat) (n : Nat) (hn : 2 ≤ n) (U : UnbiasedNAryCat C n hn),
      ∃ (D : SmallCat) (S : UnbiasedNAryCat D n hn), S.IsStrict ∧ Nonempty (StrongNAryEquiv U S)) ∧
    -- (4) Exact n = 2 recovery for braidings: BraidedSemigroupalCat C ↔ BraidedNAryCat C 2
    (∀ (C : SmallCat) (B : BraidedSemigroupalCat C),
      ∃ N : BraidedNAryCat C 2 (Nat.le_refl 2),
        ∀ X Y : C.Obj, N.tensor (fun i => if i.val = 0 then X else Y) = B.tensor X Y) ∧
    (∀ (C : SmallCat) (N : BraidedNAryCat C 2 (Nat.le_refl 2)),
      ∃ B : BraidedSemigroupalCat C,
        ∀ X Y : C.Obj, B.tensor X Y = N.tensor (fun i => if i.val = 0 then X else Y)) ∧
    -- (5) Explicit genuinely braided (non-symmetric) n-ary semigroupal category for every n ≥ 2
    (∀ (n : Nat) (hn : 2 ≤ n),
      ∃ (C : SmallCat) (B : BraidedNAryCat C n hn) (x : Fin n → C.Obj),
        C.comp (B.braid ⟨0, by omega⟩ (swapAdj ⟨0, by omega⟩ x)).hom
          (B.braid ⟨0, by omega⟩ x).hom ≠
        C.eqToHom (congrArg B.tensor (Eq.symm (by
          funext j; dsimp only [swapAdj]
          by_cases h1 : j.val = 0
          · rw [dif_pos h1, dif_neg (by omega), dif_pos rfl]; congr 1; exact Fin.ext h1.symm
          · by_cases h2 : j.val = 1
            · rw [dif_neg h1, dif_pos h2, dif_pos rfl]; congr 1; exact Fin.ext h2.symm
            · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2])))) := by
  sorry

end OMA.S_mo_348286
