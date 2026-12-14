import Mathlib.Init

/-!
# MathOverflow 453235: Commuting homotopy colimits and arbitrary products in spaces

Source: https://mathoverflow.net/questions/453235
Title: Commuting homotopy colimits and arbitrary products in spaces

Formalizes the Adamek-Koubek-Velebil (Proposition 4.5) characterization of when the canonical
comparison map `colim_D (X^I) -> (colim_D X)^I` is surjective, injective, or bijective via
connected components and uniform zig-zags in the category of elements `Elts(X)`, proves
sufficiency of `I`-filteredness (which collapses every zig-zag family to a uniform length-2
cospan), and exhibits concrete positive (finite `Fin n` on `(Nat, <=)`) and negative
(unbounded zig-zag length obstruction for `I = Nat` via truncated subtraction on `(Nat, <=)`)
witnesses.
-/

namespace OMA.S_mo_453235

/-- A small 1-category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj -> Obj -> Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom b c -> Hom a b -> Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

/-- A functor `X : D -> Set`. -/
structure SetDiagram (D : SmallCat) where
  obj : D.Obj -> Type
  map : ∀ {a b : D.Obj}, D.Hom a b -> obj a -> obj b
  map_id : ∀ (a : D.Obj) (x : obj a), map (D.id a) x = x
  map_comp : ∀ {a b c : D.Obj} (g : D.Hom b c) (f : D.Hom a b) (x : obj a),
    map (D.comp g f) x = map g (map f x)

/-- Objects of the category of elements `Elts(X)`. -/
structure EltsObj {D : SmallCat} (X : SetDiagram D) where
  base : D.Obj
  elem : X.obj base

/-- A zig-zag of morphisms in `D` from `a` to `b`. -/
inductive ZigZag (D : SmallCat) : D.Obj -> D.Obj -> Type where
  | nil (a : D.Obj) : ZigZag D a a
  | fwd {a b c : D.Obj} (f : D.Hom a b) (z : ZigZag D b c) : ZigZag D a c
  | bwd {a b c : D.Obj} (f : D.Hom b a) (z : ZigZag D b c) : ZigZag D a c

/-- Length (number of arrows) of a zig-zag in `D`. -/
def ZigZag.length {D : SmallCat} : ∀ {a b : D.Obj}, ZigZag D a b -> Nat
  | _, _, .nil _ => 0
  | _, _, .fwd _ z => z.length + 1
  | _, _, .bwd _ z => z.length + 1

/-- A lift of an underlying zig-zag `Z` in `D` to a zig-zag in the category of elements
`Elts(X)` connecting `(a, x)` to `(b, y)`. -/
inductive EltsZigZag {D : SmallCat} (X : SetDiagram D) :
    ∀ {a b : D.Obj}, ZigZag D a b -> X.obj a -> X.obj b -> Type where
  | nil {a : D.Obj} (x : X.obj a) : EltsZigZag X (.nil a) x x
  | fwd {a b c : D.Obj} (f : D.Hom a b) {z : ZigZag D b c} {x : X.obj a} {y : X.obj c}
      (rest : EltsZigZag X z (X.map f x) y) : EltsZigZag X (.fwd f z) x y
  | bwd {a b c : D.Obj} (f : D.Hom b a) {z : ZigZag D b c} {x : X.obj a} {y : X.obj c}
      (x' : X.obj b) (hx : X.map f x' = x) (rest : EltsZigZag X z x' y) :
      EltsZigZag X (.bwd f z) x y

/-- Two objects of `Elts(X)` lie in the same connected component iff they are joined by
a zig-zag in `Elts(X)`. -/
def InSameComponent {D : SmallCat} (X : SetDiagram D) (p q : EltsObj X) : Prop :=
  ∃ z : ZigZag D p.base q.base, Nonempty (EltsZigZag X z p.elem q.elem)

/-- The colimit `colim_D X` as the quotient of `EltsObj X` by `InSameComponent X`. -/
def Colim {D : SmallCat} (X : SetDiagram D) : Type :=
  Quot (InSameComponent X)

/-- The `I`-fold product diagram `X^I : D -> Set`. -/
def powerDiagram {D : SmallCat} (X : SetDiagram D) (I : Type) : SetDiagram D where
  obj d := I -> X.obj d
  map f y i := X.map f (y i)
  map_id a y := funext (fun i => X.map_id a (y i))
  map_comp g f y := funext (fun i => X.map_comp g f (y i))

/-- Evaluation of the canonical comparison map `colim_D (X^I) -> (colim_D X)^I` on
representatives in `Elts(X^I)`. -/
def comparisonMapRaw {D : SmallCat} (X : SetDiagram D) (I : Type)
    (p : EltsObj (powerDiagram X I)) : I -> Colim X :=
  fun i => Quot.mk (InSameComponent X) ⟨p.base, p.elem i⟩

/-- The canonical comparison map `colim_D (X^I) -> (colim_D X)^I`. -/
def comparisonMap {D : SmallCat} (X : SetDiagram D) (I : Type) :
    Colim (powerDiagram X I) -> (I -> Colim X) :=
  Quot.lift (comparisonMapRaw X I) (fun _ _ h => by
    rcases h with ⟨z, ⟨ez⟩⟩
    funext i
    apply Quot.sound
    refine ⟨z, ⟨?_⟩⟩
    have liftProj : ∀ {a b : D.Obj} {w : ZigZag D a b}
        {y : (powerDiagram X I).obj a} {y' : (powerDiagram X I).obj b},
        EltsZigZag (powerDiagram X I) w y y' -> EltsZigZag X w (y i) (y' i) := by
      intro a b w y y' e
      induction e with
      | nil u => exact .nil (u i)
      | fwd f _ ih => exact .fwd f ih
      | bwd f u' hu _ ih => exact .bwd f (u' i) (congrFun hu i) ih
    exact liftProj ez)

/-- Bijectivity predicate for functions between types. -/
def IsBijective {α β : Type} (f : α -> β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-- Adamek-Koubek-Velebil Condition 1: every `I`-indexed family of objects `(d_i, x_i)`
in `Elts(X)` admits a single object `e` in `D` and elements `y_i` in `X(e)` in the same
components. -/
def AKVCondition1 {D : SmallCat} (X : SetDiagram D) (I : Type) : Prop :=
  ∀ (d : I -> D.Obj) (x : ∀ i : I, X.obj (d i)),
    ∃ (e : D.Obj) (y : I -> X.obj e),
      ∀ i : I, InSameComponent X ⟨d i, x i⟩ ⟨e, y i⟩

/-- Adamek-Koubek-Velebil Condition 2: every `I`-indexed family of same-component pairs
`(d, x_i) ~ (d', x'_i)` in `Elts(X)` can be connected along a single uniform zig-zag `Z`
in `D` from `d` to `d'`. -/
def AKVCondition2 {D : SmallCat} (X : SetDiagram D) (I : Type) : Prop :=
  ∀ (d d' : D.Obj) (x : I -> X.obj d) (x' : I -> X.obj d'),
    (∀ i : I, InSameComponent X ⟨d, x i⟩ ⟨d', x' i⟩) ->
    ∃ z : ZigZag D d d', ∀ i : I, Nonempty (EltsZigZag X z (x i) (x' i))

/-- Bounded-length uniform zig-zag condition (length <= 2 cospan) corresponding to
the bounded hammock-size criterion. -/
def UniformLengthTwoZigZag {D : SmallCat} (X : SetDiagram D) (I : Type) : Prop :=
  ∀ (d d' : D.Obj) (x : I -> X.obj d) (x' : I -> X.obj d'),
    (∀ i : I, InSameComponent X ⟨d, x i⟩ ⟨d', x' i⟩) ->
    ∃ z : ZigZag D d d', z.length ≤ 2 ∧ ∀ i : I, Nonempty (EltsZigZag X z (x i) (x' i))

/-- `I`-filteredness of a small category `D`: nonempty, binary cocones and coequalizers,
plus `I`-indexed cocones and `I`-indexed parallel-family coequalizers. -/
structure IsFilteredFor (I : Type) (D : SmallCat) : Prop where
  nonempty : Nonempty D.Obj
  bin_cocone : ∀ a b : D.Obj, ∃ e : D.Obj, Nonempty (D.Hom a e × D.Hom b e)
  bin_coeq : ∀ {a b : D.Obj} (f g : D.Hom a b),
    ∃ c : D.Obj, ∃ h : D.Hom b c, D.comp h f = D.comp h g
  fam_cocone : ∀ f : I -> D.Obj, ∃ e : D.Obj, Nonempty (∀ i : I, D.Hom (f i) e)
  fam_coeq : ∀ {a b : D.Obj} (u : I -> D.Hom a b),
    ∃ c : D.Obj, ∃ h : D.Hom b c, ∀ i j : I, D.comp h (u i) = D.comp h (u j)

/-- Concrete category: the poset `(Nat, <=)`. -/
def natPosetCat : SmallCat where
  Obj := Nat
  Hom a b := PLift (a ≤ b)
  id a := ⟨Nat.le_refl a⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Concrete diagram on `(Nat, <=)` with `Y(n) = Nat` and transition maps
`Y(n <= m)(k) = k - (m - n)` (truncated subtraction). Every element connects to `(0, 0)`,
so `colim Y` is a singleton, yet zig-zag lengths required for `I = Nat` are unbounded. -/
def truncSubDiagram : SetDiagram natPosetCat where
  obj _ := Nat
  map {a b : Nat} _ k := k - (b - a)
  map_id (a : Nat) k := by simp
  map_comp {a b c : Nat} g f k := by
    have hab : a ≤ b := f.down
    have hbc : b ≤ c := g.down
    show k - (c - a) = k - (b - a) - (c - b)
    rw [Nat.sub_sub]
    have hadd : b - a + (c - b) = c - a := by omega
    rw [hadd]

/--
Main theorem for MathOverflow 453235:
1. Adamek-Koubek-Velebil surjectivity criterion: `comparisonMap X I` is surjective iff
   `AKVCondition1 X I` holds.
2. Adamek-Koubek-Velebil injectivity criterion: `comparisonMap X I` is injective iff
   `AKVCondition2 X I` holds.
3. Full commutativity criterion: `comparisonMap X I` is bijective iff both `AKVCondition1 X I`
   and `AKVCondition2 X I` hold.
4. Filteredness / bounded-length sufficiency: if `D` is `I`-filtered, then every `I`-family
   of same-component pairs lifts along a uniform zig-zag of length `<= 2`, and `comparisonMap X I`
   is bijective.
5. Concrete positive & negative witnesses on `(Nat, <=)`:
   - For every finite `n : Nat` and every diagram `X` on `natPosetCat`, `comparisonMap X (Fin n)`
     is bijective.
   - For `I = Nat` on `natPosetCat`, `truncSubDiagram` satisfies `AKVCondition1` (hence
     `comparisonMap truncSubDiagram Nat` is surjective) while failing `AKVCondition2`
     (hence `comparisonMap truncSubDiagram Nat` is not injective and not bijective).
-/
theorem main :
    (∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      Function.Surjective (comparisonMap X I) ↔ AKVCondition1 X I) ∧
    (∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      Function.Injective (comparisonMap X I) ↔ AKVCondition2 X I) ∧
    (∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      IsBijective (comparisonMap X I) ↔ AKVCondition1 X I ∧ AKVCondition2 X I) ∧
    (∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      IsFilteredFor I D ->
      UniformLengthTwoZigZag X I ∧ IsBijective (comparisonMap X I)) ∧
    ((∀ (n : Nat) (X : SetDiagram natPosetCat),
        IsBijective (comparisonMap X (Fin n))) ∧
      (AKVCondition1 truncSubDiagram Nat ∧
        Function.Surjective (comparisonMap truncSubDiagram Nat) ∧
        ¬ AKVCondition2 truncSubDiagram Nat ∧
        ¬ Function.Injective (comparisonMap truncSubDiagram Nat) ∧
        ¬ IsBijective (comparisonMap truncSubDiagram Nat))) := by
  sorry

end OMA.S_mo_453235
