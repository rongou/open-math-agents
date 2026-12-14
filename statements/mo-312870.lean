import Mathlib.Logic.Basic

/-!
# MO-312870: Is `Ind(N_dg(C)) ≃ N_dg(Ind(C))` for an Additive Category `C`?

Let `C` be an additive category and `N_dg(C) := N_dg(Ch(C))` the differential
graded nerve of the dg category of (unbounded) chain complexes in `C`.
We formalize the complete answer:

1. **Positive theorem for bounded complexes**: For any additive category `D`,
   any bounded chain complex `X ∈ Ch^b(D)` whose terms are compact at all
   degree slices of a filtered colimit cocone `c : F → colim F`, the canonical
   comparison maps
   - `colim_i Hom_dg^k(X, F_i) → Hom_dg^k(X, colim F)` (every dg degree `k`),
   - `colim_i Hom_Ch(X, F_i) → Hom_Ch(X, colim F)` (chain maps / `Z⁰`),
   - `colim_i Hom_K(X, F_i) → Hom_K(X, colim F)` (homotopy classes / `H⁰`),
   are all bijections.
2. **Negative answer for unbounded complexes `Ch(C)`**: For `C = FinVect_{F₂}`
   and `Ind(C) = Vect_{F₂}`, every finite-dimensional `F₂`-vector space is
   compact at filtered colimits in `Vect_{F₂}`, yet the unbounded complex
   `X = c.pt` (`X_n = F₂`, `d = 0`) is the degreewise filtered colimit of its
   bounded truncations `F(N)` while `[id_X]` does not lie in the image of
   `colim_N Hom_K(X, F(N)) → Hom_K(X, X)`. Thus `X` is not compact in
   `K(Ch(Vect_{F₂}))` (nor in `N_dg(Ch(Vect_{F₂}))`), refuting
   `Ind(N_dg(Ch(C))) ≃ N_dg(Ch(Ind(C)))`.
3. **Failure for `Ch^b(Ind(C))`**: The same directed system `F(N)` of bounded
   complexes has degreewise filtered colimit `c.pt` which is unbounded, so
   `Ch^b(Ind(C))` is not closed under filtered colimits either.
4. **General principle (exactness of filtered colimits on cohomology)**:
   In `Ch(Vect_{F₂})`, cohomology `H^n` commutes with filtered colimits
   (cocycles lift and coboundary relations descend to a finite stage),
   pinpointing the obstruction in Part 2 to the non-commutation of filtered
   colimits with the infinite product `∏_{n ∈ ℤ}` in `Hom_dg`.
-/

namespace OMA.S_mo_312870

universe u v

-- ============================================================================
-- 1. Additive Categories, Chain Complexes, and Homotopy Categories
-- ============================================================================

structure AddCat (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_left_neg : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)

/-- A cohomologically graded chain complex in an additive category `C`. -/
structure ChainCx {Obj : Type u} (C : AddCat.{u, v} Obj) where
  obj : Int → Obj
  d : ∀ n : Int, C.Hom (obj n) (obj (n + 1))
  d_sq : ∀ n : Int, C.comp (d (n + 1)) (d n) = C.zero (obj n) (obj (n + 1 + 1))

/-- A complex `X` is bounded in `[a, b]` if every term outside `[a, b]` is a zero object. -/
def IsBounded {Obj : Type u} (C : AddCat.{u, v} Obj) (X : ChainCx C) (a b : Int) : Prop :=
  ∀ n : Int, (n < a ∨ b < n) → C.id (X.obj n) = C.zero (X.obj n) (X.obj n)

/-- Degree-`k` graded morphisms in the dg Hom-complex `Hom_dg^k(X, Y)`. -/
def DgHom {Obj : Type u} (C : AddCat.{u, v} Obj) (X Y : ChainCx C) (k : Int) : Type v :=
  ∀ n : Int, C.Hom (X.obj n) (Y.obj (n + k))

/-- Chain maps (degree-`0` cocycles in `Hom_dg(X, Y)`). -/
structure ChainMap {Obj : Type u} (C : AddCat.{u, v} Obj) (X Y : ChainCx C) where
  map : ∀ n : Int, C.Hom (X.obj n) (Y.obj n)
  comm : ∀ n : Int, C.comp (Y.d n) (map n) = C.comp (map (n + 1)) (X.d n)

def chainMapId {Obj : Type u} (C : AddCat.{u, v} Obj) (X : ChainCx C) : ChainMap C X X where
  map := fun n => C.id (X.obj n)
  comm := fun n => by rw [C.comp_id, C.id_comp]

def chainMapComp {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y Z : ChainCx C}
    (g : ChainMap C Y Z) (f : ChainMap C X Y) : ChainMap C X Z where
  map := fun n => C.comp (g.map n) (f.map n)
  comm := fun n => by
    rw [← C.comp_assoc, g.comm n, C.comp_assoc, f.comm n, ← C.comp_assoc]

/-- Chain homotopy between chain maps `f, g : X → Y` (indexed at `n + 1` to avoid casts). -/
def ChainHtpy {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : ChainCx C}
    (f g : ChainMap C X Y) : Prop :=
  ∃ h : ∀ n : Int, C.Hom (X.obj (n + 1)) (Y.obj n),
    ∀ n : Int,
      C.add (f.map (n + 1)) (C.neg (g.map (n + 1))) =
        C.add (C.comp (Y.d n) (h n)) (C.comp (h (n + 1)) (X.d (n + 1)))

/-- Morphisms in the homotopy category `K(C) = H⁰(Ch(C)) = Ho(N_dg(Ch(C)))`. -/
def KHom {Obj : Type u} (C : AddCat.{u, v} Obj) (X Y : ChainCx C) : Type v :=
  Quot (ChainHtpy C (X := X) (Y := Y))

def kHomMk {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : ChainCx C}
    (f : ChainMap C X Y) : KHom C X Y :=
  Quot.mk _ f

-- ============================================================================
-- 2. Directed Systems, Filtered Colimits, and Compactness
-- ============================================================================

structure DirPoset where
  Idx : Type v
  le : Idx → Idx → Prop
  nonempty : Nonempty Idx
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k

structure DirSys {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v}) where
  obj : I.Idx → Obj
  map : ∀ {i j}, I.le i j → D.Hom (obj i) (obj j)
  map_refl : ∀ i, map (I.refl i) = D.id (obj i)
  map_trans : ∀ {i j k} (hij : I.le i j) (hjk : I.le j k),
    map (I.trans hij hjk) = D.comp (map hjk) (map hij)

structure Cocone {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}} (F : DirSys D I) where
  pt : Obj
  ι : ∀ i, D.Hom (F.obj i) pt
  comm : ∀ {i j} (h : I.le i j), D.comp (ι j) (F.map h) = ι i

/-- Compactness of `X` with respect to a filtered cocone `c : F → c.pt`. -/
def IsCompactAt {Obj : Type u} (D : AddCat.{u, v} Obj) (X : Obj) {I : DirPoset.{v}}
    {F : DirSys D I} (c : Cocone D F) : Prop :=
  (∀ f : D.Hom X c.pt, ∃ (i : I.Idx) (f' : D.Hom X (F.obj i)), D.comp (c.ι i) f' = f) ∧
  (∀ (i : I.Idx) (f₁ f₂ : D.Hom X (F.obj i)),
    D.comp (c.ι i) f₁ = D.comp (c.ι i) f₂ →
    ∃ (j : I.Idx) (hij : I.le i j), D.comp (F.map hij) f₁ = D.comp (F.map hij) f₂)

/-- A directed system of chain complexes `F : I → Ch(D)`. -/
structure ChainDirSys {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v}) where
  obj : I.Idx → ChainCx D
  map : ∀ {i j}, I.le i j → ChainMap D (obj i) (obj j)
  map_refl : ∀ i n, (map (I.refl i)).map n = D.id ((obj i).obj n)
  map_trans : ∀ {i j k} (hij : I.le i j) (hjk : I.le j k) n,
    (map (I.trans hij hjk)).map n = D.comp ((map hjk).map n) ((map hij).map n)

/-- Degree-`n` slice of a directed system of chain complexes. -/
def ChainDirSys.deg {Obj : Type u} {D : AddCat.{u, v} Obj} {I : DirPoset.{v}}
    (F : ChainDirSys D I) (n : Int) : DirSys D I where
  obj := fun i => (F.obj i).obj n
  map := fun h => (F.map h).map n
  map_refl := fun i => F.map_refl i n
  map_trans := fun hij hjk => F.map_trans hij hjk n

structure ChainCocone {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (F : ChainDirSys D I) where
  pt : ChainCx D
  ι : ∀ i, ChainMap D (F.obj i) pt
  comm : ∀ {i j} (h : I.le i j) n, D.comp ((ι j).map n) ((F.map h).map n) = (ι i).map n

/-- Degree-`n` slice of a cocone of chain complexes. -/
def ChainCocone.deg {Obj : Type u} {D : AddCat.{u, v} Obj} {I : DirPoset.{v}}
    {F : ChainDirSys D I} (c : ChainCocone D F) (n : Int) : Cocone D (F.deg n) where
  pt := c.pt.obj n
  ι := fun i => (c.ι i).map n
  comm := fun h => c.comm h n

-- Filtered colimit of `DgHom`, `ChainMap`, and `KHom`
def ColimDgRel {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (F : ChainDirSys D I) (k : Int)
    (p q : Σ i : I.Idx, DgHom D X (F.obj i) k) : Prop :=
  ∃ (l : I.Idx) (h₁ : I.le p.1 l) (h₂ : I.le q.1 l),
    ∀ n : Int, D.comp ((F.map h₁).map (n + k)) (p.2 n) = D.comp ((F.map h₂).map (n + k)) (q.2 n)

def ColimDgHom {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (F : ChainDirSys D I) (k : Int) : Type v :=
  Quot (ColimDgRel D X F k)

def colimDgComp {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}} (X : ChainCx D)
    {F : ChainDirSys D I} (c : ChainCocone D F) (k : Int) :
    ColimDgHom D X F k → DgHom D X c.pt k :=
  Quot.lift
    (fun p n => D.comp ((c.ι p.1).map (n + k)) (p.2 n))
    (fun p q ⟨l, h₁, h₂, heq⟩ => funext fun n => by
      rw [← c.comm h₁ (n + k), ← c.comm h₂ (n + k), D.comp_assoc, D.comp_assoc, heq n])

def ColimChRel {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (F : ChainDirSys D I)
    (p q : Σ i : I.Idx, ChainMap D X (F.obj i)) : Prop :=
  ∃ (l : I.Idx) (h₁ : I.le p.1 l) (h₂ : I.le q.1 l),
    ∀ n : Int, D.comp ((F.map h₁).map n) (p.2.map n) = D.comp ((F.map h₂).map n) (q.2.map n)

def ColimChHom {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (F : ChainDirSys D I) : Type v :=
  Quot (ColimChRel D X F)

def colimChComp {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}} (X : ChainCx D)
    {F : ChainDirSys D I} (c : ChainCocone D F) :
    ColimChHom D X F → ChainMap D X c.pt :=
  Quot.lift
    (fun p => chainMapComp D (c.ι p.1) p.2)
    (fun p q ⟨l, h₁, h₂, heq⟩ => by
      cases p with | mk i f =>
      cases q with | mk j g =>
      dsimp only [chainMapComp]
      congr 1
      funext n
      rw [← c.comm h₁ n, ← c.comm h₂ n, D.comp_assoc, D.comp_assoc, heq n])

def ColimKRel {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (F : ChainDirSys D I)
    (p q : Σ i : I.Idx, ChainMap D X (F.obj i)) : Prop :=
  ∃ (l : I.Idx) (h₁ : I.le p.1 l) (h₂ : I.le q.1 l),
    ChainHtpy D (chainMapComp D (F.map h₁) p.2) (chainMapComp D (F.map h₂) q.2)

def ColimKHom {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}}
    (X : ChainCx D) (F : ChainDirSys D I) : Type v :=
  Quot (ColimKRel D X F)

def colimKComp {Obj : Type u} (D : AddCat.{u, v} Obj) {I : DirPoset.{v}} (X : ChainCx D)
    {F : ChainDirSys D I} (c : ChainCocone D F) :
    ColimKHom D X F → KHom D X c.pt :=
  Quot.lift
    (fun p => kHomMk D (chainMapComp D (c.ι p.1) p.2))
    (fun p q ⟨l, h₁, h₂, ⟨h, hh⟩⟩ => Quot.sound ⟨fun n => D.comp ((c.ι l).map n) (h n), fun n => by
      have hc1 : ∀ m, D.comp ((c.ι p.1).map m) (p.2.map m) =
          D.comp ((c.ι l).map m) (D.comp ((F.map h₁).map m) (p.2.map m)) := fun m => by
        rw [← D.comp_assoc, c.comm h₁ m]
      have hc2 : ∀ m, D.comp ((c.ι q.1).map m) (q.2.map m) =
          D.comp ((c.ι l).map m) (D.comp ((F.map h₂).map m) (q.2.map m)) := fun m => by
        rw [← D.comp_assoc, c.comm h₂ m]
      dsimp only [chainMapComp] at hh ⊢
      rw [hc1 (n + 1), hc2 (n + 1)]
      have hneg : D.neg (D.comp ((c.ι l).map (n + 1)) (D.comp ((F.map h₂).map (n + 1)) (q.2.map (n + 1)))) =
          D.comp ((c.ι l).map (n + 1)) (D.neg (D.comp ((F.map h₂).map (n + 1)) (q.2.map (n + 1)))) := by
        have h0 : D.add (D.comp ((c.ι l).map (n + 1)) (D.comp ((F.map h₂).map (n + 1)) (q.2.map (n + 1))))
            (D.comp ((c.ι l).map (n + 1)) (D.neg (D.comp ((F.map h₂).map (n + 1)) (q.2.map (n + 1))))) =
            D.zero (X.obj (n + 1)) (c.pt.obj (n + 1)) := by
          rw [← D.comp_add, D.add_comm, D.add_left_neg]
          have h1 := D.comp_add ((c.ι l).map (n + 1))
            (D.zero (X.obj (n + 1)) ((F.obj l).obj (n + 1)))
            (D.zero (X.obj (n + 1)) ((F.obj l).obj (n + 1)))
          rw [D.zero_add] at h1
          have h2 := congrArg (D.add (D.neg (D.comp ((c.ι l).map (n + 1))
            (D.zero (X.obj (n + 1)) ((F.obj l).obj (n + 1)))))) h1
          rw [← D.add_assoc, D.add_left_neg, D.zero_add] at h2
          exact h2.symm
        have h3 := congrArg (D.add (D.neg (D.comp ((c.ι l).map (n + 1))
            (D.comp ((F.map h₂).map (n + 1)) (q.2.map (n + 1)))))) h0
        rw [← D.add_assoc, D.add_left_neg, D.zero_add, D.add_comm, D.zero_add] at h3
        exact h3.symm
      rw [hneg, ← D.comp_add, hh n, D.comp_add, ← D.comp_assoc, ← (c.ι l).comm n,
          D.comp_assoc, D.comp_assoc]⟩)

-- ============================================================================
-- 3. Concrete Category of `F₂`-Vector Spaces (`Vect_{F₂}` and `FinVect_{F₂}`)
-- ============================================================================

structure F2Vec where
  Carrier : Type v
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

structure F2Lin (V W : F2Vec.{v}) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ a b, toFun (V.add a b) = W.add (toFun a) (toFun b)

abbrev Vect2Cat : AddCat.{v + 1, v} F2Vec.{v} where
  Hom := F2Lin
  id := fun V => ⟨fun x => x, fun _ _ => rfl⟩
  comp := fun g f => ⟨fun x => g.toFun (f.toFun x), fun a b => by rw [f.map_add, g.map_add]⟩
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  zero := fun _ W => ⟨fun _ => W.zero, fun _ _ => (W.zero_add W.zero).symm⟩
  add := fun f g => ⟨fun x => _root_.OMA.S_mo_312870.F2Vec.add _ (f.toFun x) (g.toFun x),
    fun a b => by
      rw [f.map_add, g.map_add]
      rw [F2Vec.add_assoc, ← F2Vec.add_assoc _ (f.toFun b), F2Vec.add_comm _ (f.toFun b) (g.toFun a),
          F2Vec.add_assoc, ← F2Vec.add_assoc]⟩
  neg := fun f => f
  add_assoc := fun f g h => by
    cases f; cases g; cases h
    congr 1; funext x; exact F2Vec.add_assoc _ _ _ _
  add_comm := fun f g => by
    cases f; cases g
    congr 1; funext x; exact F2Vec.add_comm _ _ _
  zero_add := fun f => by
    cases f
    congr 1; funext x; exact F2Vec.zero_add _ _
  add_left_neg := fun f => by
    cases f
    congr 1; funext x; exact F2Vec.add_self _ _
  comp_add := fun g f₁ f₂ => by
    cases g; cases f₁; cases f₂
    congr 1; funext x; exact F2Lin.map_add _ _ _
  add_comp := fun _ _ _ => rfl

/-- Standard `n`-dimensional `F₂`-vector space `F₂^n`. -/
def finVec2 (n : Nat) : F2Vec.{v} where
  Carrier := ULift.{v} (Fin n → Bool)
  zero := ULift.up (fun _ => false)
  add := fun a b => ULift.up (fun k => xor (a.down k) (b.down k))
  add_assoc := fun a b c => congrArg ULift.up (funext fun k => by dsimp only; cases a.down k <;> cases b.down k <;> cases c.down k <;> rfl)
  add_comm := fun a b => congrArg ULift.up (funext fun k => by cases a.down k <;> cases b.down k <;> rfl)
  zero_add := fun a => congrArg ULift.up (funext fun k => by cases a.down k <;> rfl)
  add_self := fun a => congrArg ULift.up (funext fun k => by cases a.down k <;> rfl)

/-- Finite-dimensionality in `Vect_{F₂}`: linear isomorphism to `F₂^n`. -/
def IsFinDim2 (V : F2Vec.{v}) : Prop :=
  ∃ (n : Nat) (e : F2Lin V (finVec2 n)) (e' : F2Lin (finVec2 n) V),
    (∀ x, e'.toFun (e.toFun x) = x) ∧ (∀ y, e.toFun (e'.toFun y) = y)

/-- Concrete characterization of a filtered colimit cocone in `Vect_{F₂}`. -/
def IsF2Colim {I : DirPoset.{v}} {F : DirSys Vect2Cat.{v} I} (c : Cocone Vect2Cat.{v} F) : Prop :=
  (∀ y : c.pt.Carrier, ∃ (i : I.Idx) (x : (F.obj i).Carrier), (c.ι i).toFun x = y) ∧
  (∀ (i : I.Idx) (x₁ x₂ : (F.obj i).Carrier),
    (c.ι i).toFun x₁ = (c.ι i).toFun x₂ →
    ∃ (j : I.Idx) (hij : I.le i j), (F.map hij).toFun x₁ = (F.map hij).toFun x₂)

/-- The standard directed poset `(ℕ, ≤)` lifted to universe `v`. -/
def natDirPoset : DirPoset.{v} where
  Idx := ULift.{v} Nat
  le := fun a b => a.down ≤ b.down
  nonempty := ⟨ULift.up 0⟩
  refl := fun a => Nat.le_refl a.down
  trans := fun h₁ h₂ => Nat.le_trans h₁ h₂
  directed := fun a b => ⟨ULift.up (Nat.max a.down b.down), Nat.le_max_left _ _, Nat.le_max_right _ _⟩

-- ============================================================================
-- 4. Main Theorem (MO-312870)
-- ============================================================================

theorem main :
    -- Part 1: Positive theorem for bounded complexes `X ∈ Ch^b(D)`.
    -- Whenever `X` is bounded in `[a, b]` and each `X.obj n` is compact at
    -- every degree slice `c.deg m` of a filtered cocone `c : F → c.pt`, the
    -- canonical comparison maps on dg Hom-complexes, chain maps, and homotopy
    -- classes (`K = H⁰ ∘ N_dg`) are all bijections.
    (∀ (Obj : Type u) (D : AddCat.{u, v} Obj) (I : DirPoset.{v}) (X : ChainCx D) (a b : Int)
      (_hb : IsBounded D X a b) (F : ChainDirSys D I) (c : ChainCocone D F)
      (_hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m)),
      -- (1a) dg Hom-complexes commute with filtered colimits in every degree `k`:
      (∀ k : Int,
        (∀ f : DgHom D X c.pt k, ∃ α : ColimDgHom D X F k, colimDgComp D X c k α = f) ∧
        (∀ α β : ColimDgHom D X F k, colimDgComp D X c k α = colimDgComp D X c k β → α = β)) ∧
      -- (1b) Chain maps (`Z⁰`) commute with filtered colimits:
      ((∀ f : ChainMap D X c.pt, ∃ α : ColimChHom D X F, colimChComp D X c α = f) ∧
       (∀ α β : ColimChHom D X F, colimChComp D X c α = colimChComp D X c β → α = β)) ∧
      -- (1c) Homotopy classes (`K = H⁰ ∘ N_dg`) commute with filtered colimits:
      ((∀ φ : KHom D X c.pt, ∃ α : ColimKHom D X F, colimKComp D X c α = φ) ∧
       (∀ α β : ColimKHom D X F, colimKComp D X c α = colimKComp D X c β → α = β))) ∧
    -- Part 2 & Part 3: Negative answer for `Ind(N_dg(Ch(C))) ≃ N_dg(Ch(Ind(C)))`
    -- and for `Ind(Ch^b(C)) ≃ Ch^b(Ind(C))` on `C = FinVect_{F₂} ↪ Vect_{F₂}`.
    ((∀ (V : F2Vec.{v}) (_hV : IsFinDim2 V) (I : DirPoset.{v})
        (F : DirSys Vect2Cat.{v} I) (c : Cocone Vect2Cat.{v} F) (_hc : IsF2Colim c),
        IsCompactAt Vect2Cat.{v} V c) ∧
     (∃ (F : ChainDirSys Vect2Cat.{v} natDirPoset.{v})
        (c : ChainCocone Vect2Cat.{v} F),
        (∀ n : Int, IsFinDim2 (c.pt.obj n)) ∧
        (∀ N : natDirPoset.{v}.Idx,
          IsBounded Vect2Cat.{v} (F.obj N) (-(Int.ofNat N.down)) (Int.ofNat N.down) ∧
          (∀ n : Int, IsFinDim2 ((F.obj N).obj n))) ∧
        (∀ n : Int, IsF2Colim (c.deg n)) ∧
        -- (2b) `c.pt` fails compactness in `K(Ch(Vect_{F₂}))`: `[id]` does not factor:
        (¬ ∃ α : ColimKHom Vect2Cat.{v} c.pt F,
            colimKComp Vect2Cat.{v} c.pt c α = kHomMk Vect2Cat.{v} (chainMapId Vect2Cat.{v} c.pt)) ∧
        -- (3) `c.pt = colim_N F(N)` is unbounded, so `Ch^b(Ind(C))` is not closed under filtered colimits:
        (∀ a b : Int, ¬ IsBounded Vect2Cat.{v} c.pt a b))) ∧
    -- Part 4: Exactness of filtered colimits on cohomology `H^n` in `Ch(Vect_{F₂})`.
    (∀ (I : DirPoset.{v}) (F : ChainDirSys Vect2Cat.{v} I)
      (c : ChainCocone Vect2Cat.{v} F) (_hc : ∀ n : Int, IsF2Colim (c.deg n)) (n : Int),
      -- Every cocycle in `c.pt` lifts to a cocycle at some finite stage `i`:
      (∀ z : (c.pt.obj n).Carrier, (c.pt.d n).toFun z = (c.pt.obj (n + 1)).zero →
        ∃ (i : I.Idx) (x : ((F.obj i).obj n).Carrier),
          ((F.obj i).d n).toFun x = ((F.obj i).obj (n + 1)).zero ∧
          ((c.ι i).map n).toFun x = z) ∧
      -- Any cocycle at stage `i` that becomes a coboundary in `c.pt` is already a coboundary at some `j ≥ i`:
      (∀ (i : I.Idx) (x : ((F.obj i).obj (n + 1)).Carrier) (y : (c.pt.obj n).Carrier),
        (c.pt.d n).toFun y = ((c.ι i).map (n + 1)).toFun x →
        ∃ (j : I.Idx) (hij : I.le i j) (w : ((F.obj j).obj n).Carrier),
          ((F.obj j).d n).toFun w = ((F.map hij).map (n + 1)).toFun x)) := by
  sorry

end OMA.S_mo_312870
