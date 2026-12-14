import Mathlib.Logic.Basic

namespace OMA.S_mo_514150

/-!
# Modules Determined by Their Top and Socle: i-Rigid Modules (MO 514150)

Let `A` be a finite-dimensional algebra and consider left `A`-modules. A module `X` is
called *i-rigid* if `Ext^1_A(X, X) = 0` and every morphism `Omega X -> Omega^- X` from
the syzygy to the cosyzygy that factors through an injective module (equivalently, through
a projective module) is zero.

We formalize a unified, purely constructive preadditive module-category framework `ModCat`
and instantiate it concretely on finite-dimensional representations `repA3Cat` of the
`A_3` quiver `1 -> 2 -> 3` over `F_2`, establishing:
1. Exact Factorization Equivalence: for any module `X` with projective cover
   `0 -> Omega X -> P -> X -> 0` and injective hull `0 -> X -> I -> Omega^- X -> 0`, a
   morphism `alpha : Omega X -> Omega^- X` factors through an injective module iff it
   factors through a projective module, iff `alpha = q o psi o iota` for some
   `psi : P -> I`.
2. Conceptual Characterization (Infinitesimal Orbit Openness): `X` is i-rigid if and only
   if the infinitesimal `End(P) x End(I)`-orbit differential
   `(a, b) |-> b o c_X + c_X o a` at the canonical morphism `c_X = j o pi : P -> I` is
   surjective onto `Hom(P, I)` (explaining conceptually why i-rigid modules correspond to
   open orbits in `Hom(P(X), I(X))` and are uniquely determined by `(top X, soc X)`).
3. Projectives and Injectives are Always i-Rigid: every projective module and every
   injective module in any `ModCat` with a zero object is i-rigid.
4. Concrete Non-Degenerate Positive and Negative Witnesses on `repA3Cat`:
   - `S_2` is i-rigid while being neither projective nor injective;
   - `S_1 (+) S_3` satisfies `Ext^1(X, X) = 0` (rigid) yet is NOT i-rigid (a nonzero map
     `Omega(S_1 (+) S_3) = P_2 -> I_2 = Omega^-(S_1 (+) S_3)` factors through `P_1 = I_3`).
5. Necessity of i-Rigidity for `(top, soc)` Uniqueness on `repA3Cat`:
   `P_1 (+) S_2` and `P_2 (+) I_2` share the exact same projective cover `P_1 (+) P_2`
   and injective hull `P_1 (+) I_2`, `P_1 (+) S_2` is i-rigid, `P_2 (+) I_2` is NOT
   i-rigid, and `P_1 (+) S_2` is not isomorphic to `P_2 (+) I_2`.
-/

-- ============================================================================
-- Section 1: Preadditive Module Category & Homological Algebra Interface
-- ============================================================================

/-- Preadditive category structure suitable for module categories. -/
structure ModCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_neg : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero X Y
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f1 f2 : Hom X Y),
    comp g (add f1 f2) = add (comp g f1) (comp g f2)
  add_comp : ∀ {X Y Z} (g1 g2 : Hom Y Z) (f : Hom X Y),
    comp (add g1 g2) f = add (comp g1 f) (comp g2 f)
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z

/-- Zero object in a preadditive category. -/
def IsZeroObj (C : ModCat) (Z : C.Obj) : Prop :=
  (∀ X (f : C.Hom Z X), f = C.zero Z X) ∧ (∀ X (g : C.Hom X Z), g = C.zero X Z)

/-- Categorical monomorphism. -/
def IsMono (C : ModCat) {A B : C.Obj} (f : C.Hom A B) : Prop :=
  ∀ (W : C.Obj) (u v : C.Hom W A), C.comp f u = C.comp f v → u = v

/-- Categorical epimorphism. -/
def IsEpi (C : ModCat) {A B : C.Obj} (g : C.Hom A B) : Prop :=
  ∀ (W : C.Obj) (u v : C.Hom B W), C.comp u g = C.comp v g → u = v

/-- Projective object: lifts along all epimorphisms. -/
def IsProj (C : ModCat) (P : C.Obj) : Prop :=
  ∀ {A B : C.Obj} (g : C.Hom A B), IsEpi C g →
    ∀ (f : C.Hom P B), ∃ h : C.Hom P A, C.comp g h = f

/-- Injective object: extends along all monomorphisms. -/
def IsInj (C : ModCat) (I : C.Obj) : Prop :=
  ∀ {A B : C.Obj} (f : C.Hom A B), IsMono C f →
    ∀ (g : C.Hom A I), ∃ h : C.Hom B I, C.comp h f = g

/-- Short exact sequence `0 -> A --f--> B --g--> D -> 0` (kernel/cokernel pair). -/
structure ShortExact (C : ModCat) {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D) : Prop where
  mono : IsMono C f
  epi : IsEpi C g
  comp_eq_zero : C.comp g f = C.zero A D
  ker_univ : ∀ {W : C.Obj} (u : C.Hom W B), C.comp g u = C.zero W D →
    ∃ v : C.Hom W A, C.comp f v = u
  coker_univ : ∀ {W : C.Obj} (v : C.Hom B W), C.comp v f = C.zero A W →
    ∃ u : C.Hom D W, C.comp u g = v

/-- Projective presentation / cover `0 -> syz --ι--> P --π--> X -> 0`. -/
structure ProjCover (C : ModCat) (X : C.Obj) where
  syz : C.Obj
  P : C.Obj
  ι : C.Hom syz P
  π : C.Hom P X
  proj : IsProj C P
  exact : ShortExact C ι π

/-- Injective copresentation / hull `0 -> X --j--> I --q--> cosyz -> 0`. -/
structure InjHull (C : ModCat) (X : C.Obj) where
  I : C.Obj
  cosyz : C.Obj
  j : C.Hom X I
  q : C.Hom I cosyz
  inj : IsInj C I
  exact : ShortExact C j q

/-- Vanishing of `Ext^1(X, Y)` via the projective cover `0 -> Omega X -> P -> X -> 0`:
    every morphism `Omega X -> Y` extends along `ι : Omega X -> P`. -/
def Ext1Zero (C : ModCat) (X : C.Obj) (pc : ProjCover C X) (Y : C.Obj) : Prop :=
  ∀ w : C.Hom pc.syz Y, ∃ u : C.Hom pc.P Y, C.comp u pc.ι = w

/-- A morphism factors through an injective object. -/
def FactorsThroughInj (C : ModCat) {A B : C.Obj} (α : C.Hom A B) : Prop :=
  ∃ (E : C.Obj), IsInj C E ∧ ∃ (u : C.Hom A E) (v : C.Hom E B), α = C.comp v u

/-- A morphism factors through a projective object. -/
def FactorsThroughProj (C : ModCat) {A B : C.Obj} (α : C.Hom A B) : Prop :=
  ∃ (Q : C.Obj), IsProj C Q ∧ ∃ (u : C.Hom A Q) (v : C.Hom Q B), α = C.comp v u

/-- An i-rigid module: `Ext^1(X, X) = 0` and every morphism `Omega X -> Omega^- X`
    factoring through an injective module is zero. -/
def IsIRigid (C : ModCat) (X : C.Obj) (pc : ProjCover C X) (ih : InjHull C X) : Prop :=
  Ext1Zero C X pc X ∧
  ∀ α : C.Hom pc.syz ih.cosyz, FactorsThroughInj C α → α = C.zero pc.syz ih.cosyz

/-- Canonical morphism `c_X = j o π : P(X) -> I(X)` associated to `X`. -/
def canonicalMap (C : ModCat) {X : C.Obj} (pc : ProjCover C X) (ih : InjHull C X) :
    C.Hom pc.P ih.I :=
  C.comp ih.j pc.π

/-- Infinitesimal `End(P) x End(I)`-orbit differential surjectivity at `c_X = j o π`:
    every `ψ : P -> I` is of the form `b o c_X + c_X o a`. -/
def OrbitDiffSurj (C : ModCat) (X : C.Obj) (pc : ProjCover C X) (ih : InjHull C X) : Prop :=
  ∀ ψ : C.Hom pc.P ih.I,
    ∃ (a : C.Hom pc.P pc.P) (b : C.Hom ih.I ih.I),
      ψ = C.add (C.comp b (canonicalMap C pc ih)) (C.comp (canonicalMap C pc ih) a)

-- ============================================================================
-- Section 2: Concrete Category of Finite-Dimensional F_2-Representations of A_3
-- ============================================================================

/-- Vector addition in `F_2^n`. -/
def xorVec {n : Nat} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

/-- Zero vector in `F_2^n`. -/
def zeroVec (n : Nat) : Fin n → Bool :=
  fun _ => false

/-- Linear map `F_2^m -> F_2^n`. -/
structure F2Lin (m n : Nat) where
  toFun : (Fin m → Bool) → (Fin n → Bool)
  map_add : ∀ x y, toFun (xorVec x y) = xorVec (toFun x) (toFun y)

/-- Finite-dimensional `F_2`-representation of the `A_3` quiver `1 --a1--> 2 --a2--> 3`. -/
structure RepA3 where
  d1 : Nat
  d2 : Nat
  d3 : Nat
  a1 : F2Lin d1 d2
  a2 : F2Lin d2 d3

/-- Morphism of `A_3`-representations over `F_2`. -/
structure RepA3Hom (M N : RepA3) where
  f1 : F2Lin M.d1 N.d1
  f2 : F2Lin M.d2 N.d2
  f3 : F2Lin M.d3 N.d3
  comm1 : ∀ x, f2.toFun (M.a1.toFun x) = N.a1.toFun (f1.toFun x)
  comm2 : ∀ x, f3.toFun (M.a2.toFun x) = N.a2.toFun (f2.toFun x)

/-- Identity `F_2`-linear map. -/
def f2LinId (n : Nat) : F2Lin n n where
  toFun := fun x => x
  map_add := fun _ _ => rfl

/-- Zero `F_2`-linear map. -/
def f2LinZero (m n : Nat) : F2Lin m n where
  toFun := fun _ => zeroVec n
  map_add := fun _ _ => by
    funext i
    rfl

/-- Composition of `F_2`-linear maps. -/
def f2LinComp {m n k : Nat} (g : F2Lin n k) (f : F2Lin m n) : F2Lin m k where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by
    rw [f.map_add, g.map_add]

/-- Sum of `F_2`-linear maps. -/
def f2LinAdd {m n : Nat} (f g : F2Lin m n) : F2Lin m n where
  toFun := fun x => xorVec (f.toFun x) (g.toFun x)
  map_add := fun x y => by
    funext i
    simp only [xorVec, f.map_add, g.map_add]
    cases f.toFun x i <;> cases f.toFun y i <;> cases g.toFun x i <;> cases g.toFun y i <;> rfl

/-- Concrete preadditive category `repA3Cat` of `F_2`-representations of `1 -> 2 -> 3`. -/
def repA3Cat : ModCat where
  Obj := RepA3
  Hom := RepA3Hom
  id := fun M => {
    f1 := f2LinId M.d1
    f2 := f2LinId M.d2
    f3 := f2LinId M.d3
    comm1 := fun _ => rfl
    comm2 := fun _ => rfl
  }
  comp := fun {_ _ _} g f => {
    f1 := f2LinComp g.f1 f.f1
    f2 := f2LinComp g.f2 f.f2
    f3 := f2LinComp g.f3 f.f3
    comm1 := fun x => by
      dsimp only [f2LinComp]
      rw [f.comm1, g.comm1]
    comm2 := fun x => by
      dsimp only [f2LinComp]
      rw [f.comm2, g.comm2]
  }
  zero := fun M N => {
    f1 := f2LinZero M.d1 N.d1
    f2 := f2LinZero M.d2 N.d2
    f3 := f2LinZero M.d3 N.d3
    comm1 := fun _ => by
      dsimp only [f2LinZero]
      have h := N.a1.map_add (zeroVec N.d1) (zeroVec N.d1)
      have hz : xorVec (zeroVec N.d1) (zeroVec N.d1) = zeroVec N.d1 := by funext i; rfl
      rw [hz] at h
      funext i
      have hi := congrFun h i
      simp only [xorVec] at hi
      cases hval : N.a1.toFun (zeroVec N.d1) i <;> simp [hval, zeroVec] at hi ⊢
    comm2 := fun _ => by
      dsimp only [f2LinZero]
      have h := N.a2.map_add (zeroVec N.d2) (zeroVec N.d2)
      have hz : xorVec (zeroVec N.d2) (zeroVec N.d2) = zeroVec N.d2 := by funext i; rfl
      rw [hz] at h
      funext i
      have hi := congrFun h i
      simp only [xorVec] at hi
      cases hval : N.a2.toFun (zeroVec N.d2) i <;> simp [hval, zeroVec] at hi ⊢
  }
  add := fun {_ N} f g => {
    f1 := f2LinAdd f.f1 g.f1
    f2 := f2LinAdd f.f2 g.f2
    f3 := f2LinAdd f.f3 g.f3
    comm1 := fun x => by
      dsimp only [f2LinAdd]
      rw [f.comm1, g.comm1, ← N.a1.map_add]
    comm2 := fun x => by
      dsimp only [f2LinAdd]
      rw [f.comm2, g.comm2, ← N.a2.map_add]
  }
  neg := fun f => f
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  add_assoc := fun f g h => by
    simp only [RepA3Hom.mk.injEq, f2LinAdd, F2Lin.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (funext x i; simp only [xorVec, Bool.xor_assoc])
  add_comm := fun f g => by
    simp only [RepA3Hom.mk.injEq, f2LinAdd, F2Lin.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (funext x i; simp only [xorVec, Bool.xor_comm])
  zero_add := fun f => by
    cases f with | mk f1 f2 f3 _ _ =>
    cases f1; cases f2; cases f3
    simp only [RepA3Hom.mk.injEq, f2LinAdd, f2LinZero, F2Lin.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (funext x i; simp only [xorVec, zeroVec, Bool.false_xor])
  add_neg := fun f => by
    simp only [RepA3Hom.mk.injEq, f2LinAdd, f2LinZero, F2Lin.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (funext x i; simp only [xorVec, zeroVec, Bool.xor_self])
  comp_add := fun g f1 f2 => by
    simp only [RepA3Hom.mk.injEq, f2LinComp, f2LinAdd, F2Lin.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (funext x; exact F2Lin.map_add _ _ _)
  add_comp := fun g1 g2 f => rfl
  comp_zero := fun {_ Y _} g => by
    simp only [RepA3Hom.mk.injEq, f2LinComp, f2LinZero, F2Lin.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext _ i
      have h := g.f1.map_add (zeroVec Y.d1) (zeroVec Y.d1)
      have hz : xorVec (zeroVec Y.d1) (zeroVec Y.d1) = zeroVec Y.d1 := by funext j; rfl
      rw [hz] at h
      have hi := congrFun h i
      simp only [xorVec] at hi
      cases hv : g.f1.toFun (zeroVec Y.d1) i <;> simp [hv, zeroVec] at hi ⊢
    · funext _ i
      have h := g.f2.map_add (zeroVec Y.d2) (zeroVec Y.d2)
      have hz : xorVec (zeroVec Y.d2) (zeroVec Y.d2) = zeroVec Y.d2 := by funext j; rfl
      rw [hz] at h
      have hi := congrFun h i
      simp only [xorVec] at hi
      cases hv : g.f2.toFun (zeroVec Y.d2) i <;> simp [hv, zeroVec] at hi ⊢
    · funext _ i
      have h := g.f3.map_add (zeroVec Y.d3) (zeroVec Y.d3)
      have hz : xorVec (zeroVec Y.d3) (zeroVec Y.d3) = zeroVec Y.d3 := by funext j; rfl
      rw [hz] at h
      have hi := congrFun h i
      simp only [xorVec] at hi
      cases hv : g.f3.toFun (zeroVec Y.d3) i <;> simp [hv, zeroVec] at hi ⊢
  zero_comp := fun _ => rfl

-- ============================================================================
-- Section 3: Concrete Indecomposable & Direct-Sum Modules of A_3
-- ============================================================================

/-- Direct sum of two `A_3`-representations. -/
def repDirectSum (M N : RepA3) : RepA3 where
  d1 := M.d1 + N.d1
  d2 := M.d2 + N.d2
  d3 := M.d3 + N.d3
  a1 := {
    toFun := fun x i =>
      if h : i.val < M.d2 then
        M.a1.toFun (fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) ⟨i.val, h⟩
      else
        N.a1.toFun (fun j => x ⟨M.d1 + j.val, Nat.add_lt_add_left j.isLt _⟩)
          ⟨i.val - M.d2, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩
    map_add := fun x y => by
      funext i
      rcases Decidable.em (i.val < M.d2) with h | h
      · simp only [h, ↓reduceDIte, xorVec]
        exact congrFun (M.a1.map_add _ _) ⟨i.val, h⟩
      · simp only [h, ↓reduceDIte, xorVec]
        exact congrFun (N.a1.map_add _ _) ⟨i.val - M.d2, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩
  }
  a2 := {
    toFun := fun x i =>
      if h : i.val < M.d3 then
        M.a2.toFun (fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) ⟨i.val, h⟩
      else
        N.a2.toFun (fun j => x ⟨M.d2 + j.val, Nat.add_lt_add_left j.isLt _⟩)
          ⟨i.val - M.d3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩
    map_add := fun x y => by
      funext i
      rcases Decidable.em (i.val < M.d3) with h | h
      · simp only [h, ↓reduceDIte, xorVec]
        exact congrFun (M.a2.map_add _ _) ⟨i.val, h⟩
      · simp only [h, ↓reduceDIte, xorVec]
        exact congrFun (N.a2.map_add _ _) ⟨i.val - M.d3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩
  }

/-- Simple injective module `S_1 = I_1` (`1 -> 0 -> 0`). -/
def repS1 : RepA3 := ⟨1, 0, 0, f2LinZero 1 0, f2LinZero 0 0⟩

/-- Simple non-projective, non-injective module `S_2` (`0 -> 1 -> 0`). -/
def repS2 : RepA3 := ⟨0, 1, 0, f2LinZero 0 1, f2LinZero 1 0⟩

/-- Simple projective module `S_3 = P_3` (`0 -> 0 -> 1`). -/
def repS3 : RepA3 := ⟨0, 0, 1, f2LinZero 0 0, f2LinZero 0 1⟩

/-- Indecomposable projective-injective module `P_1 = I_3` (`1 -> 1 -> 1`). -/
def repP1 : RepA3 := ⟨1, 1, 1, f2LinId 1, f2LinId 1⟩

/-- Indecomposable projective module `P_2` (`0 -> 1 -> 1`). -/
def repP2 : RepA3 := ⟨0, 1, 1, f2LinZero 0 1, f2LinId 1⟩

/-- Indecomposable injective module `I_2` (`1 -> 1 -> 0`). -/
def repI2 : RepA3 := ⟨1, 1, 0, f2LinId 1, f2LinZero 1 0⟩

/-- Composite modules for concrete positive/negative witnesses. -/
def repS1S3 : RepA3 := repDirectSum repS1 repS3
def repP1S3 : RepA3 := repDirectSum repP1 repS3
def repS1P1 : RepA3 := repDirectSum repS1 repP1
def repP1S2 : RepA3 := repDirectSum repP1 repS2
def repP2I2 : RepA3 := repDirectSum repP2 repI2
def repP1P2 : RepA3 := repDirectSum repP1 repP2
def repP1I2 : RepA3 := repDirectSum repP1 repI2

-- ============================================================================
-- Section 4: Main Theorem
-- ============================================================================

theorem main :
    -- Part 1: Equivalence of factorization through injectives, projectives, and `P -> I`
    (∀ (C : ModCat) (X : C.Obj) (pc : ProjCover C X) (ih : InjHull C X)
       (α : C.Hom pc.syz ih.cosyz),
       (FactorsThroughInj C α ↔ FactorsThroughProj C α) ∧
       (FactorsThroughInj C α ↔ ∃ ψ : C.Hom pc.P ih.I, α = C.comp ih.q (C.comp ψ pc.ι))) ∧
    -- Part 2: Conceptual characterization of i-rigidity via infinitesimal orbit openness
    (∀ (C : ModCat) (X : C.Obj) (pc : ProjCover C X) (ih : InjHull C X),
       IsIRigid C X pc ih ↔ OrbitDiffSurj C X pc ih) ∧
    -- Part 3: Every projective module and every injective module is i-rigid
    (∀ (C : ModCat) (Z : C.Obj), IsZeroObj C Z →
       (∀ (X : C.Obj), IsProj C X → ∀ (ih : InjHull C X),
          ∃ pc : ProjCover C X, pc.syz = Z ∧ pc.P = X ∧ IsIRigid C X pc ih) ∧
       (∀ (X : C.Obj), IsInj C X → ∀ (pc : ProjCover C X),
          ∃ ih : InjHull C X, ih.I = X ∧ ih.cosyz = Z ∧ IsIRigid C X pc ih)) ∧
    -- Part 4: Concrete non-projective, non-injective i-rigid witness `S_2` on `A_3`
    (∃ (pc : ProjCover repA3Cat repS2) (ih : InjHull repA3Cat repS2),
       pc.syz = repS3 ∧ pc.P = repP2 ∧ ih.I = repI2 ∧ ih.cosyz = repS1 ∧
       ¬ IsProj repA3Cat repS2 ∧ ¬ IsInj repA3Cat repS2 ∧ IsIRigid repA3Cat repS2 pc ih) ∧
    -- Part 5: Rigid (`Ext^1 = 0`) yet NOT i-rigid negative witness `S_1 (+) S_3` on `A_3`
    (∃ (pc : ProjCover repA3Cat repS1S3) (ih : InjHull repA3Cat repS1S3),
       pc.syz = repP2 ∧ pc.P = repP1S3 ∧ ih.I = repS1P1 ∧ ih.cosyz = repI2 ∧
       Ext1Zero repA3Cat repS1S3 pc repS1S3 ∧ ¬ IsIRigid repA3Cat repS1S3 pc ih) ∧
    -- Part 6: Necessity of i-rigidity for `(top, soc)` uniqueness: `P_1 (+) S_2` vs `P_2 (+) I_2`
    (∃ (pcY : ProjCover repA3Cat repP1S2) (ihY : InjHull repA3Cat repP1S2)
       (pcZ : ProjCover repA3Cat repP2I2) (ihZ : InjHull repA3Cat repP2I2),
       pcY.P = repP1P2 ∧ pcZ.P = repP1P2 ∧ ihY.I = repP1I2 ∧ ihZ.I = repP1I2 ∧
       IsIRigid repA3Cat repP1S2 pcY ihY ∧ ¬ IsIRigid repA3Cat repP2I2 pcZ ihZ ∧
       (∀ (f : repA3Cat.Hom repP1S2 repP2I2) (g : repA3Cat.Hom repP2I2 repP1S2),
          repA3Cat.comp g f ≠ repA3Cat.id repP1S2)) := by
  sorry

end OMA.S_mo_514150
