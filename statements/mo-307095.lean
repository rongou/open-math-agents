import Mathlib.Logic.Basic

namespace OMA.S_mo_307095

structure AbGroup (G : Type) where
  add : G -> G -> G
  zero : G
  neg : G -> G
  add_assoc : forall a b c, add (add a b) c = add a (add b c)
  zero_add : forall a, add zero a = a
  add_zero : forall a, add a zero = a
  add_left_neg : forall a, add (neg a) a = zero
  add_comm : forall a b, add a b = add b a

structure AbHom {G H : Type} (AG : AbGroup G) (AH : AbGroup H) where
  toFun : G -> H
  map_add : forall a b, toFun (AG.add a b) = AH.add (toFun a) (toFun b)
  map_zero : toFun AG.zero = AH.zero

structure CochainComplex where
  obj : Int -> Type
  ab : forall n, AbGroup (obj n)
  d : forall n, AbHom (ab n) (ab (n + 1))
  d_sq : forall n (x : obj n), (d (n + 1)).toFun ((d n).toFun x) = (ab ((n + 1) + 1)).zero

structure ChainMap (X Y : CochainComplex) where
  f : forall n, AbHom (X.ab n) (Y.ab n)
  comm : forall n (x : X.obj n),
    (f (n + 1)).toFun ((X.d n).toFun x) = (Y.d n).toFun ((f n).toFun x)

def IsShortExact (K A I : CochainComplex) (u : ChainMap K A) (p : ChainMap A I) : Prop :=
  forall n,
    (forall x y, (u.f n).toFun x = (u.f n).toFun y -> x = y) /\
    (forall z, exists a, (p.f n).toFun a = z) /\
    (forall a, (p.f n).toFun a = (I.ab n).zero <-> exists k, (u.f n).toFun k = a)

def IsCocycle (X : CochainComplex) (n : Int) (x : X.obj n) : Prop :=
  (X.d n).toFun x = (X.ab (n + 1)).zero

def IsCoboundary (X : CochainComplex) (n : Int) (x : X.obj n) : Prop :=
  exists y : X.obj (n - 1), (Int.sub_add_cancel n 1 ▸ (X.d (n - 1)).toFun y) = x

def CohomEq (X : CochainComplex) (n : Int) (x1 x2 : X.obj n) : Prop :=
  IsCoboundary X n ((X.ab n).add x1 ((X.ab n).neg x2))

def VanishesH (X : CochainComplex) (n : Int) : Prop :=
  forall x, IsCocycle X n x -> IsCoboundary X n x

def NonzeroH (X : CochainComplex) (n : Int) : Prop :=
  exists x, IsCocycle X n x /\ ¬ IsCoboundary X n x

def HSurjective (X Y : CochainComplex) (m : ChainMap X Y) (n : Int) : Prop :=
  forall y, IsCocycle Y n y ->
    exists x, IsCocycle X n x /\ CohomEq Y n ((m.f n).toFun x) y

def HInjective (X Y : CochainComplex) (m : ChainMap X Y) (n : Int) : Prop :=
  forall x, IsCocycle X n x ->
    IsCoboundary Y n ((m.f n).toFun x) -> IsCoboundary X n x

def HImageMatches (A I B : CochainComplex) (p : ChainMap A I) (q : ChainMap I B) (n : Int) : Prop :=
  (forall y, IsCocycle I n y ->
    exists a, IsCocycle A n a /\ CohomEq B n ((q.f n).toFun ((p.f n).toFun a)) ((q.f n).toFun y)) /\
  HInjective I B q n

-- Concrete Z-module AbGroup and Zero AbGroup
def intAb : AbGroup Int where
  add := Int.add
  zero := 0
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

def zeroAb : AbGroup Unit where
  add _ _ := ()
  zero := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

-- Counterexample 1: Projective f : P^1 -> pt, i : A^1 -> P^1, M = Z_{A^1}[1]
-- K = Z_infty[0] (deg 0), I = Rf_* IC_{P^1} (deg -1, +1), C = Z_infty[0] (deg 0)
-- A = Rf_* i_! M (deg -1 -> 0 id, deg +1: Z), B = Rf_* i_* M (deg -1: Z, deg 0 -> +1 id)
def p1Obj (active : Int -> Bool) (n : Int) : Type :=
  if active n then Int else Unit

def p1Ab (active : Int -> Bool) (n : Int) : AbGroup (p1Obj active n) := by
  unfold p1Obj
  cases active n
  · exact zeroAb
  · exact intAb

def p1K : CochainComplex where
  obj := p1Obj (fun n => n == 0)
  ab := p1Ab (fun n => n == 0)
  d n := {
    toFun := fun _ => (p1Ab (fun k => k == 0) (n + 1)).zero
    map_add := fun _ _ => ((p1Ab (fun k => k == 0) (n + 1)).zero_add _).symm
    map_zero := rfl
  }
  d_sq _ _ := rfl

def p1I : CochainComplex where
  obj := p1Obj (fun n => n == -1 || n == 1)
  ab := p1Ab (fun n => n == -1 || n == 1)
  d n := {
    toFun := fun _ => (p1Ab (fun k => k == -1 || k == 1) (n + 1)).zero
    map_add := fun _ _ => ((p1Ab (fun k => k == -1 || k == 1) (n + 1)).zero_add _).symm
    map_zero := rfl
  }
  d_sq _ _ := rfl

def p1A_dFun (n : Int) : p1Obj (fun k => k == -1 || k == 0 || k == 1) n ->
    p1Obj (fun k => k == -1 || k == 0 || k == 1) (n + 1) :=
  if h : n = -1 then
    fun x => by
      subst h
      exact x
  else
    fun _ => (p1Ab (fun k => k == -1 || k == 0 || k == 1) (n + 1)).zero

def p1A : CochainComplex where
  obj := p1Obj (fun k => k == -1 || k == 0 || k == 1)
  ab := p1Ab (fun k => k == -1 || k == 0 || k == 1)
  d n := {
    toFun := p1A_dFun n
    map_add := fun a b => by
      unfold p1A_dFun
      by_cases h : n = -1
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
        exact ((p1Ab (fun k => k == -1 || k == 0 || k == 1) (n + 1)).zero_add _).symm
    map_zero := by
      unfold p1A_dFun
      by_cases h : n = -1
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  d_sq n x := by
    unfold p1A_dFun
    by_cases h : n = -1
    · subst h
      have h1 : ¬ ((-1 : Int) + 1 = -1) := by decide
      simp only [h1, ↓reduceDIte]
    · by_cases h1 : n + 1 = -1
      · have hn : n = -2 := by omega
        subst hn
        rfl
      · simp only [h1, ↓reduceDIte]

def p1B_dFun (n : Int) : p1Obj (fun k => k == -1 || k == 0 || k == 1) n ->
    p1Obj (fun k => k == -1 || k == 0 || k == 1) (n + 1) :=
  if h : n = 0 then
    fun x => by
      subst h
      exact x
  else
    fun _ => (p1Ab (fun k => k == -1 || k == 0 || k == 1) (n + 1)).zero

def p1B : CochainComplex where
  obj := p1Obj (fun k => k == -1 || k == 0 || k == 1)
  ab := p1Ab (fun k => k == -1 || k == 0 || k == 1)
  d n := {
    toFun := p1B_dFun n
    map_add := fun a b => by
      unfold p1B_dFun
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
        exact ((p1Ab (fun k => k == -1 || k == 0 || k == 1) (n + 1)).zero_add _).symm
    map_zero := by
      unfold p1B_dFun
      by_cases h : n = 0
      · subst h; rfl
      · simp only [h, ↓reduceDIte]
  }
  d_sq n x := by
    unfold p1B_dFun
    by_cases h : n = 0
    · subst h
      have h1 : ¬ ((0 : Int) + 1 = 0) := by decide
      simp only [h1, ↓reduceDIte]
    · by_cases h1 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn
        rfl
      · simp only [h1, ↓reduceDIte]

theorem main :
    -- Part 1: Exactness / vanishing-obstruction criterion for H^n(I) = Im(H^n(A) -> H^n(B))
    (forall (K A I B C : CochainComplex)
        (u : ChainMap K A) (p : ChainMap A I) (q : ChainMap I B) (v : ChainMap B C) (n : Int),
      IsShortExact K A I u p ->
      IsShortExact I B C q v ->
      (VanishesH K (n + 1) -> HSurjective A I p n) /\
      (VanishesH C (n - 1) -> HInjective I B q n) /\
      (VanishesH K (n + 1) -> VanishesH C (n - 1) -> HImageMatches A I B p q n)) /\
    -- Part 2: Concrete projective failure for f : P^1 -> pt, i : A^1 -> P^1, M = Z_{A^1}[1]:
    -- Short exact sequences 0 -> K -> A -> I -> 0 and 0 -> I -> B -> C -> 0 exist,
    -- yet H^{-1}(I) != 0 while H^{-1}(A) = 0, and H^{+1}(I) != 0 while H^{+1}(B) = 0
    -- (so H^k(I) != Im(H^k(A) -> H^k(B)) in degrees k = -1 and k = +1)
    (exists (u : ChainMap p1K p1A) (p : ChainMap p1A p1I)
            (q : ChainMap p1I p1B) (v : ChainMap p1B p1K),
      IsShortExact p1K p1A p1I u p /\
      IsShortExact p1I p1B p1K q v /\
      VanishesH p1A (-1) /\ NonzeroH p1I (-1) /\ ¬ HImageMatches p1A p1I p1B p q (-1) /\
      VanishesH p1B 1 /\ NonzeroH p1I 1 /\ ¬ HImageMatches p1A p1I p1B p q 1) /\
    -- Part 3: Even assuming BOTH Rf_* i_! M and Rf_* i_* M are concentrated in degree 0
    -- (not complexes, i.e., H^k(A) = 0 and H^k(B) = 0 for all k != 0), the formula STILL fails
    -- whenever H^1(K) != 0 or H^{-1}(C) != 0
    (exists (K A I B C : CochainComplex)
            (u : ChainMap K A) (p : ChainMap A I) (q : ChainMap I B) (v : ChainMap B C),
      IsShortExact K A I u p /\
      IsShortExact I B C q v /\
      (forall k, k ≠ 0 -> VanishesH A k) /\
      (forall k, k ≠ 0 -> VanishesH B k) /\
      NonzeroH I 0 /\
      ¬ HImageMatches A I B p q 0) := by
  sorry

end OMA.S_mo_307095
