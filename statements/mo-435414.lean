import Mathlib.Init

/-!
# MathOverflow 435414: Invariants of objects in Ch(Ab) up to chain homotopy

Source: https://mathoverflow.net/questions/435414
Title: Invariants of objects in Ch(Ab) up to chain homotopy

Formalizes chain complexes over abelian groups, chain homotopy equivalence (`Kom(Ab)`),
homology `H_n`, and additive-functor invariants `H_n(F(-))`:
1. Ordinary homology `H_n` is invariant under chain homotopy equivalence.
2. Every additive functor `F : Ab -> Ab` induces a chain-homotopy invariant `H_n(F(-))`.
3. In `Kom(Ab)`, ordinary homology is NOT a complete invariant: the free resolution
   `resZ2Complex` (`0 -> Z --(*2)--> Z -> 0`) and the concentrated complex `concZ2Complex`
   (`0 -> Z/2Z -> 0`) have isomorphic homology in every degree `n : Int`, yet are NOT
   chain-homotopy equivalent, and are strictly distinguished by the 2-torsion invariant
   `H_0(T_2(-))`.
4. Contrast with `Kom(ab)` (free/projective complexes): any chain map from a bounded-below
   projective complex to an acyclic complex is null-homotopic; in particular, every
   bounded-below acyclic projective complex is contractible. Moreover `Z` is projective
   while `Z/2Z` is not projective.
-/

namespace OMA.S_mo_435414

/-- An abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier -> Carrier -> Carrier
  neg : Carrier -> Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero

/-- Group homomorphism between abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier -> B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Identity homomorphism. -/
def AbHom.id (A : AbGroup) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Composition of group homomorphisms. -/
def AbHom.comp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]

/-- Zero homomorphism. -/
def AbHom.zero (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm

/-- Pointwise addition of homomorphisms. -/
def AbHom.add {A B : AbGroup} (f g : AbHom A B) : AbHom A B where
  toFun x := B.add (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add]
    rw [B.add_assoc, ← B.add_assoc (f.toFun y), B.add_comm (f.toFun y) (g.toFun x),
      B.add_assoc, ← B.add_assoc]

/-- Pointwise negation of a homomorphism. -/
def AbHom.neg {A B : AbGroup} (f : AbHom A B) : AbHom A B where
  toFun x := B.neg (f.toFun x)
  map_add x y := by
    rw [f.map_add]
    have huniq : ∀ u v : B.Carrier, B.add u v = B.zero -> u = B.neg v := by
      intro u v huv
      calc u = B.add B.zero u := (B.zero_add u).symm
        _ = B.add (B.add (B.neg v) v) u := by rw [B.add_left_neg]
        _ = B.add (B.neg v) (B.add v u) := B.add_assoc _ _ _
        _ = B.add (B.neg v) (B.add u v) := by rw [B.add_comm v u]
        _ = B.add (B.neg v) B.zero := by rw [huv]
        _ = B.add B.zero (B.neg v) := B.add_comm _ _
        _ = B.neg v := B.zero_add _
    have hsum : B.add (B.add (B.neg (f.toFun x)) (B.neg (f.toFun y)))
        (B.add (f.toFun x) (f.toFun y)) = B.zero := by
      rw [B.add_assoc, ← B.add_assoc (B.neg (f.toFun y)), B.add_comm (B.neg (f.toFun y)) (f.toFun x),
        B.add_assoc (f.toFun x), B.add_left_neg, B.add_comm (f.toFun x) B.zero, B.zero_add,
        B.add_left_neg]
    exact (huniq _ _ hsum).symm

/-- A chain complex of abelian groups indexed by `Int` with `d_n : C_n -> C_{n-1}`. -/
structure ChainComplex where
  obj : Int -> AbGroup
  d : ∀ n : Int, AbHom (obj n) (obj (n - 1))
  d_comp_d : ∀ (n : Int) (x : (obj n).Carrier),
    (d (n - 1)).toFun ((d n).toFun x) = (obj (n - 1 - 1)).zero

/-- A chain map between chain complexes. -/
structure ChainMap (X Y : ChainComplex) where
  f : ∀ n : Int, AbHom (X.obj n) (Y.obj n)
  comm : ∀ (n : Int) (x : (X.obj n).Carrier),
    (Y.d n).toFun ((f n).toFun x) = (f (n - 1)).toFun ((X.d n).toFun x)

/-- Identity chain map. -/
def ChainMap.id (X : ChainComplex) : ChainMap X X where
  f n := AbHom.id (X.obj n)
  comm _ _ := rfl

/-- Composition of chain maps. -/
def ChainMap.comp {X Y Z : ChainComplex} (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f n := AbHom.comp (g.f n) (f.f n)
  comm n x := by
    dsimp [AbHom.comp]
    rw [g.comm, f.comm]

/-- Zero chain map. -/
def ChainMap.zero (X Y : ChainComplex) : ChainMap X Y where
  f n := AbHom.zero (X.obj n) (Y.obj n)
  comm n _ := by
    dsimp [AbHom.zero]
    have hz : ∀ {A B : AbGroup} (h : AbHom A B), h.toFun A.zero = B.zero := by
      intro A B h
      have h1 : B.add (h.toFun A.zero) (h.toFun A.zero) = h.toFun A.zero := by
        rw [← h.map_add, A.zero_add]
      calc h.toFun A.zero = B.add B.zero (h.toFun A.zero) := (B.zero_add _).symm
        _ = B.add (B.add (B.neg (h.toFun A.zero)) (h.toFun A.zero)) (h.toFun A.zero) := by
            rw [B.add_left_neg]
        _ = B.add (B.neg (h.toFun A.zero)) (B.add (h.toFun A.zero) (h.toFun A.zero)) :=
            B.add_assoc _ _ _
        _ = B.add (B.neg (h.toFun A.zero)) (h.toFun A.zero) := by rw [h1]
        _ = B.zero := B.add_left_neg _
    exact hz (Y.d n)

/-- Chain homotopy between `f, g : X -> Y`: maps `h_n : X_n -> Y_{n+1}` with
`f_n - g_n = d_{n+1} h_n + h_{n-1} d_n`. -/
def ChainHomotopy {X Y : ChainComplex} (f g : ChainMap X Y) : Prop :=
  ∃ h : ∀ n : Int, AbHom (X.obj n) (Y.obj (n + 1)),
    ∀ (n : Int) (x : (X.obj n).Carrier),
      (Y.obj n).add ((f.f n).toFun x) ((Y.obj n).neg ((g.f n).toFun x)) =
      (Y.obj n).add
        ((Y.d (n + 1)).toFun ((h n).toFun x) |> fun y =>
          cast (congrArg (fun k => (Y.obj k).Carrier) (by omega : n + 1 - 1 = n)) y)
        ((h (n - 1)).toFun ((X.d n).toFun x) |> fun y =>
          cast (congrArg (fun k => (Y.obj k).Carrier) (by omega : n - 1 + 1 = n)) y)

/-- Chain homotopy equivalence (isomorphism in `Kom(Ab)`). -/
def ChainHomotopyEquiv (X Y : ChainComplex) : Prop :=
  ∃ (f : ChainMap X Y) (g : ChainMap Y X),
    ChainHomotopy (ChainMap.comp g f) (ChainMap.id X) ∧
    ChainHomotopy (ChainMap.comp f g) (ChainMap.id Y)

/-- Cycle predicate in degree `n`: `d_n x = 0`. -/
def IsCycle (X : ChainComplex) (n : Int) (x : (X.obj n).Carrier) : Prop :=
  (X.d n).toFun x = (X.obj (n - 1)).zero

/-- Boundary equivalence relation on cycles in degree `n`:
`x ~ y` iff `x - y = d_{n+1} w` for some `w : X_{n+1}`. -/
def Homologous (X : ChainComplex) (n : Int)
    (x y : { z : (X.obj n).Carrier // IsCycle X n z }) : Prop :=
  ∃ w : (X.obj (n + 1)).Carrier,
    (X.obj n).add x.val ((X.obj n).neg y.val) =
      cast (congrArg (fun k => (X.obj k).Carrier) (by omega : n + 1 - 1 = n))
        ((X.d (n + 1)).toFun w)

/-- The `n`-th homology group `H_n(X)` as a quotient of `n`-cycles by `n`-boundaries. -/
def Homology (X : ChainComplex) (n : Int) : Type :=
  Quot (Homologous X n)

/-- Isomorphism (bijection) between `H_n(X)` and `H_n(Y)`. -/
structure HomologyIso (X Y : ChainComplex) (n : Int) where
  toFun : Homology X n -> Homology Y n
  invFun : Homology Y n -> Homology X n
  left_inv : ∀ a : Homology X n, invFun (toFun a) = a
  right_inv : ∀ b : Homology Y n, toFun (invFun b) = b

/-- An additive functor `F : Ab -> Ab`. -/
structure AddFunctor where
  obj : AbGroup -> AbGroup
  map : ∀ {A B : AbGroup}, AbHom A B -> AbHom (obj A) (obj B)
  map_id : ∀ (A : AbGroup) (x : (obj A).Carrier), (map (AbHom.id A)).toFun x = x
  map_comp : ∀ {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) (x : (obj A).Carrier),
    (map (AbHom.comp g f)).toFun x = (map g).toFun ((map f).toFun x)
  map_add : ∀ {A B : AbGroup} (f g : AbHom A B) (x : (obj A).Carrier),
    (map (AbHom.add f g)).toFun x = (obj B).add ((map f).toFun x) ((map g).toFun x)
  map_neg : ∀ {A B : AbGroup} (f : AbHom A B) (x : (obj A).Carrier),
    (map (AbHom.neg f)).toFun x = (obj B).neg ((map f).toFun x)
  map_zero : ∀ (A B : AbGroup) (x : (obj A).Carrier),
    (map (AbHom.zero A B)).toFun x = (obj B).zero

/-- Applying an additive functor degreewise to a chain complex. -/
def applyFunctor (F : AddFunctor) (X : ChainComplex) : ChainComplex where
  obj n := F.obj (X.obj n)
  d n := F.map (X.d n)
  d_comp_d n x := by
    rw [← F.map_comp]
    have h0 : AbHom.comp (X.d (n - 1)) (X.d n) = AbHom.zero (X.obj n) (X.obj (n - 1 - 1)) := by
      cases h1 : AbHom.comp (X.d (n - 1)) (X.d n) with
      | mk tf ma =>
        have htf : tf = (fun _ => (X.obj (n - 1 - 1)).zero) := by
          funext y
          have := X.d_comp_d n y
          have h2 : tf y = (X.d (n - 1)).toFun ((X.d n).toFun y) := by
            exact congrFun (congrArg AbHom.toFun h1.symm) y
          rw [h2, this]
        subst htf
        rfl
    rw [h0, F.map_zero]

/-- The 2-torsion subgroup `A[2] = { a in A | a + a = 0 }`. -/
def torsion2Group (A : AbGroup) : AbGroup where
  Carrier := { a : A.Carrier // A.add a a = A.zero }
  zero := ⟨A.zero, A.zero_add A.zero⟩
  add x y := ⟨A.add x.val y.val, by
    rw [A.add_assoc, ← A.add_assoc y.val, A.add_comm y.val x.val, A.add_assoc x.val,
      y.property, A.add_comm x.val A.zero, A.zero_add, x.property]⟩
  neg x := ⟨A.neg x.val, by
    have h : A.add (A.add (A.neg x.val) (A.neg x.val)) (A.add x.val x.val) = A.zero := by
      rw [A.add_assoc, ← A.add_assoc (A.neg x.val) x.val, A.add_left_neg, A.zero_add,
        A.add_left_neg]
    rw [x.property, A.add_comm _ A.zero, A.zero_add] at h
    exact h⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (A.zero_add x.val)
  add_comm x y := Subtype.ext (A.add_comm x.val y.val)
  add_left_neg x := Subtype.ext (A.add_left_neg x.val)

/-- The 2-torsion additive functor `T_2(A) = A[2]`. -/
def torsion2Functor : AddFunctor where
  obj := torsion2Group
  map {A B} f := {
    toFun := fun x => ⟨f.toFun x.val, by
      rw [← f.map_add, x.property]
      have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
        rw [← f.map_add, A.zero_add]
      calc f.toFun A.zero = B.add B.zero (f.toFun A.zero) := (B.zero_add _).symm
        _ = B.add (B.add (B.neg (f.toFun A.zero)) (f.toFun A.zero)) (f.toFun A.zero) := by
            rw [B.add_left_neg]
        _ = B.add (B.neg (f.toFun A.zero)) (B.add (f.toFun A.zero) (f.toFun A.zero)) :=
            B.add_assoc _ _ _
        _ = B.add (B.neg (f.toFun A.zero)) (f.toFun A.zero) := by rw [h1]
        _ = B.zero := B.add_left_neg _⟩
    map_add := fun x y => Subtype.ext (f.map_add x.val y.val)
  }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  map_add _ _ _ := rfl
  map_neg _ _ := rfl
  map_zero _ _ _ := rfl

/-- The trivial abelian group `0`. -/
def zeroAbGroup : AbGroup where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

/-- The additive group of integers `Z`. -/
def intAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add a b := a + b
  neg a := -a
  add_assoc a b c := by omega
  zero_add a := by omega
  add_comm a b := by omega
  add_left_neg a := by omega

/-- The cyclic group `Z/2Z` represented by `Bool` with XOR. -/
def zmod2AbGroup : AbGroup where
  Carrier := Bool
  zero := false
  add a b := xor a b
  neg a := a
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_left_neg a := by cases a <;> rfl

/-- The zero chain complex `0`. -/
def zeroComplex : ChainComplex where
  obj _ := zeroAbGroup
  d _ := AbHom.zero zeroAbGroup zeroAbGroup
  d_comp_d _ _ := rfl

/-- Degree-`n` group of `resZ2Complex`: `Z` in degrees 0 and 1, `0` otherwise. -/
def resZ2Obj : Int -> AbGroup
  | 0 => intAbGroup
  | 1 => intAbGroup
  | _ => zeroAbGroup

/-- Differential `d_n` of `resZ2Complex`: multiplication by 2 in degree 1, zero otherwise. -/
def resZ2D : ∀ n : Int, AbHom (resZ2Obj n) (resZ2Obj (n - 1))
  | 1 =>
    { toFun := fun (x : Int) => x + x
      map_add := fun (x y : Int) => by show (x + y) + (x + y) = (x + x) + (y + y); omega }
  | _ => AbHom.zero _ _

/-- The free resolution `0 -> Z --(*2)--> Z -> 0` of `Z/2Z` (in degrees 1 and 0). -/
def resZ2Complex : ChainComplex where
  obj := resZ2Obj
  d := resZ2D
  d_comp_d n x := by
    by_cases h1 : n = 1
    · subst h1; rfl
    · have hd0 : (resZ2D n).toFun x = (resZ2Obj (n - 1)).zero := by
        unfold resZ2D
        split
        · exact False.elim (h1 rfl)
        · rfl
      rw [hd0]
      let g := resZ2D (n - 1)
      let A := resZ2Obj (n - 1)
      let B := resZ2Obj (n - 1 - 1)
      have hz : B.add (g.toFun A.zero) (g.toFun A.zero) = g.toFun A.zero := by
        rw [← g.map_add, A.zero_add]
      calc g.toFun A.zero = B.add B.zero (g.toFun A.zero) := (B.zero_add _).symm
        _ = B.add (B.add (B.neg (g.toFun A.zero)) (g.toFun A.zero)) (g.toFun A.zero) := by
            rw [B.add_left_neg]
        _ = B.add (B.neg (g.toFun A.zero)) (B.add (g.toFun A.zero) (g.toFun A.zero)) :=
            B.add_assoc _ _ _
        _ = B.add (B.neg (g.toFun A.zero)) (g.toFun A.zero) := by rw [hz]
        _ = B.zero := B.add_left_neg _

/-- The concentrated complex `0 -> Z/2Z -> 0` (in degree 0). -/
def concZ2Complex : ChainComplex where
  obj
    | 0 => zmod2AbGroup
    | _ => zeroAbGroup
  d _ := AbHom.zero _ _
  d_comp_d _ _ := rfl

/-- Projectivity of an abelian group: every homomorphism into a quotient/surjective target lifts. -/
def IsProjective (P : AbGroup) : Prop :=
  ∀ (A B : AbGroup) (p : AbHom A B) (f : AbHom P B),
    (∀ b : B.Carrier, ∃ a : A.Carrier, p.toFun a = b) ->
    ∃ g : AbHom P A, ∀ x : P.Carrier, p.toFun (g.toFun x) = f.toFun x

/-- A chain complex is acyclic iff every cycle is a boundary. -/
def IsAcyclic (X : ChainComplex) : Prop :=
  ∀ (n : Int) (z : (X.obj n).Carrier),
    IsCycle X n z ->
    ∃ w : (X.obj (n + 1)).Carrier,
      cast (congrArg (fun k => (X.obj k).Carrier) (by omega : n + 1 - 1 = n))
        ((X.d (n + 1)).toFun w) = z

/-- A chain complex is bounded below (at 0) and projective iff `P_n = 0` for `n < 0` and
every `P_n` is projective. -/
def IsBoundedBelowProjective (P : ChainComplex) : Prop :=
  (∀ n : Int, n < 0 -> ∀ x : (P.obj n).Carrier, x = (P.obj n).zero) ∧
  (∀ n : Int, IsProjective (P.obj n))

/--
Main theorem for MathOverflow 435414:
1. Ordinary homology `H_n` is invariant under chain homotopy equivalence in `Kom(Ab)`.
2. Every additive functor `F : Ab -> Ab` preserves chain homotopy equivalence and yields
   chain-homotopy invariants `H_n(F(-))`.
3. Ordinary homology is NOT a complete invariant in `Kom(Ab)`: `resZ2Complex` and
   `concZ2Complex` have isomorphic homology in every degree `n : Int`, yet are NOT
   chain-homotopy equivalent, and are strictly distinguished by the 2-torsion invariant
   `H_0(T_2(-))`.
4. Contrast with `Kom(ab)` (projective/free complexes): every chain map from a bounded-below
   projective complex to an acyclic complex is null-homotopic; every bounded-below acyclic
   projective complex is contractible; and `Z` is projective while `Z/2Z` is not projective.
-/
theorem main :
    (∀ (X Y : ChainComplex), ChainHomotopyEquiv X Y ->
      ∀ n : Int, Nonempty (HomologyIso X Y n)) ∧
    (∀ (F : AddFunctor) (X Y : ChainComplex), ChainHomotopyEquiv X Y ->
      ChainHomotopyEquiv (applyFunctor F X) (applyFunctor F Y) ∧
      ∀ n : Int, Nonempty (HomologyIso (applyFunctor F X) (applyFunctor F Y) n)) ∧
    ((∀ n : Int, Nonempty (HomologyIso resZ2Complex concZ2Complex n)) ∧
      ¬ ChainHomotopyEquiv resZ2Complex concZ2Complex ∧
      ¬ Nonempty (HomologyIso (applyFunctor torsion2Functor resZ2Complex)
        (applyFunctor torsion2Functor concZ2Complex) 0)) ∧
    ((∀ (P Q : ChainComplex) (f : ChainMap P Q),
        IsBoundedBelowProjective P -> IsAcyclic Q ->
        ChainHomotopy f (ChainMap.zero P Q)) ∧
      (∀ P : ChainComplex,
        IsBoundedBelowProjective P -> IsAcyclic P ->
        ChainHomotopyEquiv P zeroComplex) ∧
      IsProjective intAbGroup ∧ ¬ IsProjective zmod2AbGroup) := by
  sorry

end OMA.S_mo_435414
