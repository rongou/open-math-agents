import OMAStatements.S_mo_153204

/- Crux.
∃ (W : SingleSortedWeakOmega) (A B D E F : W.Ob)
    (k : Hom W.toSingleSortedGlobular E F) (h : Hom W.toSingleSortedGlobular D E)
    (g : Hom W.toSingleSortedGlobular B D) (f : Hom W.toSingleSortedGlobular A B),
    (W.comp (W.assoc k h (W.comp g f)) (W.assoc (W.comp k h) g f)).val ≠
      (W.comp (W.hcomp (W.id k.val) (W.assoc h g f))
        (W.comp (W.assoc k (W.comp h g) f) (W.hcomp (W.assoc k h g) (W.id f.val)))).val ∧
    stasheffK5Lhs true true true true false ≠ stasheffK5Rhs true true true true false
-/

open OMA.S_mo_153204

private def reindexHom {C : SingleSortedGlobular} {A B A' B' : C.Ob}
    (eA : A = A') (eB : B = B') (f : Hom C A B) : Hom C A' B' :=
  ⟨f.val, f.isArr, f.dom_eq.trans eA, f.cod_eq.trans eB⟩

private theorem reindexComp {C : SingleSortedCat} {A B D A' B' D' : C.Ob}
    (eA : A = A') (eB : B = B') (eD : D = D')
    (g : Hom C.toSingleSortedGlobular B D) (f : Hom C.toSingleSortedGlobular A B) :
    (C.comp (reindexHom eB eD g) (reindexHom eA eB f)).val = (C.comp g f).val := by
  cases eA
  cases eB
  cases eD
  rfl

private structure TreeNode (C : SingleSortedCat) where
  left : C.Ob
  right : C.Ob
  forward : Hom C.toSingleSortedGlobular left right
  backward : Hom C.toSingleSortedGlobular right left

private def TreeNode.endpoint {C : SingleSortedCat} (v : TreeNode C) : Bool → C.Ob
  | false => v.left
  | true => v.right

private def TreeNode.targets {C : SingleSortedCat} (v : TreeNode C) : Bool → C.Ob × C.Ob
  | false => ((C.comp v.backward v.forward).val, (C.id v.left).val)
  | true => ((C.comp v.forward v.backward).val, (C.id v.right).val)

private def unfoldTree {C : SingleSortedCat} {S : Type}
    (node : S → TreeNode C) (step : S → Bool → S)
    (nextLeft : ∀ s b, (node (step s b)).left = ((node s).targets b).1)
    (nextRight : ∀ s b, (node (step s b)).right = ((node s).targets b).2)
    (root : S) : TreeEquiv C (node root).left (node root).right := by
  let state := fun t : List Bool => t.foldl step root
  let read : List Bool → C.Ob
    | [] => (node root).left
    | b :: r => (node (state r.reverse)).endpoint b
  let X := fun t : List Bool => read t.reverse
  have xSnoc (t : List Bool) (b : Bool) :
      X (t ++ [b]) = (node (state t)).endpoint b := by
    simp [X, read, List.reverse_append]
  have stateSnoc (t : List Bool) (b : Bool) : state (t ++ [b]) = step (state t) b := by
    simp [state, List.foldl_append]
  have leftEndpoint (t : List Bool) : (node (state t)).left = X (t ++ [false]) :=
    (xSnoc t false).symm
  have rightEndpoint (t : List Bool) : (node (state t)).right = X (t ++ [true]) :=
    (xSnoc t true).symm
  have leftChild (t : List Bool) (b : Bool) :
      X (t ++ [b, false]) = ((node (state t)).targets b).1 := calc
    X (t ++ [b, false]) = X ((t ++ [b]) ++ [false]) := by rw [List.append_assoc]; rfl
    _ = (node (state (t ++ [b]))).left := xSnoc _ false
    _ = _ := by rw [stateSnoc]; exact nextLeft _ _
  have rightChild (t : List Bool) (b : Bool) :
      X (t ++ [b, true]) = ((node (state t)).targets b).2 := calc
    X (t ++ [b, true]) = X ((t ++ [b]) ++ [true]) := by rw [List.append_assoc]; rfl
    _ = (node (state (t ++ [b]))).right := xSnoc _ true
    _ = _ := by rw [stateSnoc]; exact nextRight _ _
  refine {
    X := X
    root0 := rfl
    root1 := rfl
    f0 := fun t => reindexHom (leftEndpoint t) (rightEndpoint t) (node (state t)).forward
    f1 := fun t => reindexHom (rightEndpoint t) (leftEndpoint t) (node (state t)).backward
    child00 := ?_
    child01 := ?_
    child10 := ?_
    child11 := ?_
  }
  · intro t
    rw [reindexComp]
    exact leftChild t false
  · intro t
    exact (rightChild t false).trans (congrArg (fun a => (C.id a).val) (leftEndpoint t))
  · intro t
    rw [reindexComp]
    exact leftChild t true
  · intro t
    exact (rightChild t true).trans (congrArg (fun a => (C.id a).val) (rightEndpoint t))

private inductive TaggedCell where
  | point
  | edge (tag : Bool) (source target : TaggedCell)

private def taggedParallel : TaggedCell → TaggedCell → Prop
  | .point, .point => True
  | .edge _ a b, .edge _ c d => a = c ∧ b = d
  | _, _ => False

private theorem taggedParallelRefl (a : TaggedCell) : taggedParallel a a := by
  cases a
  · trivial
  · exact ⟨rfl, rfl⟩

private theorem taggedParallelSymm {a b : TaggedCell} :
    taggedParallel a b → taggedParallel b a := by
  cases a <;> cases b <;> intro h
  · trivial
  · exact h
  · exact h
  · exact ⟨h.1.symm, h.2.symm⟩

private theorem taggedParallelTrans {a b c : TaggedCell} :
    taggedParallel a b → taggedParallel b c → taggedParallel a c := by
  cases a <;> cases b <;> cases c <;> intro h j
  · trivial
  · exact j
  · exact h.elim
  · exact h
  · exact h
  · exact h.elim
  · exact j
  · exact ⟨h.1.trans j.1, h.2.trans j.2⟩

private def taggedGlob : SingleSortedGlobular where
  Ob := TaggedCell
  IsArrow
    | .point => False
    | .edge _ a b => taggedParallel a b
  dom
    | .point, h => h.elim
    | .edge _ a _, _ => a
  cod
    | .point, h => h.elim
    | .edge _ _ b, _ => b
  globular := by
    intro x hx hs ht
    cases x with
    | point => exact hx.elim
    | edge bit a b =>
      cases a with
      | point => exact hs.elim
      | edge aBit aSrc aTgt =>
        cases b with
        | point => exact ht.elim
        | edge bBit bSrc bTgt => exact hx

private def taggedBit : TaggedCell → Bool
  | .point => false
  | .edge bit _ _ => bit

private def taggedHom (bit : Bool) {a b : TaggedCell} (p : taggedParallel a b) :
    Hom taggedGlob a b :=
  ⟨.edge bit a b, p, rfl, rfl⟩

private theorem taggedHomVal {a b : TaggedCell} (f : Hom taggedGlob a b) :
    f.val = .edge (taggedBit f.val) a b := by
  obtain ⟨x, hx, ha, hb⟩ := f
  cases x with
  | point => exact hx.elim
  | edge bit u v =>
    change u = a at ha
    change v = b at hb
    cases ha
    cases hb
    rfl

private theorem taggedHomEnds {a b : TaggedCell} (f : Hom taggedGlob a b) :
    taggedParallel a b := by
  have hf := f.isArr
  rw [taggedHomVal f] at hf
  exact hf

private theorem taggedHomParallel {a b : TaggedCell} (f g : Hom taggedGlob a b) :
    taggedParallel f.val g.val := by
  rw [taggedHomVal f, taggedHomVal g]
  exact ⟨rfl, rfl⟩

private def taggedCat : SingleSortedCat where
  toSingleSortedGlobular := taggedGlob
  id a := taggedHom false (taggedParallelRefl a)
  comp g f :=
    taggedHom (xor (taggedBit g.val) (taggedBit f.val))
      (taggedParallelTrans (taggedHomEnds f) (taggedHomEnds g))

private def TaggedPair := { ab : TaggedCell × TaggedCell // taggedParallel ab.1 ab.2 }

private def taggedNode (s : TaggedPair) : TreeNode taggedCat where
  left := s.val.1
  right := s.val.2
  forward := taggedHom false s.property
  backward := taggedHom false (taggedParallelSymm s.property)

private def taggedStep (s : TaggedPair) (b : Bool) : TaggedPair :=
  ⟨(taggedNode s).targets b, by
    cases b
    · exact taggedHomParallel (taggedCat.comp (taggedNode s).backward (taggedNode s).forward)
        (taggedCat.id (taggedNode s).left)
    · exact taggedHomParallel (taggedCat.comp (taggedNode s).forward (taggedNode s).backward)
        (taggedCat.id (taggedNode s).right)⟩

private def taggedTree {a b : TaggedCell} (p : taggedParallel a b) : TreeEquiv taggedCat a b :=
  unfoldTree taggedNode taggedStep (fun _ _ => rfl) (fun _ _ => rfl) ⟨(a, b), p⟩

private def taggedOmega : SingleSortedWeakOmega where
  toSingleSortedCat := taggedCat
  hcomp := fun {_ _ _ g1 g2 f1 f2} beta alpha =>
    taggedHom (xor (taggedBit beta.val) (taggedBit alpha.val))
      (taggedHomParallel (taggedCat.comp g1 f1) (taggedCat.comp g2 f2))
  assoc h g f :=
    taggedHom true
      (taggedHomParallel (taggedCat.comp (taggedCat.comp h g) f)
        (taggedCat.comp h (taggedCat.comp g f)))
  leftUnit := fun {_ b} f =>
    taggedHom false (taggedHomParallel (taggedCat.comp (taggedCat.id b) f) f)
  rightUnit := fun {a _} f =>
    taggedHom false (taggedHomParallel (taggedCat.comp f (taggedCat.id a)) f)
  assoc_equiv _ _ _ := ⟨taggedTree (taggedHomParallel _ _)⟩
  leftUnit_equiv _ := ⟨taggedTree (taggedHomParallel _ _)⟩
  rightUnit_equiv _ := ⟨taggedTree (taggedHomParallel _ _)⟩
  pentagon_equiv _ _ _ _ := ⟨taggedTree (taggedHomParallel _ _)⟩
  triangle_equiv _ _ := ⟨taggedTree (taggedHomParallel _ _)⟩

private def treeBranch {C : SingleSortedCat} {A B : C.Ob}
    (T : TreeEquiv C A B) (b : Bool) :
    TreeEquiv C (T.X [b, false]) (T.X [b, true]) where
  X t := T.X (b :: t)
  root0 := rfl
  root1 := rfl
  f0 t := T.f0 (b :: t)
  f1 t := T.f1 (b :: t)
  child00 t := T.child00 (b :: t)
  child01 t := T.child01 (b :: t)
  child10 t := T.child10 (b :: t)
  child11 t := T.child11 (b :: t)

private def treeJoin {C : SingleSortedCat} {A B : C.Ob}
    (f : Hom C.toSingleSortedGlobular A B) (g : Hom C.toSingleSortedGlobular B A)
    (L : TreeEquiv C (C.comp g f).val (C.id A).val)
    (R : TreeEquiv C (C.comp f g).val (C.id B).val) : TreeEquiv C A B := by
  let State := Option (Σ a b : C.Ob, TreeEquiv C a b × List Bool)
  let node : State → TreeNode C
    | none => ⟨A, B, f, g⟩
    | some ⟨_, _, T, t⟩ => ⟨T.X (t ++ [false]), T.X (t ++ [true]), T.f0 t, T.f1 t⟩
  let step : State → Bool → State
    | none, false => some ⟨_, _, L, []⟩
    | none, true => some ⟨_, _, R, []⟩
    | some ⟨a, b, T, t⟩, i => some ⟨a, b, T, t ++ [i]⟩
  refine unfoldTree node step ?_ ?_ none
  · intro s i
    cases s with
    | none =>
      cases i
      · exact L.root0
      · exact R.root0
    | some s =>
      obtain ⟨a, b, T, t⟩ := s
      cases i
      · exact (congrArg T.X (List.append_assoc t [false] [false])).trans (T.child00 t)
      · exact (congrArg T.X (List.append_assoc t [true] [false])).trans (T.child10 t)
  · intro s i
    cases s with
    | none =>
      cases i
      · exact L.root1
      · exact R.root1
    | some s =>
      obtain ⟨a, b, T, t⟩ := s
      cases i
      · exact (congrArg T.X (List.append_assoc t [false] [true])).trans (T.child01 t)
      · exact (congrArg T.X (List.append_assoc t [true] [true])).trans (T.child11 t)

private theorem treeCharacterization (C : SingleSortedCat) (A B : C.Ob) :
    Nonempty (TreeEquiv C A B) ↔
      ∃ (f : Hom C.toSingleSortedGlobular A B) (g : Hom C.toSingleSortedGlobular B A),
        Nonempty (TreeEquiv C (C.comp g f).val (C.id A).val) ∧
        Nonempty (TreeEquiv C (C.comp f g).val (C.id B).val) := by
  constructor
  · rintro ⟨T⟩
    have left : T.X ([] ++ [false]) = A := T.root0
    have right : T.X ([] ++ [true]) = B := T.root1
    refine ⟨reindexHom left right (T.f0 []), reindexHom right left (T.f1 []), ?_, ?_⟩
    · rw [reindexComp]
      have L := treeBranch T false
      have L0 : T.X [false, false] = (C.comp (T.f1 []) (T.f0 [])).val := T.child00 []
      have L1 : T.X [false, true] = (C.id A).val :=
        (T.child01 []).trans (congrArg (fun a => (C.id a).val) left)
      rw [L0, L1] at L
      exact ⟨L⟩
    · rw [reindexComp]
      have R := treeBranch T true
      have R0 : T.X [true, false] = (C.comp (T.f0 []) (T.f1 [])).val := T.child10 []
      have R1 : T.X [true, true] = (C.id B).val :=
        (T.child11 []).trans (congrArg (fun a => (C.id a).val) right)
      rw [R0, R1] at R
      exact ⟨R⟩
  · rintro ⟨f, g, ⟨L⟩, ⟨R⟩⟩
    exact ⟨treeJoin f g L R⟩

private def swapFirst : List Bool → List Bool
  | [] => []
  | b :: t => (!b) :: t

private def treeSymm {C : SingleSortedCat} {A B : C.Ob} (T : TreeEquiv C A B) :
    TreeEquiv C B A where
  X := fun t => T.X (swapFirst t)
  root0 := T.root1
  root1 := T.root0
  f0
    | [] => T.f1 []
    | b :: t => T.f0 ((!b) :: t)
  f1
    | [] => T.f0 []
    | b :: t => T.f1 ((!b) :: t)
  child00
    | [] => T.child10 []
    | b :: t => T.child00 ((!b) :: t)
  child01
    | [] => T.child11 []
    | b :: t => T.child01 ((!b) :: t)
  child10
    | [] => T.child00 []
    | b :: t => T.child10 ((!b) :: t)
  child11
    | [] => T.child01 []
    | b :: t => T.child11 ((!b) :: t)

private def diagonalTree (C : SingleSortedCat)
    (idem : ∀ a, (C.comp (C.id a) (C.id a)).val = (C.id a).val)
    (a : C.Ob) : TreeEquiv C a a := by
  let node : C.Ob → TreeNode C := fun x => ⟨x, x, C.id x, C.id x⟩
  refine unfoldTree node (fun x _ => (C.id x).val) ?_ ?_ a
  · intro x b
    cases b <;> exact (idem x).symm
  · intro x b
    cases b <;> rfl

private theorem lowerCell (C : SingleSortedGlobular) (n k : Nat) (x : C.Ob) :
    k ≤ n → isNCell C n x → isNCell C k x := by
  induction k generalizing n x with
  | zero => exact fun _ _ => trivial
  | succ k ih =>
    cases n with
    | zero => exact fun h _ => (Nat.not_succ_le_zero k h).elim
    | succ n =>
      rintro h ⟨arr, hs, ht⟩
      exact ⟨arr, ih n _ (Nat.le_of_succ_le_succ h) hs, ih n _ (Nat.le_of_succ_le_succ h) ht⟩

private theorem gradedDimension (G : GradedStrictOmega) (k n : Nat) (c : G.Cell n) :
    isNCell (ofGradedGlob G) k ⟨n, c⟩ ↔ k ≤ n := by
  induction k generalizing n with
  | zero => exact ⟨fun _ => Nat.zero_le n, fun _ => trivial⟩
  | succ k ih =>
    cases n with
    | zero =>
      exact ⟨fun ⟨h, _, _⟩ => (Nat.not_lt_zero 0 h).elim,
        fun h => (Nat.not_succ_le_zero k h).elim⟩
    | succ n =>
      constructor
      · rintro ⟨_, hs, _⟩
        exact Nat.succ_le_succ ((ih n (G.src c)).mp hs)
      · intro h
        have le := Nat.le_of_succ_le_succ h
        exact ⟨Nat.zero_lt_succ n, (ih n (G.src c)).mpr le, (ih n (G.tgt c)).mpr le⟩

private def loopCat : SingleSortedCat where
  Ob := Unit
  IsArrow := fun _ => True
  dom := fun _ _ => ()
  cod := fun _ _ => ()
  globular := fun _ _ _ _ => ⟨rfl, rfl⟩
  id a := ⟨(), trivial, Subsingleton.elim _ a, Subsingleton.elim _ a⟩
  comp := fun {_ _ _} _ _ => ⟨(), trivial, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private def loopOmega : SingleSortedWeakOmega where
  toSingleSortedCat := loopCat
  hcomp _ _ := loopCat.id ()
  assoc _ _ _ := loopCat.id ()
  leftUnit f := reindexHom rfl (Subsingleton.elim () f.val) (loopCat.id ())
  rightUnit f := reindexHom rfl (Subsingleton.elim () f.val) (loopCat.id ())
  assoc_equiv _ _ _ := ⟨diagonalTree loopCat (fun _ => rfl) ()⟩
  leftUnit_equiv f := by
    have h : f.val = () := @Subsingleton.elim Unit inferInstance _ _
    rw [h]
    exact ⟨diagonalTree loopCat (fun _ => rfl) ()⟩
  rightUnit_equiv f := by
    have h : f.val = () := @Subsingleton.elim Unit inferInstance _ _
    rw [h]
    exact ⟨diagonalTree loopCat (fun _ => rfl) ()⟩
  pentagon_equiv _ _ _ _ := ⟨diagonalTree loopCat (fun _ => rfl) ()⟩
  triangle_equiv _ _ := ⟨diagonalTree loopCat (fun _ => rfl) ()⟩

private theorem loopCells (n : Nat) : isNCell loopCat.toSingleSortedGlobular n () := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih, ih⟩

private def asymmetricGlob : SingleSortedGlobular where
  Ob := Bool
  IsArrow := fun b => b = true
  dom := fun _ _ => true
  cod := fun _ _ => false
  globular := fun _ _ _ _ => ⟨rfl, rfl⟩

private theorem trunc2HomEqual {a b : trunc2Z2Cat.Ob}
    (f : Hom trunc2Z2Cat.toSingleSortedGlobular a b) : a = b := by
  obtain ⟨x, hx, ha, hb⟩ := f
  have ends : trunc2Z2Cat.dom x hx = trunc2Z2Cat.cod x hx := by
    cases x with
    | obj0 => exact hx.elim
    | cell1 b => rfl
    | cell2 b c => rfl
    | idHigher n b c => cases n <;> rfl
  exact ha.symm.trans (ends.trans hb)

private theorem trunc2Pentagon :
    ¬ Nonempty (TreeEquiv trunc2Z2Cat
      (.cell2 false (pentagonPath1Bit true true true false))
      (.cell2 false (pentagonPath2Bit true true true false))) := by
  rintro ⟨T⟩
  have eq := trunc2HomEqual (reindexHom T.root0 T.root1 (T.f0 []))
  change Trunc2Z2Cell.cell2 false false = Trunc2Z2Cell.cell2 false true at eq
  cases eq

private theorem homEq {C : SingleSortedGlobular} {A B : C.Ob}
    {f g : Hom C A B} (e : f.val = g.val) : f = g := by
  cases f
  cases g
  cases e
  rfl

private def gradedHomAt (G : GradedStrictOmega) {n : Nat} {a b : G.Cell n}
    (c : G.Cell (n + 1)) (hs : G.src c = a) (ht : G.tgt c = b) :
    Hom (ofGradedGlob G) ⟨n, a⟩ ⟨n, b⟩ :=
  ⟨⟨n + 1, c⟩, Nat.zero_lt_succ n, congrArg (Sigma.mk n) hs, congrArg (Sigma.mk n) ht⟩

private def gradedHomFrom (G : GradedStrictOmega) {n : Nat} {a : G.Cell n}
    {B : (ofGradedGlob G).Ob} (f : Hom (ofGradedGlob G) ⟨n, a⟩ B) :
    { c : G.Cell (n + 1) //
      G.src c = a ∧ (⟨n, G.tgt c⟩ : Sigma G.Cell) = B ∧ f.val = ⟨n + 1, c⟩ } := by
  obtain ⟨⟨m, c⟩, hc, hs, ht⟩ := f
  cases m with
  | zero => exact (Nat.not_lt_zero 0 hc).elim
  | succ m =>
    change (⟨m, G.src c⟩ : Sigma G.Cell) = ⟨n, a⟩ at hs
    have hm : m = n := congrArg Sigma.fst hs
    subst m
    exact ⟨c, eq_of_heq (Sigma.mk.inj hs).2, ht, rfl⟩

private structure GradedHomData (G : GradedStrictOmega) {n : Nat} {a b : G.Cell n}
    (f : Hom (ofGradedGlob G) ⟨n, a⟩ ⟨n, b⟩) where
  cell : G.Cell (n + 1)
  source : G.src cell = a
  target : G.tgt cell = b
  eq_hom : f = gradedHomAt G cell source target

private def gradedHomData (G : GradedStrictOmega) {n : Nat} {a b : G.Cell n}
    (f : Hom (ofGradedGlob G) ⟨n, a⟩ ⟨n, b⟩) : GradedHomData G f := by
  let data := gradedHomFrom G f
  exact ⟨data.val, data.property.1, eq_of_heq (Sigma.mk.inj data.property.2.1).2,
    homEq data.property.2.2⟩

private def gradedHomCases (G : GradedStrictOmega)
    {motive : ∀ {A B}, Hom (ofGradedGlob G) A B → Sort u}
    (step : ∀ {n} (c : G.Cell (n + 1)), motive (gradedHomAt G c rfl rfl))
    {A B} (f : Hom (ofGradedGlob G) A B) : motive f := by
  obtain ⟨n, a⟩ := A
  obtain ⟨c, spec⟩ := gradedHomFrom G f
  have ht := spec.2.1
  have hs := spec.1
  have hv := spec.2.2
  subst B
  have hf : f = gradedHomAt G c hs rfl := homEq hv
  subst f
  change G.src c = a at hs
  subst a
  exact step c

private theorem gradedCompAt (G : GradedStrictOmega) {n : Nat} {a b d : G.Cell n}
    (g f : G.Cell (n + 1)) (gs : G.src g = b) (gt : G.tgt g = d)
    (fs : G.src f = a) (ft : G.tgt f = b) :
    (ofGradedCat G).comp (gradedHomAt G g gs gt) (gradedHomAt G f fs ft) =
      gradedHomAt G (G.vcomp g f (gs.trans ft.symm))
        ((G.src_vcomp g f _).trans fs) ((G.tgt_vcomp g f _).trans gt) := by
  rfl

private theorem gradedIdAt (G : GradedStrictOmega) {n : Nat} (a : G.Cell n) :
    (ofGradedCat G).id ⟨n, a⟩ = gradedHomAt G (G.idCell a) (G.src_id a) (G.tgt_id a) :=
  rfl

private theorem gradedLeftUnit (G : GradedStrictOmega) {A B : (ofGradedGlob G).Ob}
    (f : Hom (ofGradedGlob G) A B) :
    (ofGradedCat G).comp ((ofGradedCat G).id B) f = f := by
  induction f using gradedHomCases G with
  | @step n c =>
    rw [gradedIdAt, gradedCompAt]
    apply homEq
    exact congrArg (Sigma.mk (n + 1)) (G.vcomp_id_left c)

private theorem gradedRightUnit (G : GradedStrictOmega) {A B : (ofGradedGlob G).Ob}
    (f : Hom (ofGradedGlob G) A B) :
    (ofGradedCat G).comp f ((ofGradedCat G).id A) = f := by
  induction f using gradedHomCases G with
  | @step n c =>
    rw [gradedIdAt, gradedCompAt]
    apply homEq
    exact congrArg (Sigma.mk (n + 1)) (G.vcomp_id_right c)

private theorem gradedAssoc (G : GradedStrictOmega) {A B D E : (ofGradedGlob G).Ob}
    (h : Hom (ofGradedGlob G) D E) (g : Hom (ofGradedGlob G) B D)
    (f : Hom (ofGradedGlob G) A B) :
    let C := ofGradedCat G
    C.comp (C.comp h g) f = C.comp h (C.comp g f) := by
  revert g h
  induction f using gradedHomCases G with
  | @step n fc =>
    intro h g
    obtain ⟨gc, gs, gt, gv⟩ := gradedHomFrom G g
    subst D
    have eg : g = gradedHomAt G gc gs rfl := homEq gv
    subst g
    obtain ⟨hc, hs, ht, hv⟩ := gradedHomFrom G h
    subst E
    have eh : h = gradedHomAt G hc hs rfl := homEq hv
    subst h
    dsimp only
    simp only [gradedCompAt]
    apply homEq
    exact congrArg (Sigma.mk (n + 1)) (G.vcomp_assoc hc gc fc hs gs)

private theorem gradedVcompCongr (G : GradedStrictOmega) {n : Nat}
    {g₁ g₂ f₁ f₂ : G.Cell (n + 1)} (eg : g₁ = g₂) (ef : f₁ = f₂)
    {p₁ : G.src g₁ = G.tgt f₁} {p₂ : G.src g₂ = G.tgt f₂} :
    G.vcomp g₁ f₁ p₁ = G.vcomp g₂ f₂ p₂ := by
  cases eg
  cases ef
  rfl

private def gradedHorizontal (G : GradedStrictOmega) {A B D : (ofGradedGlob G).Ob}
    {g₁ g₂ : Hom (ofGradedGlob G) B D} {f₁ f₂ : Hom (ofGradedGlob G) A B}
    (beta : Hom (ofGradedGlob G) g₁.val g₂.val)
    (alpha : Hom (ofGradedGlob G) f₁.val f₂.val) :
    Hom (ofGradedGlob G) ((ofGradedCat G).comp g₁ f₁).val ((ofGradedCat G).comp g₂ f₂).val := by
  revert alpha beta f₂ g₂ g₁
  induction f₁ using gradedHomCases G with
  | @step n fc =>
    intro g₁ g₂ f₂ beta alpha
    obtain ⟨gc, spec⟩ := gradedHomFrom G g₁
    have gt := spec.2.1
    have gs := spec.1
    have gv := spec.2.2
    subst D
    have eg : g₁ = gradedHomAt G gc gs rfl := homEq gv
    subst g₁
    obtain ⟨g₂c, g₂s, g₂t, eg₂⟩ := gradedHomData G g₂
    subst g₂
    obtain ⟨f₂c, f₂s, f₂t, ef₂⟩ := gradedHomData G f₂
    subst f₂
    let a := gradedHomData G (n := n + 1) alpha
    let b := gradedHomData G (n := n + 1) beta
    have gs' : G.src (G.src b.cell) = G.tgt (G.src a.cell) := by
      rw [b.source, a.source]
      exact gs
    exact gradedHomAt G (G.hcomp b.cell a.cell gs')
      ((G.src_hcomp _ _ _).trans (gradedVcompCongr G b.source a.source))
      ((G.tgt_hcomp _ _ _).trans (gradedVcompCongr G b.target a.target))

private theorem gradedHorizontalId (G : GradedStrictOmega) {A B D : (ofGradedGlob G).Ob}
    (g : Hom (ofGradedGlob G) B D) (f : Hom (ofGradedGlob G) A B) :
    let C := ofGradedCat G
    gradedHorizontal G (g₁ := g) (f₁ := f) (C.id g.val) (C.id f.val) =
      C.id (C.comp g f).val := by
  revert g
  induction f using gradedHomCases G with
  | @step n fc =>
    intro g
    obtain ⟨gc, gs, gt, gv⟩ := gradedHomFrom G g
    subst D
    have eg : g = gradedHomAt G gc gs rfl := homEq gv
    subst g
    dsimp only
    apply homEq
    exact congrArg (Sigma.mk (n + 2)) (G.hcomp_id gc fc gs)

private def idFromEq (C : SingleSortedCat) {a b : C.Ob} (e : a = b) :
    Hom C.toSingleSortedGlobular a b :=
  reindexHom rfl e (C.id a)

private theorem composeIds (C : SingleSortedCat)
    (idem : ∀ x, C.comp (C.id x) (C.id x) = C.id x)
    {a b d : C.Ob} (ab : a = b) (bd : b = d) :
    C.comp (idFromEq C bd) (idFromEq C ab) = idFromEq C (ab.trans bd) := by
  cases ab
  cases bd
  exact idem a

private abbrev HorizontalComposition (C : SingleSortedCat) :=
  ∀ {A B D : C.Ob} {g₁ g₂ : Hom C.toSingleSortedGlobular B D}
    {f₁ f₂ : Hom C.toSingleSortedGlobular A B},
    Hom C.toSingleSortedGlobular g₁.val g₂.val → Hom C.toSingleSortedGlobular f₁.val f₂.val →
    Hom C.toSingleSortedGlobular (C.comp g₁ f₁).val (C.comp g₂ f₂).val

private theorem horizontalIds (C : SingleSortedCat) (horizontal : HorizontalComposition C)
    (idLaw : ∀ {A B D : C.Ob} (g : Hom C.toSingleSortedGlobular B D)
      (f : Hom C.toSingleSortedGlobular A B),
      horizontal (g₁ := g) (f₁ := f) (C.id g.val) (C.id f.val) = C.id (C.comp g f).val)
    {A B D : C.Ob} {g₁ g₂ : Hom C.toSingleSortedGlobular B D}
    {f₁ f₂ : Hom C.toSingleSortedGlobular A B}
    (eg : g₁.val = g₂.val) (ef : f₁.val = f₂.val) :
    horizontal (idFromEq C eg) (idFromEq C ef) = idFromEq C (by rw [homEq eg, homEq ef]) := by
  have gEq := homEq eg
  have fEq := homEq ef
  subst g₂
  subst f₂
  exact idLaw g₁ f₁

private theorem gradedIdem (G : GradedStrictOmega) (a : (ofGradedGlob G).Ob) :
    (ofGradedCat G).comp ((ofGradedCat G).id a) ((ofGradedCat G).id a) =
      (ofGradedCat G).id a :=
  gradedLeftUnit G ((ofGradedCat G).id a)

private theorem treeOfEq (C : SingleSortedCat)
    (idem : ∀ x, C.comp (C.id x) (C.id x) = C.id x) {a b : C.Ob} (e : a = b) :
    Nonempty (TreeEquiv C a b) := by
  subst b
  exact ⟨diagonalTree C (fun x => congrArg Hom.val (idem x)) a⟩

private def strictAsWeak (C : SingleSortedCat) (horizontal : HorizontalComposition C)
    (idLaw : ∀ {A B D : C.Ob} (g : Hom C.toSingleSortedGlobular B D)
      (f : Hom C.toSingleSortedGlobular A B),
      horizontal (g₁ := g) (f₁ := f) (C.id g.val) (C.id f.val) = C.id (C.comp g f).val)
    (assocLaw : ∀ {A B D E : C.Ob} (h : Hom C.toSingleSortedGlobular D E)
      (g : Hom C.toSingleSortedGlobular B D) (f : Hom C.toSingleSortedGlobular A B),
      C.comp (C.comp h g) f = C.comp h (C.comp g f))
    (leftLaw : ∀ {A B : C.Ob} (f : Hom C.toSingleSortedGlobular A B), C.comp (C.id B) f = f)
    (rightLaw : ∀ {A B : C.Ob} (f : Hom C.toSingleSortedGlobular A B), C.comp f (C.id A) = f) :
    SingleSortedWeakOmega where
  toSingleSortedCat := C
  hcomp := horizontal
  assoc h g f := idFromEq C (congrArg Hom.val (assocLaw h g f))
  leftUnit f := idFromEq C (congrArg Hom.val (leftLaw f))
  rightUnit f := idFromEq C (congrArg Hom.val (rightLaw f))
  assoc_equiv h g f := treeOfEq C (fun x => leftLaw (C.id x)) (congrArg Hom.val (assocLaw h g f))
  leftUnit_equiv f := treeOfEq C (fun x => leftLaw (C.id x)) (congrArg Hom.val (leftLaw f))
  rightUnit_equiv f := treeOfEq C (fun x => leftLaw (C.id x)) (congrArg Hom.val (rightLaw f))
  pentagon_equiv := by
    intro A B D E F k h g f
    apply treeOfEq C (fun x => leftLaw (C.id x))
    change (C.comp (idFromEq C _) (idFromEq C _)).val =
      (C.comp (horizontal (idFromEq C rfl) (idFromEq C _))
        (C.comp (idFromEq C _) (horizontal (idFromEq C _) (idFromEq C rfl)))).val
    simp only [horizontalIds C horizontal idLaw, composeIds C (fun x => leftLaw (C.id x))]
  triangle_equiv := by
    intro A B D g f
    apply treeOfEq C (fun x => leftLaw (C.id x))
    change (C.comp (horizontal (idFromEq C rfl) (idFromEq C _)) (idFromEq C _)).val =
      (horizontal (idFromEq C _) (idFromEq C rfl)).val
    simp only [horizontalIds C horizontal idLaw, composeIds C (fun x => leftLaw (C.id x))]

private def gradedOmega (G : GradedStrictOmega) : SingleSortedWeakOmega :=
  strictAsWeak (ofGradedCat G) (gradedHorizontal G) (gradedHorizontalId G) (gradedAssoc G)
    (gradedLeftUnit G) (gradedRightUnit G)

private theorem deloopTrees :
    ∃ T1 T2 : TreeEquiv (ofGradedCat deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩, T1 ≠ T2 := by
  let C := ofGradedCat deloopZ2
  let a : C.Ob := ⟨0, ()⟩
  let f : Hom C.toSingleSortedGlobular a a := gradedHomAt deloopZ2 (n := 0) true rfl rfl
  let diagonal := diagonalTree C (fun x => congrArg Hom.val (gradedIdem deloopZ2 x))
  let L : TreeEquiv C (C.comp f f).val (C.id a).val := diagonal (C.id a).val
  refine ⟨diagonal a, treeJoin f f L L, ?_⟩
  intro eq
  have he := congrArg (fun T : TreeEquiv C a a => (T.f0 []).val) eq
  change (⟨1, false⟩ : Sigma deloopZ2.Cell) = ⟨1, true⟩ at he
  have bitEq : false = true := eq_of_heq (Sigma.mk.inj he).2
  cases bitEq

theorem OMA.solution : type_of% @OMA.S_mo_153204.main := by
  refine ⟨⟨lowerCell, treeCharacterization, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro C A B ⟨T⟩
    exact ⟨treeSymm T⟩
  · intro C idem A
    exact ⟨diagonalTree C idem A⟩
  · intro G
    exact ⟨⟨gradedOmega G, rfl⟩, gradedDimension G⟩
  · exact ⟨⟨loopOmega, (), trivial, rfl, rfl, loopCells⟩,
      ⟨asymmetricGlob, true, false, ⟨⟨true, rfl, rfl, rfl⟩⟩, rfl, by
        change false ≠ true
        decide⟩⟩
  · refine ⟨deloopTrees, trunc2Pentagon, ?_⟩
    let a := TaggedCell.point
    let f := taggedCat.id a
    refine ⟨taggedOmega, a, a, a, a, a, f, f, f, f, ?_, ?_⟩
    · intro eq
      have tags := congrArg taggedBit eq
      change false = true at tags
      cases tags
    · decide
