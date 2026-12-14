import OMAStatements.S_mo_165424

open OMA.S_mo_165424

namespace OMA.P_mo_165424

private theorem hofib_ext {I : Interval} {B C : PtSpace} {j : PtMap B C}
    {u v : Hofib I j} (hv : u.val = v.val) (hp : u.path = v.path) : u = v := by
  cases u; cases v; dsimp only at hv hp; subst hv; subst hp; rfl

/-- Part 1: Exact necessary and sufficient criterion for strict commutativity of the
    homotopy fiber naturality square. -/
private theorem part1_iff_criterion
    (I : Interval) (A B C A' B' C' : PtSpace)
    (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C')
    (H : Nullhomotopy I i j) (H' : Nullhomotopy I i' j')
    (L : SequenceLadder i j i' j') :
    (∀ a, (hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j H a) =
          comparisonMap I i' j' H' (L.f0.toFun a)) ↔
    (∀ a t, L.f2.toFun (H.hom a t) = H'.hom (L.f0.toFun a) t) := by
  constructor
  · intro hcomm a t
    exact congrFun (congrArg Hofib.path (hcomm a)) t
  · intro hhom a
    exact hofib_ext (L.comm_left a) (funext fun t => hhom a t)

/-- Part 2: Goodwillie's contractible-space factorization implies strict compatibility
    of nullhomotopies and strict commutativity of the homotopy fiber square. -/
private theorem part2_goodwillie
    (I : Interval) (A B C A' B' C' : PtSpace)
    (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C')
    (L : SequenceLadder i j i' j')
    (G : GoodwillieFactorization I i j) (G' : GoodwillieFactorization I i' j')
    (GL : GoodwillieLadder L G G') :
    (∀ a t, L.f2.toFun (G.nullhomotopy.hom a t) = G'.nullhomotopy.hom (L.f0.toFun a) t) ∧
    (∀ a, (hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j G.nullhomotopy a) =
          comparisonMap I i' j' G'.nullhomotopy (L.f0.toFun a)) := by
  have hhom : ∀ a t, L.f2.toFun (G.nullhomotopy.hom a t) = G'.nullhomotopy.hom (L.f0.toFun a) t := by
    intro a t
    dsimp only [GoodwillieFactorization.nullhomotopy]
    rw [GL.comm_k, GL.comm_contr, GL.comm_q]
  exact ⟨hhom, (part1_iff_criterion I A B C A' B' C' i j i' j' G.nullhomotopy G'.nullhomotopy L).mpr hhom⟩

/-- Part 3: Categorical origin (Waldhausen Prop. 1.3.1) — every strict zero-preserving functor
    automatically commutes strictly with the canonical initial morphism `0 → X`. -/
private theorem part3_initial_naturality (C D : ZeroCat) (F : StrictZeroFunctor C D) (X : C.Obj) :
    HEq (F.map (C.fromZero X)) (D.fromZero (F.obj X)) := by
  have aux : ∀ (z : D.Obj) (hz : z = D.zero) (f : D.Hom z (F.obj X)),
      HEq f (D.fromZero (F.obj X)) := by
    intro z hz
    subst hz
    intro f
    exact heq_of_eq (D.unique_fromZero f)
  exact aux (F.obj C.zero) F.map_zero (F.map (C.fromZero X))

private def fin3Interval : Interval where
  Carrier := Fin 3
  t0 := ⟨0, by decide⟩
  t1 := ⟨2, by decide⟩

private def boolPt : PtSpace where
  Carrier := Bool
  pt := false

private def idPt : PtMap boolPt boolPt where
  toFun b := b
  map_pt := rfl

private def boolLadder : SequenceLadder idPt idPt idPt idPt where
  f0 := idPt
  f1 := idPt
  f2 := idPt
  comm_left _ := rfl
  comm_right _ := rfl

private def boolGoodwillie : GoodwillieFactorization fin3Interval idPt idPt where
  D := boolPt
  q := idPt
  k := idPt
  contr :=
    { hom := fun d t => if t.val == 2 then d else false
      at_t0 := fun _ => rfl
      at_t1 := fun _ => rfl }
  factor _ := rfl

private def boolGoodwillieLadder : GoodwillieLadder boolLadder boolGoodwillie boolGoodwillie where
  fc := idPt
  comm_q _ := rfl
  comm_k _ := rfl
  comm_contr _ _ := rfl

private def twistedNullhomotopy : Nullhomotopy fin3Interval idPt idPt where
  hom a t := if t.val == 0 then false else if t.val == 2 then a else true
  at_t0 _ := rfl
  at_t1 _ := rfl

/-- Part 4: Concrete non-degenerate positive and negative witnesses. -/
private theorem part4_witnesses :
    ∃ (I : Interval) (A B C A' B' C' : PtSpace)
      (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C')
      (L : SequenceLadder i j i' j')
      (G : GoodwillieFactorization I i j) (G' : GoodwillieFactorization I i' j')
      (_GL : GoodwillieLadder L G G')
      (x1 x2 : Hofib I j')
      (H'_alt : Nullhomotopy I i' j') (a0 : A.Carrier),
      I.t0 ≠ I.t1 ∧
      x1 ≠ x2 ∧
      (∀ a, (hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j G.nullhomotopy a) =
            comparisonMap I i' j' G'.nullhomotopy (L.f0.toFun a)) ∧
      ((hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j G.nullhomotopy a0) ≠
       comparisonMap I i' j' H'_alt (L.f0.toFun a0)) := by
  refine ⟨fin3Interval, boolPt, boolPt, boolPt, boolPt, boolPt, boolPt,
    idPt, idPt, idPt, idPt, boolLadder, boolGoodwillie, boolGoodwillie, boolGoodwillieLadder,
    comparisonMap fin3Interval idPt idPt boolGoodwillie.nullhomotopy false,
    comparisonMap fin3Interval idPt idPt boolGoodwillie.nullhomotopy true,
    twistedNullhomotopy, false, ?_, ?_, ?_, ?_⟩
  · intro h
    have hv : (0 : Nat) = 2 := congrArg Fin.val h
    exact Nat.noConfusion hv
  · intro h
    exact Bool.false_ne_true (congrArg Hofib.val h)
  · exact (part2_goodwillie fin3Interval boolPt boolPt boolPt boolPt boolPt boolPt
      idPt idPt idPt idPt boolLadder boolGoodwillie boolGoodwillie boolGoodwillieLadder).2
  · intro h
    have hp := congrFun (congrArg Hofib.path h) ⟨1, by decide⟩
    exact Bool.false_ne_true hp

end OMA.P_mo_165424

theorem OMA.solution : type_of% @OMA.S_mo_165424.main :=
  ⟨OMA.P_mo_165424.part1_iff_criterion,
   OMA.P_mo_165424.part2_goodwillie,
   OMA.P_mo_165424.part3_initial_naturality,
   OMA.P_mo_165424.part4_witnesses⟩
