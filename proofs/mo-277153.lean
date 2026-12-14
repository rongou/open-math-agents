import OMAStatements.S_mo_277153

-- Crux: in every universe u, for all T T' : CherryTree (ULift.{u} ℝ) Interval,
-- TreeMove treeEval T T' implies state T = state T', where state is the
-- pair-valued recursion below and treeEval is its projection to ULift.{u} ℝ.

open OMA.S_mo_277153 OMA.S_mo_277153.CherryTree

universe u

private abbrev TreeState := Multiplicative ℝ × ℝ

private def insertCherry (x : ℝ) : TreeState :=
  (Multiplicative.ofAdd (x + 1), 0)

private def projectRoot (q : TreeState) : ℝ :=
  q.1.toAdd + q.2 - 1

private def alongEdge (t : Interval) (q : TreeState) : TreeState :=
  (Multiplicative.ofAdd (q.1.toAdd + t.val * q.2), (1 - t.val) * q.2)

private def state : CherryTree (ULift.{u} ℝ) Interval → TreeState
  | .cherry x => insertCherry x.down
  | .vertex lengths children =>
      (List.ofFn fun i => alongEdge (lengths i) (state (children i))).prod

private def treeEval (T : CherryTree (ULift.{u} ℝ) Interval) : ULift.{u} ℝ :=
  ULift.up (projectRoot (state T))

private theorem state_node (branches : List (Interval × CherryTree (ULift.{u} ℝ) Interval)) :
    state (node branches) =
      (branches.map fun branch => alongEdge branch.1 (state branch.2)).prod := by
  rw [node, state]
  congr 1
  exact List.ofFn_getElem_eq_map branches (fun branch => alongEdge branch.1 (state branch.2))

private theorem projectRoot_insertCherry (x : ℝ) :
    projectRoot (insertCherry x) = x := by
  simp [projectRoot, insertCherry]

private theorem projectRoot_alongEdge (t : Interval) (q : TreeState) :
    projectRoot (alongEdge t q) = projectRoot q := by
  change q.1.toAdd + t.val * q.2 + (1 - t.val) * q.2 - 1 = q.1.toAdd + q.2 - 1
  ring

private theorem alongEdge_zero (q : TreeState) : alongEdge 0 q = q := by
  simp [alongEdge]

private theorem alongEdge_join (s t : Interval) (q : TreeState) :
    alongEdge s (alongEdge t q) = alongEdge (joinLength s t) q := by
  apply Prod.ext
  · change q.1.toAdd + t.val * q.2 + s.val * ((1 - t.val) * q.2) =
      q.1.toAdd + (1 - (1 - s.val) * (1 - t.val)) * q.2
    ring
  · change (1 - s.val) * ((1 - t.val) * q.2) =
      (1 - (1 - (1 - s.val) * (1 - t.val))) * q.2
    ring

private theorem alongEdge_cherry (t : Interval) (x : ℝ) :
    alongEdge t (insertCherry x) = insertCherry x := by
  simp [alongEdge, insertCherry]

private theorem alongEdge_one (q : TreeState) :
    alongEdge 1 q = insertCherry (projectRoot q) := by
  simp [alongEdge, insertCherry, projectRoot]

private theorem state_move {T T' : CherryTree (ULift.{u} ℝ) Interval}
    (h : TreeMove treeEval T T') : state T = state T' := by
  induction h with
  | contract before after inputs =>
      simp [state_node, List.map_append, List.prod_append, alongEdge_zero, mul_assoc]
  | removeUnary before after s t T =>
      simp [state_node, List.map_append, alongEdge_join]
  | twig before after s x =>
      simp [state_node, List.map_append, state, alongEdge_cherry]
  | cut before after T =>
      simp [state_node, List.map_append, state, alongEdge_one, treeEval, projectRoot_insertCherry]
  | withinBranch before after s h ih =>
      simp [state_node, List.map_append, ih]

private theorem continuous_insertCherry : Continuous insertCherry :=
  (continuous_id.add continuous_const).prodMk continuous_const

private theorem continuous_projectRoot : Continuous projectRoot :=
  (continuous_fst.add continuous_snd).sub continuous_const

private theorem continuous_alongEdge {P : Type*} [TopologicalSpace P]
    {t : P → Interval} {q : P → TreeState}
    (ht : Continuous t) (hq : Continuous q) :
    Continuous (fun p => alongEdge (t p) (q p)) := by
  have ha : Continuous (fun p => (q p).1.toAdd) := hq.fst
  have hb := continuous_subtype_val.comp ht
  exact (ha.add (hb.mul hq.snd)).prodMk ((continuous_const.sub hb).mul hq.snd)

private theorem continuous_state {P : Type*} [TopologicalSpace P]
    (T : CherryTree C(P, ULift.{u} ℝ) C(P, Interval)) :
    Continuous (fun p : P => state (T.mapLabels (fun x => x p) (fun t => t p))) := by
  induction T with
  | cherry x =>
      exact continuous_insertCherry.comp (continuous_uliftDown.comp x.continuous)
  | @vertex n lengths children ih =>
      let f (i : Fin n) (p : P) :=
        alongEdge (lengths i p)
          (state ((children i).mapLabels (fun x => x p) (fun t => t p)))
      have hf (i : Fin n) : Continuous (f i) :=
        continuous_alongEdge (lengths i).continuous (ih i)
      simpa [f, mapLabels, state, List.map_ofFn, Function.comp_def] using
        (continuous_list_prod (f := f) (List.ofFn id) (fun i _ => hf i))

private def counterexample : WUSpace (ULift.{u} ℝ) where
  eval := treeEval
  eval_cherry x := by
    simpa [treeEval, state, projectRoot_insertCherry]
  eval_unary_root s T := by
    simpa [treeEval, state_node] using
      congrArg (ULift.up : ℝ → ULift.{u} ℝ) (projectRoot_alongEdge s (state T))
  eval_move h := congrArg (fun q => ULift.up (projectRoot q)) (state_move h)
  continuous_eval P _ _ _ T :=
    continuous_uliftUp.comp (continuous_projectRoot.comp (continuous_state T))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277153.main) := by
  intro h
  have hleft := congrArg ULift.down (h (ULift ℝ) counterexample 1).1
  norm_num [leftUnitTree, unitPoint, counterexample, treeEval, state_node, stump,
    alongEdge, insertCherry, projectRoot, state] at hleft
