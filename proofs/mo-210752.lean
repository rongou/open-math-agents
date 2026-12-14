import OMAStatements.S_mo_210752

open OMA.S_mo_210752

private lemma reedy_fibrant_tot_weq_holim
    (R : ReedyFramedCosimplicialModel) (X : R.CosimpObj)
    (hX : R.IsReedyFibrant X) : R.base.IsWeakEquiv (R.totToHolim X) :=
  R.Tot_ken_brown (R.fibrantReplMap X) hX
    (R.fibrantRepl_isReedyFibrant X) (R.fibrantReplMap_weq X)

private lemma exact_tot_obstruction
    (R : ReedyFramedCosimplicialModel) (X Y : R.CosimpObj) (f : R.CosimpHom X Y)
    (hY : R.IsReedyFibrant Y) (hf : R.IsLevelwiseWeq f) :
    R.base.IsWeakEquiv (R.TotMap f) ↔ R.base.IsWeakEquiv (R.totToHolim X) := by
  have hRY : R.base.IsWeakEquiv (R.TotMap (R.fibrantReplMap Y)) :=
    reedy_fibrant_tot_weq_holim R Y hY
  have hcomp_weq : R.IsLevelwiseWeq (R.ccomp (R.fibrantReplMap Y) f) :=
    R.lweq_comp hf (R.fibrantReplMap_weq Y)
  rw [R.fibrantRepl_nat f] at hcomp_weq
  have hRf_lweq : R.IsLevelwiseWeq (R.fibrantReplFun f) :=
    R.lweq_of_comp_right (R.fibrantReplMap_weq X) hcomp_weq
  have hRf : R.base.IsWeakEquiv (R.TotMap (R.fibrantReplFun f)) :=
    R.Tot_ken_brown (R.fibrantReplFun f)
      (R.fibrantRepl_isReedyFibrant X) (R.fibrantRepl_isReedyFibrant Y) hRf_lweq
  have hnat : R.base.comp (R.TotMap (R.fibrantReplMap Y)) (R.TotMap f) =
      R.base.comp (R.TotMap (R.fibrantReplFun f)) (R.totToHolim X) := by
    have h := congrArg R.TotMap (R.fibrantRepl_nat f)
    rw [R.TotMap_comp, R.TotMap_comp] at h
    exact h
  constructor
  · intro hTotf
    have h1 := R.base.weq_comp hTotf hRY
    rw [hnat] at h1
    exact R.base.weq_of_comp_left hRf h1
  · intro hTotX
    have h1 : R.base.IsWeakEquiv (R.base.comp (R.TotMap (R.fibrantReplFun f)) (R.totToHolim X)) :=
      R.base.weq_comp hTotX hRf
    rw [← hnat] at h1
    exact R.base.weq_of_comp_left hRY h1

private lemma dual_reedy_cofibrant_hocolim_weq_real
    (S : ReedyFramedSimplicialModel) (X : S.SimpObj)
    (hX : S.IsReedyCofibrant X) : S.base.IsWeakEquiv (S.hocolimToReal X) :=
  reedy_fibrant_tot_weq_holim (dualToCosimp S) X hX

private def toPtGraphHom (G : ReflGraph) : ReflGraphHom G ptGraph where
  mapV _ := ()
  mapE _ := ()
  map_src _ := rfl
  map_tgt _ := rfl
  map_refl _ := rfl

private lemma delta1_pi0_eq (a b : pi0 delta1Graph) : a = b := by
  have h01 : Quot.mk (GraphAdj delta1Graph) false = Quot.mk (GraphAdj delta1Graph) true :=
    Quot.sound ⟨.e01, rfl, rfl⟩
  have hall : ∀ v : Bool,
      Quot.mk (GraphAdj delta1Graph) v = Quot.mk (GraphAdj delta1Graph) false := by
    intro v
    cases v with
    | false => rfl
    | true => exact h01.symm
  induction a using Quot.ind with | _ u =>
  induction b using Quot.ind with | _ v =>
  exact (hall u).trans (hall v).symm

private lemma tree_pi0_eq (a b : pi0 treeGraph) : a = b := by
  have h0L_1L : Quot.mk (GraphAdj treeGraph) .v0L = Quot.mk (GraphAdj treeGraph) .v1L :=
    Quot.sound ⟨.eL, rfl, rfl⟩
  have h0L_1R : Quot.mk (GraphAdj treeGraph) .v0L = Quot.mk (GraphAdj treeGraph) .v1R :=
    Quot.sound ⟨.eBridge, rfl, rfl⟩
  have h0R_1R : Quot.mk (GraphAdj treeGraph) .v0R = Quot.mk (GraphAdj treeGraph) .v1R :=
    Quot.sound ⟨.eR, rfl, rfl⟩
  have hall : ∀ v : TreeVert,
      Quot.mk (GraphAdj treeGraph) v = Quot.mk (GraphAdj treeGraph) .v0L := by
    intro v
    cases v with
    | v0L => rfl
    | v1L => exact h0L_1L.symm
    | v0R => exact h0R_1R.trans h0L_1R.symm
    | v1R => exact h0L_1R.symm
  induction a using Quot.ind with | _ u =>
  induction b using Quot.ind with | _ v =>
  exact (hall u).trans (hall v).symm

private lemma pt_pi0_eq (b : pi0 ptGraph) : b = Quot.mk (GraphAdj ptGraph) () := by
  induction b using Quot.ind with | _ u =>
  cases u
  rfl

private lemma treeZigZag_weq_constPt :
    ∃ f : ZigZagCosimpModel.CosimpHom treeZigZagCosimp constPtCosimp,
      ZigZagCosimpModel.IsLevelwiseWeq f := by
  refine ⟨⟨toPtGraphHom delta1Graph, toPtGraphHom treeGraph, rfl, rfl, rfl⟩, ?_, ?_⟩
  · exact ⟨fun a₁ a₂ _ => delta1_pi0_eq a₁ a₂,
           fun b => ⟨Quot.mk (GraphAdj delta1Graph) false, (pt_pi0_eq b).symm⟩⟩
  · exact ⟨fun a₁ a₂ _ => tree_pi0_eq a₁ a₂,
           fun b => ⟨Quot.mk (GraphAdj treeGraph) .v0L, (pt_pi0_eq b).symm⟩⟩

private lemma treeZigZag_not_reedy_fibrant :
    ¬ ZigZagCosimpModel.IsReedyFibrant treeZigZagCosimp := by
  intro hfib
  rcases (hfib false).1 with ⟨γ, hsrc, htgt, _⟩
  cases γ <;> cases hsrc <;> cases htgt

private lemma treeZigZag_tot_empty (t : (ZigZagCosimpModel.Tot treeZigZagCosimp).V) : False := by
  rcases t with ⟨x0, γ, hsrc, htgt, _⟩
  cases x0 <;> cases γ <;> cases hsrc <;> cases htgt

private lemma treeZigZag_holim_nonempty :
    ∃ _ : (ZigZagCosimpModel.holim treeZigZagCosimp).V, True :=
  ⟨⟨false, .refl0, rfl, rfl, rfl⟩, trivial⟩

private lemma treeZigZag_totToHolim_not_weq :
    ¬ ZigZagCosimpModel.base.IsWeakEquiv (ZigZagCosimpModel.totToHolim treeZigZagCosimp) := by
  intro hweq
  let target : pi0 (ZigZagCosimpModel.holim treeZigZagCosimp) :=
    Quot.mk (GraphAdj (ZigZagCosimpModel.holim treeZigZagCosimp)) ⟨false, .refl0, rfl, rfl, rfl⟩
  rcases hweq.2 target with ⟨a, _⟩
  induction a using Quot.ind with | _ t =>
  exact treeZigZag_tot_empty t

theorem OMA.solution : type_of% @OMA.S_mo_210752.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact reedy_fibrant_tot_weq_holim
  · exact exact_tot_obstruction
  · exact dual_reedy_cofibrant_hocolim_weq_real
  · have hpt_fib : ZigZagCosimpModel.IsReedyFibrant constPtCosimp :=
      ZigZagCosimpModel.fibrantRepl_isReedyFibrant constPtCosimp
    exact ⟨hpt_fib,
           reedy_fibrant_tot_weq_holim ZigZagCosimpModel constPtCosimp hpt_fib,
           treeZigZag_weq_constPt,
           treeZigZag_not_reedy_fibrant,
           treeZigZag_tot_empty,
           treeZigZag_holim_nonempty,
           treeZigZag_totToHolim_not_weq⟩
