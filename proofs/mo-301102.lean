import OMAStatements.S_mo_301102

namespace OMA.P_mo_301102

open OMA.S_mo_301102

private theorem minFin_le :
    ∀ (n : Nat) (f : Fin (n + 1) → Int) (j : Fin (n + 1)), minFin n f ≤ f j
  | 0, f, j => by
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := by
        apply Fin.ext
        dsimp only
        omega
      subst hj
      simp only [minFin]
      omega
  | n + 1, f, j => by
      simp only [minFin]
      by_cases h : j.val < n + 1
      · have ih := minFin_le n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, h⟩
        have heq : (⟨j.val, Nat.lt_succ_of_lt h⟩ : Fin (n + 2)) = j := by
          apply Fin.ext
          rfl
        rw [heq] at ih
        omega
      · have hj : j = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
          apply Fin.ext
          dsimp only
          omega
        subst hj
        omega

private theorem minFin_exists :
    ∀ (n : Nat) (f : Fin (n + 1) → Int), ∃ (j : Fin (n + 1)), f j = minFin n f
  | 0, f => ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl⟩
  | n + 1, f => by
      obtain ⟨j0, hj0⟩ := minFin_exists n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      simp only [minFin]
      by_cases h : minFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
          f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      · refine ⟨⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩, ?_⟩
        omega
      · refine ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩, ?_⟩
        omega

private theorem fan_lr_opt (m : Nat) (F : Fan m) :
    (∀ (j : Fin (m + 1)), fanCostLR F ≤ fanLRPathCost F j) ∧
    (∃ (j : Fin (m + 1)), fanLRPathCost F j = fanCostLR F) := by
  let g : Fin (m + 1) → Int := fun i =>
    F.spoke ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
    F.spoke ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ -
    F.cycle i
  refine ⟨?_, ?_⟩
  · intro j
    have hle : minFin m g ≤ g j := minFin_le m g j
    unfold fanCostLR fanLRPathCost fanMinDelta
    dsimp only [g] at hle
    omega
  · obtain ⟨j, hj⟩ := minFin_exists m g
    refine ⟨j, ?_⟩
    unfold fanCostLR fanLRPathCost fanMinDelta
    dsimp only [g] at hj
    omega

private theorem contract_three_cuts (m : Nat) (F : Fan m) (cw : CutWeights) :
    let cw' := contractWeights F cw
    let off := contractOffset F
    cw'.wL + cw'.wP + off = cw.wL + cw.wP + fanCostLP F ∧
    cw'.wR + cw'.wP + off = cw.wR + cw.wP + fanCostRP F ∧
    cw'.wL + cw'.wR + off = cw.wL + cw.wR + fanCostLR F := by
  dsimp only
  unfold contractWeights contractOffset fanCostLP fanCostRP fanCostLR
  dsimp only
  omega

private theorem global_tsp_preserve (m : Nat) (F : Fan m) (cw : CutWeights)
    (extLP extRP extLR : Int) :
    let cw' := contractWeights F cw
    let off := contractOffset F
    min (min (extLP + cw.wL + cw.wP + fanCostLP F)
             (extRP + cw.wR + cw.wP + fanCostRP F))
        (extLR + cw.wL + cw.wR + fanCostLR F) =
      off + min (min (extLP + cw'.wL + cw'.wP)
                     (extRP + cw'.wR + cw'.wP))
                (extLR + cw'.wL + cw'.wR) := by
  have ⟨h1, h2, h3⟩ := contract_three_cuts m F cw
  dsimp only at h1 h2 h3 ⊢
  omega

private theorem wheel_opt_theorem (n : Nat) (W : Wheel n) :
    (∀ (j : Fin (n + 3)), wheelOpt W ≤ wheelTourCost W j) ∧
    (∃ (j : Fin (n + 3)), wheelTourCost W j = wheelOpt W) :=
  ⟨fun j => minFin_le (n + 2) (wheelTourCost W) j,
   minFin_exists (n + 2) (wheelTourCost W)⟩

private theorem halin_7_vertex (F : Fan 1) (cw : CutWeights) (d0 d1 d2 : Int) :
    let cw' := contractWeights F cw
    let W : Wheel 0 :=
      { spoke := fun i => if i.val = 0 then cw'.wP else if i.val = 1 then cw'.wL else cw'.wR
        rim := fun i => if i.val = 0 then d0 else if i.val = 1 then d1 else d2 }
    let tourLP := (d1 + d2) + cw.wL + cw.wP + fanCostLP F
    let tourRP := (d0 + d1) + cw.wR + cw.wP + fanCostRP F
    let tourLR0 := (d0 + d2) + cw.wL + cw.wR + fanLRPathCost F ⟨0, by omega⟩
    let tourLR1 := (d0 + d2) + cw.wL + cw.wR + fanLRPathCost F ⟨1, by omega⟩
    contractOffset F + wheelOpt W =
      min (min tourLP tourRP) (min tourLR0 tourLR1) := by
  let cw' := contractWeights F cw
  let W : Wheel 0 :=
    { spoke := fun i => if i.val = 0 then cw'.wP else if i.val = 1 then cw'.wL else cw'.wR
      rim := fun i => if i.val = 0 then d0 else if i.val = 1 then d1 else d2 }
  have hsum : sumFin 3 W.rim = d0 + d1 + d2 := by
    change 0 + d0 + d1 + d2 = d0 + d1 + d2
    omega
  have hw0 : wheelTourCost W ⟨0, by omega⟩ = d1 + d2 + cw'.wP + cw'.wL := by
    unfold wheelTourCost
    rw [hsum]
    change d0 + d1 + d2 + cw'.wP + cw'.wL - d0 = d1 + d2 + cw'.wP + cw'.wL
    omega
  have hw1 : wheelTourCost W ⟨1, by omega⟩ = d0 + d2 + cw'.wL + cw'.wR := by
    unfold wheelTourCost
    rw [hsum]
    change d0 + d1 + d2 + cw'.wL + cw'.wR - d1 = d0 + d2 + cw'.wL + cw'.wR
    omega
  have hw2 : wheelTourCost W ⟨2, by omega⟩ = d0 + d1 + cw'.wR + cw'.wP := by
    unfold wheelTourCost
    rw [hsum]
    have hmod : (2 + 1) % (0 + 3) = 0 := by omega
    dsimp only [W]
    simp only [hmod, ite_true]
    change d0 + d1 + d2 + cw'.wR + cw'.wP - d2 = d0 + d1 + cw'.wR + cw'.wP
    omega
  have hopt : wheelOpt W =
      min (min (d1 + d2 + cw'.wP + cw'.wL) (d0 + d2 + cw'.wL + cw'.wR))
          (d0 + d1 + cw'.wR + cw'.wP) := by
    change min (min (wheelTourCost W ⟨0, by omega⟩) (wheelTourCost W ⟨1, by omega⟩))
               (wheelTourCost W ⟨2, by omega⟩) = _
    rw [hw0, hw1, hw2]
  have ⟨h1, h2, h3⟩ := contract_three_cuts 1 F cw
  have hlr : fanCostLR F =
      min (fanLRPathCost F ⟨0, by omega⟩) (fanLRPathCost F ⟨1, by omega⟩) := by
    change fanCycleSum F +
        min (F.spoke ⟨0, by omega⟩ + F.spoke ⟨1, by omega⟩ - F.cycle ⟨0, by omega⟩)
            (F.spoke ⟨1, by omega⟩ + F.spoke ⟨2, by omega⟩ - F.cycle ⟨1, by omega⟩) =
      min (fanCycleSum F + F.spoke ⟨0, by omega⟩ + F.spoke ⟨1, by omega⟩ - F.cycle ⟨0, by omega⟩)
          (fanCycleSum F + F.spoke ⟨1, by omega⟩ + F.spoke ⟨2, by omega⟩ - F.cycle ⟨1, by omega⟩)
    omega
  change contractOffset F + wheelOpt W =
    min (min ((d1 + d2) + cw.wL + cw.wP + fanCostLP F)
             ((d0 + d1) + cw.wR + cw.wP + fanCostRP F))
        (min ((d0 + d2) + cw.wL + cw.wR + fanLRPathCost F ⟨0, by omega⟩)
             ((d0 + d2) + cw.wL + cw.wR + fanLRPathCost F ⟨1, by omega⟩))
  rw [hopt]
  dsimp only [cw'] at h1 h2 h3 ⊢
  omega

end OMA.P_mo_301102

theorem OMA.solution : type_of% @OMA.S_mo_301102.main :=
  ⟨OMA.P_mo_301102.fan_lr_opt,
   OMA.P_mo_301102.contract_three_cuts,
   OMA.P_mo_301102.global_tsp_preserve,
   OMA.P_mo_301102.wheel_opt_theorem,
   OMA.P_mo_301102.halin_7_vertex⟩
