import Mathlib.Init

namespace OMA.S_mo_301102

/-- Sum of `f i` for `i = 0, ..., n - 1`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Minimum of `f i` over `i : Fin (n + 1)`. -/
def minFin : (n : Nat) → (Fin (n + 1) → Int) → Int
  | 0, f => f ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, f =>
      min (minFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)

/-- A weighted fan `F_k` (`k = m + 2 ≥ 2` leaves `v_0, ..., v_{k-1}` attached to a common
parent `w`) inside a Halin graph:
- `spoke i` is the weight of the tree edge `(w, v_i)`,
- `cycle i` is the weight of the outer cycle edge `(v_i, v_{i+1})`. -/
structure Fan (m : Nat) where
  spoke : Fin (m + 2) → Int
  cycle : Fin (m + 1) → Int

/-- Total weight of all outer cycle edges inside the fan `F_{m+2}`. -/
def fanCycleSum {m : Nat} (F : Fan m) : Int :=
  sumFin (m + 1) F.cycle

/-- Weight of the unique spanning `(v_0, w)`-path `v_0 - v_1 - ⋯ - v_{m+1} - w`
entering via the left cut-edge `e_L` and exiting via the parent cut-edge `e_P`. -/
def fanCostLP {m : Nat} (F : Fan m) : Int :=
  fanCycleSum F + F.spoke ⟨m + 1, Nat.lt_succ_self (m + 1)⟩

/-- Weight of the unique spanning `(v_{m+1}, w)`-path `v_{m+1} - ⋯ - v_0 - w`
entering via the right cut-edge `e_R` and exiting via the parent cut-edge `e_P`. -/
def fanCostRP {m : Nat} (F : Fan m) : Int :=
  fanCycleSum F + F.spoke ⟨0, Nat.zero_lt_succ (m + 1)⟩

/-- Weight of the spanning `(v_0, v_{m+1})`-path splitting at cycle edge `j`, namely
`v_0 - ⋯ - v_j - w - v_{j+1} - ⋯ - v_{m+1}` (replacing `cycle j` by `spoke j + spoke (j+1)`). -/
def fanLRPathCost {m : Nat} (F : Fan m) (j : Fin (m + 1)) : Int :=
  fanCycleSum F +
    F.spoke ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ +
    F.spoke ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ -
    F.cycle j

/-- Minimum spoke-detour delta `M(F) = min_{j} (spoke j + spoke (j+1) - cycle j)`. -/
def fanMinDelta {m : Nat} (F : Fan m) : Int :=
  minFin m (fun j =>
    F.spoke ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ +
    F.spoke ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ -
    F.cycle j)

/-- Minimum internal weight `P_{LR}(F)` over all spanning `(v_0, v_{m+1})`-paths in `F`. -/
def fanCostLR {m : Nat} (F : Fan m) : Int :=
  fanCycleSum F + fanMinDelta F

/-- Weights of the three cut-edges `(e_L, e_R, e_P)` incident to a fan in a Halin graph. -/
structure CutWeights where
  wL : Int
  wR : Int
  wP : Int

/-- Cornuéjols–Naddef–Pulleyblank (1983) exact integer fan-contraction weight update
`(w_L, w_R, w_P) ↦ (w'_L, w'_R, w'_P)` shrinking a fan `F_{m+2}` to a single vertex. -/
def contractWeights {m : Nat} (F : Fan m) (cw : CutWeights) : CutWeights :=
  let aFirst := F.spoke ⟨0, Nat.zero_lt_succ (m + 1)⟩
  let aLast := F.spoke ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
  { wL := cw.wL + aLast
    wR := cw.wR + aFirst
    wP := cw.wP + aFirst + aLast - fanMinDelta F }

/-- Constant tour-length offset `Δ(F)` accumulated when contracting the fan `F_{m+2}`. -/
def contractOffset {m : Nat} (F : Fan m) : Int :=
  fanCycleSum F + fanMinDelta F -
    F.spoke ⟨0, Nat.zero_lt_succ (m + 1)⟩ -
    F.spoke ⟨m + 1, Nat.lt_succ_self (m + 1)⟩

/-- A weighted wheel graph `W_k` (`k = n + 3 ≥ 3` rim vertices in a cycle plus a central hub),
the terminal base case of the Cornuéjols–Naddef–Pulleyblank linear-time Halin TSP algorithm. -/
structure Wheel (n : Nat) where
  spoke : Fin (n + 3) → Int
  rim : Fin (n + 3) → Int

/-- Weight of the Hamiltonian cycle of `W_{n+3}` obtained by omitting rim edge `j` and using
the two adjacent hub spokes `j` and `(j + 1) mod (n + 3)`. -/
def wheelTourCost {n : Nat} (W : Wheel n) (j : Fin (n + 3)) : Int :=
  sumFin (n + 3) W.rim +
    W.spoke j +
    W.spoke ⟨(j.val + 1) % (n + 3), Nat.mod_lt _ (Nat.zero_lt_succ (n + 2))⟩ -
    W.rim j

/-- Exact optimal TSP tour length of the wheel graph `W_{n+3}`. -/
def wheelOpt {n : Nat} (W : Wheel n) : Int :=
  minFin (n + 2) (wheelTourCost W)

/-- Cornuéjols–Naddef–Pulleyblank (1983) linear-time TSP reduction theorem for Halin graphs:
1. Exact `(L, R)`-path optimality: for every fan `F_{m+2}` (`m ≥ 0`), `fanCostLR F` is a lower
   bound on every spanning `(v_0, v_{m+1})`-path `fanLRPathCost F j`, and is attained by some
   split index `j* : Fin (m + 1)`.
2. Exact 3-cut preservation: for every fan `F_{m+2}` and cut-edge weights `(w_L, w_R, w_P)`,
   the contracted weights `(w'_L, w'_R, w'_P)` plus `contractOffset F` reproduce the exact
   cost of all three traversal types `(L, P)`, `(R, P)`, and `(L, R)`.
3. Global Halin TSP optimality preservation: for any external completion costs
   `(extLP, extRP, extLR)` of `H \ F`, the minimum TSP tour cost in `H` equals
   `contractOffset F` plus the minimum TSP tour cost in the contracted Halin graph `H / F`.
4. Exact wheel base case: for every wheel `W_{n+3}` (`n ≥ 0`), `wheelOpt W` is a lower bound
   on every Hamiltonian cycle `wheelTourCost W j` and is attained by some `j* : Fin (n + 3)`.
5. Concrete end-to-end 7-vertex Halin graph verification (a 3-leaf fan `F_3` joined to a
   triangle with rim weights `d0, d1, d2`): contracting `F_3` to the wheel `W_3 = K_4` and
   evaluating `contractOffset F + wheelOpt W` equals the exact minimum over all 4 Hamiltonian
   cycles of the 7-vertex Halin graph for ALL arbitrary integer edge weights. -/
theorem main :
    (∀ (m : Nat) (F : Fan m),
      (∀ (j : Fin (m + 1)), fanCostLR F ≤ fanLRPathCost F j) ∧
      (∃ (j : Fin (m + 1)), fanLRPathCost F j = fanCostLR F))
    ∧ (∀ (m : Nat) (F : Fan m) (cw : CutWeights),
        let cw' := contractWeights F cw
        let off := contractOffset F
        cw'.wL + cw'.wP + off = cw.wL + cw.wP + fanCostLP F ∧
        cw'.wR + cw'.wP + off = cw.wR + cw.wP + fanCostRP F ∧
        cw'.wL + cw'.wR + off = cw.wL + cw.wR + fanCostLR F)
    ∧ (∀ (m : Nat) (F : Fan m) (cw : CutWeights) (extLP extRP extLR : Int),
        let cw' := contractWeights F cw
        let off := contractOffset F
        min (min (extLP + cw.wL + cw.wP + fanCostLP F)
                 (extRP + cw.wR + cw.wP + fanCostRP F))
            (extLR + cw.wL + cw.wR + fanCostLR F) =
          off + min (min (extLP + cw'.wL + cw'.wP)
                         (extRP + cw'.wR + cw'.wP))
                    (extLR + cw'.wL + cw'.wR))
    ∧ (∀ (n : Nat) (W : Wheel n),
        (∀ (j : Fin (n + 3)), wheelOpt W ≤ wheelTourCost W j) ∧
        (∃ (j : Fin (n + 3)), wheelTourCost W j = wheelOpt W))
    ∧ (∀ (F : Fan 1) (cw : CutWeights) (d0 d1 d2 : Int),
        let cw' := contractWeights F cw
        let W : Wheel 0 :=
          { spoke := fun i => if i.val = 0 then cw'.wP else if i.val = 1 then cw'.wL else cw'.wR
            rim := fun i => if i.val = 0 then d0 else if i.val = 1 then d1 else d2 }
        let tourLP := (d1 + d2) + cw.wL + cw.wP + fanCostLP F
        let tourRP := (d0 + d1) + cw.wR + cw.wP + fanCostRP F
        let tourLR0 := (d0 + d2) + cw.wL + cw.wR + fanLRPathCost F ⟨0, by omega⟩
        let tourLR1 := (d0 + d2) + cw.wL + cw.wR + fanLRPathCost F ⟨1, by omega⟩
        contractOffset F + wheelOpt W =
          min (min tourLP tourRP) (min tourLR0 tourLR1)) := by
  sorry

end OMA.S_mo_301102
