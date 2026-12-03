import OMAStatements.S_mo_234537
import Mathlib
open OMA.S_mo_234537 Set Filter Topology
private theorem mapTree {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {s : Set E} {t : Set F} {f : E → F} (hf : Continuous f)
    (h : ∀ z ∈ s, LimitTree t (f z)) {x} (hx : LimitTree s x) : LimitTree t (f x) := by
  induction hx with
  | leaf he => exact h _ he
  | node _ hu ih => exact LimitTree.node ih ((hf.tendsto _).comp hu)

theorem OMA.solution : type_of% @OMA.S_mo_234537.main := by
  intro E _ _ _ _ _
  constructor
  · intro H s
    let c := convexHull ℝ s
    let t : Set E := {x | LimitTree c x}
    have hc : Convex ℝ c := convex_convexHull ℝ s
    have ht : Convex ℝ t := by
      intro x hx y hy a b ha hb hab
      change LimitTree c (a • x + b • y)
      apply mapTree (f := fun z => a • z + b • y) (by fun_prop) _ (show LimitTree c x from hx)
      intro z hz
      apply mapTree (f := fun w => a • z + b • w) (by fun_prop) _ (show LimitTree c y from hy)
      intro w hw
      exact .leaf (hc hz hw ha hb hab)
    have hs : IsSeqClosed t := by
      intro u x hu hlim
      exact LimitTree.node hu hlim
    intro x hx
    exact closure_minimal (s := c) (fun _ he => LimitTree.leaf he) (H t ht hs) hx
  · intro H s hc hs
    apply closure_subset_iff_isClosed.mp
    intro x hx
    have h := H s
    rw [hc.convexHull_eq] at h
    have hh := h x hx
    clear hx
    induction hh with
    | leaf he => exact he
    | node _ hu ih => exact hs ih hu
