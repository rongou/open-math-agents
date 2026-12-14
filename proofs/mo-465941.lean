import OMAStatements.S_mo_465941
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

open OMA.S_mo_465941

theorem OMA.solution : type_of% @OMA.S_mo_465941.main := by
  intro E _ _ b u u' t hsym hu
  have h := (b.isBoundedBilinearMap.hasFDerivAt (u t, u t)).comp_hasDerivAt t (hu.prodMk hu)
  have hval : (b.isBoundedBilinearMap.deriv (u t, u t)) (u', u') = 2 * b u' (u t) := by
    change b (u t) u' + b u' (u t) = 2 * b u' (u t)
    rw [hsym (u t) u']
    ring
  have hd : HasDerivAt (fun s => b (u s) (u s)) (2 * b u' (u t)) t := by
    rw [← hval]
    exact h
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  ring
