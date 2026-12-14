import OMAStatements.S_mo_328739
import Mathlib
open OMA.S_mo_328739

-- T = 1, k = 2, mu = (4/7, 3/7), alpha = 1/2: the prior norm is sqrt(25/49) = 5/7, so the bound
-- reads 4/7 <= 3/7, false; norm_num evaluates everything (including the square root).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328739.main) := fun h =>
  absurd ((h 1 2 (fun _ => 0) ![4/7, 3/7] one_pos two_pos (by norm_num [Fin.forall_fin_two])
    (by norm_num)).1 (1/2) (by norm_num) (by norm_num))
  (by norm_num [weightedVisits, visits, priorNorm, ← Real.sqrt_eq_rpow])
