import OMAStatements.S_mo_212810
import Mathlib
open OMA.S_mo_212810
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212810.main) := by
 intro h
 have he := h ℚ 2 (by norm_num) (fun n hn => ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))) (0,Finsupp.single (0,0) 1,0)
 have hh := congrArg (fun t : A ℚ × A ℚ × A ℚ × A ℚ => t.2.2.2 (-1,1)) he
 norm_num [d1,d2,lx,rx,ly,ry,Finsupp.sum_single_index,Finsupp.single_apply, -Finsupp.single_mul] at hh
