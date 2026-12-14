import OMAStatements.S_mo_447965
open OMA.S_mo_447965
theorem OMA.solution : type_of% @OMA.S_mo_447965.main := by
  rintro ⟨C, hC⟩
  have := hC (fun x _ => x ^ 4) (fun _ _ => 24) 1 1 (by fun_prop) one_pos one_pos (fun x y => by simp [biharmonic, dx, dy]; norm_num) 0 0
  simp [gauss, show dy (fun x _ => x ^ 4) = fun _ _ => 0 from by ext; simp [dy], dx] at this
