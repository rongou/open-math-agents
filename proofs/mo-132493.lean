import OMAStatements.S_mo_132493
import Mathlib
open OMA.S_mo_132493
theorem OMA.solution : type_of% @OMA.S_mo_132493.main := by
  have hn : ¬ Isometric 1 (-1) := fun ⟨e, he⟩ => by
    have h := congrArg (fun z : GaussianQ => z.re) (he 1 1)
    simp [lineForm, QuadraticAlgebra.re_one] at h
    nlinarith [sq_nonneg (e 1).re, sq_nonneg (e 1).im]
  refine ⟨QuadraticAlgebra.finrank_eq_two _ _, Module.finrank_self _, hn, fun P ⟨c, hc, hu⟩ => ?_⟩
  by_contra! H
  obtain ⟨e, he⟩ := hu 1 (H 1)
  obtain ⟨e', he'⟩ := hu (-1) (H (-1))
  exact hn ⟨e.symm.trans e', fun x y => by simpa using (he' (e.symm x) (e.symm y)).trans (he _ _).symm⟩
