import OMAStatements.S_mo_78698
import Mathlib
open OMA.S_mo_78698
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78698.main) := by
  intro h
  obtain ⟨δ, hδ, h'⟩ := h Prod.fst (fun x => (-1, -(x.1 ^ 2 + x.2 ^ 2))) (fun _ _ => (0, -1)) 0 1 contDiff_fst (by fun_prop) contDiff_const one_pos (fun _ _ => rfl) (by simp [hamiltonianField, sharp, fderiv_fst]) (fun x hx => by
    simp [sharp, fderiv_fst]; by_contra k; exact hx (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith)) (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith)))) _ Filter.univ_mem
  obtain ⟨γ, S, hS, hp, -, hs⟩ := h' (δ / 2) (by linarith) (by linarith)
  have := strictAnti_of_hasDerivAt_neg (fun t => hasFDerivAt_fst.comp_hasDerivAt t (hs t)) fun t => by
    simp [hamiltonianField, sharp, fderiv_fst]
    nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]
  exact (this hS).ne (congrArg Prod.fst (by simpa using hp 0))
