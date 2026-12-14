import OMAStatements.S_mo_270837
import Mathlib
open Unitary EuclideanSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270837.main) := by
  intro h
  let u := linearIsometryEquiv.symm (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1))
  have := congrArg (· (single 0 1)) (h _ u _ (isStarProjection_starProjection (U := ℂ ∙ single (0 : Fin 2) (1 : ℂ)))
    (fun n => by rw [← star_pow, mul_star_self_of_mem (pow_mem u.2 n), one_mul]) (fun n => by rw [← star_pow, star_mul_self_of_mem (pow_mem u.2 n), one_mul]))
  simp [Submodule.starProjection_singleton, u, linearIsometryEquiv, inner_single_left] at this

