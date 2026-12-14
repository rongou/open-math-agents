import OMAStatements.S_mo_308460
import Mathlib
open OMA.S_mo_308460

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308460.main) := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have E x (g : ℝ → ℝ) (hg : ∀ᶠ t in nhds x, 1 + b t * t ^ 2 = g t) : deriv (deriv fun t => 1 + b t * t ^ 2) x = deriv (deriv g) x :=
    (Filter.EventuallyEq.deriv hg).deriv.eq_of_nhds
  have := h (fun t => 1 + b t * t ^ 2) (contDiff_const.add (b.contDiff.mul (contDiff_id.pow 2))) (fun x => by have := b.nonneg (x := x); positivity)
    ⟨(3, 0), Prod.fst ⁻¹' Set.Ioi 2, isOpen_Ioi.preimage continuous_fst, by norm_num, fun q hq => ?_⟩ (0, 0)
  · simp only [gauss] at this
    rw [E 0 (fun t => 1 + t ^ 2) (b.eventuallyEq_one.mono fun x (hx : b x = 1) => by simp [hx]),
      show deriv (fun t : ℝ => 1 + t ^ 2) = fun t => 2 * t from funext fun t => by simp] at this
    simp at this
  rw [gauss, E _ (fun _ => 1) ((lt_mem_nhds hq).mono fun t (ht : 2 < t) => by simp [b.zero_of_le_dist (x := t) (by simp [abs_of_pos (by linarith : (0 : ℝ) < t)]; exact ht.le)])]
  simp
