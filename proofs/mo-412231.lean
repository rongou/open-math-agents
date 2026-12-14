import OMAStatements.S_mo_412231
import Mathlib
open OMA.S_mo_412231

theorem i {G K : Type} [Group G] [Countable G] [Field K] [Algebra ℝ K] {n : ℕ} (hn : 0 < n) (rep : G →* GL (Fin n) K) (h : Works G K n rep) : False := by
  have := rep.rangeRestrict_surjective.countable
  refine not_countable (α := ℝ) (Function.Injective.countable (f := fun t => (⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom
    (Units.mk0 (algebraMap ℝ K (Real.exp t)) (by simp [Real.exp_ne_zero])), h.2.1 _ ⟨1, fun x => ?_⟩⟩ : rep.range)) fun a b e => ?_)
  · simp only [one_mul, inv_one, mul_one]
    exact mul_inv_eq_of_eq_mul (Matrix.scalar_commute _ (fun _ => .all _ _) _).units_of_val
  simpa using congrArg (fun M : rep.range => M.1.1 ⟨0, hn⟩ ⟨0, hn⟩) e

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412231.main) := by
  intro h
  have : Countable (Surface 2) := by unfold Surface PresentedGroup; exact QuotientGroup.mk_surjective.countable
  rcases h 2 le_rfl with ⟨n, hn, ⟨rep, hr⟩ | ⟨rep, hr⟩⟩ <;> exact i hn rep hr
