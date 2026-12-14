import OMAStatements.S_mo_500235
import Mathlib

open Set Filter Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_500235.main := by
  intro N M F E _ _ _ _ _ _ _ _ _ _ _ _ U V f a φ o _ w _ z c b j k
  classical
  let D := fderiv ℝ f
  let B := fun x => (a (f x)).comp (φ x)
  have d : ContDiffOn ℝ ∞ D U := z.fderiv_of_isOpen o (by simp)
  have e : ContDiffOn ℝ ∞ B U := (c.comp z w).clm_comp b
  have s (x : N) (hx : x ∈ U) : ∃ R : M →L[ℝ] N, ∀ v, R (D x v) = v := by
    obtain ⟨r, hr⟩ := (D x).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (j x hx))
    exact ⟨r.toContinuousLinearMap, fun v => LinearMap.congr_fun hr v⟩
  let R := fun x => if hx : x ∈ U then (s x hx).choose else 0
  have t (x) (hx : x ∈ U) (v) : R x (D x v) = v := by
    simpa [R, hx] using (s x hx).choose_spec v
  let L := fun x => (R x).comp (B x)
  have u (x) (hx : x ∈ U) (v) : D x (L x v) = B x v := by
    obtain ⟨w, hw⟩ := k x hx v
    change D x w = B x v at hw
    change D x (R x (B x v)) = B x v
    rw [← hw, t x hx]
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    let G := fun y => (R x).comp (D y)
    have q := o.mem_nhds hx
    have g : ContDiffAt ℝ ∞ G x := contDiffAt_const.clm_comp (d.contDiffAt q)
    have l : (ContinuousLinearEquiv.refl ℝ N) = G x := by ext v; exact (t x hx v).symm
    haveI : CompleteSpace N := FiniteDimensional.complete ℝ N
    have m := contDiffAt_map_inverse (n := ∞) (ContinuousLinearEquiv.refl ℝ N)
    rw [l] at m
    have n : ContDiffAt ℝ ∞ (fun y => (G y).inverse.comp ((R x).comp (B y))) x :=
      (m.comp x g).clm_comp (contDiffAt_const.clm_comp (e.contDiffAt q))
    apply ContDiffAt.contDiffWithinAt
    apply n.congr_of_eventuallyEq
    have p : ∀ᶠ y in 𝓝 x, (G y).IsInvertible := g.continuousAt.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, l⟩)
    filter_upwards [p, q] with y hy hyU
    ext v
    symm
    apply hy.inverse_apply_eq.mpr
    exact congrArg (fun w => R x w) (u y hyU v).symm
  · intro x hx v w
    exact ⟨fun hw => j x hx (hw.trans (u x hx v).symm), fun hw => hw ▸ u x hx v⟩
