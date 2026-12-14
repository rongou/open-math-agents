import OMAStatements.S_mo_479235
import Mathlib

-- Problem: mo-479235
-- Upstream: https://mathoverflow.net/questions/479235
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter OMA.S_mo_479235

theorem OMA.solution : type_of% @OMA.S_mo_479235.main := by
  intro E _ _ f hf
  obtain ⟨R, hR⟩ := hf
  have upper (x : E) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, ‖f i - x‖ < asympRadius f x + ε := by
    refine eventually_lt_add_pos_of_limsup_le ?_ le_rfl he
    exact ⟨R + ‖x‖, eventually_map.mpr (Eventually.of_forall fun i =>
      (norm_sub_le _ _).trans (add_le_add_left (hR i) _))⟩
  have bound (x : E) (c : ℝ)
      (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖f i - x‖ ≤ c + ε) :
      asympRadius f x ≤ c := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun i =>
      norm_nonneg (f i - x)) (h ε he)
  have lip (x y : E) : asympRadius f x ≤ asympRadius f y + ‖x - y‖ := by
    apply bound
    intro ε he
    filter_upwards [upper y ε he] with i hi
    have ht := norm_sub_le_norm_sub_add_norm_sub (f i) y x
    rw [norm_sub_rev y x] at ht
    linarith
  constructor
  · intro x y
    have hy := lip y x
    rw [norm_sub_rev y x] at hy
    exact abs_le.mpr ⟨by linarith, by linarith [lip x y]⟩
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply bound
  intro ε he
  filter_upwards [upper x ε he, upper y ε he] with i hx hy
  have hid : f i - (a • x + b • y) = a • (f i - x) + b • (f i - y) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.le ha)
    (mul_le_mul_of_nonneg_left hy.le hb)).trans (by linarith [congrArg (· * ε) hab])
