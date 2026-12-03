import OMAStatements.S_mo_244105

-- Problem: mo-244105 (statement written in this run, statements/mo-244105.lean)
-- Credit: @julianibarz

open BoundedContinuousFunction Set Filter
open scoped Topology

namespace OMA.Mo244105

abbrev X := ℕ →ᵇ ℂ

noncomputable def shiftSeq (x : X) : X :=
  ofNormedAddCommGroup (fun n => Nat.casesOn n 0 (fun k => x k))
    (continuous_of_discreteTopology) ‖x‖ (by
      intro n
      cases n with
      | zero => exact (norm_zero (E := ℂ)).le.trans (norm_nonneg x)
      | succ n => exact norm_coe_le_norm x n)

@[simp] theorem shiftSeq_zero (x : X) : shiftSeq x 0 = 0 := rfl

@[simp] theorem shiftSeq_succ (x : X) (n : ℕ) : shiftSeq x (n + 1) = x n := rfl

theorem norm_shiftSeq (x : X) : ‖shiftSeq x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg x)).2
    intro n
    cases n with
    | zero => simp
    | succ n => simpa using norm_coe_le_norm x n
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (shiftSeq x))).2
    intro n
    simpa using norm_coe_le_norm (shiftSeq x) (n + 1)

noncomputable def shift : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := shiftSeq
      map_add' := by
        intro x y
        ext n
        cases n <;> simp
      map_smul' := by
        intro a x
        ext n
        cases n <;> simp }
    1 (by intro x; simp [norm_shiftSeq])

theorem shift_apply (x : X) : shift x = shiftSeq x := rfl

theorem shift_injective : Function.Injective shift := by
  intro x y h
  ext n
  simpa only [shift_apply, shiftSeq_succ] using congrArg (fun z : X => z (n + 1)) h

theorem exists_shift_eq {y : X} (hy : y 0 = 0) : ∃ x, shift x = y := by
  let x : X := ofNormedAddCommGroup (fun n => y (n + 1))
    continuous_of_discreteTopology ‖y‖ (fun n => norm_coe_le_norm y (n + 1))
  refine ⟨x, ?_⟩
  ext n
  cases n with
  | zero => simpa only [shift_apply, shiftSeq_zero] using hy.symm
  | succ n => rfl

theorem norm_constSeq (z : ℂ) : ‖BoundedContinuousFunction.const ℕ z‖ = ‖z‖ := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg z)).2 (fun _ => le_rfl)
  · exact norm_coe_le_norm (BoundedContinuousFunction.const ℕ z) 0

end OMA.Mo244105

open OMA.Mo244105

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244105.main) := by
  classical
  intro h
  -- The unit ball maps onto its hyperplane slice, and the translated piece fills the rest.
  let V : Set X := Metric.ball 0 1
  let c : X := BoundedContinuousFunction.const ℕ (3 : ℂ)
  let W : Set X := V ∩ {y : X | y 0 ≠ 0}
  let T : Set X := (fun x : X => x - c) ⁻¹' W
  let f : X → X := fun x => if x ∈ V then shift x else x - c
  have hV : IsOpen V := Metric.isOpen_ball
  have hW : IsOpen W :=
    hV.inter (isOpen_ne_fun (evalCLM ℂ (0 : ℕ)).continuous continuous_const)
  have hT : IsOpen T := hW.preimage (continuous_id.sub continuous_const)
  have mem_V (x : X) : x ∈ V ↔ ‖x‖ < 1 := by
    simp [V, Metric.mem_ball, dist_zero_right]
  have hc : ‖c‖ = 3 := by
    change ‖BoundedContinuousFunction.const ℕ (3 : ℂ)‖ = 3
    rw [norm_constSeq]
    norm_num
  have not_V_of_T {x : X} (hx : x ∈ T) : x ∉ V := by
    have hxc : ‖x - c‖ < 1 := (mem_V _).1 hx.1
    intro hxV
    have hx' := (mem_V _).1 hxV
    have htri := norm_sub_le x (x - c)
    rw [show x - (x - c) = c by abel, hc] at htri
    linarith
  have f_V {x : X} (hx : x ∈ V) : f x = shift x := if_pos hx
  have f_T {x : X} (hx : x ∈ T) : f x = x - c := if_neg (not_V_of_T hx)
  have add_mem_T {y : X} (hy : y ∈ W) : y + c ∈ T := by
    change y + c - c ∈ W
    rwa [add_sub_cancel_right]
  have f_add {y : X} (hy : y ∈ W) : f (y + c) = y :=
    (f_T (add_mem_T hy)).trans (add_sub_cancel_right y c)
  have hshift_mem (x : X) : shift x ∈ V ↔ x ∈ V := by
    rw [mem_V, mem_V, shift_apply, norm_shiftSeq]
  have hshift_zero (x : X) : shift x 0 = 0 := by
    rw [shift_apply, shiftSeq_zero]
  have hf : AnalyticOnNhd ℂ f (V ∪ T) := by
    intro x hx
    rcases hx with hx | hx
    · apply (shift.analyticAt x).congr
      filter_upwards [hV.eventually_mem hx] with y hy
      exact (f_V hy).symm
    · have ha : AnalyticAt ℂ (fun y : X => y - c) x :=
        analyticAt_id.sub analyticAt_const
      apply ha.congr
      filter_upwards [hT.eventually_mem hx] with y hy
      exact (f_T hy).symm
  have hbij : BijOn f (V ∪ T) V := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hx | hx
      · rw [f_V hx]
        exact (hshift_mem x).2 hx
      · rw [f_T hx]
        exact hx.1
    · intro x hx y hy hxy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact shift_injective ((f_V hx).symm.trans (hxy.trans (f_V hy)))
      · exfalso
        apply hy.2
        change (y - c) 0 = 0
        rw [← f_T hy, ← hxy, f_V hx, hshift_zero]
      · exfalso
        apply hx.2
        change (x - c) 0 = 0
        rw [← f_T hx, hxy, f_V hy, hshift_zero]
      · rw [f_T hx, f_T hy] at hxy
        simpa only [sub_add_cancel] using congrArg (fun z : X => z + c) hxy
    · intro y hy
      by_cases hy0 : y 0 = 0
      · obtain ⟨x, hxy⟩ := exists_shift_eq hy0
        have hx : x ∈ V := (hshift_mem x).1 (by rwa [hxy])
        exact ⟨x, Or.inl hx, (f_V hx).trans hxy⟩
      · have hyW : y ∈ W := ⟨hy, hy0⟩
        exact ⟨y + c, Or.inr (add_mem_T hyW), f_add hyW⟩
  obtain ⟨g, hg, hgf⟩ := h X X (V ∪ T) V f (hV.union hT) hV hf hbij
  have h0 : (0 : X) ∈ V := (mem_V _).2 (by simp)
  have hg0 : g 0 = 0 := by
    simpa only [f_V h0, map_zero] using hgf 0 (Or.inl h0)
  -- A continuous inverse would send every sufficiently small target point into the unit ball.
  have hnear : ∀ᶠ y in 𝓝 (0 : X), g y ∈ V :=
    (hg 0 h0).continuousAt.eventually_mem (hV.mem_nhds (by rwa [hg0]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnear
  let t : ℝ := min ε 1 / 2
  have ht : 0 < t := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have htε : t < ε := by
    dsimp [t]
    linarith [min_le_left ε (1 : ℝ)]
  have ht1 : t < 1 := by
    dsimp [t]
    linarith [min_le_right ε (1 : ℝ)]
  let y : X := BoundedContinuousFunction.const ℕ (t : ℂ)
  have hyNorm : ‖y‖ = t := by
    change ‖BoundedContinuousFunction.const ℕ (t : ℂ)‖ = t
    rw [norm_constSeq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hyV : y ∈ V := (mem_V _).2 (by rwa [hyNorm])
  have hy0 : y 0 ≠ 0 := by
    change (t : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt ht)
  have hgy : g y ∈ V := hball (by simpa [Metric.mem_ball, dist_zero_right, hyNorm] using htε)
  have hyW : y ∈ W := ⟨hyV, hy0⟩
  have hx : y + c ∈ T := add_mem_T hyW
  have hgxy : g y = y + c := by
    simpa only [f_add hyW] using hgf (y + c) (Or.inr hx)
  exact not_V_of_T hx (hgxy ▸ hgy)
