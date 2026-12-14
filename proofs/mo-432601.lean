import OMAStatements.S_mo_432601

-- Problem: mo-432601 (statement written in this run, statements/mo-432601.lean)
-- Credit: @julianibarz

open scoped Topology
open Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_432601.main := by
  intro n k
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (‖x‖ ^ 2) ^ (k + 1)
  have hSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    (contDiff_norm_sq ℝ).pow (k + 1)
  have hzero : f 0 = 0 := by simp [f]
  have hpos (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) : f 0 < f x := by
    rw [hzero]
    exact pow_pos (pow_pos (norm_pos_iff.mpr hx) 2) (k + 1)
  refine ⟨f, fun x => -f x, hSmooth, hSmooth.neg, ?_, hpos, ?_⟩
  · have hOrder : (fun x => f x) =o[𝓝 0] (fun x => ‖x‖ ^ k) := by
      simpa only [f, ← pow_mul] using
        (isLittleO_norm_pow_norm_pow (E' := EuclideanSpace ℝ (Fin n))
          (show k < 2 * (k + 1) by omega))
    simpa only [sub_neg_eq_add] using hOrder.add hOrder
  · intro x hx
    exact neg_lt_neg (hpos x hx)
