import OMAStatements.S_mo_161863

/-!
Proof for MathOverflow 161863: a continuous linear projection `P : X →L[ℝ] X` lifts to an
idempotent linear map `P_𝒰` on `ultrapower X 𝒰 = boundedSeq X ⧸ nullSeq X 𝒰` whose range
is the natural copy of the ultrapower of `range P`.
Credit: @yhay81
-/

open OMA.S_mo_161863

theorem OMA.solution : type_of% @OMA.S_mo_161863.main := by
  intro X _ _ 𝒰 P hP
  have hPbdd : ∀ x : boundedSeq X, (fun n => P (x.1 n)) ∈ boundedSeq X := by
    rintro ⟨x, C, hC⟩
    refine ⟨‖P‖ * max C 0, fun n => ?_⟩
    exact (P.le_opNorm (x n)).trans
      (mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (norm_nonneg P))
  let mapB : boundedSeq X →ₗ[ℝ] boundedSeq X :=
    { toFun := fun x => ⟨fun n => P (x.1 n), hPbdd x⟩
      map_add' := fun x y => by
        ext n
        exact P.map_add (x.1 n) (y.1 n)
      map_smul' := fun c x => by
        ext n
        exact P.map_smul c (x.1 n) }
  have hnull : nullSeq X 𝒰 ≤ Submodule.comap mapB (nullSeq X 𝒰) := by
    intro x hx
    change Filter.Tendsto (fun n => ‖P (x.1 n)‖) 𝒰 (nhds 0)
    have hmul : Filter.Tendsto (fun n => ‖P‖ * ‖x.1 n‖) 𝒰 (nhds (‖P‖ * 0)) :=
      hx.const_mul ‖P‖
    rw [mul_zero] at hmul
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => P.le_opNorm (x.1 n)) hmul
  let P_U : ultrapower X 𝒰 →ₗ[ℝ] ultrapower X 𝒰 :=
    Submodule.mapQ (nullSeq X 𝒰) (nullSeq X 𝒰) mapB hnull
  refine ⟨P_U, ?_, ?_, ?_⟩
  · intro x
    exact ⟨mapB x, fun _ => rfl, Submodule.mapQ_apply _ _ _ _⟩
  · apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change P_U (P_U (Submodule.Quotient.mk x)) = P_U (Submodule.Quotient.mk x)
      rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
      congr 1
      ext n
      change P (P (x.1 n)) = P (x.1 n)
      exact congrArg (fun f : X →L[ℝ] X => f (x.1 n)) hP
  · intro q
    constructor
    · rintro ⟨r, rfl⟩
      induction r using Submodule.Quotient.induction_on with
      | H x =>
        refine ⟨mapB x, fun n => ⟨x.1 n, rfl⟩, ?_⟩
        exact (Submodule.mapQ_apply _ _ _ _).symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [Submodule.mapQ_apply]
      congr 1
      ext n
      rcases hx n with ⟨v, hv⟩
      change P (x.1 n) = x.1 n
      rw [← hv]
      exact congrArg (fun f : X →L[ℝ] X => f v) hP
