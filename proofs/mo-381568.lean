import OMAStatements.S_mo_381568
import Mathlib

-- Problem: mo-381568
-- Upstream: https://mathoverflow.net/questions/381568
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_381568

open Filter Topology OMA.S_mo_381568

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem fixed_iff {p : Op F} {W : Submodule ℂ F} (hp : Projects p W) (v : F) :
    p v = v ↔ v ∈ W :=
  ⟨fun h => h ▸ hp.1 v, fun h => hp.2 v h⟩

private theorem idempotent_of_projects {p : Op F} {W : Submodule ℂ F}
    (hp : Projects p W) : p * p = p :=
  ContinuousLinearMap.ext fun v => hp.2 _ (hp.1 v)

private theorem inverse_apply_left {b : Op F} (hb : IsUnit b) (v : F) :
    Ring.inverse b (b v) = v :=
  congrArg (fun T : Op F => T v) (Ring.inverse_mul_cancel b hb)

private theorem inverse_apply_right {b : Op F} (hb : IsUnit b) (v : F) :
    b (Ring.inverse b v) = v :=
  congrArg (fun T : Op F => T v) (Ring.mul_inverse_cancel b hb)

private theorem mul_eq_of_projects {p q : Op F} {W : Submodule ℂ F}
    (hq : Projects q W) (hp : ∀ v ∈ W, p v = v) : p * q = q :=
  ContinuousLinearMap.ext fun v => hp _ (hq.1 v)

private theorem mul_zero_of_projects {p q : Op F} {W : Submodule ℂ F}
    (hq : Projects q W) (hp : ∀ v ∈ W, p v = 0) : p * q = 0 :=
  ContinuousLinearMap.ext fun v => hp _ (hq.1 v)

variable [FiniteDimensional ℂ F]

private theorem eventually_unit {B : E → Op F} {x : E}
    (hB : DifferentiableAt ℂ B x) (hBx : IsUnit (B x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (B y) := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  exact hB.continuousAt.eventually (Units.isOpen.mem_nhds hBx)

theorem holSub_iff_projects (W : E → Submodule ℂ F) (x : E) :
    HolSub W x ↔
      ∃ Q : E → Op F, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y) := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨U, hU⟩ := (W x).exists_isCompl
    let p : Op F := ((W x).projection U hU).toContinuousLinearMap
    have hp : Projects p (W x) :=
      ⟨Submodule.projection_apply_mem hU, fun _ hv =>
        Submodule.projection_apply_of_mem_left hU hv⟩
    refine ⟨fun y => B y * p * Ring.inverse (B y), ?_⟩
    filter_upwards [hB] with y ⟨hd, hu, hW⟩
    refine ⟨(hd.mul (differentiableAt_const (c := p))).mul (hd.inverse hu), ?_⟩
    constructor
    · intro v
      exact (hW _).2 (hp.1 _)
    · intro v hv
      have hw : B y (Ring.inverse (B y) v) = v := inverse_apply_right hu v
      have hm := (hW (Ring.inverse (B y) v)).1 (hw.symm ▸ hv)
      change B y (p (Ring.inverse (B y) v)) = v
      rw [hp.2 _ hm, hw]
  · rintro ⟨Q, hQ⟩
    let p := Q x
    let B : E → Op F := fun y => Q y * p + (1 - Q y) * (1 - p)
    have hQx := hQ.self_of_nhds
    have hp : Projects p (W x) := hQx.2
    have hp2 := idempotent_of_projects hp
    have hdiff : ∀ y, DifferentiableAt ℂ Q y → DifferentiableAt ℂ B y := by
      intro y hy
      exact (hy.mul (differentiableAt_const (c := p))).add
        (((differentiableAt_const (c := (1 : Op F))).sub hy).mul (differentiableAt_const (c := 1 - p)))
    have hBx : B x = 1 := by
      change p * p + (1 - p) * (1 - p) = 1
      rw [sub_mul, one_mul, mul_sub, mul_one, hp2, sub_self, sub_zero, add_sub_cancel]
    have hunit := eventually_unit (hdiff x hQx.1) (hBx ▸ isUnit_one)
    refine ⟨B, ?_⟩
    filter_upwards [hQ, hunit] with y ⟨hd, hq⟩ hu
    have hq2 := idempotent_of_projects hq
    have hleft : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp2, sub_self]
    have hright : Q y * (1 - Q y) = 0 := by rw [mul_sub, mul_one, hq2, sub_self]
    have hcomm : B y * p = Q y * B y := by
      change (Q y * p + (1 - Q y) * (1 - p)) * p =
        Q y * (Q y * p + (1 - Q y) * (1 - p))
      rw [add_mul, mul_add, mul_assoc (Q y) p p, mul_assoc (1 - Q y) (1 - p) p,
        hp2, hleft, mul_zero, add_zero, ← mul_assoc (Q y) (Q y) p,
        ← mul_assoc (Q y) (1 - Q y) (1 - p), hq2, hright, zero_mul, add_zero]
    refine ⟨hdiff y hd, hu, fun v => ?_⟩
    have hc : B y (p v) = Q y (B y v) :=
      congrArg (fun T : Op F => T v) hcomm
    rw [← fixed_iff hq, ← fixed_iff hp, ← hc]
    constructor
    · intro hv
      simpa only [inverse_apply_left hu] using congrArg (fun w : F => (Ring.inverse (B y)) w) hv
    · exact congrArg (B y)

theorem spectral_iff {ι : Type} [Fintype ι] (x : E) (A : E → Op F)
    (μ : ι → E → ℂ) (P : ι → E → Op F)
    (hP : ∀ᶠ y in 𝓝 x, Spectral A μ P y) :
    (∀ i, HolSub (eig A (μ i)) x) ↔
      ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (P i) y := by
  classical
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  constructor
  · intro hW
    choose Q hQ using fun i => (holSub_iff_projects (eig A (μ i)) x).1 (hW i)
    have hQall := Filter.eventually_all.2 hQ
    have hQx := hQall.self_of_nhds
    have hPx := hP.self_of_nhds
    let B : E → Op F := fun y => ∑ j, Q j y * P j x
    have hdiff (y : E) (hy : ∀ j, DifferentiableAt ℂ (Q j) y) :
        DifferentiableAt ℂ B y :=
      DifferentiableAt.fun_sum fun j _ =>
        (hy j).mul (differentiableAt_const (c := P j x))
    have hBx : B x = 1 := by
      calc
        B x = ∑ j, P j x :=
          Finset.sum_congr rfl fun j _ => mul_eq_of_projects (hPx.2.1 j) (hQx j).2.2
        _ = 1 := hPx.1
    have hunit := eventually_unit (hdiff x fun j => (hQx j).1) (hBx ▸ isUnit_one)
    intro i
    have hconj : P i =ᶠ[𝓝 x] fun y => B y * P i x * Ring.inverse (B y) := by
      filter_upwards [hP, hQall, hunit] with y hy hqy hu
      apply (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu).2
      have hleft : P i y * B y = Q i y * P i x := by
        change P i y * (∑ j, Q j y * P j x) = _
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [← mul_assoc, mul_eq_of_projects (hqy i).2 (hy.2.1 i).2]
        · intro j _ hji
          rw [← mul_assoc, mul_zero_of_projects (hqy j).2 (hy.2.2 i j hji.symm), zero_mul]
        · simp
      have hright : B y * P i x = Q i y * P i x := by
        change (∑ j, Q j y * P j x) * P i x = _
        rw [Finset.sum_mul, Finset.sum_eq_single i]
        · rw [mul_assoc, idempotent_of_projects (hPx.2.1 i)]
        · intro j _ hji
          rw [mul_assoc, mul_zero_of_projects (hPx.2.1 i) (hPx.2.2 j i hji), mul_zero]
        · simp
      exact hleft.trans hright.symm
    filter_upwards [hQall, hunit, hconj.eventuallyEq_nhds] with y hqy hu heq
    have hd := hdiff y fun j => (hqy j).1
    exact ((hd.mul (differentiableAt_const (c := P i x))).mul (hd.inverse hu)).congr_of_eventuallyEq heq
  · intro hd i
    apply (holSub_iff_projects (eig A (μ i)) x).2
    refine ⟨P i, ?_⟩
    filter_upwards [hd i, hP] with y hdy hpy
    exact ⟨hdy, hpy.2.1 i⟩

end OMA.Aux_mo_381568

theorem OMA.solution : type_of% @OMA.S_mo_381568.main := by
  intro E F _ _ _ _ _ x
  exact ⟨fun W => OMA.Aux_mo_381568.holSub_iff_projects W x,
    fun A μ P hP => OMA.Aux_mo_381568.spectral_iff x A μ P hP⟩
