import OMAStatements.S_mo_372810
import Mathlib
open Set OMA.S_mo_372810

theorem OMA.solution : type_of% @OMA.S_mo_372810.main := by
  intro τ hτ
  let L : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
  have hL : chartInv = L := rfl
  let v : ℝ → Plane → Plane := fun _ x => (0,x.1)
  let T : ℝ → Plane → Plane := fun t x => (x.1,x.2 + t*x.1)
  refine ⟨v,T,fun x => continuousOn_const,?_,?_,?_,?_,?_,?_⟩
  · let B : Plane →L[ℝ] Plane := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    exact ⟨_, fun _ _ => B.lipschitz⟩
  · intro x
    simp [T]
  · intro x t ht
    have h := (hasDerivAt_const t x.1).prodMk ((hasDerivAt_const t x.2).add ((hasDerivAt_id t).mul_const x.1))
    simpa [T,v] using h
  · intro t ht
    rfl
  · intro u hu t ht h
    rw [rayTan,hL,L.fderiv] at h
    obtain ⟨w,hw⟩ := h
    have hh := congrArg Prod.snd hw
    change 0 = u at hh
    linarith
  · intro u hu t ht h
    obtain ⟨w,hw,he⟩ := h
    have hh := congrArg Prod.snd he
    change 0 = 0 + t * u at hh
    linarith [mul_pos ht.1 hu]
