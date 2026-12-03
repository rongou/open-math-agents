import OMAStatements.S_mo_432455
import Mathlib
open OMA.S_mo_432455 Set Topology
private def clock (t : ℝ) : unitInterval := ⟨min 1 (max 0 (2*t-1)), by constructor <;> grind⟩
private theorem clock_cont : Continuous clock := by unfold clock; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_432455.main := by
  classical
  intro n S
  constructor
  · intro h
    obtain ⟨e⟩ := h.hequiv_unit'
    obtain ⟨H⟩ := e.left_inv
    let c := e.invFun ()
    have h0 (x : S) : H (0,x) = c := H.map_zero_left x
    have h1 (x : S) : H (1,x) = x := H.map_one_left x
    let T : Set (ℝ × E n) := {p | p = 0 ∨ 0 < p.1 ∧ p.1⁻¹ • p.2 ∈ S}
    have ht : StarConvex ℝ 0 T := by
      intro p hp a b ha hb hab
      rcases hp with hp | ⟨hp,hs⟩
      · simp [hp,T]
      · by_cases he : b = 0
        · simp [he,T]
        · right
          simp only [smul_zero,zero_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
          refine ⟨mul_pos (lt_of_le_of_ne hb (Ne.symm he)) hp, ?_⟩
          rwa [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ he, mul_one]
    let i : C(S,T) := ⟨fun x => ⟨(1,x.val), Or.inr (by simp [x.property])⟩, by fun_prop⟩
    let x (p : T) : S := if h : p.val.1⁻¹ • p.val.2 ∈ S then ⟨_,h⟩ else c
    let r (p : T) := H (clock p.val.1, x p)
    have hx (p : T) (hp : 0 < p.val.1) : (x p).val = p.val.1⁻¹ • p.val.2 := by
      have hs := p.property
      rcases hs with he | hs
      · simp [he] at hp
      · simp [x,hs.2]
    have hc : Continuous r := by
      apply continuous_iff_continuousAt.2
      intro p
      have hh : Continuous (fun q : T => q.val.1) := by fun_prop
      by_cases hp : 0 < p.val.1
      · have hxc : ContinuousAt x p := by
          apply IsInducing.subtypeVal.continuousAt_iff.2
          apply ContinuousAt.congr_of_eventuallyEq ((hh.continuousAt.inv₀ hp.ne').smul (show ContinuousAt (fun q : T => q.val.2) p by fun_prop))
          filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hp)] with q hq using hx q hq
        exact H.continuous.continuousAt.comp (((clock_cont.comp hh).continuousAt).prodMk hxc)
      · apply ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := c))
        have hh' : p.val.1 < 1/2 := by linarith
        filter_upwards [hh.continuousAt.eventually (gt_mem_nhds hh')] with q hq
        have he : clock q.val.1 = 0 := by apply Subtype.ext; change min 1 (max 0 (2*q.val.1-1)) = 0; grind
        simpa [r,he] using h0 (x q)
    refine ⟨T,0,Or.inl rfl,ht,i,⟨r,hc⟩,?_⟩
    intro y
    have hi : x (i y) = y := Subtype.ext (by simpa [i] using hx (i y) (by norm_num [i]))
    change H (clock 1,x (i y)) = y
    rw [hi,show clock 1 = 1 by apply Subtype.ext; norm_num [clock]]
    exact h1 y
  · rintro ⟨T,c,hc,ht,i,r,hi⟩
    obtain ⟨e⟩ := (ht.contractibleSpace ⟨c,hc⟩).hequiv_unit'
    obtain ⟨H⟩ := e.left_inv
    refine ⟨⟨{ toFun := e.toFun.comp i, invFun := r.comp e.invFun, left_inv := ⟨?_⟩, right_inv := ?_ }⟩⟩
    · exact { toFun := fun p => r (H (p.1,i p.2)), continuous_toFun := by fun_prop, map_zero_left := fun x => by simp, map_one_left := fun x => by simpa using hi x }
    · convert ContinuousMap.Homotopic.refl (ContinuousMap.id Unit) using 1
      exact Subsingleton.elim _ _
