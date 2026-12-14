import OMAStatements.S_mo_252506
import Mathlib
open OMA.S_mo_252506 Set Filter
open scoped Topology Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_252506.main := by
  have cx : Continuous (fun a : G => a.1) := @continuous_fst ℝ (ℝ × ℝ) _ _
  have cm : IsTopologicalGroup G := by
    letI : ContinuousMul G := ⟨by
      change Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (p.1.1 + p.2.1 + p.1.2.2 * p.2.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2))
      fun_prop⟩
    letI : ContinuousInv G := ⟨by
      change Continuous (fun a : ℝ × ℝ × ℝ => (-a.1 + a.2.2 * a.2.1, -a.2.1, -a.2.2))
      fun_prop⟩
    exact {}
  refine ⟨cm, inferInstanceAs (LocallyCompactSpace (ℝ × ℝ × ℝ)), inferInstanceAs (T2Space (ℝ × ℝ × ℝ)), ?_, ?_, ?_⟩
  · exact (isClosed_eq cx continuous_const).inter (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
  · intro z hz
    change ¬ (z.1 = 0 ∧ z.2.1 = 0) at hz
    by_cases hy : z.2.1 = 0
    · have hx : z.1 ≠ 0 := fun h => hz ⟨h,hy⟩
      refine ⟨{a : G | a.1 ≠ z.1}, (isClosed_eq cx continuous_const).isOpen_compl.mem_nhds (Ne.symm hx), ?_⟩
      rintro ⟨w, ⟨l,hl,u,hu,rfl⟩, r,hr,e⟩
      change l.1 = 0 ∧ l.2.1 = 0 at hl
      change r.1 = 0 ∧ r.2.1 = 0 at hr
      have ey := congrArg (fun a : G => a.2.1) e
      change l.2.1 + u.2.1 + r.2.1 = z.2.1 at ey
      have uy : u.2.1 = 0 := by simpa [hl.2,hr.2,hy] using ey
      have ex := congrArg (fun a : G => a.1) e
      change l.1 + u.1 + l.2.2 * u.2.1 + r.1 + (l.2.2 + u.2.2) * r.2.1 = z.1 at ex
      exact hu (by simpa [hl.1,hr.1,uy,hr.2] using ex)
    · refine ⟨{a : G | a.2.1 ≠ z.2.1}, (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).isOpen_compl.mem_nhds (Ne.symm hy), ?_⟩
      rintro ⟨w, ⟨l,hl,u,hu,rfl⟩, r,hr,e⟩
      change l.1 = 0 ∧ l.2.1 = 0 at hl
      change r.1 = 0 ∧ r.2.1 = 0 at hr
      have ey := congrArg (fun a : G => a.2.1) e
      change l.2.1 + u.2.1 + r.2.1 = z.2.1 at ey
      exact hu (by simpa [hl.2,hr.2] using ey)
  · intro hs
    obtain ⟨U,hU,hsub⟩ := hs {a : G | a.1 < 1} ((isOpen_lt cx continuous_const).mem_nhds (by change (0:ℝ) < 1; norm_num))
    have cf : Continuous (fun y : ℝ => ((0,y,0) : G)) := by
      change Continuous (fun y : ℝ => ((0:ℝ),y,(0:ℝ)))
      fun_prop
    have hn : (fun y : ℝ => ((0,y,0) : G)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := cf.continuousAt.preimage_mem_nhds hU
    obtain ⟨d,hd,hdU⟩ := Metric.mem_nhds_iff.mp hn
    let y := d / 2
    have hpos : 0 < y := by dsimp [y]; linarith
    have hu : ((0,y,0) : G) ∈ U := by
      apply hdU
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hpos]
      dsimp [y]; linarith
    let l : G := (0,0,y⁻¹)
    let u : G := (0,y,0)
    have hl : l ∈ H := by exact ⟨rfl,rfl⟩
    obtain ⟨v,hv,r,hr,e⟩ := hsub (show l*u*(1:G) ∈ (H : Set G)*U*H from ⟨_,⟨l,hl,u,hu,rfl⟩,1,H.one_mem,rfl⟩)
    change r.1 = 0 ∧ r.2.1 = 0 at hr
    have ex := congrArg (fun a : G => a.1) e
    change v.1 + r.1 + v.2.2 * r.2.1 = (0 + 0 + y⁻¹ * y) + 0 + (y⁻¹ + 0) * 0 at ex
    have hvx : v.1 = 1 := by simpa [hr.1,hr.2,ne_of_gt hpos] using ex
    exact (not_lt_of_ge hvx.ge) hv
