import OMAStatements.S_mo_358197
import Mathlib
open OMA.S_mo_358197 Set
open scoped ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_358197.main := by
  classical
  intro n hn f hm hf
  have co (i : Fin n) : ContDiffOn ℝ ∞ (fun x : E n => x i) (D n) := by fun_prop
  constructor
  · rintro ⟨fixes,g,gm,gg,gl,gr⟩
    refine ⟨fun u _ x hx => congrArg u (fixes x hx), ?_, ?_⟩
    · intro u v hu hv he x hx
      simpa [Function.comp_def, gr hx] using he (gm hx)
    · intro u hu
      exact ⟨u ∘ g, hu.comp gg gm, fun x hx => congrArg u (gl hx)⟩
  · rintro ⟨ht,hi,hs⟩
    constructor
    · intro x hx
      ext i
      exact ht _ (co i) x hx
    have sur : SurjOn f (D n) (D n) := by
      intro y hy
      by_contra h
      have hc := (isCompact_closedBall (0 : E n) 1).image_of_continuousOn hf.continuousOn
      obtain ⟨r,hr,hrb⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl y h
      let b : ContDiffBump y := ⟨r/2, r, by positivity, by linarith⟩
      have he : EqOn ((fun x => b x) ∘ f) ((fun _ => (0:ℝ)) ∘ f) (D n) := by
        intro x hx
        apply b.zero_of_le_dist
        by_contra! hk
        exact hrb hk ⟨x,hx,rfl⟩
      have hh := hi _ _ b.contDiff.contDiffOn contDiffOn_const he hy
      have ho : (b : E n → ℝ) y = 1 := by
        first | exact b.eq_one (by simpa using b.rIn_pos.le) | exact b.eq_one_of_dist_le (by simpa using b.rIn_pos.le) | exact b.eq_one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le) | exact b.eq_one_of_mem_closedBall (by simpa using b.rIn_pos.le) | exact b.eq_one_of_mem_ball (Metric.mem_ball_self b.rIn_pos) | exact b.eq_one_of_dist_le_rIn (by simpa using b.rIn_pos.le) | exact b.eventuallyEq_one.eq_of_nhds
      change (b : E n → ℝ) y = 0 at hh
      linarith
    choose v hv he using fun i => hs _ (co i)
    let g : E n → E n := fun x => WithLp.toLp 2 (fun i => v i x)
    have gl : LeftInvOn g f (D n) := by
      intro x hx
      ext i
      exact he i hx
    refine ⟨g, ?_, ?_, gl, ?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := sur hy
      rwa [gl hx]
    · exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hv)
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := sur hy
      rw [gl hx]
