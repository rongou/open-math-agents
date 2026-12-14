import OMAStatements.S_mo_303308
import Mathlib
open OMA.S_mo_303308 MeasureTheory Filter Set
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_303308.main := by
 classical
 constructor
 · simp [U]
 · intro k hk t ht x hx
   let h : Kernel := fun s z y => if z < 0 ↔ y < 0 then k s z y else 0
   have loc (z : ℝ) (hz : z ∈ U) : ∀ᶠ w in 𝓝 z, (w < 0 ↔ z < 0) := by
    have hn : z ≠ 0 := hz
    rcases lt_or_gt_of_ne hn with hn|hn
    · filter_upwards [gt_mem_nhds hn] with w hw using iff_of_true hw hn
    · filter_upwards [lt_mem_nhds hn] with w hw using iff_of_false (not_lt.mpr hw.le) (not_lt.mpr hn.le)
   have hd : ∀ s > 0, ∀ z ∈ U, ∀ y ∈ U, ∃ a b : ℝ,
       HasDerivAt (fun r => h r z y) b s ∧ HasDerivAt (fun w => h s w y) a z ∧
       HasDerivAt (deriv (fun w => h s w y)) b z := by
    intro s hs z hz y hy
    obtain ⟨a,b,hab,haz,hbz⟩ := hk.1.2.1 s hs z hz y hy
    by_cases e : z < 0 ↔ y < 0
    · have eq : (fun w => h s w y) =ᶠ[𝓝 z] (fun w => k s w y) := by
       filter_upwards [loc z hz] with w hw; simp [h, hw.trans e]
      exact ⟨a,b,by simpa [h,e] using hab,haz.congr_of_eventuallyEq eq,hbz.congr_of_eventuallyEq eq.deriv⟩
    · have eq : (fun w => h s w y) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
       filter_upwards [loc z hz] with w hw; simp [h,hw,e]
      refine ⟨0,0,by simpa [h,e] using hasDerivAt_const s (0:ℝ),(hasDerivAt_const z 0).congr_of_eventuallyEq eq,?_⟩
      apply (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
      simpa using eq.deriv
   have hh : Fundamental h := by
    refine ⟨?_, hd, ?_, ?_⟩
    · intro s hs z hz y hy
      dsimp [h]; split <;> first | exact hk.1.1 s hs z hz y hy | exact le_rfl
    · intro f hf hc hu y hy
      let g := fun z : ℝ => if z < 0 ↔ y < 0 then f z else 0
      have sub : Function.support g ⊆ Function.support f := by
       intro z hz; contrapose! hz; simp_all [Function.mem_support,g]
      have sub' : tsupport g ⊆ tsupport f := closure_mono sub
      have cg : Continuous g := continuous_iff_continuousAt.mpr fun z => by
       by_cases hz : z ∈ U
       · by_cases e : z < 0 ↔ y < 0
         · apply hf.continuousAt.congr_of_eventuallyEq
           filter_upwards [loc z hz] with w hw; simp [g,hw,e]
         · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
           filter_upwards [loc z hz] with w hw; simp [g,hw,e]
       · have hn : z ∉ tsupport g := fun hh => hz (hu (sub' hh))
         exact continuousAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
      have lim := hk.1.2.2.1 g cg (hc.of_isClosed_subset (isClosed_tsupport _) sub') (sub'.trans hu) y hy
      have eqfun : (fun s => ∫ z in U, h s z y * f z) =
          (fun s => ∫ z in U, k s z y * g z) := by
       funext s
       apply integral_congr_ae
       filter_upwards with z
       by_cases e : z < 0 ↔ y < 0 <;> simp [h,g,e]
      rw [eqfun]
      have gy : g y = f y := by simp [g]
      rwa [gy] at lim
    · intro s hs z hz y hy
      obtain ⟨a,b,ht',hx',hxx'⟩ := hd s hs z hz y hy
      exact ht'.deriv.trans hxx'.deriv.symm
   have zero : ∀ y ∈ Icc (1:ℝ) 2, k t x y = 0 := by
    intro y hy
    have yp : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have xu : x ∈ U := ne_of_lt hx
    have yu : y ∈ U := ne_of_gt yp
    apply le_antisymm _ (hk.1.1 t ht x xu y yu)
    simpa [h,hx,not_lt.mpr yp.le] using hk.2 h hh t ht x xu y yu
   rw [setIntegral_congr_fun measurableSet_Icc zero]; simp only [integral_zero]
   have cf : Continuous (free t x) := by unfold free; fun_prop
   apply (integral_pos_iff_support_of_nonneg_ae _ (cf.continuousOn.integrableOn_compact isCompact_Icc)).2
   · have es : Function.support (free t x) = univ := by
      ext y; simp only [Function.mem_support,mem_univ,iff_true]; unfold free; positivity
     simp [es, Real.volume_Icc]
   · filter_upwards with y; unfold free; positivity
