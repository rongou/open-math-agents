import OMAStatements.S_arxiv_2111_02285
import Mathlib
open Filter Set OMA.S_arxiv_2111_02285
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285.main := by
  classical
  intro I _ e a l r he ht hl ha hA
  have uni (k : I) (R : ℝ) : TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, spectralTerm e a k n s) (fun s => ∑' n, spectralTerm e a k n s) atTop (Metric.ball 0 R) := by
    apply tendstoUniformlyOn_tsum_nat_eventually ((ha k).mul_right 2)
    filter_upwards [ht.eventually_ge_atTop (2*R)] with n hn
    intro s hs
    have hs' : ‖s‖ < R := by simpa using hs
    have hh := norm_sub_le_norm_add (e n : ℂ) s
    rw [Complex.norm_real, Real.norm_of_nonneg (he n).le, add_comm] at hh
    have hd : 0 < ‖s + (e n : ℂ)‖ := by linarith [he n]
    simp only [spectralTerm, norm_mul, norm_div, Complex.norm_real]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_of_nonneg (he n).le, div_le_iff₀ hd]
    linarith
  refine ⟨fun k R _ => (uni k R).mono inter_subset_left, ?_⟩
  have diff (k : I) (s : ℂ) (hs : s ∈ poleFree e) : DifferentiableAt ℂ (fun z => ∑' n, spectralTerm e a k n z) s := by
    let R := ‖s‖ + 1
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_ge_atTop R)
    let P := (Finset.range N).image (fun n => -(e n : ℂ))
    let U := Metric.ball (0:ℂ) R ∩ (P : Set ℂ)ᶜ
    have ho : IsOpen U := Metric.isOpen_ball.inter P.finite_toSet.isClosed.isOpen_compl
    have hUs : s ∈ U := by
      constructor
      · simpa [R] using (show ‖s‖ < ‖s‖ + 1 by linarith)
      · intro h
        obtain ⟨n,_,hn⟩ := Finset.mem_image.mp h
        exact hs ⟨n,hn⟩
    have hD (n : ℕ) (z : ℂ) (hz : z ∈ U) : z + (e n : ℂ) ≠ 0 := by
      intro h
      have hz' : z = -(e n : ℂ) := eq_neg_of_add_eq_zero_left h
      by_cases hn : n < N
      · exact hz.2 (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,hz'.symm⟩)
      · have hh : ‖z‖ < R := by simpa using hz.1
        rw [hz', norm_neg, Complex.norm_real, Real.norm_of_nonneg (he n).le] at hh
        exact (not_lt_of_ge (hN n (by omega))) hh
    suffices d : DifferentiableOn ℂ (fun z => ∑' n, spectralTerm e a k n z) U from d.differentiableAt (ho.mem_nhds hUs)
    apply ((uni k R).mono (show U ⊆ _ from inter_subset_left)).tendstoLocallyUniformlyOn.differentiableOn _ ho
    filter_upwards with N
    apply DifferentiableOn.fun_sum
    intro n _ z hz
    unfold spectralTerm
    fun_prop (disch := exact hD n z hz)
  refine ⟨fun k s hs => (diff k s hs).differentiableWithinAt, ?_⟩
  let H := {s : ℂ | 0 < s.re}
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hP (s : ℂ) (hs : s ∈ H) : s ∈ poleFree e := by
    rintro ⟨n,rfl⟩
    change 0 < (-(e n : ℂ)).re at hs
    simp at hs
    linarith [he n]
  apply DifferentiableOn.analyticOnNhd _ ho
  apply TendstoLocallyUniformlyOn.differentiableOn (F := fun (t : Finset I) s => ∑ k ∈ t, (Complex.exp (-(l k : ℂ) * s) - Complex.exp (-(r k : ℂ) * s)) * (∑' n, spectralTerm e a k n s)) (φ := atTop) _ _ ho
  · apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply tendstoUniformlyOn_tsum (hA.mul_left 2)
    intro k s hs
    change 0 < s.re at hs
    have hb (x : ℝ) (hx : 0 ≤ x) : ‖Complex.exp (-(x : ℂ) * s)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp [Complex.mul_re]
      positivity
    rw [norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
    · exact (norm_sub_le _ _).trans (by linarith [hb _ (hl k).1,hb _ (hl k).2])
    · apply tsum_of_norm_bounded (ha k).hasSum
      intro n
      have hh := Complex.re_le_norm (s + (e n : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re] at hh
      rw [spectralTerm, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (he n).le]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (by linarith [he n])).2 (by linarith))
  · filter_upwards with t
    apply DifferentiableOn.fun_sum
    intro k _ s hs
    apply DifferentiableWithinAt.mul _ (diff k s (hP s hs)).differentiableWithinAt
    fun_prop
