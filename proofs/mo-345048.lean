import OMAStatements.S_mo_345048

open OMA.S_mo_345048
open Set Filter Topology

namespace OMA.P_mo_345048

lemma phase {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hn : ∀ z ∈ U, ‖f z‖ = ‖g z‖) {a : ℂ} (ha : a ∈ U) (hga : g a ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ U, f z = c * g z := by
  have hU : ∀ᶠ z in 𝓝 a, z ∈ U := ho.eventually_mem ha
  have hne : ∀ᶠ z in 𝓝 a, g z ≠ 0 :=
    ((hg a ha).differentiableAt (ho.mem_nhds ha)).continuousAt.eventually_ne hga
  have hdiff : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun z => f z / g z) z := by
    filter_upwards [hU, hne] with z hz hgz
    exact ((hf z hz).differentiableAt (ho.mem_nhds hz)).div
      ((hg z hz).differentiableAt (ho.mem_nhds hz)) hgz
  have hnorm : ∀ᶠ z in 𝓝 a, ‖f z / g z‖ = 1 := by
    filter_upwards [hU, hne] with z hz hgz
    rw [norm_div, hn z hz, div_self (norm_ne_zero_iff.mpr hgz)]
  have hna : ‖f a / g a‖ = 1 := hnorm.self_of_nhds
  have hm : IsLocalMax (norm ∘ fun z => f z / g z) a := by
    filter_upwards [hnorm] with z hz
    exact le_of_eq (hz.trans hna.symm)
  have heq := Complex.eventually_eq_of_isLocalMax_norm hdiff hm
  have he : f =ᶠ[𝓝 a] (fun z => (f a / g a) * g z) := by
    filter_upwards [heq, hne] with z hz hgz
    exact (div_eq_iff hgz).mp hz
  exact ⟨f a / g a, hna, (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((hg.const_mul (f a / g a)).analyticOnNhd ho) hc ha he⟩

end OMA.P_mo_345048

open OMA.P_mo_345048

theorem OMA.solution : type_of% @OMA.S_mo_345048.main := by
  intro k Z f hf hn hZ hT hS
  obtain ⟨a, ha, hfa⟩ := hn
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have ho : IsOpen U := Complex.isOpen_im_gt 0
  have hc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hz0 (z : ℂ) (hz : z ∈ U) : z ≠ 0 := by
    intro h
    subst z
    simpa [U] using hz
  have ht (z : ℂ) (hz : z ∈ U) : z + 1 ∈ U := by
    simpa [U, Complex.add_im] using hz
  have hs (z : ℂ) (hz : z ∈ U) : -1 / z ∈ U := by
    change 0 < (-1 / z : ℂ).im
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr (hz0 z hz))
  have hdt : DifferentiableOn ℂ (fun z => f (z + 1)) U :=
    hf.comp (by fun_prop) (fun z hz => ht z hz)
  have hds : DifferentiableOn ℂ (fun z => f (-1 / z)) U := by
    apply hf.comp
    · exact DifferentiableOn.div (differentiableOn_const (-1 : ℂ)) differentiableOn_id hz0
    · exact fun z hz => hs z hz
  have hdp : DifferentiableOn ℂ (fun z : ℂ => z ^ ((k / 2 : ℝ) : ℂ)) U := by
    apply differentiableOn_id.cpow_const
    intro z hz
    exact Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz))
  have hdt_norm : ∀ z ∈ U, ‖f (z + 1)‖ = ‖f z‖ := by
    intro z hz
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← hZ (z + 1) (ht z hz), hT z hz, hZ z hz]
  have hds_norm : ∀ z ∈ U, ‖f (-1 / z)‖ = ‖z ^ ((k / 2 : ℝ) : ℂ) * f z‖ := by
    intro z hz
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← hZ (-1 / z) (hs z hz), hS z hz, hZ z hz, norm_mul, Complex.norm_cpow_real, mul_pow]
    have hp : (‖z‖ ^ (k / 2)) ^ (2 : ℕ) = ‖z‖ ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
      congr 1
      norm_num
    rw [hp]
  have hpa : a ^ ((k / 2 : ℝ) : ℂ) * f a ≠ 0 := by
    apply mul_ne_zero _ hfa
    apply norm_pos_iff.mp
    rw [Complex.norm_cpow_real]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (hz0 a ha)) _
  obtain ⟨c₁, hc₁, he₁⟩ := phase ho hc hdt hf hdt_norm ha hfa
  obtain ⟨c₂, hc₂, he₂⟩ := phase ho hc hds (hdp.mul hf) hds_norm ha hpa
  exact ⟨c₁, c₂, hc₁, hc₂, fun z hz => ⟨he₁ z hz, by simpa [mul_assoc] using he₂ z hz⟩⟩
