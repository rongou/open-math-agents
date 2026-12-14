import OMAReductions.R_wp_fujita_conjecture_R1_H1_R1

-- Credit: @pmaster, with OpenAI GPT-6.2 Astra (Ultra) in Codex.

open OMA.S_wp_fujita_conjecture Filter Function Set
open scoped Manifold ContDiff Topology

namespace FujitaCutoff

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  (L : HolomorphicLineBundle n M)

private abbrev coord (i j : M) := L.chart i ∘ (L.chart j).symm

private lemma overlap (i j : M) {z : Coordinates n}
    (hz : z ∈ (L.chart j).target) (hi : (L.chart j).symm z ∈ (L.chart i).source) :
    ∀ᶠ w in 𝓝 z, w ∈ (L.chart j).target ∧ (L.chart j).symm w ∈ (L.chart i).source :=
  ((L.chart j).isOpen_inter_preimage_symm (L.chart i).open_source).mem_nhds ⟨hz, hi⟩

private lemma coord_smooth (i j : M) {z : Coordinates n}
    (hz : z ∈ (L.chart j).target) (hi : (L.chart j).symm z ∈ (L.chart i).source) :
    ContDiffAt ℂ ω (coord L i j) z := by
  have h := (IsManifold.compatible_of_mem_maximalAtlas (L.compatible j) (L.compatible i)).1
  have h' : ContDiffOn ℂ ω (coord L i j)
      ((L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source) := by
    simpa [coord, contDiffPregroupoid, mfld_simps] using h
  exact h'.contDiffAt (overlap L i j hz hi)

private lemma det_smooth {z : Coordinates n}
    {F : Coordinates n → Coordinates n →L[ℂ] Coordinates n}
    (hF : ContDiffAt ℂ ∞ F z) :
    ContDiffAt ℂ ∞ (fun w => LinearMap.det (F w).toLinearMap) z := by
  classical
  simp_rw [← LinearMap.det_toMatrix', Matrix.det_apply', LinearMap.toMatrix'_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro j _
  exact (contDiffAt_apply ℂ ℂ (σ j) _).comp z (hF.clm_apply contDiffAt_const)

private lemma adj_comp (m : ℕ) (i j k y : M)
    (hi : y ∈ (L.chart i).source) (hj : y ∈ (L.chart j).source) (hk : y ∈ (L.chart k).source) :
    adjointTransition L m j k y * adjointTransition L m i j y = adjointTransition L m i k y := by
  let z := L.chart k y
  have hz : z ∈ (L.chart k).target := (L.chart k).map_source hk
  have hky : (L.chart k).symm z = y := (L.chart k).left_inv hk
  have hc : (coord L i j) ∘ (coord L j k) =ᶠ[𝓝 z] coord L i k := by
    filter_upwards [overlap L j k hz (hky ▸ hj)] with w hw
    simp only [coord, comp_apply, (L.chart j).left_inv hw.2]
  have hkj := (coord_smooth L j k hz (hky ▸ hj)).differentiableAt (by simp)
  have hji := (coord_smooth L i j ((L.chart j).map_source hj)
    (by simpa only [(L.chart j).left_inv hj] using hi)).differentiableAt (by simp)
  have hjz : coord L j k z = L.chart j y := congrArg (L.chart j) hky
  have hd : fderiv ℂ (coord L i k) z =
      (fderiv ℂ (coord L i j) (L.chart j y)).comp (fderiv ℂ (coord L j k) z) := by
    rw [← hc.fderiv_eq, fderiv_comp z (hjz ▸ hji) hkj, hjz]
  unfold adjointTransition
  change _ * _ = LinearMap.det (fderiv ℂ (coord L i k) z).toLinearMap * _
  rw [hd]
  change _ = LinearMap.det ((fderiv ℂ (coord L i j) (L.chart j y)).toLinearMap.comp
    (fderiv ℂ (coord L j k) z).toLinearMap) * _
  rw [LinearMap.det_comp, ← L.transition_comp i j k y hi hj hk, mul_pow]
  ac_rfl

private lemma adj_self (m : ℕ) (i y : M) (hi : y ∈ (L.chart i).source) :
    adjointTransition L m i i y = 1 := by
  have hg : coord L i i =ᶠ[𝓝 (L.chart i y)] id := by
    filter_upwards [(L.chart i).open_target.mem_nhds ((L.chart i).map_source hi)] with w hw
    exact (L.chart i).right_inv hw
  have ht := L.transition_comp i i i y hi hi hi
  have ht' := (mul_eq_left₀ (L.transition_ne i i y hi hi)).mp ht
  unfold adjointTransition
  change LinearMap.det (fderiv ℂ (coord L i i) _).toLinearMap * _ = 1
  simp [hg.fderiv_eq, ht']

private lemma adj_smooth (m : ℕ) (i j : M) {z : Coordinates n}
    (hz : z ∈ (L.chart j).target) (hi : (L.chart j).symm z ∈ (L.chart i).source) :
    ContDiffAt ℝ ∞ (fun w => adjointTransition L m i j ((L.chart j).symm w)) z := by
  have hg := coord_smooth L i j hz hi
  have ht := L.transition_holomorphic i j (coord L i j z)
    (show coord L i j z ∈ (L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart j).source from
      ⟨(L.chart i).map_source hi, by
        change (L.chart i).symm (L.chart i ((L.chart j).symm z)) ∈ (L.chart j).source
        rw [(L.chart i).left_inv hi]
        exact (L.chart j).map_target hz⟩)
  have hc : ContDiffAt ℂ ∞
      (fun w => (L.transition i j ∘ (L.chart i).symm) (coord L i j w)) z :=
    ht.contDiffAt.comp z (hg.of_le (by simp))
  have ht' : ContDiffAt ℂ ∞ (fun w => L.transition i j ((L.chart j).symm w)) z := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [overlap L i j hz hi] with w hw
    simp only [coord, comp_apply, (L.chart i).left_inv hw.2]
  have hd := det_smooth (hg.fderiv_right (m := ∞) (by simp))
  apply ((hd.mul (ht'.pow m)).restrict_scalars ℝ).congr_of_eventuallyEq
  filter_upwards [(L.chart j).open_target.mem_nhds hz] with w hw
  simp only [adjointTransition, (L.chart j).right_inv hw, coord]

private lemma local_cutoff (x : Coordinates n) {U : Set (Coordinates n)} (hU : U ∈ 𝓝 x) :
    ∃ (b : Coordinates n → ℝ) (K : Set (Coordinates n)), IsCompact K ∧ K ⊆ U ∧
      (∀ w ∉ K, b w = 0) ∧ ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 x] 1 := by
  obtain ⟨f, hfU, hfK, hfs, _, hf1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  let g : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hg0 : g 0 = 0 := g.zero_of_le_dist (by norm_num [g, Real.dist_eq])
  refine ⟨g ∘ f, tsupport f, hfK, hfU, ?_, g.contDiff.comp hfs, ?_⟩
  · intro w hw
    have hf0 : f w = 0 := notMem_support.mp (fun h => hw (subset_tsupport f h))
    simp only [comp_apply, hf0, hg0]
  · have hft : Tendsto f (𝓝 x) (𝓝 1) := hf1 ▸ hfs.continuous.continuousAt
    exact g.eventuallyEq_one.comp_tendsto hft

private theorem build : OMA.R_wp_fujita_conjecture_R1_H1_R1.H1 := by
  classical
  intro n _ M _ _ _ _ _ L x
  have hx := (L.chart x).map_source (L.mem_source x)
  obtain ⟨b, K, hK, hKU, hb0, hbs, hb1⟩ :=
    local_cutoff (L.chart x x) ((L.chart x).open_target.mem_nhds hx)
  let C := (L.chart x).symm '' K
  have hC : IsClosed C :=
    (hK.image_of_continuousOn ((L.chart x).continuousOn_invFun.mono hKU)).isClosed
  have hCU : C ⊆ (L.chart x).source := by
    rintro y ⟨v, hv, rfl⟩
    exact (L.chart x).map_target (hKU hv)
  let s (i : M) (z : Coordinates n) : ℂ :=
    if (L.chart i).symm z ∈ (L.chart x).source then
      adjointTransition L (n+1) x i ((L.chart i).symm z) * (b (coord L x i z) : ℂ)
    else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hxi : (L.chart i).symm z ∈ (L.chart x).source
    · have hcoord : ContDiffAt ℝ ∞ (coord L x i) z :=
        ((coord_smooth L x i hz hxi).of_le (show ∞ ≤ ω by simp)).restrict_scalars ℝ
      have hb : ContDiffAt ℝ ∞ (fun w => (b (coord L x i w) : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z (hbs.contDiffAt.comp z hcoord)
      apply ((adj_smooth L (n+1) x i hz hxi).mul hb).congr_of_eventuallyEq
      filter_upwards [overlap L x i hz hxi] with w hw
      simp [s, hw.2]
    · have hnot : (L.chart i).symm z ∈ Cᶜ := fun h => hxi (hCU h)
      have hnear := ((L.chart i).isOpen_inter_preimage_symm hC.isOpen_compl).mem_nhds
        (show z ∈ (L.chart i).target ∩ (L.chart i).symm ⁻¹' Cᶜ from ⟨hz, hnot⟩)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hnear] with w hw
      by_cases hwx : (L.chart i).symm w ∈ (L.chart x).source
      · have hk : coord L x i w ∉ K := by
          intro h
          apply hw.2
          exact ⟨coord L x i w, h, (L.chart x).left_inv hwx⟩
        simp only [s, if_pos hwx, hb0 _ hk, Complex.ofReal_zero, mul_zero]
      · simp [s, hwx]
  · intro i j y hi hj
    by_cases hy : y ∈ (L.chart x).source
    · simp only [s, coord, comp_apply, (L.chart i).left_inv hi, (L.chart j).left_inv hj,
        if_pos hy, ← mul_assoc, adj_comp L (n+1) x i j y hy hi hj]
    · simp [s, (L.chart i).left_inv hi, (L.chart j).left_inv hj, hy]
  · filter_upwards [(L.chart x).open_target.mem_nhds hx, hb1] with z hz hb
    have hin := (L.chart x).map_target hz
    have hdiag := adj_self L (n+1) x ((L.chart x).symm z) hin
    change b z = 1 at hb
    simp [s, hin, hdiag, coord, (L.chart x).right_inv hz, hb]

end
end FujitaCutoff

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R1_H1_R1.H1 := FujitaCutoff.build
