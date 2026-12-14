import OMAStatements.S_arxiv_2409_07565

namespace OMA.S_arxiv_2409_07565
open Filter
open scoped Topology

lemma part1 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (htr : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    doubleAction tr g A B =
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  unfold doubleAction singleAction
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : ((Real.sqrt 2)⁻¹) ^ 4 = 1 / 4 := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  simp only [smul_pow, map_smul, smul_eq_mul, h2, h4]
  have e2 : (A + B) ^ 2 + (A - B) ^ 2 = 2 • (A ^ 2 + B ^ 2) := by noncomm_ring
  have e4 : (A + B) ^ 4 + (A - B) ^ 4 = 2 • (A ^ 4 + B ^ 4 + (A*A*B*B + A*B*A*B + A*B*B*A
      + B*A*A*B + B*A*B*A + B*B*A*A)) := by noncomm_ring
  have t2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = 2 * tr (A ^ 2 + B ^ 2) := by
    rw [← map_add, e2, map_nsmul]; simp; ring
  have t4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) = 2 * (tr (A ^ 4 + B ^ 4) +
      (4 * tr (A ^ 2 * B ^ 2) + 2 * tr (A * B * A * B))) := by
    rw [← map_add, e4, map_nsmul, map_add, map_add, map_add, map_add, map_add, map_add, map_add]
    have a1 : tr (A*A*B*B) = tr (A ^ 2 * B ^ 2) := by
      rw [sq, sq]; simp only [mul_assoc]
    have a2 : tr (A*B*B*A) = tr (A ^ 2 * B ^ 2) := by
      rw [htr (A*B*B) A]; congr 1; noncomm_ring
    have a3 : tr (B*A*A*B) = tr (A ^ 2 * B ^ 2) := by
      rw [htr (B*A*A) B, show B*(B*A*A) = (B*B)*(A*A) by noncomm_ring, htr]; congr 1; noncomm_ring
    have a4 : tr (B*B*A*A) = tr (A ^ 2 * B ^ 2) := by
      rw [show B*B*A*A = (B*B)*(A*A) by noncomm_ring, htr]; congr 1; noncomm_ring
    have a5 : tr (B*A*B*A) = tr (A*B*A*B) := by
      rw [show B*A*B*A = B*(A*B*A) by noncomm_ring, htr]
    rw [a1, a2, a3, a4, a5]; simp; ring
  linear_combination (-1/4 : ℝ) * t2 - (g / 8) * t4

lemma fED (h : ℝ) (_hh : 0 < h) : freeEnergyDerivative (critical + h) =
    -4 * (1 + 3 * (Real.sqrt 24 * Real.sqrt h)) / (1 + Real.sqrt 24 * Real.sqrt h) ^ 3 := by
  unfold freeEnergyDerivative
  rw [show 1 + 24 * (critical + h) = 24 * h by unfold critical; ring, Real.sqrt_mul (by norm_num) h]

lemma tl (F : ℝ → ℝ) (G : ℝ → ℝ) (hG : ContinuousAt G 0)
    (hF : ∀ h : ℝ, 0 < h → F h = G (Real.sqrt h)) :
    Tendsto F (𝓝[>] 0) (𝓝 (G 0)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have := hG.tendsto.comp hs
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hF h hh).symm

lemma part2 (g : ℝ) (hg : critical < g) (hg0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  unfold critical at hg
  have hs : Real.sqrt (1 + 24 * g) ^ 2 = 1 + 24 * g := Real.sq_sqrt (by linarith)
  have hs0 := Real.sqrt_nonneg (1 + 24 * g)
  unfold freeEnergyDerivative secondMoment
  simp only
  set s := Real.sqrt (1 + 24 * g)
  have h1 : 1 + s ≠ 0 := by positivity
  have hs1 : s ^ 2 - 1 ≠ 0 := by intro h; apply hg0; linarith
  rw [show 2 * g = (s ^ 2 - 1) / 12 by linarith]
  field_simp
  ring

lemma part4 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 0) := by
  have hu : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hu0 : 0 ≤ Real.sqrt 24 := Real.sqrt_nonneg _
  have := tl (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h) (fun t => 4 * Real.sqrt 24 ^ 2 * t * (3 + Real.sqrt 24 * t) / (1 + Real.sqrt 24 * t) ^ 3)
    (by fun_prop (disch := norm_num)) (fun h hh => by
      rw [fED h hh]
      have ht : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
      have h1 : 1 + Real.sqrt 24 * Real.sqrt h ≠ 0 := by positivity
      field_simp
      ring)
  simpa using this

lemma part5 : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) /
        (h * Real.sqrt h))
      (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  have hu : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hu0 : 0 ≤ Real.sqrt 24 := Real.sqrt_nonneg _
  have := tl (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) /
        (h * Real.sqrt h)) (fun t => -24 * Real.sqrt 24 * (32 + 36 * (Real.sqrt 24 * t) + 12 * (Real.sqrt 24 * t) ^ 2)
      / (1 + Real.sqrt 24 * t) ^ 3)
    (by fun_prop (disch := norm_num)) (fun h hh => by
      rw [fED h hh]
      have ht : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
      have hh' : h = Real.sqrt h ^ 2 := (Real.sq_sqrt hh.le).symm
      have h1 : 1 + Real.sqrt 24 * Real.sqrt h ≠ 0 := by positivity
      rw [hh']
      simp only [Real.sqrt_sq ht.le]
      field_simp
      linear_combination (12 * Real.sqrt h ^ 2 + 4 * Real.sqrt 24 * Real.sqrt h ^ 3) * hu)
  convert this using 2
  norm_num; ring

theorem part3 : ∀ c d : ℝ, Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d) → c = -4 ∧ d = 0 := by
  intro c d hcd
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  have hf : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h)) (𝓝[>] 0) (𝓝 (-4)) := by
    have := part4.mul hs
    have h2 := this.add_const (-4)
    simp only [zero_mul, zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    field_simp; ring
  have hc : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h)) (𝓝[>] 0) (𝓝 c) := by
    have := hcd.mul hs
    have h2 := this.add_const c
    simp only [mul_zero, zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    field_simp; ring
  have c4 : c = -4 := tendsto_nhds_unique hc hf
  subst c4
  refine ⟨rfl, ?_⟩
  have := part4
  simp only [sub_neg_eq_add] at hcd
  exact tendsto_nhds_unique hcd this


end OMA.S_arxiv_2409_07565


theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main :=
  ⟨fun tr htr g A B => OMA.S_arxiv_2409_07565.part1 tr htr g A B, OMA.S_arxiv_2409_07565.part2,
    OMA.S_arxiv_2409_07565.part3, OMA.S_arxiv_2409_07565.part4, OMA.S_arxiv_2409_07565.part5⟩
