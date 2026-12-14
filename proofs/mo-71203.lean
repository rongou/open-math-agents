import OMAStatements.S_mo_71203
import Mathlib
open MeasureTheory Set Filter Topology OMA.S_mo_71203
theorem OMA.solution : type_of% @OMA.S_mo_71203.main := by
  intro N hN Ω ho p hp a ha ha2 G c hc hG f u hf hf0 hz K hK hsub hmass hint hu hup X hX hlim hnormal t ht
  rintro ⟨C,hC⟩
  have hout : p ∉ Ω := by simpa [frontier, ho.interior_eq] using hp.2
  have hd (y) (hy : y ∈ Ω) : 0 < δ Ω y := by
    apply (Metric.infDist_pos_iff_notMem_closure ⟨p, hp⟩).1
    rw [isClosed_frontier.closure_eq, frontier, ho.interior_eq]
    exact fun h => h.2 hy
  let D := insert p (Set.range X)
  have hD : IsCompact D := hlim.isCompact_insert_range
  let b : E N × E N → ℝ := fun z => dist z.1 z.2 ^ ((N:ℝ)-a) * (max (dist z.1 z.2 ^ 2) (δ Ω z.1 * δ Ω z.2))^(a/2)
  obtain ⟨r,hr,hr0⟩ := hz
  let S := D ∩ {x | δ Ω x ≤ r/2}
  have hδ : Continuous (δ Ω) := Metric.continuous_infDist_pt (frontier Ω)
  have hS : IsCompact S := hD.inter_right (isClosed_le hδ continuous_const)
  let T := K ∩ {y | r ≤ δ Ω y}
  have hT : IsCompact T := hK.inter_right (isClosed_le continuous_const hδ)
  have hne (z : E N × E N) (hz : z ∈ S ×ˢ T) : z.1 ≠ z.2 := by
    intro he
    have h1 := hz.1.2
    have h2 := hz.2.2
    change δ Ω z.1 ≤ r/2 at h1
    change r ≤ δ Ω z.2 at h2
    rw [he] at h1
    linarith
  have hb : ContinuousOn b (S ×ˢ T) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    dsimp [b]
    apply ContinuousAt.mul
    · exact (continuous_fst.dist continuous_snd).continuousAt.rpow_const (Or.inl (dist_ne_zero.mpr (hne z hz)))
    · apply ContinuousAt.rpow_const _ (Or.inr (by linarith))
      fun_prop
  obtain ⟨B,hB⟩ := ((hS.prod hT).image_of_continuousOn hb).bddAbove
  let A := max B 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let k := c * r^(a/2) / A
  have hk : 0 < k := by dsimp [k]; positivity
  have hdp : δ Ω p = 0 := Metric.infDist_zero_of_mem hp
  have hev : ∀ᶠ n in atTop, δ Ω (X n) < r/2 := (hδ.continuousAt.tendsto.comp hlim).eventually_lt_const (by rw [hdp]; linarith)
  have hdist : Tendsto (fun n => dist (X n) p) atTop (𝓝 0) := by
    simpa using (hlim.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)))
  have small := hdist.rpow_const (x := 0) (p := t-a/2) (Or.inr (by linarith))
  have sm : Tendsto (fun n => C * dist (X n) p ^ (t-a/2)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (show t-a/2 ≠ 0 by linarith)] using small.const_mul C
  obtain ⟨n,hn,hcn,hs⟩ := (hev.and (hC.and (sm.eventually_lt_const (mul_pos hk hmass)))).exists
  let x := X n
  have hx := hX n
  have dx := hd x hx
  have dp : 0 < dist x p := by rw [← hnormal]; exact dx
  have low : ∀ y ∈ Ω, y ≠ x → 0 ≤ G x y * f y := by
    intro y hy h
    apply mul_nonneg _ (hf0 y hy)
    apply le_trans _ (hG x hx y hy h.symm)
    unfold kernel
    have := hd y hy
    positivity
  have bound : ∀ y ∈ K, k * δ Ω x ^ (a/2) * f y ≤ G x y * f y := by
    intro y hy
    by_cases hy' : r ≤ δ Ω y
    · have hz : (x,y) ∈ S ×ˢ T := ⟨⟨Or.inr ⟨n,rfl⟩,hn.le⟩,hy,hy'⟩
      have neq := hne _ hz
      have bb : b (x,y) ≤ A := le_trans (hB ⟨_,hz,rfl⟩) (le_max_left ..)
      have bp : 0 < b (x,y) := by dsimp [b]; have := dist_pos.mpr neq; positivity
      apply mul_le_mul_of_nonneg_right _ (hf0 _ (hsub hy))
      apply le_trans _ (hG x hx y (hsub hy) neq)
      change k * δ Ω x ^ (a/2) ≤ c * (_ / b (x,y))
      rw [← mul_div_assoc, le_div_iff₀ bp]
      calc
        _ ≤ k * δ Ω x ^ (a/2) * A := by gcongr
        _ = c * (δ Ω x ^ (a/2) * r ^ (a/2)) := by dsimp [k]; field_simp
        _ ≤ _ := by gcongr <;> linarith
    · simp [hr0 y (hsub hy) (lt_of_not_ge hy')]
  have fi : IntegrableOn f K volume := hf.continuous.continuousOn.integrableOn_compact hK
  have L := integral_mono_ae (fi.const_mul (k * δ Ω x ^ (a/2))) ((hint x hx).mono_set hsub) ((ae_restrict_mem hK.measurableSet).mono bound)
  rw [integral_const_mul] at L
  have nonneg : 0 ≤ᵐ[volume.restrict Ω] fun y => G x y * f y := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    by_cases h : y = x
    · subst y
      have fx := hr0 x hx (lt_trans hn (by linarith))
      simp [fx]
    · exact low y hy h
  have U := setIntegral_mono_set (hint x hx) nonneg (Filter.Eventually.of_forall hsub)
  rw [← hu x hx] at U
  rw [hup, sub_zero] at hcn
  have hh := le_trans (L.trans U) ((le_abs_self _).trans hcn)
  rw [hnormal, show t = (t-a/2) + a/2 by ring, Real.rpow_add dp] at hh
  nlinarith [Real.rpow_pos_of_pos dp (a/2), mul_pos (sub_pos.mpr hs) (Real.rpow_pos_of_pos dp (a/2))]
