import OMAStatements.S_mo_229244
import Mathlib

-- Problem: mo-229244
-- Upstream: https://mathoverflow.net/questions/229244
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_229244

open Set Filter MeasureTheory
open scoped Topology

private theorem integrableOn_of_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K s : Set X} {f : X → ℝ}
    (hK : IsCompact K) (hKs : K ⊆ s) (hf : ContinuousOn f s)
    (hzero : ∀ x ∉ K, f x = 0) : IntegrableOn f s μ :=
  (((hf.mono hKs).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero hzero).integrableOn

private theorem vertical_flux_integral
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [SigmaFinite (volume : Measure X)]
    (u : X × ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hK : HasCompactSupport u)
    (hpos : tsupport u ⊆ univ ×ˢ Ioi (0 : ℝ)) (m : ℕ)
    (fluxDeriv : X × ℝ → ℝ)
    (hD : ∀ p, fluxDeriv p = -(m : ℝ) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2) +
      2 * p.2 ^ (-(m : ℤ)) * u p * fderiv ℝ u p (0, 1))
    (hDi : IntegrableOn fluxDeriv (univ ×ˢ Ioi (0 : ℝ)) (volume : Measure (X × ℝ))) :
    ∫ p in univ ×ˢ Ioi (0 : ℝ), fluxDeriv p = 0 := by
  rw [Measure.volume_eq_prod] at hDi ⊢
  rw [setIntegral_prod fluxDeriv hDi, Measure.restrict_univ]
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hDi
  -- Integrate the derivative on each vertical line using its values at the endpoints.
  have ha := hDi.prod_right_ae
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := Prod.snd) continuous_snd.continuousOn
  calc
    (∫ x, ∫ y in Ioi (0 : ℝ), fluxDeriv (x, y)) = ∫ _ : X, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      let F : ℝ → ℝ := fun y => y ^ (-(m : ℤ)) * u (x, y) ^ 2
      have hF0 : F =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
        have hmem : (x, (0 : ℝ)) ∈ (tsupport u)ᶜ := by
          intro h
          exact (lt_irrefl (0 : ℝ)) (hpos h).2
        have hopen : IsOpen ((tsupport u)ᶜ) := (isClosed_tsupport u).isOpen_compl
        have hc : Continuous (fun y : ℝ => (x, y)) := by fun_prop
        filter_upwards [hc.continuousAt (hopen.mem_nhds hmem)] with y hy
        have hz : u (x, y) = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [F, hz]
      have hFz : F 0 = 0 := hF0.eq_of_nhds
      have hFc : ContinuousAt F 0 := by
        exact (continuousAt_congr hF0).mpr continuousAt_const
      have hFt : Tendsto F atTop (𝓝 0) := by
        apply Filter.Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [Ioi_mem_atTop B] with y hy
        have hz : u (x, y) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro h
          exact (not_le_of_gt hy) (hB (mem_image_of_mem Prod.snd h))
        simp [F, hz]
      have hFd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F (fluxDeriv (x, y)) y := by
        intro y hy
        have hy' : 0 < y := hy
        have hline : HasDerivAt (fun t : ℝ => (x, t)) ((0 : X), (1 : ℝ)) y :=
          (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
        have hslice : HasDerivAt (fun t => u (x, t)) (fderiv ℝ u (x, y) (0, 1)) y :=
          (hu.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y hline
        have hw := hasDerivAt_zpow (-(m : ℤ)) y (Or.inl hy'.ne')
        have h := hw.mul (hslice.pow 2)
        apply h.congr_deriv
        rw [hD]
        have hexp : -(m : ℤ) - 1 = -((m : ℤ) + 1) := by ring
        simp only [Pi.pow_apply, hexp, Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat,
          show 2 - 1 = (1 : ℕ) by decide, pow_one]
        ring
      rw [integral_Ioi_of_hasDerivAt_of_tendsto hFc.continuousWithinAt hFd hx hFt,
        hFz, sub_zero]
    _ = 0 := integral_zero X ℝ

end OMA.Aux_mo_229244

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_229244.main := by
  intro m _ u hu hK hpos
  let s : Set ((Fin m → ℝ) × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  let v := fun p => fderiv ℝ u p (0, 1)
  let mass := fun p : (Fin m → ℝ) × ℝ => p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2
  let energy := fun p : (Fin m → ℝ) × ℝ => p.2 ^ (1 - (m : ℤ)) *
    ((∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) + v p ^ 2)
  let fluxDeriv := fun p : (Fin m → ℝ) × ℝ =>
    -(m : ℝ) * mass p + 2 * p.2 ^ (-(m : ℤ)) * u p * v p
  have hs : s = {p : (Fin m → ℝ) × ℝ | 0 < p.2} := by
    ext p
    simp [s]
  have hKs : tsupport u ⊆ s := hs.symm ▸ hpos
  have hsz : ∀ (k : ℤ), ContinuousOn (fun p : (Fin m → ℝ) × ℝ => p.2 ^ k) s := by
    intro k
    apply (continuousOn_zpow₀ k).comp continuous_snd.continuousOn
    intro p hp
    exact (show 0 < p.2 from hp.2).ne'
  have hu0 : ∀ p ∉ tsupport u, u p = 0 :=
    fun p hp => image_eq_zero_of_notMem_tsupport hp
  have hd0 : ∀ p ∉ tsupport u, fderiv ℝ u p = 0 :=
    fun p hp => image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_fderiv_subset ℝ h))
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hv : Continuous v := hd.clm_apply continuous_const
  have hsum : Continuous (fun p => ∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) := by
    exact continuous_finsetSum _ (fun i _ => (hd.clm_apply continuous_const).pow 2)
  have hMi : IntegrableOn mass s := by
    apply OMA.Aux_mo_229244.integrableOn_of_compact hK hKs
    · exact (hsz _).mul (hu.continuous.continuousOn.pow 2)
    · intro p hp
      simp [mass, hu0 p hp]
  have hEi : IntegrableOn energy s := by
    apply OMA.Aux_mo_229244.integrableOn_of_compact hK hKs
    · exact (hsz _).mul (hsum.continuousOn.add (hv.continuousOn.pow 2))
    · intro p hp
      simp [energy, v, hd0 p hp]
  have hDi : IntegrableOn fluxDeriv s := by
    apply OMA.Aux_mo_229244.integrableOn_of_compact hK hKs
    · exact (continuousOn_const.mul ((hsz _).mul (hu.continuous.continuousOn.pow 2))).add
        (((continuousOn_const.mul (hsz _)).mul hu.continuous.continuousOn).mul hv.continuousOn)
    · intro p hp
      simp [fluxDeriv, mass, hu0 p hp]
  have hDzero : ∫ p in s, fluxDeriv p = 0 :=
    OMA.Aux_mo_229244.vertical_flux_integral u hu hK hKs m fluxDeriv (fun _ => rfl) hDi
  -- Complete the square in the vertical derivative.
  have hle : ∀ p ∈ s, ((m : ℝ) ^ 2 / 4) * mass p ≤ energy p - ((m : ℝ) / 2) * fluxDeriv p := by
    intro p hp
    have hy : 0 < p.2 := hp.2
    have hpow (k : ℕ) : p.2 ^ ((k : ℤ) + (-((m : ℤ) + 1))) =
        p.2 ^ k * p.2 ^ (-((m : ℤ) + 1)) := by
      rw [zpow_add₀ hy.ne', zpow_natCast]
    have hcross : p.2 ^ (-(m : ℤ)) = p.2 * p.2 ^ (-((m : ℤ) + 1)) := by
      have he : (1 : ℤ) + (-((m : ℤ) + 1)) = -(m : ℤ) := by ring
      simpa only [Nat.cast_one, he, pow_one] using hpow 1
    have henergy : p.2 ^ (1 - (m : ℤ)) = p.2 ^ (2 : ℕ) * p.2 ^ (-((m : ℤ) + 1)) := by
      have he : (2 : ℤ) + (-((m : ℤ) + 1)) = 1 - (m : ℤ) := by ring
      simpa only [Nat.cast_ofNat, he] using hpow 2
    have hsum0 : 0 ≤ ∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    apply sub_nonneg.mp
    calc
      0 ≤ p.2 ^ (-((m : ℤ) + 1)) *
          ((p.2 * v p - (m : ℝ) / 2 * u p) ^ 2 +
            p.2 ^ (2 : ℕ) * (∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2)) :=
        mul_nonneg (zpow_nonneg hy.le _) (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hsum0))
      _ = energy p - (m : ℝ) / 2 * fluxDeriv p - ((m : ℝ) ^ 2 / 4) * mass p := by
        dsimp only [energy, fluxDeriv, mass]
        rw [henergy, hcross]
        ring
  have hsm : MeasurableSet s := MeasurableSet.univ.prod measurableSet_Ioi
  have hI := setIntegral_mono_on (hMi.const_mul ((m : ℝ) ^ 2 / 4))
    (hEi.sub (hDi.const_mul ((m : ℝ) / 2))) hsm hle
  simp only [Pi.sub_apply] at hI
  rw [integral_const_mul, integral_sub hEi (hDi.const_mul ((m : ℝ) / 2)),
    integral_const_mul, hDzero, mul_zero, sub_zero] at hI
  rw [hs] at hI
  exact hI
