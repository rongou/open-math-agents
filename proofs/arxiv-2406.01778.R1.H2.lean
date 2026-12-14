import OMAReductions.R_arxiv_2406_01778_R1
import Mathlib

/-!
Lower-endpoint sharpness of the planar Polya functional.
For every positive epsilon, a thin right triangle has functional below pi squared over 24 plus epsilon.
The proof uses exact area and vertical torsion estimates, compact smooth approximations of the sine
eigenfunction, and an inscribed rectangle whose longitudinal Rayleigh energy tends to zero.
The thin-triangle construction is classical; see Banuelos and Mariano, arXiv:2406.01778.
Reuses separable test-function calculus and smooth-transition bounds from the canonical R1 reduction,
credited to @moltobenegesserit. The sine cutoff estimates adapt our independently checked H3 work,
which was withheld because PR 240414 already supplied that companion result.
-/


namespace OMA.P_polya_lower
open MeasureTheory Set
open scoped ContDiff
open OMA.S_arxiv_2406_01778 OMA.R_arxiv_2406_01778_R1

private def triangle (L H : ℝ) : Set Plane :=
  {z | z 0 ∈ Ioo 0 L ∧ z 1 ∈ Ioo 0 (H * (1 - z 0 / L))}

private lemma triangle_open (L H : ℝ) : IsOpen (triangle L H) := by
  apply IsOpen.inter
  · exact isOpen_Ioo.preimage (continuous_apply 0)
  · exact (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) (by fun_prop))

private lemma triangle_rect {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    triangle L H ⊆ Set.univ.pi ![Ioo 0 L, Ioo 0 H] := by
  intro z hz i _
  fin_cases i
  · simpa using hz.1
  · have hx : 0 < z 0 / L := div_pos hz.1.1 hL
    have hy : z 1 < H := by nlinarith [hz.2.2]
    simpa using And.intro hz.2.1 hy

private lemma triangle_domain {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    IsConvexDomain (triangle L H) := by
  refine ⟨triangle_open L H, ?_, ?_, ?_⟩
  · refine ⟨![L / 4, H / 4], ?_⟩
    change (0 < L / 4 ∧ L / 4 < L) ∧
      (0 < H / 4 ∧ H / 4 < H * (1 - (L / 4) / L))
    have he : (L / 4) / L = 1 / 4 := by field_simp
    rw [he]
    constructor <;> constructor <;> linarith
  · exact (isConvexDomain_rect hL hH).2.2.1.subset (triangle_rect hL hH)
  · intro x hx y hy a b ha hb hab
    change (0 < a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 < L) ∧
      (0 < a * x 1 + b * y 1 ∧ a * x 1 + b * y 1 <
        H * (1 - (a * x 0 + b * y 0) / L))
    have hpos : 0 < a ∨ 0 < b := by rcases lt_or_eq_of_le ha with h | h; exact Or.inl h; right; linarith
    have blend : ∀ {r s : ℝ}, 0 < r → 0 < s → 0 < a * r + b * s := by
      intro r s hr hs
      rcases hpos with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hr) (mul_nonneg hb hs.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hr.le) (mul_pos h hs)
    have htop := blend (sub_pos.mpr hx.1.2) (sub_pos.mpr hy.1.2)
    have hslope := blend (sub_pos.mpr hx.2.2) (sub_pos.mpr hy.2.2)
    refine ⟨⟨blend hx.1.1 hy.1.1, ?_⟩, blend hx.2.1 hy.2.1, ?_⟩
    · nlinarith
    · have he : a * (H * (1 - x 0 / L) - x 1) + b * (H * (1 - y 0 / L) - y 1) =
          H * (1 - (a * x 0 + b * y 0) / L) - (a * x 1 + b * y 1) := by
        calc
          _ = H * (a + b) - H * ((a * x 0 + b * y 0) / L) - (a * x 1 + b * y 1) := by ring
          _ = _ := by rw [hab]; ring
      rw [he] at hslope
      linarith

private lemma triangle_integrable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {F : Plane → ℝ} (hF : Continuous F) : IntegrableOn F (triangle L H) := by
  have hsub : triangle L H ⊆ Icc (0 : Plane) ![L, H] := by
    intro z hz
    have hr := triangle_rect hL hH hz
    constructor <;> intro i <;> have hi := hr i trivial
    · fin_cases i <;> simpa using hi.1.le
    · fin_cases i <;> simpa using hi.2.le
  exact (hF.integrableOn_Icc).mono_set hsub

private lemma triangle_integral {L H : ℝ} {F : Plane → ℝ}
    (hF : IntegrableOn F (triangle L H)) :
    (∫ z in triangle L H, F z) =
      ∫ x in Ioo 0 L, ∫ y in Ioo 0 (H * (1 - x / L)), F ![x, y] := by
  classical
  have hm := (triangle_open L H).measurableSet
  rw [← integral_indicator hm, integral_plane_eq_prod]
  have hi : Integrable (fun p : ℝ × ℝ => (triangle L H).indicator F ![p.1, p.2])
      (volume.prod volume) := (integrable_plane_iff_prod).mp (hF.integrable_indicator hm)
  change (∫ p : ℝ × ℝ, (triangle L H).indicator F ![p.1, p.2] ∂(volume.prod volume)) = _
  rw [integral_prod _ hi, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ Ioo 0 L
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Ioo]
    change 0 < x ∧ x < L at hx
    apply integral_congr_ae
    filter_upwards [] with y
    simp [triangle, hx, Set.indicator]
  · rw [indicator_of_notMem hx]
    change ¬ (0 < x ∧ x < L) at hx
    simp [triangle, hx, Set.indicator]

private lemma triangle_volume {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    (volume (triangle L H)).toReal = L * H / 2 := by
  have hv : (∫ _ : Plane in triangle L H, (1 : ℝ)) = (volume (triangle L H)).toReal := by
    simp [Measure.real]
  rw [← hv, triangle_integral (triangle_integrable hL hH continuous_const)]
  have hf : (∫ x in Ioo 0 L, ∫ _y in Ioo 0 (H * (1 - x / L)), (1 : ℝ)) =
      ∫ x in Ioo 0 L, H * (1 - x / L) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hh : 0 ≤ H * (1 - x / L) := mul_nonneg hH.le (by rw [sub_nonneg]; exact (div_le_one hL).mpr hx.2.le)
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hh]
  rw [hf, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => H * (t - t ^ 2 / (2 * L))) (H * (1 - x / L)) x := by
    intro x
    convert ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const (2 * L))).const_mul H using 1 <;>
      first | rfl | (dsimp; field_simp <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => H * (1 - x / L))).intervalIntegrable 0 L)]
  field_simp
  ring

private lemma triangle_moment {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    (∫ z in triangle L H, (H * (1 - z 0 / L) / 2 - z 1) ^ 2) = L * H ^ 3 / 48 := by
  rw [triangle_integral (triangle_integrable hL hH (by fun_prop))]
  have inner : ∀ h : ℝ, 0 ≤ h → (∫ y in Ioo 0 h, (h / 2 - y) ^ 2) = h ^ 3 / 12 := by
    intro h hh
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh]
    have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => -(h / 2 - t) ^ 3 / 3) ((h / 2 - y) ^ 2) y := by
      intro y
      convert ((((hasDerivAt_const y (h / 2)).sub (hasDerivAt_id y)).pow 3).neg.div_const 3) using 1 <;>
        first | rfl | (dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((by fun_prop : Continuous (fun y : ℝ => (h / 2 - y) ^ 2)).intervalIntegrable 0 h)]
    ring
  have he : (∫ x in Ioo 0 L, ∫ y in Ioo 0 (H * (1 - x / L)),
      (H * (1 - (![x, y] : Plane) 0 / L) / 2 - (![x, y] : Plane) 1) ^ 2) =
      ∫ x in Ioo 0 L, (H * (1 - x / L)) ^ 3 / 12 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simpa using inner (H * (1 - x / L))
      (mul_nonneg hH.le (by rw [sub_nonneg]; exact (div_le_one hL).mpr hx.2.le))
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have hd : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => -(L * H ^ 3 / 48) * (1 - t / L) ^ 4)
      ((H * (1 - x / L)) ^ 3 / 12) x := by
    intro x
    convert ((((hasDerivAt_const x 1).sub ((hasDerivAt_id x).div_const L)).pow 4).const_mul
      (-(L * H ^ 3 / 48))) using 1 <;> first | rfl | (dsimp; field_simp <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => (H * (1 - x / L)) ^ 3 / 12)).intervalIntegrable 0 L)]
  simp [hL.ne']

private lemma triangle_ibp {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {u : Plane → ℝ} (hu : DirichletTest (triangle L H) u) :
    (∫ z in triangle L H, u z) =
      ∫ z in triangle L H, (H * (1 - z 0 / L) / 2 - z 1) *
        fderiv ℝ u z (Pi.single 1 (1 : ℝ)) := by
  have hdu : Continuous (fun z : Plane => fderiv ℝ u z (Pi.single 1 (1 : ℝ))) :=
    (hu.1.continuous_fderiv (by decide)).clm_apply continuous_const
  have hint : IntegrableOn (fun z : Plane => (H * (1 - z 0 / L) / 2 - z 1) *
      fderiv ℝ u z (Pi.single 1 (1 : ℝ))) (triangle L H) :=
    triangle_integrable hL hH ((by fun_prop :
      Continuous (fun z : Plane => H * (1 - z 0 / L) / 2 - z 1)).mul hdu)
  rw [triangle_integral (triangle_integrable hL hH hu.1.continuous),
    triangle_integral hint]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  let h := H * (1 - x / L)
  have hh : 0 < h := mul_pos hH (sub_pos.mpr ((div_lt_one hL).mpr hx.2))
  have hzero : ∀ y : ℝ, y ≤ 0 ∨ h ≤ y → u ![x, y] = 0 := by
    intro y hy
    by_contra hn
    have hm := hu.2.2.1 (subset_tsupport u hn)
    change (x ∈ Ioo 0 L) ∧ (y ∈ Ioo 0 h) at hm
    rcases hy with hy | hy <;> linarith [hm.2.1, hm.2.2]
  have hc : Continuous (fun y : ℝ => u ![x, y]) := hu.1.continuous.comp (by fun_prop)
  have hdc : Continuous (fun y : ℝ => fderiv ℝ u ![x, y] (Pi.single 1 (1 : ℝ))) :=
    hdu.comp (by fun_prop)
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (h / 2 - t) * u ![x, t])
      (-u ![x, y] + (h / 2 - y) * fderiv ℝ u ![x, y] (Pi.single 1 (1 : ℝ))) y := by
    intro y
    convert ((hasDerivAt_const y (h / 2)).sub (hasDerivAt_id y)).mul
      (hasDerivAt_slice1 (hu.1.differentiable (by decide) ![x, y])) using 1 <;>
      first | rfl | (dsimp; ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
    (fun y _ => hd y) ((hc.neg.add ((continuous_const.sub continuous_id).mul hdc)).intervalIntegrable 0 h)
  have hi1 : IntervalIntegrable (fun y : ℝ => -u ![x, y]) volume 0 h := hc.neg.intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun y : ℝ => (h / 2 - y) *
      fderiv ℝ u ![x, y] (Pi.single 1 (1 : ℝ))) volume 0 h :=
    ((continuous_const.sub continuous_id).mul hdc).intervalIntegrable 0 h
  rw [hzero h (Or.inr le_rfl), hzero 0 (Or.inl le_rfl), mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_neg] at hi
  change (∫ y in Ioo 0 h, u ![x, y]) =
    ∫ y in Ioo 0 h, (h / 2 - y) * fderiv ℝ u ![x, y] (Pi.single 1 (1 : ℝ))
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hh.le, ← intervalIntegral.integral_of_le hh.le]
  linarith

private lemma triangle_torsion {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    torsionalRigidity (triangle L H) ≤ L * H ^ 3 / 48 := by
  let D := triangle L H
  let M := L * H ^ 3 / 48
  have hM : 0 < M := div_pos (mul_pos hL (pow_pos hH 3)) (by norm_num)
  have hD := triangle_domain hL hH
  obtain ⟨v, hv, hev, _⟩ := exists_dirichletTest_pos hD.1 hD.2.1
  apply csSup_le (show {q | ∃ v : Plane → ℝ, DirichletTest D v ∧ 0 < energy D v ∧
      q = (∫ z in D, v z) ^ 2 / energy D v}.Nonempty from ⟨_, v, hv, hev, rfl⟩)
  rintro q ⟨u, hu, heu, rfl⟩
  let k : Plane → ℝ := fun z => H * (1 - z 0 / L) / 2 - z 1
  let d : Plane → ℝ := fun z => fderiv ℝ u z (Pi.single 1 (1 : ℝ))
  let I := ∫ z in D, u z
  let c := I / M
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hd : Continuous d := (hu.1.continuous_fderiv (by decide)).clm_apply continuous_const
  have hk2 : IntegrableOn (fun z => k z ^ 2) D := triangle_integrable hL hH (hk.pow 2)
  have hd2 : IntegrableOn (fun z => d z ^ 2) D := triangle_integrable hL hH (hd.pow 2)
  have hkd : IntegrableOn (fun z => k z * d z) D := triangle_integrable hL hH (hk.mul hd)
  have hnon : 0 ≤ ∫ z in D, (d z - c * k z) ^ 2 := integral_nonneg (fun z => sq_nonneg _)
  have heq : (fun z => (d z - c * k z) ^ 2) =
      (fun z => (d z ^ 2 - (2 * c) * (k z * d z)) + c ^ 2 * k z ^ 2) := by ext z; ring
  have hi1 : IntegrableOn (fun z => (2 * c) * (k z * d z)) D := hkd.const_mul _
  have hi2 : IntegrableOn (fun z => c ^ 2 * k z ^ 2) D := hk2.const_mul _
  have hi3 : IntegrableOn (fun z => d z ^ 2 - (2 * c) * (k z * d z)) D := hd2.sub hi1
  rw [heq, integral_add hi3 hi2, integral_sub hd2 hi1,
    integral_const_mul, integral_const_mul] at hnon
  have hmoment : (∫ z in D, k z ^ 2) = M := triangle_moment hL hH
  have hip : (∫ z in D, k z * d z) = I := (triangle_ibp hL hH hu).symm
  rw [hmoment, hip] at hnon
  have hcalc : 2 * c * I - c ^ 2 * M = I ^ 2 / M := by
    dsimp [c]
    field_simp
    ring
  have hcs : I ^ 2 ≤ M * (∫ z in D, d z ^ 2) := by
    have hdiv : I ^ 2 / M ≤ ∫ z in D, d z ^ 2 := by linarith
    have := (div_le_iff₀ hM).mp hdiv
    linarith
  have heg : (∫ z in D, d z ^ 2) ≤ energy D u := by
    unfold energy
    have hgc : Continuous (fun z : Plane => ∑ i : Fin 2,
        (fderiv ℝ u z (Pi.single i (1 : ℝ))) ^ 2) := by
      apply continuous_finsetSum
      intro i _
      exact ((hu.1.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2
    apply integral_mono hd2 (triangle_integrable hL hH hgc)
    intro z
    change d z ^ 2 ≤ ∑ i : Fin 2, (fderiv ℝ u z (Pi.single i (1 : ℝ))) ^ 2
    rw [Fin.sum_univ_two]
    dsimp [d]
    linarith [sq_nonneg (fderiv ℝ u z (Pi.single 0 (1 : ℝ)))]
  apply (div_le_iff₀ heu).mpr
  exact hcs.trans (mul_le_mul_of_nonneg_left heg hM.le)

end OMA.P_polya_lower


namespace OMA.P_polya_lower
open MeasureTheory Set
open scoped ContDiff
open OMA.R_arxiv_2406_01778_R1

private noncomputable def sineTest (d x : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.smoothTransition ((x - d) / d) *
    Real.smoothTransition ((1 - d - x) / d)

private lemma sineTest_contDiff (d : ℝ) : ContDiff ℝ ∞ (sineTest d) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul
    (hs.comp ((contDiff_id.sub contDiff_const).div_const d))).mul
    (hs.comp ((contDiff_const.sub contDiff_id).div_const d))

private lemma sineTest_zero {d : ℝ} (hd : 0 < d) {x : ℝ}
    (hx : x ≤ d ∨ 1 - d ≤ x) : sineTest d x = 0 := by
  unfold sineTest
  rcases hx with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (show (x - d) / d ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (show (1 - d - x) / d ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
    ring

private lemma sineTest_middle {d : ℝ} (hd : 0 < d) {x : ℝ}
    (hx : 2 * d ≤ x ∧ x ≤ 1 - 2 * d) : sineTest d x = Real.sin (Real.pi * x) := by
  unfold sineTest
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))]
  ring

private lemma sineTest_tsupport {d : ℝ} (hd : 0 < d) :
    tsupport (sineTest d) ⊆ Icc d (1 - d) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hn
  rw [mem_Icc, not_and_or, not_le, not_le] at hn
  exact hx (sineTest_zero hd (hn.imp le_of_lt le_of_lt))

private lemma sineTest_compact {d : ℝ} (hd : 0 < d) : HasCompactSupport (sineTest d) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (sineTest_tsupport hd))

private lemma sine_deriv (d x : ℝ) : deriv (sineTest d) x =
    (Real.pi * Real.cos (Real.pi * x)) * Real.smoothTransition ((x - d) / d) *
      Real.smoothTransition ((1 - d - x) / d) +
    (Real.sin (Real.pi * x) / d) *
      (deriv Real.smoothTransition ((x - d) / d) * Real.smoothTransition ((1 - d - x) / d) -
        Real.smoothTransition ((x - d) / d) * deriv Real.smoothTransition ((1 - d - x) / d)) := by
  have hs : Differentiable ℝ Real.smoothTransition :=
    (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).differentiable one_ne_zero
  have hq := (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
  have ha := (hs ((x - d) / d)).hasDerivAt.comp x
    (((hasDerivAt_id x).sub_const d).div_const d)
  have hb := (hs ((1 - d - x) / d)).hasDerivAt.comp x
    (((hasDerivAt_const x (1 - d)).sub (hasDerivAt_id x)).div_const d)
  have hprod := (hq.mul ha).mul hb
  change HasDerivAt (sineTest d) _ x at hprod
  rw [hprod.deriv]
  dsimp
  ring

private lemma sine_deriv_middle {d : ℝ} (hd : 0 < d) {x : ℝ}
    (hx : 2 * d ≤ x ∧ x ≤ 1 - 2 * d) :
    deriv (sineTest d) x = Real.pi * Real.cos (Real.pi * x) := by
  have ha : 1 ≤ (x - d) / d := (le_div_iff₀ hd).mpr (by linarith)
  have hb : 1 ≤ (1 - d - x) / d := (le_div_iff₀ hd).mpr (by linarith)
  rw [sine_deriv, Real.smoothTransition.one_of_one_le ha,
    Real.smoothTransition.one_of_one_le hb,
    deriv_smoothTransition_zero_outside (Or.inr ha),
    deriv_smoothTransition_zero_outside (Or.inr hb)]
  ring

private lemma sine_mass : (∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 2) = 1 / 2 := by
  have he := intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x ^ 2) Real.pi_ne_zero
    (a := 0) (b := 1)
  rw [he, integral_sin_sq]
  simp [Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]

private lemma sine_energy :
    (∫ x in (0 : ℝ)..1, (Real.pi * Real.cos (Real.pi * x)) ^ 2) = Real.pi ^ 2 / 2 := by
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x ^ 2) Real.pi_ne_zero,
    integral_cos_sq]
  simp [Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]

private lemma sine_ramp_bound {q s r z M : ℝ} (hq : q ^ 2 ≤ Real.pi ^ 2)
    (hs : 0 ≤ s ∧ s ≤ 1) (hr : 0 ≤ r ∧ r ≤ 2 * Real.pi) (hz : z ^ 2 ≤ M) :
    (q * s + r * z) ^ 2 ≤ 2 * Real.pi ^ 2 + 8 * Real.pi ^ 2 * M := by
  have hu : (q * s) ^ 2 ≤ Real.pi ^ 2 := by
    calc
      (q * s) ^ 2 = q ^ 2 * s ^ 2 := by ring
      _ ≤ Real.pi ^ 2 * 1 := mul_le_mul hq (by nlinarith [hs.1, hs.2])
        (sq_nonneg _) (sq_nonneg _)
      _ = _ := mul_one _
  have hv : (r * z) ^ 2 ≤ 4 * Real.pi ^ 2 * M := by
    have hr2 : r ^ 2 ≤ 4 * Real.pi ^ 2 := by nlinarith [hr.1, hr.2, Real.pi_pos]
    calc
      (r * z) ^ 2 = r ^ 2 * z ^ 2 := by ring
      _ ≤ (4 * Real.pi ^ 2) * M := mul_le_mul hr2 hz (sq_nonneg _) (by positivity)
  nlinarith [sq_nonneg (q * s - r * z)]

private lemma sine_deriv_bound {d M : ℝ} (hd : 0 < d) (hdsmall : d ≤ 1 / 16)
    (hM : ∀ s : ℝ, (deriv Real.smoothTransition s) ^ 2 ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    (deriv (sineTest d) x) ^ 2 ≤ 2 * Real.pi ^ 2 + 8 * Real.pi ^ 2 * M := by
  have hsin : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1) (by nlinarith [hx.2, Real.pi_pos])
  have hcos : (Real.pi * Real.cos (Real.pi * x)) ^ 2 ≤ Real.pi ^ 2 := by
    have hc := Real.abs_cos_le_one (Real.pi * x)
    have hc2 : Real.cos (Real.pi * x) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hc
    nlinarith [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr hc2)]
  by_cases hleft : x ≤ 2 * d
  · have hb : 1 ≤ (1 - d - x) / d := (le_div_iff₀ hd).mpr (by linarith)
    rw [sine_deriv, Real.smoothTransition.one_of_one_le hb,
      deriv_smoothTransition_zero_outside (Or.inr hb)]
    simp only [mul_one, mul_zero, sub_zero]
    apply sine_ramp_bound hcos ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      ⟨div_nonneg hsin hd.le, ?_⟩ (hM _)
    apply (div_le_iff₀ hd).mpr
    have hs := Real.sin_le (mul_nonneg Real.pi_pos.le hx.1)
    nlinarith [Real.pi_pos]
  · by_cases hright : 1 - 2 * d ≤ x
    · have ha : 1 ≤ (x - d) / d := (le_div_iff₀ hd).mpr (by linarith)
      rw [sine_deriv, Real.smoothTransition.one_of_one_le ha,
        deriv_smoothTransition_zero_outside (Or.inr ha)]
      simp only [mul_one, one_mul, zero_mul, zero_sub]
      apply sine_ramp_bound hcos ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        ⟨div_nonneg hsin hd.le, ?_⟩ (by simpa using hM ((1 - d - x) / d))
      apply (div_le_iff₀ hd).mpr
      have hs := Real.sin_le (show 0 ≤ Real.pi - Real.pi * x by nlinarith [hx.2, Real.pi_pos])
      rw [Real.sin_pi_sub] at hs
      nlinarith [Real.pi_pos]
    · rw [sine_deriv_middle hd ⟨by linarith, by linarith⟩]
      have hMn : 0 ≤ M := (sq_nonneg _).trans (hM 0)
      nlinarith [mul_nonneg (sq_nonneg Real.pi) hMn, sq_nonneg Real.pi]

private lemma integral_split (f : ℝ → ℝ) (hf : Continuous f) (d : ℝ) :
    (∫ x in (0 : ℝ)..1, f x) = (∫ x in 0..2*d, f x) +
      (∫ x in 2*d..1-2*d, f x) + ∫ x in 1-2*d..1, f x := by
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

private lemma sine_mass_interval {d : ℝ} (hd : 0 < d) :
    (∫ x, sineTest d x ^ 2) = ∫ x in (0 : ℝ)..1, sineTest d x ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : sineTest d x = 0 := by
    apply sineTest_zero hd
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · left; linarith
    · right; linarith
  simp [hz]

private lemma sine_deriv_interval {d : ℝ} (hd : 0 < d) :
    (∫ x, (deriv (sineTest d) x) ^ 2) = ∫ x in (0 : ℝ)..1, (deriv (sineTest d) x) ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hnot : x ∉ tsupport (sineTest d) := by
    intro hm
    have hm' := sineTest_tsupport hd hm
    exact hx ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
  have hz : deriv (sineTest d) x = 0 := deriv_of_notMem_tsupport hnot
  simp [hz]


private lemma sine_mass_lower {d : ℝ} (hd : 0 < d) (hdsmall : d ≤ 1 / 16) :
    1 / 2 - 4 * d ≤ ∫ x, sineTest d x ^ 2 := by
  have hmid : 2 * d ≤ 1 - 2 * d := by linarith
  have hq : Continuous (fun x : ℝ => Real.sin (Real.pi * x) ^ 2) := by fun_prop
  have hqle : ∀ x : ℝ, Real.sin (Real.pi * x) ^ 2 ≤ 1 := fun x =>
    (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _)
  have hleft : (∫ x in (0 : ℝ)..2*d, Real.sin (Real.pi * x) ^ 2) ≤ 2 * d := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..2*d, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hq.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun x _ => hqle x)
      _ = 2 * d := by simp
  have hright : (∫ x in 1-2*d..(1 : ℝ), Real.sin (Real.pi * x) ^ 2) ≤ 2 * d := by
    calc
      _ ≤ ∫ _ in 1-2*d..(1 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hq.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun x _ => hqle x)
      _ = 2 * d := by simp
  have heq : (∫ x in 2*d..1-2*d, sineTest d x ^ 2) =
      ∫ x in 2*d..1-2*d, Real.sin (Real.pi * x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hmid] at hx
    exact congrArg (fun v : ℝ => v ^ 2) (sineTest_middle hd hx)
  have hfleft : 0 ≤ ∫ x in (0 : ℝ)..2*d, sineTest d x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => sq_nonneg _)
  have hfright : 0 ≤ ∫ x in 1-2*d..(1 : ℝ), sineTest d x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => sq_nonneg _)
  have hsplitq := integral_split (fun x : ℝ => Real.sin (Real.pi * x) ^ 2) hq d
  have hsplitf := integral_split (fun x => sineTest d x ^ 2) ((sineTest_contDiff d).continuous.pow 2) d
  rw [sine_mass] at hsplitq
  rw [heq] at hsplitf
  rw [sine_mass_interval hd]
  linarith

private lemma sine_energy_upper {d M : ℝ} (hd : 0 < d) (hdsmall : d ≤ 1 / 16)
    (hM : ∀ s : ℝ, (deriv Real.smoothTransition s) ^ 2 ≤ M) :
    (∫ x, (deriv (sineTest d) x) ^ 2) ≤ Real.pi ^ 2 / 2 +
      4 * d * (2 * Real.pi ^ 2 + 8 * Real.pi ^ 2 * M) := by
  have hmid : 2 * d ≤ 1 - 2 * d := by linarith
  have hf1 : ContDiff ℝ 1 (sineTest d) := (sineTest_contDiff d).of_le (by simp)
  have hf : Continuous (fun x => (deriv (sineTest d) x) ^ 2) :=
    (hf1.continuous_deriv le_rfl).pow 2
  have hq : Continuous (fun x : ℝ => (Real.pi * Real.cos (Real.pi * x)) ^ 2) := by fun_prop
  let C := 2 * Real.pi ^ 2 + 8 * Real.pi ^ 2 * M
  have hleft : (∫ x in (0 : ℝ)..2*d, (deriv (sineTest d) x) ^ 2) ≤ 2 * d * C := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..2*d, C :=
        intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun x hx => sine_deriv_bound hd hdsmall hM
            ⟨hx.1, by linarith [hx.2]⟩)
      _ = 2 * d * C := by simp
  have hright : (∫ x in 1-2*d..(1 : ℝ), (deriv (sineTest d) x) ^ 2) ≤ 2 * d * C := by
    calc
      _ ≤ ∫ _ in 1-2*d..(1 : ℝ), C :=
        intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun x hx => sine_deriv_bound hd hdsmall hM
            ⟨by linarith [hx.1], hx.2⟩)
      _ = 2 * d * C := by simp
  have hcenter : (∫ x in 2*d..1-2*d, (deriv (sineTest d) x) ^ 2) ≤ Real.pi ^ 2 / 2 := by
    calc
      _ = ∫ x in 2*d..1-2*d, (Real.pi * Real.cos (Real.pi * x)) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hmid] at hx
        exact congrArg (fun v : ℝ => v ^ 2) (sine_deriv_middle hd hx)
      _ ≤ ∫ x in (0 : ℝ)..1, (Real.pi * Real.cos (Real.pi * x)) ^ 2 :=
        intervalIntegral.integral_mono_interval (by linarith) hmid (by linarith)
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hq.intervalIntegrable _ _)
      _ = Real.pi ^ 2 / 2 := sine_energy
  have hsplit := integral_split (fun x => (deriv (sineTest d) x) ^ 2) hf d
  rw [sine_deriv_interval hd]
  change _ ≤ Real.pi ^ 2 / 2 + 4 * d * C
  linarith

private lemma sine_approx {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 1 ∧
      0 < (∫ x, g x ^ 2) ∧
      (∫ x, (deriv g x) ^ 2) < (Real.pi ^ 2 + η) * (∫ x, g x ^ 2) := by
  obtain ⟨M, hMn, hM⟩ := exists_smoothTransition_deriv_sq_bound
  let C := 2 * Real.pi ^ 2 + 8 * Real.pi ^ 2 * M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let d := min (1 / 32) (η / (16 * (C + Real.pi ^ 2 + η)))
  have hden : 0 < 16 * (C + Real.pi ^ 2 + η) := by positivity
  have hd : 0 < d := lt_min (by norm_num) (div_pos hη hden)
  have hd32 : d ≤ 1 / 32 := min_le_left _ _
  have hds : d ≤ 1 / 16 := by linarith
  have hrel : d * (16 * (C + Real.pi ^ 2 + η)) ≤ η :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hm := sine_mass_lower hd hds
  have he := sine_energy_upper hd hds hM
  change (∫ x, (deriv (sineTest d) x) ^ 2) ≤ Real.pi ^ 2 / 2 + 4 * d * C at he
  have hmass : 0 < ∫ x, sineTest d x ^ 2 := by linarith
  refine ⟨sineTest d, sineTest_contDiff d, sineTest_compact hd, ?_, hmass, ?_⟩
  · intro x hx
    have hs := sineTest_tsupport hd hx
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ Real.pi ^ 2 + η by positivity)
    nlinarith

end OMA.P_polya_lower

namespace OMA.P_polya_lower
open MeasureTheory Set
open scoped ContDiff
open OMA.S_arxiv_2406_01778 OMA.R_arxiv_2406_01778_R1

private lemma triangle_eigen {η H : ℝ} (hη : 0 < η) (hH : 1 < H) :
    ∃ L : ℝ, 0 < L ∧ firstEigenvalue (triangle L H) < Real.pi ^ 2 + η := by
  obtain ⟨g, hg, hgc, hgs, hgm, hge⟩ := sine_approx (half_pos hη)
  obtain ⟨f₀, hf₀, hfc₀, hfs₀, _, hfm₀, hfe₀⟩ := exists_bump_in_Ioo (show (0 : ℝ) < 1 by norm_num)
  let E := ∫ x, (deriv f₀ x) ^ 2
  let M := ∫ x, f₀ x ^ 2
  obtain ⟨A, hA⟩ := exists_gt (max (1 : ℝ) (2 * E / (η * M)))
  have hA1 : 1 < A := lt_of_le_of_lt (le_max_left _ _) hA
  have hApos : 0 < A := by linarith
  have hA2 : 2 * E / (η * M) < A ^ 2 := by
    have ha := lt_of_le_of_lt (le_max_right _ _) hA
    nlinarith
  have hprod : 2 * E < A ^ 2 * (η * M) := (div_lt_iff₀ (mul_pos hη hfm₀)).mp hA2
  let f : ℝ → ℝ := fun x => f₀ (x / A)
  have hf : ContDiff ℝ ∞ f := hf₀.comp (contDiff_id.div_const A)
  have hfs : tsupport f ⊆ Ioo 0 A := by
    intro x hx
    have hm := hfs₀ (tsupport_comp_subset_preimage f₀ (continuous_id.div_const A) hx)
    exact ⟨((div_pos_iff.mp hm.1).resolve_right (by intro h; linarith [h.2])).1,
      (div_lt_one hApos).mp hm.2⟩
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := 0) (b := A)) ((subset_tsupport f).trans (hfs.trans Ioo_subset_Icc_self))
  have hfm : (∫ x, f x ^ 2) = A * M := by
    change (∫ x, (f₀ (x / A)) ^ 2) = _
    rw [Measure.integral_comp_div (fun x => f₀ x ^ 2) A]
    simp [abs_of_pos hApos, M]
  have hdf : ∀ x : ℝ, deriv f x = deriv f₀ (x / A) / A := by
    intro x
    have hh := ((hf₀.differentiable (by decide) (x / A)).hasDerivAt).comp x
      ((hasDerivAt_id x).div_const A)
    change HasDerivAt f _ x at hh
    rw [hh.deriv]
    ring
  have hfe : (∫ x, (deriv f x) ^ 2) = E / A := by
    simp_rw [hdf, div_pow]
    rw [integral_div, Measure.integral_comp_div (fun x => (deriv f₀ x) ^ 2) A]
    simp only [abs_of_pos hApos, smul_eq_mul]
    change A * E / A ^ 2 = E / A
    field_simp
  have hfmpos : 0 < ∫ x, f x ^ 2 := by rw [hfm]; exact mul_pos hApos hfm₀
  have hfsmall : (∫ x, (deriv f x) ^ 2) < (η / 2) * (∫ x, f x ^ 2) := by
    rw [hfe, hfm]
    apply (div_lt_iff₀ hApos).mpr
    nlinarith
  let L := A * H / (H - 1)
  have hHpos : 0 < H := by linarith
  have hHsub : 0 < H - 1 := by linarith
  have hL : 0 < L := div_pos (mul_pos hApos hHpos) hHsub
  have hAL : A < L := by
    apply (lt_div_iff₀ hHsub).mpr
    nlinarith
  have hquot : A / L = (H - 1) / H := by
    dsimp [L]
    field_simp
  have hrect : Set.univ.pi ![Ioo 0 A, Ioo 0 1] ⊆ triangle L H := by
    intro z hz
    have hx : z 0 ∈ Ioo 0 A := by simpa using hz 0 trivial
    have hy : z 1 ∈ Ioo 0 1 := by simpa using hz 1 trivial
    refine ⟨⟨hx.1, hx.2.trans hAL⟩, hy.1, ?_⟩
    have hxl : z 0 / L < (H - 1) / H := by rw [← hquot]; exact div_lt_div_of_pos_right hx.2 hL
    have hmul := (lt_div_iff₀ hHpos).mp hxl
    nlinarith [hy.2]
  obtain ⟨huc, hus⟩ := tsupport_sep_subset_and_compact hfs hgs
  have husD := hus.trans hrect
  let u : Plane → ℝ := fun z => f (z 0) * g (z 1)
  obtain ⟨_, hmass⟩ := integral_and_mass_sep (Ω := triangle L H) husD
  have henergy := energy_sep (Ω := triangle L H) (hf.of_le (by simp)) hfc
    (hg.of_le (by simp)) hgc husD
  have hmpos : 0 < squaredMass (triangle L H) u := by
    rw [hmass]
    exact mul_pos hfmpos hgm
  have hu : DirichletTest (triangle L H) u :=
    ⟨(hf.comp (contDiff_apply ℝ ℝ 0)).mul (hg.comp (contDiff_apply ℝ ℝ 1)), huc, husD, hmpos⟩
  have hbdd : BddBelow {q | ∃ v : Plane → ℝ, DirichletTest (triangle L H) v ∧
      q = energy (triangle L H) v / squaredMass (triangle L H) v} := by
    refine ⟨0, ?_⟩
    rintro q ⟨v, hv, rfl⟩
    exact div_nonneg (energy_nonneg _ _) hv.2.2.2.le
  refine ⟨L, hL, lt_of_le_of_lt (csInf_le hbdd ⟨u, hu, rfl⟩) ?_⟩
  apply (div_lt_iff₀ hmpos).mpr
  rw [henergy, hmass]
  have ha := mul_lt_mul_of_pos_right hfsmall hgm
  have hb := mul_lt_mul_of_pos_left hge hfmpos
  nlinarith

end OMA.P_polya_lower

open OMA.P_polya_lower OMA.S_arxiv_2406_01778 OMA.R_arxiv_2406_01778_R1 MeasureTheory

theorem OMA.solution : OMA.R_arxiv_2406_01778_R1.H2 := by
  intro ε hε
  let d := min (1 : ℝ) (ε / (Real.pi ^ 2 + 1))
  have hden : 0 < Real.pi ^ 2 + 1 := by positivity
  have hd : 0 < d := lt_min zero_lt_one (div_pos hε hden)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hde : d * (Real.pi ^ 2 + 1) ≤ ε := (le_div_iff₀ hden).mp (min_le_right _ _)
  let H := 1 + d
  have hH1 : 1 < H := by dsimp [H]; linarith
  have hH : 0 < H := by linarith
  obtain ⟨L, hL, hlam⟩ := triangle_eigen hd hH1
  have hD := triangle_domain hL hH
  have hvol := triangle_volume hL hH
  have htors := triangle_torsion hL hH
  have hlam0 := firstEigenvalue_nonneg (triangle L H)
  have hsize : 0 < L * H / 2 := by positivity
  have hM : 0 < L * H ^ 3 / 48 := by positivity
  have hbound : polyaFunctional (triangle L H) < (Real.pi ^ 2 + d) * H ^ 2 / 24 := by
    unfold polyaFunctional
    rw [hvol]
    apply (div_lt_iff₀ hsize).mpr
    calc
      firstEigenvalue (triangle L H) * torsionalRigidity (triangle L H)
          ≤ firstEigenvalue (triangle L H) * (L * H ^ 3 / 48) :=
        mul_le_mul_of_nonneg_left htors hlam0
      _ < (Real.pi ^ 2 + d) * (L * H ^ 3 / 48) := mul_lt_mul_of_pos_right hlam hM
      _ = ((Real.pi ^ 2 + d) * H ^ 2 / 24) * (L * H / 2) := by ring
  have hsquare : (1 + d) ^ 2 ≤ 1 + 3 * d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hmul := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ Real.pi ^ 2 + d by positivity)
  have hpoly : (Real.pi ^ 2 + d) * H ^ 2 ≤ Real.pi ^ 2 + 4 * (Real.pi ^ 2 + 1) * d := by
    dsimp [H]
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1),
      mul_nonneg (sq_nonneg Real.pi) hd.le]
  refine ⟨triangle L H, hD, ?_⟩
  linarith
