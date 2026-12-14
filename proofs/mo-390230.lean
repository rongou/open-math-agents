import OMAStatements.S_mo_390230
import Mathlib

-- Problem: mo-390230
-- Upstream: https://mathoverflow.net/questions/390230
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


noncomputable section

namespace OMA.Aux_mo_390230

open MeasureTheory Set Filter Metric OMA.S_mo_390230
open scoped Topology

private theorem equi_lintegral {n : ℕ} {f fstar : Point n → ℝ}
    (hf : Rearrangement f fstar) :
    (∫⁻ x, ENNReal.ofReal (f x)) = ∫⁻ x, ENNReal.ofReal (fstar x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hf.2.2.1)
    hf.1.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hf.2.2.2.1)
    hf.2.1.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  exact hf.2.2.2.2.2

private theorem equi_integrable {n : ℕ} {f fstar : Point n → ℝ}
    (hf : Rearrangement f fstar) (hi : Integrable f) :
    Integrable fstar ∧ (∫ x, f x) = ∫ x, fstar x := by
  have hfn := ae_of_all (volume : Measure (Point n)) hf.2.2.1
  have hfsn := ae_of_all (volume : Measure (Point n)) hf.2.2.2.1
  have he := equi_lintegral hf
  have hs : Integrable fstar := ⟨hf.2.1.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hfsn).mpr
      (he ▸ (hasFiniteIntegral_iff_ofReal hfn).mp hi.2)⟩
  exact ⟨hs, by rw [integral_eq_lintegral_of_nonneg_ae hfn hi.1,
    integral_eq_lintegral_of_nonneg_ae hfsn hs.1, he]⟩

private theorem exists_good {n : ℕ} {h : Point n → ℝ} (hn : ∀ x, 0 ≤ h x)
    (hz : ¬ h =ᵐ[volume] 0) {p : Point n → Prop} (hp : ∀ᵐ y ∂volume, p y) :
    ∃ y, 0 < h y ∧ p y := by
  by_contra! hc
  apply hz
  filter_upwards [hp] with y hy
  exact le_antisymm (le_of_not_gt (fun hpos => hc y hpos hy)) (hn y)

private theorem ae_dist_ne {n : ℕ} [Nontrivial (Point n)] (x : Point n) (r : ℝ) :
    ∀ᵐ y : Point n ∂volume, dist x y ≠ r := by
  rw [ae_iff]
  simpa [Metric.sphere, dist_comm] using
    (Measure.addHaar_sphere (volume : Measure (Point n)) x r)

private theorem slice_meas {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hg : Measurable g) :
    Measurable (interaction f h g) := by
  unfold interaction
  fun_prop

private theorem bound_slice {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) {y : Point n} (hy : 0 < h y)
    (hi : Integrable (fun x => interaction f h g (x,y)))
    {s : Set (Point n)} (hs : MeasurableSet s) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ s, c ≤ |g (dist x y)|) : IntegrableOn f s := by
  have hcy : 0 < c * h y := mul_pos hc hy
  refine (hi.norm.mul_const (c * h y)⁻¹).integrableOn.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  have hbound := hb x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hfn x)]
  change f x ≤ ‖f x * h y * g ‖x-y‖‖ * (c * h y)⁻¹
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hfn x),
    abs_of_pos hy, ← dist_eq_norm]
  rw [← div_eq_mul_inv, le_div_iff₀ hcy]
  calc
    f x * (c * h y) = f x * h y * c := by ring
    _ ≤ f x * h y * |g (dist x y)| :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (hfn x) hy.le)

private theorem mass_integrable {n : ℕ} [Nontrivial (Point n)] {f h : Point n → ℝ}
    {g : ℝ → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hhn : ∀ x, 0 ≤ h x) (hhz : ¬ h =ᵐ[volume] 0)
    (hg : StrictAntiOn g (Ioi 0)) {R : ℝ} (hR : 0 < R) (hgR : g R < 0)
    (hi : Integrable (interaction f h g)) : Integrable f := by
  classical
  have hslice : ∀ᵐ y : Point n ∂volume, Integrable (fun x => interaction f h g (x,y)) :=
    hi.prod_left_ae
  have hlocal : LocallyIntegrable f volume := by
    intro x
    obtain ⟨y, hy, hyi, hyd⟩ := exists_good hhn hhz (hslice.and (ae_dist_ne x 0))
    have hydpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hyd)
    obtain ⟨z, hz, hzi, hzd, hzy⟩ :=
      exists_good hhn hhz (hslice.and ((ae_dist_ne x 0).and (ae_dist_ne x (dist x y))))
    have hzdpos : 0 < dist x z := lt_of_le_of_ne dist_nonneg (Ne.symm hzd)
    have pair : ∀ (a b : Point n), 0 < h a → 0 < h b →
        Integrable (fun w => interaction f h g (w,a)) →
        Integrable (fun w => interaction f h g (w,b)) →
        0 < dist x a → dist x a < dist x b →
        ∃ s ∈ 𝓝 x, IntegrableOn f s := by
      intro a b ha hb hai hbi hda hdab
      let m := (dist x a + dist x b) / 2
      have hm : 0 < m := by dsimp [m]; linarith
      have ham : dist x a < m := by dsimp [m]; linarith
      have hmb : m < dist x b := by dsimp [m]; linarith
      by_cases hgm : 0 ≤ g m
      · let t := (dist x a + m) / 2
        have ht : 0 < t := by dsimp [t]; linarith
        have hxt : dist x a < t := by dsimp [t]; linarith
        have htm : t < m := by dsimp [t]; linarith
        have hgt : 0 < g t := hgm.trans_lt (hg ht hm htm)
        let s := {w : Point n | dist w a ∈ Ioo 0 t}
        have ho : IsOpen s := isOpen_Ioo.preimage (continuous_id.dist continuous_const)
        refine ⟨s, ho.mem_nhds ⟨hda, hxt⟩, bound_slice hf hfn ha hai ho.measurableSet hgt ?_⟩
        intro w hw
        have hw' : 0 < dist w a ∧ dist w a < t := hw
        have hge := hg hw'.1 ht hw'.2
        exact le_trans hge.le (le_abs_self _)
      · let s := {w : Point n | m < dist w b}
        have ho : IsOpen s := isOpen_Ioi.preimage (continuous_id.dist continuous_const)
        refine ⟨s, ho.mem_nhds hmb, bound_slice hf hfn hb hbi ho.measurableSet
          (neg_pos.mpr (lt_of_not_ge hgm)) ?_⟩
        intro w hw
        have hw' : m < dist w b := hw
        have hl := hg hm (hm.trans hw') hw'
        exact le_trans (neg_le_neg hl.le) (neg_le_abs _)
    rcases lt_or_gt_of_ne hzy with hlt | hgt
    · exact pair z y hz hy hzi hyi hzdpos hlt
    · exact pair y z hy hz hyi hzi hydpos hgt
  obtain ⟨y, hy, hyi⟩ := exists_good hhn hhz hslice
  have hball := hlocal.integrableOn_isCompact (isCompact_closedBall y R)
  have htail : IntegrableOn f (closedBall y R)ᶜ := by
    apply bound_slice hf hfn hy hyi measurableSet_closedBall.compl (neg_pos.mpr hgR)
    intro x hx
    have hd : R < dist x y := lt_of_not_ge hx
    have hl := hg hR (hR.trans hd) hd
    exact le_trans (neg_le_neg hl.le) (neg_le_abs _)
  rw [← integrableOn_univ, ← union_compl_self (closedBall y R), integrableOn_union]
  exact ⟨hball, htail⟩


private def cut (k : ℝ → ℝ) (m : ℕ) (r : ℝ) : ℝ := max (k r) (-(m : ℝ))

private theorem abs_cut_le (k : ℝ → ℝ) (m : ℕ) (r : ℝ) :
    |cut k m r| ≤ |k r| := by
  unfold cut
  apply abs_le.mpr
  constructor
  · exact (neg_abs_le _).trans (le_max_left _ _)
  · exact max_le (le_abs_self _) (by
      have : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith [abs_nonneg (k r)])

private theorem cut_integrable {n : ℕ} {f h : Point n → ℝ} {k : ℝ → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hk : Measurable k)
    (hi : Integrable (interaction f h k)) (m : ℕ) :
    Integrable (interaction f h (cut k m)) := by
  have hm : Measurable (cut k m) := hk.max measurable_const
  refine hi.mono (slice_meas hf hh hm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [interaction, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_cut_le k m _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem cut_tendsto {n : ℕ} {f h : Point n → ℝ} {k : ℝ → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hk : Measurable k)
    (hi : Integrable (interaction f h k)) :
    Tendsto (fun m : ℕ => energy f h (cut k m)) atTop (𝓝 (energy f h k)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖interaction f h k z‖)
  · exact fun m => (cut_integrable hf hh hk hi m).aestronglyMeasurable
  · exact hi.norm
  · intro m
    apply ae_of_all
    intro z
    simp only [interaction, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_cut_le k m _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · apply ae_of_all
    intro z
    apply Tendsto.congr' _ tendsto_const_nhds
    obtain ⟨N, hN⟩ := exists_nat_ge (-k ‖z.1 - z.2‖)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hb : -(m : ℝ) ≤ k ‖z.1-z.2‖ := by
      have hnm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    simp [interaction, cut, max_eq_left hb]

private theorem signed_le {n : ℕ} {f h fs hs : Point n → ℝ} {k : ℝ → ℝ}
    (hf : Integrable f) (hh : Integrable h) (hfs : Integrable fs) (hhs : Integrable hs)
    (mf : Measurable f) (mh : Measurable h) (mfs : Measurable fs) (mhs : Measurable hs)
    (hmass : (∫ x, f x) * (∫ y, h y) = (∫ x, fs x) * (∫ y, hs y))
    (hr : NonnegativeRiesz f h fs hs) (hk : Measurable k) (hka : AntitoneOn k (Ioi 0))
    (hi : Integrable (interaction f h k)) (his : Integrable (interaction fs hs k)) :
    energy f h k ≤ energy fs hs k := by
  have hl : ∀ m : ℕ, energy f h (cut k m) ≤ energy fs hs (cut k m) := by
    intro m
    let q : ℝ → ℝ := fun r => cut k m r + (m : ℝ)
    have hqm : Measurable q := (hk.max measurable_const).add measurable_const
    have hqn : ∀ r, 0 ≤ q r := by
      intro r
      have hb : -(m : ℝ) ≤ cut k m r := le_max_right _ _
      dsimp [q]
      linarith
    have hqa : AntitoneOn q (Ioi 0) := by
      intro a ha b hb hab
      exact add_le_add_left (max_le_max (hka ha hb hab) le_rfl) _
    have heq (u v : Point n → ℝ) : interaction u v q =
        fun z => interaction u v (cut k m) z + u z.1 * v z.2 * (m : ℝ) := by
      funext z
      simp [interaction, q, mul_add]
    have hif := cut_integrable mf mh hk hi m
    have hisf := cut_integrable mfs mhs hk his m
    have hw := (hf.mul_prod hh).mul_const (m : ℝ)
    have hws := (hfs.mul_prod hhs).mul_const (m : ℝ)
    have hqf : Integrable (interaction f h q) := by rw [heq]; exact hif.add hw
    have hqs : Integrable (interaction fs hs q) := by rw [heq]; exact hisf.add hws
    have hc := (hr q hqm hqn hqa hqf hqs).1
    unfold energy at hc ⊢
    rw [heq, heq, integral_add hif hw, integral_add hisf hws] at hc
    simp only [integral_mul_const] at hc
    have hmprod : (∫ z : Point n × Point n, f z.1 * h z.2) =
        ∫ z : Point n × Point n, fs z.1 * hs z.2 := by
      calc
        _ = (∫ x, f x) * (∫ y, h y) := integral_prod_mul f h
        _ = (∫ x, fs x) * (∫ y, hs y) := hmass
        _ = _ := (integral_prod_mul fs hs).symm
    rw [hmprod] at hc
    linarith
  exact le_of_tendsto_of_tendsto' (cut_tendsto mf mh hk hi) (cut_tendsto mfs mhs hk his) hl

private def phi (t : ℝ) : ℝ := if t ≤ 0 then 1 / (1 - t) else 1 + t

private theorem phi_meas : Measurable phi := by
  unfold phi
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)

private theorem phi_pos (t : ℝ) : 0 < phi t := by
  unfold phi
  split <;> rename_i ht
  · exact one_div_pos.mpr (by linarith)
  · linarith

private theorem phi_bound (t : ℝ) : phi t ≤ |t| + 1 := by
  unfold phi
  split <;> rename_i ht
  · have h : 1 / (1 - t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith [abs_nonneg t]
  · linarith [le_abs_self t]

private theorem phi_neg_interval {x y : ℝ} (hxy : x < y) (hy : y ≤ 0) :
    phi x < phi y ∧ phi y - phi x ≤ y - x := by
  have hx := hxy.le.trans hy
  have hd : 0 < 1 - y := by linarith
  have he : 0 < 1 - x := by linarith
  rw [phi, if_pos hx, phi, if_pos hy]
  constructor
  · exact one_div_lt_one_div_of_lt hd (by linarith)
  · have hden : 1 ≤ (1-x)*(1-y) := by
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have heq : 1 / (1-y) - 1 / (1-x) = (y-x)/((1-x)*(1-y)) := by
      field_simp
      ring
    rw [heq, div_le_iff₀ (mul_pos he hd)]
    exact le_mul_of_one_le_right (sub_nonneg.mpr hxy.le) hden

private theorem phi_pos_interval {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    phi x < phi y ∧ phi y - phi x ≤ y - x := by
  have hphi : ∀ t : ℝ, 0 ≤ t → phi t = 1 + t := by
    intro t ht
    rcases eq_or_lt_of_le ht with heq | hlt
    · subst t; norm_num [phi]
    · simp [phi, not_le.mpr hlt]
  rw [hphi x hx, hphi y (hx.trans hxy.le)]
  constructor <;> linarith

private theorem phi_interval {x y : ℝ} (hxy : x < y) :
    phi x < phi y ∧ phi y - phi x ≤ y - x := by
  by_cases hy : y ≤ 0
  · exact phi_neg_interval hxy hy
  by_cases hx : 0 ≤ x
  · exact phi_pos_interval hx hxy
  have h₁ := phi_neg_interval (lt_of_not_ge hx) (le_refl 0)
  have h₂ := phi_pos_interval (le_refl 0) (lt_of_not_ge hy)
  exact ⟨h₁.1.trans h₂.1, by linarith [h₁.2, h₂.2]⟩

private theorem split_integrable {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (mf : Measurable f) (mh : Measurable h) (mg : Measurable g)
    (hf : Integrable f) (hh : Integrable h) (hi : Integrable (interaction f h g)) :
    Integrable (interaction f h (phi ∘ g)) := by
  refine (hi.norm.add (hf.mul_prod hh).norm).mono'
    (slice_meas mf mh (phi_meas.comp mg)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [interaction, Function.comp_apply, Pi.add_apply, norm_mul, Real.norm_eq_abs,
    abs_of_pos (phi_pos _)]
  calc
    _ ≤ |f z.1| * |h z.2| * (|g ‖z.1 - z.2‖| + 1) :=
      mul_le_mul_of_nonneg_left (phi_bound _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

private theorem energy_split {n : ℕ} {f h : Point n → ℝ} {g : ℝ → ℝ}
    (hi : Integrable (interaction f h g)) (hp : Integrable (interaction f h (phi ∘ g))) :
    Integrable (interaction f h (fun r => g r - phi (g r))) ∧
      energy f h g = energy f h (phi ∘ g) + energy f h (fun r => g r - phi (g r)) := by
  have he : interaction f h (fun r => g r - phi (g r)) =
      fun z => interaction f h g z - interaction f h (phi ∘ g) z := by
    funext z
    simp [interaction, mul_sub]
  have hl : Integrable (interaction f h (fun r => g r - phi (g r))) := by
    rw [he]
    exact hi.sub hp
  refine ⟨hl, ?_⟩
  unfold energy
  rw [he, integral_sub hi hp]
  ring


private theorem translate_energy {n : ℕ} {f h fs hs : Point n → ℝ} {g : ℝ → ℝ}
    (mf : Measurable f) (mh : Measurable h) (mfs : Measurable fs) (mhs : Measurable hs)
    (hc : CommonTranslate f h fs hs) :
    energy f h g = energy fs hs g := by
  obtain ⟨a, ha, hb⟩ := hc
  have H : ∀ᵐ z : Point n × Point n ∂volume,
      f z.1 = fs (z.1 - a) ∧ h z.2 = hs (z.2 - a) := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [ha] with x hx
      filter_upwards [hb] with y hy
      exact ⟨hx, hy⟩
    · exact (measurableSet_eq_fun (mf.comp measurable_fst)
        (mfs.comp (measurable_fst.sub measurable_const))).inter
        (measurableSet_eq_fun (mh.comp measurable_snd)
          (mhs.comp (measurable_snd.sub measurable_const)))
  unfold energy
  calc
    _ = ∫ z : Point n × Point n, interaction fs hs g (z - (a,a)) := by
      apply integral_congr_ae
      filter_upwards [H] with z hz
      change f z.1 * h z.2 * g ‖z.1 - z.2‖ =
        fs (z.1 - a) * hs (z.2 - a) * g ‖(z.1-a) - (z.2-a)‖
      rw [hz.1, hz.2, sub_sub_sub_cancel_right]
    _ = _ := integral_sub_right_eq_self (μ := (volume : Measure (Point n)).prod volume) _ _

private theorem ae_pos_dist {n : ℕ} [Nontrivial (Point n)] :
    ∀ᵐ z : Point n × Point n ∂volume, 0 < ‖z.1 - z.2‖ := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · apply ae_of_all
    intro x
    filter_upwards [ae_dist_ne x 0] with y hy
    rw [← dist_eq_norm]
    exact lt_of_le_of_ne dist_nonneg hy.symm
  · exact measurableSet_lt measurable_const (by fun_prop)

private theorem nonneg_branch {n : ℕ} [Nontrivial (Point n)]
    {f h fs hs : Point n → ℝ} {g : ℝ → ℝ}
    (hr : NonnegativeRiesz f h fs hs) (mg : Measurable g) (hg : StrictAntiOn g (Ioi 0))
    (hn : ∀ r, 0 < r → 0 ≤ g r)
    (hi : Integrable (interaction f h g)) (his : Integrable (interaction fs hs g)) :
    energy f h g ≤ energy fs hs g ∧
      (energy f h g = energy fs hs g → CommonTranslate f h fs hs) := by
  let k : ℝ → ℝ := fun r => max (g r) 0
  have hkm : Measurable k := mg.max measurable_const
  have hkn : ∀ r, 0 ≤ k r := fun _ => le_max_right _ _
  have hks : StrictAntiOn k (Ioi 0) := by
    intro a ha b hb hab
    change max (g b) 0 < max (g a) 0
    rw [max_eq_left (hn a ha), max_eq_left (hn b hb)]
    exact hg ha hb hab
  have he (u v : Point n → ℝ) : interaction u v g =ᵐ[volume] interaction u v k := by
    filter_upwards [ae_pos_dist (n := n)] with z hz
    simp [interaction, k, max_eq_left (hn _ hz)]
  have hf := integral_congr_ae (he f h)
  have hes := integral_congr_ae (he fs hs)
  change energy f h g = energy f h k at hf
  change energy fs hs g = energy fs hs k at hes
  rw [hf, hes]
  have hc := hr k hkm hkn hks.antitoneOn (hi.congr (he f h)) (his.congr (he fs hs))
  exact ⟨hc.1, hc.2 hks⟩

private theorem negative_branch {n : ℕ} [Nontrivial (Point n)]
    {f h fs hs : Point n → ℝ} {g : ℝ → ℝ}
    (hf : Rearrangement f fs) (hh : Rearrangement h hs)
    (hfz : ¬ f =ᵐ[volume] 0) (hhz : ¬ h =ᵐ[volume] 0)
    (hr : NonnegativeRiesz f h fs hs) (mg : Measurable g) (hg : StrictAntiOn g (Ioi 0))
    {R : ℝ} (hR : 0 < R) (hgn : g R < 0)
    (hi : Integrable (interaction f h g)) (his : Integrable (interaction fs hs g)) :
    energy f h g ≤ energy fs hs g ∧
      (energy f h g = energy fs hs g → CommonTranslate f h fs hs) := by
  have hif := mass_integrable hf.1 hf.2.2.1 hh.2.2.1 hhz hg hR hgn hi
  have hswap : Integrable (interaction h f g) := by
    have heq : interaction h f g = interaction f h g ∘ Prod.swap := by
      funext z
      simp [interaction, Function.comp_apply, mul_comm, norm_sub_rev]
    rw [heq]
    exact hi.swap
  have hih := mass_integrable hh.1 hh.2.2.1 hf.2.2.1 hfz hg hR hgn hswap
  obtain ⟨hifs, hmf⟩ := equi_integrable hf hif
  obtain ⟨hihs, hmh⟩ := equi_integrable hh hih
  have hmass : (∫ x, f x) * (∫ y, h y) = (∫ x, fs x) * (∫ y, hs y) := by rw [hmf, hmh]
  have hk : StrictAntiOn (phi ∘ g) (Ioi 0) := by
    intro a ha b hb hab
    exact (phi_interval (hg ha hb hab)).1
  have hp := split_integrable hf.1 hh.1 mg hif hih hi
  have hps := split_integrable hf.2.1 hh.2.1 mg hifs hihs his
  have hcomp := hr (phi ∘ g) (phi_meas.comp mg) (fun r => (phi_pos (g r)).le)
    hk.antitoneOn hp hps
  obtain ⟨hq, he⟩ := energy_split hi hp
  obtain ⟨hqs, hes⟩ := energy_split his hps
  have hanti : AntitoneOn (fun r => g r - phi (g r)) (Ioi 0) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with hab | hab
    · subst b; exact le_rfl
    have hh := (phi_interval (hg ha hb hab)).2
    dsimp
    linarith
  have hle := signed_le hif hih hifs hihs hf.1 hh.1 hf.2.1 hh.2.1 hmass hr
    (mg.sub (phi_meas.comp mg)) hanti hq hqs
  change energy f h (fun r => g r - phi (g r)) ≤
    energy fs hs (fun r => g r - phi (g r)) at hle
  refine ⟨by linarith [hcomp.1], fun hh => hcomp.2 hk ?_⟩
  linarith [hcomp.1]

end OMA.Aux_mo_390230

open OMA.S_mo_390230 OMA.Aux_mo_390230 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_390230.main := by
  intro n hn f h fs hs g hf hh hfz hhz hr mg hg hi his
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let : Nontrivial (Point n) := inferInstance
  have hc : energy f h g ≤ energy fs hs g ∧
      (energy f h g = energy fs hs g → CommonTranslate f h fs hs) := by
    by_cases hneg : ∃ R : ℝ, 0 < R ∧ g R < 0
    · obtain ⟨R, hR, hgn⟩ := hneg
      exact negative_branch hf hh hfz hhz hr mg hg hR hgn hi his
    · apply nonneg_branch hr mg hg _ hi his
      intro r hR
      exact le_of_not_gt (fun hgr => hneg ⟨r, hR, hgr⟩)
  exact ⟨hc.1, hc.2, translate_energy hf.1 hh.1 hf.2.1 hh.2.1⟩
