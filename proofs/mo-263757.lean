import OMAStatements.S_mo_263757

open OMA.S_mo_263757
open Set

namespace HeatProof

lemma rightSlope {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivWithinAt f d (Icc a b) a) (hm : IsMaxOn f (Icc a b) a) :
    d ≤ 0 := by
  have hd' := hd.mono (show Ioo a b ⊆ Icc a b from fun _ h => ⟨h.1.le, h.2.le⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (by simp)] at hd'
  apply le_of_tendsto (hd'.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hab)))
  filter_upwards [Ioo_mem_nhdsGT hab] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm ⟨hy.1.le, hy.2.le⟩)) (sub_nonneg.mpr hy.1.le)

lemma leftSlope {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivWithinAt f d (Icc a b) b) (hm : IsMaxOn f (Icc a b) b) :
    0 ≤ d := by
  have hd' := hd.mono (show Ioo a b ⊆ Icc a b from fun _ h => ⟨h.1.le, h.2.le⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (by simp)] at hd'
  apply ge_of_tendsto (hd'.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hab)))
  filter_upwards [Ioo_mem_nhdsLT hab] with y hy
  rw [slope_def_field]
  exact (div_nonneg_iff.mpr (Or.inr ⟨sub_nonpos.mpr (hm ⟨hy.1.le, hy.2.le⟩), sub_nonpos.mpr hy.2.le⟩))

lemma secondSlope {f g : ℝ → ℝ} {x R d : ℝ} (hx : 0 < x) (hR : x < R)
    (hm : IsMaxOn f (Icc 0 R) x)
    (hf : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt f (g y) y)
    (hg : HasDerivAt g d x) : g x = 0 ∧ d ≤ 0 := by
  have hz : g x = 0 :=
    (hm.localize.isLocalMax (Icc_mem_nhds hx hR)).hasDerivAt_eq_zero (hf x hx)
  refine ⟨hz, le_of_not_gt fun hd => ?_⟩
  have hlim := hg.tendsto_slope.mono_left
    (nhdsWithin_mono x (show Ioi x ⊆ ({x} : Set ℝ)ᶜ from fun _ h => ne_of_gt h))
  have he : ∀ᶠ y in nhdsWithin x (Ioi x), 0 < slope g x y :=
    hlim.eventually (Ioi_mem_nhds hd)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  let y := min b R
  have hxy : x < y := lt_min hb hR
  have hyR : y ≤ R := min_le_right _ _
  have hfc : ContinuousOn f (Icc x y) := fun z hz' =>
    (hf z (hx.trans_le hz'.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope f g hxy hfc
    (fun z hz' => hf z (hx.trans hz'.1))
  have hp := hsub (show c ∈ Ioo x b from ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩)
  change 0 < slope g x c at hp
  rw [slope_def_field, hz, sub_zero] at hp
  have hgc : 0 < g c := (div_pos_iff.mp hp).resolve_right (by
    intro hn
    exact (not_lt_of_ge (sub_nonneg.mpr hc.1.le)) hn.2) |>.1
  rw [hcs] at hgc
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm ⟨hx.le.trans hxy.le, hyR⟩)) (sub_nonneg.mpr hxy.le))) hgc

noncomputable def E (k x : ℝ) : ℝ := Real.exp (k * x)

noncomputable def B (k x : ℝ) : ℝ := E k x + 3 * E (-k) x

noncomputable def D (k x : ℝ) : ℝ := k * E k x - 3 * k * E (-k) x

lemma Epos (k x : ℝ) : 0 < E k x := Real.exp_pos _

lemma Bpos (k x : ℝ) : 0 < B k x := by
  have := Epos k x
  have := Epos (-k) x
  unfold B
  linarith

lemma Ederiv (k x : ℝ) : HasDerivAt (E k) (k * E k x) x := by
  convert ((hasDerivAt_id x).const_mul k).exp using 1 <;> try simp [E, mul_comm]
  rfl

lemma Bderiv (k x : ℝ) : HasDerivAt (B k) (D k x) x := by
  have h := (Ederiv k x).add ((Ederiv (-k) x).const_mul 3)
  change HasDerivAt (B k) _ x at h
  convert h using 1
  unfold D
  ring

lemma Dderiv (k x : ℝ) : HasDerivAt (D k) (k * k * B k x) x := by
  have h := ((Ederiv k x).const_mul k).sub ((Ederiv (-k) x).const_mul (3*k))
  change HasDerivAt (D k) _ x at h
  convert h using 1
  unfold B
  ring

lemma eleB {A k x : ℝ} (h : A ≤ k) (hx : 0 ≤ x) : E A x ≤ B k x := by
  have h₁ : E A x ≤ E k x := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hx)
  have := Epos (-k) x
  unfold B
  linarith

lemma drift {b V k x : ℝ} (hv : |b| ≤ V) (hk : 0 ≤ k) :
    b * D k x ≤ V * k * B k x := by
  have hd : |D k x| ≤ k * B k x := by
    have h₁ := mul_nonneg hk (Epos k x).le
    have h₂ := mul_nonneg hk (Epos (-k) x).le
    apply abs_le.mpr
    constructor <;> unfold D B <;> nlinarith
  calc
    b * D k x ≤ |b * D k x| := le_abs_self _
    _ = |b| * |D k x| := abs_mul _ _
    _ ≤ V * (k * B k x) := mul_le_mul hv hd (abs_nonneg _) ((abs_nonneg _).trans hv)
    _ = _ := by ring

end HeatProof
namespace HeatProof

set_option maxHeartbeats 1000000 in
lemma compare {T V A C M m k L : ℝ} {w wt wx wxx : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (_hT : 0 < T) (hV : 0 ≤ V) (hA : 0 ≤ A) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hk : A + 1 ≤ k) (hkb : 8 * V + C < 2 * k)
    (hL : k * k / 2 + V * k + C < L)
    (hc : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Icc 0 T ×ˢ Ici 0))
    (ht : ∀ t ∈ Icc 0 T, ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => w s x) (wt t x) (Icc 0 T) t)
    (hx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt (w t) (wx t x) (Ici 0) x)
    (hxx : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (wx t) (wxx t x) x)
    (hv : ∀ t ∈ Icc 0 T, |b t| ≤ V)
    (hp : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioi (0 : ℝ),
      wt t x ≤ wxx t x / 2 + b t * wx t x + C * E A x * (m * E L t))
    (hb : ∀ t ∈ Icc 0 T, 2 * b t * w t 0 - C * (m * E L t) ≤ wx t 0)
    (hg : ∀ t ∈ Icc 0 T, ∀ x ∈ Ici (0 : ℝ), w t x ≤ M * E A x)
    (hi : ∀ x ∈ Ici (0 : ℝ), w 0 x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Ici (0 : ℝ), w t x ≤ m * E L t * B k x := by
  have hk0 : 0 ≤ k := by linarith
  have hL0 : 0 ≤ L := by nlinarith [mul_nonneg hV hk0]
  have hden (t x : ℝ) : 0 < E L t * B k x := mul_pos (Epos _ _) (Bpos _ _)
  let F (p : ℝ × ℝ) := w p.1 p.2 / (E L p.1 * B k p.2)
  intro t₀ ht₀ x₀ hx₀
  by_contra! hbad
  let r := F (t₀, x₀)
  have hr : m < r := (lt_div_iff₀ (hden _ _)).mpr (by linarith only [hbad, mul_assoc m (E L t₀) (B k x₀)])
  have hr0 := hm.trans_lt hr
  obtain ⟨R, hR⟩ := exists_gt (max x₀ (M / r))
  have hxR := (le_max_left x₀ (M / r)).trans_lt hR
  have hR0 : 0 < R := hx₀.trans_lt hxR
  have hMR : M < r * R := by
    have := (div_lt_iff₀ hr0).mp ((le_max_right x₀ (M / r)).trans_lt hR)
    simpa [mul_comm] using this
  have hfar (t : ℝ) (ht' : t ∈ Icc 0 T) : F (t, R) < r := by
    have h₁ : R ≤ E 1 R := by simpa [E] using (show R ≤ Real.exp R by linarith [Real.add_one_le_exp R])
    have h₂ : E A R * R ≤ E k R := calc
      _ ≤ E A R * E 1 R := mul_le_mul_of_nonneg_left h₁ (Epos _ _).le
      _ = E (A+1) R := by unfold E; rw [← Real.exp_add]; congr 1; ring
      _ ≤ E k R := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hR0.le)
    have h₃ : E k R ≤ B k R := eleB le_rfl hR0.le
    have h₄ : 1 ≤ E L t := by
      simpa [E] using (Real.exp_le_exp.mpr (mul_nonneg hL0 ht'.1) :
        Real.exp 0 ≤ Real.exp (L * t))
    apply (div_lt_iff₀ (hden _ _)).mpr
    calc
      w t R ≤ M * E A R := hg t ht' R hR0.le
      _ < (r * R) * E A R := mul_lt_mul_of_pos_right hMR (Epos _ _)
      _ = r * (E A R * R) := by ring
      _ ≤ r * (E L t * B k R) := by
        apply mul_le_mul_of_nonneg_left _ hr0.le
        exact h₂.trans (h₃.trans (by
          simpa using mul_le_mul_of_nonneg_right h₄ (Bpos k R).le))
  let S := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) R
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hmem : (t₀,x₀) ∈ S := ⟨ht₀, hx₀, hxR.le⟩
  have hFc : ContinuousOn F S := by
    have hE : Continuous (E L) := continuous_iff_continuousAt.mpr fun t => (Ederiv L t).continuousAt
    have hB : Continuous (B k) := continuous_iff_continuousAt.mpr fun x => (Bderiv k x).continuousAt
    exact (hc.mono (fun _ hp => ⟨hp.1, hp.2.1⟩)).div
      ((hE.comp continuous_fst).mul (hB.comp continuous_snd)).continuousOn
      (fun p _ => (hden p.1 p.2).ne')
  obtain ⟨⟨t,x⟩, ⟨ht',hx'⟩, hmax⟩ := hS.exists_isMaxOn ⟨_,hmem⟩ hFc
  let μ := F (t,x)
  have hμ : m < μ := hr.trans_le (hmax hmem)
  have hμ0 := hm.trans_lt hμ
  have htpos : 0 < t := by
    by_contra! hh
    have htz : t = 0 := le_antisymm hh ht'.1
    have h := hi x hx'.1
    have h' : w t x ≤ 0 := htz ▸ h
    exact (not_le_of_gt hμ0) (div_nonpos_of_nonpos_of_nonneg h' (hden t x).le)
  have hxlt : x < R := by
    by_contra! hh
    have hxz : x = R := le_antisymm hx'.2 hh
    have h : μ < r := by simpa [μ, hxz] using hfar t ht'
    exact (not_lt_of_ge (hmax hmem)) h
  have hcontact (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 R) :
      w s y - (μ * E L s) * B k y ≤ 0 := by
    have hh : F (s,y) ≤ μ := hmax (show (s,y) ∈ S from ⟨hs,hy⟩)
    have h := (div_le_iff₀ (hden s y)).mp hh
    rw [mul_assoc]
    exact sub_nonpos.mpr h
  have heq : w t x = (μ * E L t) * B k x := by
    change w t x = (w t x / (E L t * B k x) * E L t) * B k x
    rw [mul_assoc, div_mul_cancel₀ _ (hden t x).ne']
  have htineq : 0 ≤ wt t x - (μ * (L * E L t)) * B k x := by
    apply leftSlope htpos
    · exact ((ht t ht' x hx'.1).sub
        (((Ederiv L t).const_mul μ).mul_const (B k x)).hasDerivWithinAt).mono
        (fun s hs => ⟨hs.1, hs.2.trans ht'.2⟩)
    · intro s hs
      simpa [heq] using hcontact s ⟨hs.1, hs.2.trans ht'.2⟩ x hx'
  let a := μ * E L t
  let q := m * E L t
  have ha : 0 < a := mul_pos hμ0 (Epos _ _)
  have hq : q ≤ a := mul_le_mul_of_nonneg_right hμ.le (Epos _ _).le
  have hspace (y : ℝ) (hy : y ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun z => w t z - a * B k z) (wx t y - a * D k y) (Ici 0) y :=
    (hx t ht' y hy).sub ((Bderiv k y).const_mul a).hasDerivWithinAt
  have hmaxx : IsMaxOn (fun y => w t y - a * B k y) (Icc 0 R) x := by
    intro y hy
    simpa [a, heq] using hcontact t ht' y hy
  have hxnonneg : 0 ≤ x := hx'.1
  rcases eq_or_lt_of_le hxnonneg with hzero | hxpos
  · subst x
    have hh := rightSlope hR0 ((hspace 0 (show (0 : ℝ) ≤ 0 from le_rfl)).mono
      (show Icc 0 R ⊆ Ici (0 : ℝ) from fun _ hy => hy.1)) hmaxx
    have hB0 : B k 0 = 4 := by norm_num [B, E]
    have hD0 : D k 0 = -2 * k := by simp [D, E]; ring
    change w t 0 = a * B k 0 at heq
    have hbound := hb t ht'
    change 2 * b t * w t 0 - C * q ≤ wx t 0 at hbound
    rw [heq, hB0] at hbound
    rw [hD0] at hh
    have hneg : -V ≤ b t := (abs_le.mp (hv t ht')).1
    have hmul := mul_le_mul_of_nonneg_right hneg ha.le
    have hmul' := mul_le_mul_of_nonneg_left hq hC
    have hstrict := mul_lt_mul_of_pos_right hkb ha
    nlinarith only [hh, hbound, hmul, hmul', hstrict]
  · have ⟨hd₁, hd₂⟩ := secondSlope hxpos hxlt hmaxx
      (fun y hy => (hspace y (show 0 ≤ y from hy.le)).hasDerivAt (Ici_mem_nhds (show 0 < y from hy)))
      ((hxx t ht' x hxpos).sub ((Dderiv k x).const_mul a))
    have hwt : (L * a) * B k x ≤ wt t x := by
      convert sub_nonneg.mp htineq using 1
      simp only [a]
      ring
    have hpd := hp t ht' x hxpos
    have hxval := sub_eq_zero.mp hd₁
    rw [hxval] at hpd
    have hdd := sub_nonpos.mp hd₂
    have hbb := drift (x := x) (hv t ht') hk0
    have hab := mul_le_mul_of_nonneg_left hbb ha.le
    have hforce : C * E A x * q ≤ C * B k x * a :=
      mul_le_mul (mul_le_mul_of_nonneg_left (eleB (by linarith) hxpos.le) hC)
        hq (mul_nonneg hm (Epos _ _).le) (mul_nonneg hC (Bpos _ _).le)
    have hstrict := mul_lt_mul_of_pos_right hL (mul_pos ha (Bpos k x))
    change wt t x ≤ wxx t x / 2 + b t * (a * D k x) + C * E A x * q at hpd
    nlinarith only [hwt, hpd, hdd, hab, hforce, hstrict]

end HeatProof
open HeatProof

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_263757.main := by
  constructor
  · intro T hT u₁ u₂ v₁ v₂ sol₁ sol₂ hv₀ hu₀
    rcases sol₁ with ⟨ut₁, ux₁, uxx₁, hc₁, _, _, _, hv₁, ht₁, hx₁, hxx₁, hdv₁, hp₁, hb₁, M₁, A₁, hM₁, hA₁, hg₁⟩
    rcases sol₂ with ⟨ut₂, ux₂, uxx₂, hc₂, _, _, _, hv₂, ht₂, hx₂, hxx₂, hdv₂, hp₂, hb₂, M₂, A₂, hM₂, hA₂, hg₂⟩
    obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hv₁
    have hv (t : ℝ) (ht : t ∈ Icc 0 T) : |v₁ t| ≤ V := by simpa [Real.norm_eq_abs] using hV t ht
    have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hV₀ := (abs_nonneg _).trans (hv 0 hzero)
    let A := max A₁ A₂
    let C := 2 * M₂
    let k := A + 4 * V + C + 2
    let L := k * k / 2 + V * k + C + 5
    have hA : 0 ≤ A := hA₁.trans (le_max_left _ _)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hk : A + 1 ≤ k := by dsimp [k]; linarith
    have hkb : 8 * V + C < 2 * k := by dsimp [k]; linarith
    have hL : k * k / 2 + V * k + C < L := by dsimp [L]; linarith
    have hL₄ : 4 ≤ L := by
      have hk₀ : 0 ≤ k := by linarith
      dsimp [L]
      nlinarith [mul_nonneg hV₀ hk₀, mul_nonneg hk₀ hk₀]
    let z (t : ℝ) := v₁ t - v₂ t
    let F (t : ℝ) := |z t| / E L t
    have hFc : ContinuousOn F (Icc 0 T) :=
      (hv₁.sub hv₂).abs.div
        (continuous_iff_continuousAt.mpr (fun t => (Ederiv L t).continuousAt)).continuousOn
        (fun t _ => (Epos L t).ne')
    obtain ⟨tₘ, htₘ, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hzero⟩ hFc
    let m := F tₘ
    have hm : 0 ≤ m := div_nonneg (abs_nonneg _) (Epos _ _).le
    have hz (t : ℝ) (ht : t ∈ Icc 0 T) : |z t| ≤ m * E L t :=
      (div_le_iff₀ (Epos L t)).mp (hmax ht)
    have hu₂b (t : ℝ) (ht : t ∈ Icc 0 T) : |u₂ t 0| ≤ M₂ := by
      have hh := hg₂ t ht 0 (show (0 : ℝ) ≤ 0 from le_rfl)
      simp at hh
      linarith [abs_nonneg (ux₂ t 0)]
    have he₁ (x : ℝ) (hx : 0 ≤ x) : E A₁ x ≤ E A x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    have he₂ (x : ℝ) (hx : 0 ≤ x) : E A₂ x ≤ E A x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
    have hside (s : ℝ) (hs : |s| = 1) :
        ∀ t ∈ Icc 0 T, ∀ x ∈ Ici (0 : ℝ),
          s * (u₁ t x - u₂ t x) ≤ m * E L t * B k x := by
      apply compare (V := V) (A := A) (C := C) (M := M₁ + M₂)
        (b := v₁)
        (wt := fun t x => s * (ut₁ t x - ut₂ t x))
        (wx := fun t x => s * (ux₁ t x - ux₂ t x))
        (wxx := fun t x => s * (uxx₁ t x - uxx₂ t x))
        hT hV₀ hA hC hm hk hkb hL
      · exact continuousOn_const.mul (hc₁.sub hc₂)
      · intro t ht x hx
        exact ((ht₁ t ht x hx).sub (ht₂ t ht x hx)).const_mul s
      · intro t ht x hx
        exact ((hx₁ t ht x hx).sub (hx₂ t ht x hx)).const_mul s
      · intro t ht x hx
        exact ((hxx₁ t ht x hx).sub (hxx₂ t ht x hx)).const_mul s
      · exact hv
      · intro t ht x hx
        have hx' : 0 ≤ x := (show 0 < x from hx).le
        have hg : |ux₂ t x| ≤ C * E A x := calc
          _ ≤ M₂ * E A₂ x := by
            have := hg₂ t ht x hx'
            change |u₂ t x| + |ux₂ t x| ≤ M₂ * E A₂ x at this
            linarith [abs_nonneg (u₂ t x)]
          _ ≤ M₂ * E A x := mul_le_mul_of_nonneg_left (he₂ x hx') hM₂
          _ ≤ C * E A x := by
            dsimp [C]
            nlinarith [mul_nonneg hM₂ (Epos A x).le]
        have hf : s * (z t * ux₂ t x) ≤ C * E A x * (m * E L t) := calc
          _ ≤ |s * (z t * ux₂ t x)| := le_abs_self _
          _ = |ux₂ t x| * |z t| := by rw [abs_mul, abs_mul, hs, one_mul, mul_comm]
          _ ≤ _ := mul_le_mul hg (hz t ht) (abs_nonneg _) (mul_nonneg hC (Epos _ _).le)
        have h₁ := hp₁ t ht x hx
        have h₂ := hp₂ t ht x hx
        change s * (ut₁ t x - ut₂ t x) ≤
          s * (uxx₁ t x - uxx₂ t x) / 2 + v₁ t * (s * (ux₁ t x - ux₂ t x)) + _
        dsimp [z] at hf
        rw [h₁, h₂]
        nlinarith only [hf]
      · intro t ht
        have hf : -(s * (2 * z t * u₂ t 0)) ≤ C * (m * E L t) := calc
          _ ≤ |s * (2 * z t * u₂ t 0)| := neg_le_abs _
          _ = (2 * |u₂ t 0|) * |z t| := by
            rw [abs_mul, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            ring
          _ ≤ _ := mul_le_mul (by dsimp [C]; linarith [hu₂b t ht]) (hz t ht) (abs_nonneg _) hC
        dsimp [z] at hf
        change 2 * v₁ t * (s * (u₁ t 0 - u₂ t 0)) - C * (m * E L t) ≤ s * (ux₁ t 0 - ux₂ t 0)
        rw [hb₁ t ht, hb₂ t ht]
        nlinarith only [hf]
      · intro t ht x hx
        have ha : |u₁ t x| ≤ M₁ * E A x := calc
          _ ≤ M₁ * E A₁ x := by
            have := hg₁ t ht x hx
            change |u₁ t x| + |ux₁ t x| ≤ M₁ * E A₁ x at this
            linarith [abs_nonneg (ux₁ t x)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (he₁ x hx) hM₁
        have hb : |u₂ t x| ≤ M₂ * E A x := calc
          _ ≤ M₂ * E A₂ x := by
            have := hg₂ t ht x hx
            change |u₂ t x| + |ux₂ t x| ≤ M₂ * E A₂ x at this
            linarith [abs_nonneg (ux₂ t x)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (he₂ x hx) hM₂
        calc
          _ ≤ |s * (u₁ t x - u₂ t x)| := le_abs_self _
          _ = |u₁ t x - u₂ t x| := by rw [abs_mul, hs, one_mul]
          _ ≤ |u₁ t x| + |u₂ t x| := abs_sub _ _
          _ ≤ _ := by linarith
      · intro x hx
        simp [hu₀ x hx]
    have hzside (s : ℝ) (hs : |s| = 1) :
        ∀ t ∈ Icc 0 T, s * z t ≤ m / 2 * E L t := by
      let g (t : ℝ) := s * z t - m / 2 * E L t
      let g' (t : ℝ) :=
        s * ((1/2 : ℝ) * u₁ t 0 - (1/2 : ℝ) * u₂ t 0) - m / 2 * (L * E L t)
      have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt g (g' t) (Icc 0 T) t :=
        (((hdv₁ t ht).sub (hdv₂ t ht)).const_mul s).sub
          ((Ederiv L t).const_mul (m/2)).hasDerivWithinAt
      have hanti : AntitoneOn g (Icc 0 T) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc 0 T)
        · exact fun t ht => (hd t ht).continuousWithinAt
        · exact fun t ht => (hd t (interior_subset ht)).mono interior_subset
        · intro t ht
          have hb := hside s hs t (interior_subset ht) 0 (show (0 : ℝ) ≤ 0 from le_rfl)
          have hB0 : B k 0 = 4 := by norm_num [B, E]
          rw [hB0] at hb
          have hmul := mul_le_mul_of_nonneg_right hL₄ (mul_nonneg hm (Epos L t).le)
          dsimp [g']
          nlinarith only [hmul, hb]
      intro t ht
      have hh := hanti hzero ht ht.1
      have hg0 : g 0 ≤ 0 := by
        have h := mul_nonneg (show 0 ≤ m / 2 by positivity) (Epos L 0).le
        simpa [g, z, hv₀] using neg_nonpos.mpr h
      exact sub_nonpos.mp (hh.trans hg0)
    have hm₀ : m = 0 := by
      have hh : |z tₘ| ≤ m / 2 * E L tₘ := by
        apply abs_le.mpr
        constructor
        · linarith [hzside (-1) (by norm_num) tₘ htₘ]
        · simpa using hzside 1 (by norm_num) tₘ htₘ
      have hh' : m ≤ m / 2 := (div_le_iff₀ (Epos L tₘ)).mpr hh
      linarith
    constructor
    · intro t ht
      have hh := hz t ht
      rw [hm₀, zero_mul] at hh
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
    · intro t ht x hx
      have h₁ := hside 1 (by norm_num) t ht x hx
      have h₂ := hside (-1) (by norm_num) t ht x hx
      rw [hm₀, zero_mul, zero_mul] at h₁ h₂
      linarith
  · intro T hT u v sol hv₀ hu₀
    rcases sol with ⟨ut, ux, uxx, hc, _, _, _, hv, ht, hx, hxx, hdv, hp, hb, M, A, hM, hA, hg⟩
    obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hv
    have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : |v t| ≤ V := by
      simpa [Real.norm_eq_abs] using hV t ht
    have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hV₀ := (abs_nonneg _).trans (hbound 0 hzero)
    let k := A + 4 * V + 2
    let L := k * k / 2 + V * k + 5
    have hnon : ∀ t ∈ Icc 0 T, ∀ x ∈ Ici (0 : ℝ), -u t x ≤ 0 := by
      have hh := compare (T := T) (V := V) (A := A) (C := 0) (M := M) (m := 0)
        (k := k) (L := L) (b := v) (w := fun t x => -u t x)
        (wt := fun t x => -ut t x) (wx := fun t x => -ux t x) (wxx := fun t x => -uxx t x)
        hT hV₀ hA (by norm_num) (by norm_num) (by dsimp [k]; linarith)
        (by dsimp [k]; linarith) (by dsimp [L]; linarith)
        hc.neg
        (fun t ht' x hx' => (ht t ht' x hx').neg)
        (fun t ht' x hx' => (hx t ht' x hx').neg)
        (fun t ht' x hx' => (hxx t ht' x hx').neg)
        hbound
      have hp' (t : ℝ) (ht' : t ∈ Icc 0 T) (x : ℝ) (hx' : x ∈ Ioi (0 : ℝ)) :
          -ut t x ≤ -uxx t x / 2 + v t * -ux t x + 0 * E A x * (0 * E L t) := by
        rw [hp t ht' x hx']
        ring_nf
        exact le_rfl
      have hb' (t : ℝ) (ht' : t ∈ Icc 0 T) :
          2 * v t * -u t 0 - 0 * (0 * E L t) ≤ -ux t 0 := by
        rw [hb t ht']
        ring_nf
        exact le_rfl
      have hg' (t : ℝ) (ht' : t ∈ Icc 0 T) (x : ℝ) (hx' : x ∈ Ici (0 : ℝ)) :
          -u t x ≤ M * E A x := by
        have h := hg t ht' x hx'
        exact (neg_le_abs _).trans (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h)
      simpa using hh hp' hb' hg' (fun x hx' => neg_nonpos.mpr (hu₀ x hx'))
    have hpos (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : 0 ≤ u t x :=
      neg_nonpos.mp (hnon t ht x hx)
    refine ⟨hpos, ?_⟩
    have hmono : MonotoneOn v (Icc 0 T) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => (1/2 : ℝ) * u t 0) (convex_Icc 0 T) hv
      · exact fun t ht' => (hdv t (interior_subset ht')).mono interior_subset
      · intro t ht'
        exact mul_nonneg (by norm_num) (hpos t (interior_subset ht') 0 (show (0 : ℝ) ≤ 0 from le_rfl))
    exact fun t ht' => hmono hzero ht' ht'.1
