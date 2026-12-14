import OMAReductions.R_mo_277035_R1
import Mathlib

namespace OMA.P_mo_277035_R1_H2

open OMA.S_mo_277035 Set MeasureTheory
open scoped Topology

private lemma intervalIntegrable_indicator_Icc (l r u v : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => if l ≤ x ∧ x ≤ r then f x else 0) volume u v := by
  have hcomp : IntegrableOn f (uIcc u v) volume :=
    hf.continuousOn.integrableOn_compact isCompact_uIcc
  have huIoc : IntegrableOn f (uIoc u v) volume := hcomp.mono_set uIoc_subset_uIcc
  have hind : IntegrableOn ((Icc l r).indicator f) (uIoc u v) volume :=
    huIoc.indicator measurableSet_Icc
  have heq : (Icc l r).indicator f = fun x => if l ≤ x ∧ x ≤ r then f x else 0 := by
    ext x
    simp [Set.indicator, Set.mem_Icc]
  rw [← heq]
  exact (intervalIntegrable_iff.mpr hind)

private lemma integral_indicator_Icc {a b l r : ℝ} (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in a..b, if l ≤ x ∧ x ≤ r then f x else 0) = ∫ x in l..r, f x := by
  let g : ℝ → ℝ := fun x => if l ≤ x ∧ x ≤ r then f x else 0
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v :=
    fun u v => intervalIntegrable_indicator_Icc l r u v hf
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hg_int a l) (hg_int l b)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hg_int l r) (hg_int r b)
  have hleft : (∫ x in a..l, g x) = 0 := by
    have hcongr : (∫ x in a..l, g x) = ∫ _ in a..l, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne l] with x hx_ne hx_mem
      rw [uIoc_of_le hl] at hx_mem
      have hlt : x < l := lt_of_le_of_ne hx_mem.2 hx_ne
      have hnot : ¬ (l ≤ x ∧ x ≤ r) := fun h => not_le_of_gt hlt h.1
      simp [g, hnot]
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid : (∫ x in l..r, g x) = ∫ x in l..r, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlr] at hx
    simp [g, hx.1, hx.2]
  have hright : (∫ x in r..b, g x) = 0 := by
    have hcongr : (∫ x in r..b, g x) = ∫ _ in r..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne r] with x _ hx_mem
      rw [uIoc_of_le hr] at hx_mem
      have hnot : ¬ (l ≤ x ∧ x ≤ r) := fun h => not_le_of_gt hx_mem.1 h.2
      simp [g, hnot]
    rw [hcongr, intervalIntegral.integral_zero]
  change (∫ x in a..b, g x) = ∫ x in l..r, f x
  linarith

private lemma continuous_heron_pair (z : ℝ) :
    Continuous (fun p : ℝ × ℝ => heron p.1 p.2 z) := by
  unfold heron
  have ha : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
  have hb : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
  have hz : Continuous (fun _ : ℝ × ℝ => z) := continuous_const
  have hpoly : Continuous (fun p : ℝ × ℝ =>
      (p.1 + p.2 + z) * (-p.1 + p.2 + z) * (p.1 - p.2 + z) * (p.1 + p.2 - z)) :=
    ((((ha.add hb).add hz).mul (((ha.neg.add hb).add hz))).mul
      (((ha.sub hb).add hz))).mul ((ha.add hb).sub hz)
  exact (Real.continuous_sqrt.comp hpoly).div_const 4

private lemma chord_integral {z k : ℝ} (hz : 1 ≤ z) (hk0 : 0 ≤ k) (hkz : k ≤ z) :
    (∫ t in (-k)..k, Real.sqrt (z ^ 2 - t ^ 2)) = chordPrimitive z k := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hz_ne : z ≠ 0 := hz_pos.ne'
  let F : ℝ → ℝ := fun t => chordPrimitive z t / 2
  have hF_cont : Continuous F := by
    dsimp only [F, chordPrimitive]
    have h1 : Continuous (fun t : ℝ => t * Real.sqrt (z ^ 2 - t ^ 2)) :=
      continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
    have h2 : Continuous (fun t : ℝ => z ^ 2 * Real.arcsin (t / z)) :=
      continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const z))
    exact (h1.add h2).div_const 2
  have hF_deriv : ∀ t ∈ Ioo (-k) k, HasDerivAt F (Real.sqrt (z ^ 2 - t ^ 2)) t := by
    intro t ht
    have ht_lt : -z < t ∧ t < z := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hrad_pos : 0 < z ^ 2 - t ^ 2 := by nlinarith [ht_lt.1, ht_lt.2]
    have hsqrt_pos : 0 < Real.sqrt (z ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hdiv_ne1 : t / z ≠ -1 := by
      intro h
      have : t = -z := by
        have := congrArg (· * z) h
        rwa [div_mul_cancel₀ _ hz_ne, neg_one_mul] at this
      linarith [ht_lt.1]
    have hdiv_ne2 : t / z ≠ 1 := by
      intro h
      have : t = z := by
        have := congrArg (· * z) h
        rwa [div_mul_cancel₀ _ hz_ne, one_mul] at this
      linarith [ht_lt.2]
    have hd_poly : HasDerivAt (fun x : ℝ => z ^ 2 - x ^ 2) (0 - (2 : ℝ) * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (z ^ 2)).sub (hasDerivAt_pow 2 t)
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (z ^ 2 - x ^ 2))
        ((0 - (2 : ℝ) * t ^ (2 - 1)) / (2 * Real.sqrt (z ^ 2 - t ^ 2))) t :=
      hd_poly.sqrt hrad_pos.ne'
    have hd_term1 : HasDerivAt (fun x : ℝ => x * Real.sqrt (z ^ 2 - x ^ 2))
        (1 * Real.sqrt (z ^ 2 - t ^ 2) +
          t * ((0 - (2 : ℝ) * t ^ (2 - 1)) / (2 * Real.sqrt (z ^ 2 - t ^ 2)))) t :=
      (hasDerivAt_id t).mul hd_sqrt
    have hd_arc := (Real.hasDerivAt_arcsin hdiv_ne1 hdiv_ne2).comp t
      ((hasDerivAt_id' t).div_const z)
    have hd_term2 := hd_arc.const_mul (z ^ 2)
    have hd_F := (hd_term1.add hd_term2).div_const 2
    refine hd_F.congr_deriv ?_
    have hratio_sqrt : Real.sqrt (1 - (t / z) ^ 2) = Real.sqrt (z ^ 2 - t ^ 2) / z := by
      have heq : 1 - (t / z) ^ 2 = (z ^ 2 - t ^ 2) / z ^ 2 := by
        field_simp
      rw [heq, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hz_pos.le]
    rw [hratio_sqrt]
    have hsq_sqrt : Real.sqrt (z ^ 2 - t ^ 2) * Real.sqrt (z ^ 2 - t ^ 2) = z ^ 2 - t ^ 2 :=
      Real.mul_self_sqrt hrad_pos.le
    norm_num only [Nat.reduceSub, pow_one, zero_sub]
    field_simp [hsqrt_pos.ne', hz_ne]
    nlinarith [Real.sq_sqrt hrad_pos.le]
  have hint : IntervalIntegrable (fun t : ℝ => Real.sqrt (z ^ 2 - t ^ 2)) volume (-k) k :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).intervalIntegrable
      (μ := volume) (-k) k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hF_cont.continuousOn
    hF_deriv hint]
  dsimp only [F, chordPrimitive]
  rw [neg_sq, neg_div, Real.arcsin_neg]
  ring

private lemma heron_sum_diff (s t z : ℝ) :
    heron ((s + t) / 2) ((s - t) / 2) z =
      Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - t ^ 2)) / 4 := by
  unfold heron
  congr 2
  ring

private lemma face_integral_eq (n z : ℝ) (hn : 1 < n) (hz1 : 1 ≤ z) (hzn : z ≤ n) :
    (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z) = face n z := by
  let G : ℝ → ℝ → ℝ := fun a s => if 1 ≤ s - a ∧ s - a ≤ n then heron a (s - a) z else 0
  have hG_int : IntegrableOn (Function.uncurry G) (uIoc (1 : ℝ) n ×ˢ uIoc (2 : ℝ) (2 * n)) := by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ n}
    have hS_closed : IsClosed S :=
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
        (isClosed_le (continuous_snd.sub continuous_fst) continuous_const)
    have hbase_cont : Continuous (fun p : ℝ × ℝ => heron p.1 (p.2 - p.1) z) :=
      (continuous_heron_pair z).comp (continuous_fst.prodMk (continuous_snd.sub continuous_fst))
    have hK : IsCompact (uIcc (1 : ℝ) n ×ˢ uIcc (2 : ℝ) (2 * n)) :=
      isCompact_uIcc.prod isCompact_uIcc
    have hbase_int : IntegrableOn (fun p : ℝ × ℝ => heron p.1 (p.2 - p.1) z)
        (uIoc (1 : ℝ) n ×ˢ uIoc (2 : ℝ) (2 * n)) :=
      (hbase_cont.continuousOn.integrableOn_compact hK).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    have heq : Function.uncurry G = S.indicator (fun p : ℝ × ℝ => heron p.1 (p.2 - p.1) z) := by
      ext ⟨a, s⟩
      simp [G, S, Set.indicator]
    rw [heq]
    exact hbase_int.indicator hS_closed.measurableSet
  have hlhs : (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z) =
      ∫ a in (1 : ℝ)..n, ∫ s in (2 : ℝ)..(2 * n), G a s := by
    apply intervalIntegral.integral_congr
    intro a ha
    dsimp only
    rw [uIcc_of_le hn.le] at ha
    have hcond : ∀ s : ℝ, (1 ≤ s - a ∧ s - a ≤ n) ↔ (a + 1 ≤ s ∧ s ≤ a + n) := by
      intro s
      constructor <;> intro h <;> constructor <;> linarith
    have hG_a : (fun s : ℝ => G a s) =
        fun s : ℝ => if a + 1 ≤ s ∧ s ≤ a + n then heron a (s - a) z else 0 := by
      ext s
      simp only [G, hcond s]
    have hfa_cont : Continuous (fun s : ℝ => heron a (s - a) z) :=
      (continuous_heron_pair z).comp (continuous_const.prodMk (continuous_id.sub continuous_const))
    rw [hG_a, integral_indicator_Icc (by linarith [ha.1]) (by linarith) (by linarith [ha.2]) hfa_cont]
    have hsub := intervalIntegral.integral_comp_sub_right (a := a + 1) (b := a + n)
      (fun b : ℝ => heron a b z) a
    have h1 : a + 1 - a = 1 := by ring
    have h2 : a + n - a = n := by ring
    rw [hsub, h1, h2]
  rw [hlhs, MeasureTheory.intervalIntegral_intervalIntegral_swap hG_int]
  let m : ℝ → ℝ := fun s => min (s - 2) (2 * n - s)
  have hinner_s : ∀ s ∈ Icc (2 : ℝ) (2 * n),
      (∫ a in (1 : ℝ)..n, G a s) =
        (∫ t in (-m s)..(m s), heron ((s + t) / 2) ((s - t) / 2) z) / 2 := by
    intro s hs
    have hm_nn : 0 ≤ m s := le_min (by linarith [hs.1]) (by linarith [hs.2])
    let L : ℝ := (s - m s) / 2
    let R : ℝ := (s + m s) / 2
    have hL_ge : 1 ≤ L := by dsimp [L, m]; simp only [min_def]; split_ifs <;> linarith
    have hLR : L ≤ R := by dsimp [L, R]; linarith
    have hR_le : R ≤ n := by dsimp [R, m]; simp only [min_def]; split_ifs <;> linarith
    have hcongr_a : (∫ a in (1 : ℝ)..n, G a s) =
        ∫ a in (1 : ℝ)..n, if L ≤ a ∧ a ≤ R then heron a (s - a) z else 0 := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le hn.le] at ha
      have hiff : (1 ≤ s - a ∧ s - a ≤ n) ↔ (L ≤ a ∧ a ≤ R) := by
        dsimp only [L, R, m]
        simp only [min_def]
        split_ifs <;> constructor <;> intro h <;> constructor <;> linarith [ha.1, ha.2]
      simp only [G, hiff]
    have hfs_cont : Continuous (fun a : ℝ => heron a (s - a) z) :=
      (continuous_heron_pair z).comp (continuous_id.prodMk (continuous_const.sub continuous_id))
    rw [hcongr_a, integral_indicator_Icc hL_ge hLR hR_le hfs_cont]
    have hlin := intervalIntegral.integral_comp_mul_add (a := -m s) (b := m s)
      (fun a : ℝ => heron a (s - a) z) (by norm_num : (1 / 2 : ℝ) ≠ 0) (s / 2)
    have hlim1 : (1 / 2 : ℝ) * (-m s) + s / 2 = L := by dsimp [L]; ring
    have hlim2 : (1 / 2 : ℝ) * m s + s / 2 = R := by dsimp [R]; ring
    rw [hlim1, hlim2, smul_eq_mul] at hlin
    have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [hinv] at hlin
    have heq_int : (∫ x in (-m s)..(m s), heron ((1 / 2 : ℝ) * x + s / 2)
          (s - ((1 / 2 : ℝ) * x + s / 2)) z) =
        ∫ t in (-m s)..(m s), heron ((s + t) / 2) ((s - t) / 2) z := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      have harg1 : (1 / 2 : ℝ) * t + s / 2 = (s + t) / 2 := by ring
      have harg2 : s - (s + t) / 2 = (s - t) / 2 := by ring
      rw [harg1, harg2]
    rw [heq_int] at hlin
    linarith
  let I : ℝ → ℝ := fun s => (∫ t in (-m s)..(m s), heron ((s + t) / 2) ((s - t) / 2) z) / 2
  have h2n_ge : 2 ≤ 2 * n := by linarith
  have hcongr_I : (∫ s in (2 : ℝ)..(2 * n), ∫ a in (1 : ℝ)..n, G a s) =
      ∫ s in (2 : ℝ)..(2 * n), I s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le h2n_ge] at hs
    exact hinner_s s hs
  rw [hcongr_I]
  let J : ℝ → ℝ := fun s =>
    if s ≤ z then 0 else Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8
  have hm_cont : Continuous m :=
    (continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)
  have hspan_cont : Continuous (fun s : ℝ => spanAt n z s) :=
    continuous_const.min hm_cont
  have hcp_cont : Continuous (fun s : ℝ => chordPrimitive z (spanAt n z s)) := by
    dsimp only [chordPrimitive]
    exact (hspan_cont.mul (Real.continuous_sqrt.comp (continuous_const.sub (hspan_cont.pow 2)))).add
      (continuous_const.mul (Real.continuous_arcsin.comp (hspan_cont.div_const z)))
  have hJ_cont : Continuous J := by
    apply Continuous.if_le
    · exact continuous_const
    · exact ((Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)).mul
        hcp_cont).div_const 8
    · exact continuous_id
    · exact continuous_const
    · intro s hs
      rw [hs]
      simp
  have hIJ : ∀ s ∈ Icc (2 : ℝ) (2 * n), I s = J s := by
    intro s hs
    have hm_nn : 0 ≤ m s := le_min (by linarith [hs.1]) (by linarith [hs.2])
    have hm_lt_s : m s < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    by_cases hsz : s ≤ z
    · simp only [J, if_pos hsz, I]
      have hzero : (∫ t in (-m s)..(m s), heron ((s + t) / 2) ((s - t) / 2) z) = 0 := by
        have hcongr_z : (∫ t in (-m s)..(m s), heron ((s + t) / 2) ((s - t) / 2) z) =
            ∫ _ in (-m s)..(m s), (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp only
          rw [uIcc_of_le (by linarith)] at ht
          have hs2 : s ^ 2 - z ^ 2 ≤ 0 := by nlinarith [hs.1, hsz]
          have ht2 : 0 ≤ z ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2, hm_lt_s, hsz]
          rw [heron_sum_diff, Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs2 ht2)]
          norm_num
        rw [hcongr_z, intervalIntegral.integral_zero]
      rw [hzero]
      norm_num
    · simp only [J, if_neg hsz, I]
      have hzs : z < s := lt_of_not_ge hsz
      have hs2 : 0 ≤ s ^ 2 - z ^ 2 := by nlinarith [hz1, hzs]
      have hpull : (∫ t in (-m s)..(m s), heron ((s + t) / 2) ((s - t) / 2) z) =
          (Real.sqrt (s ^ 2 - z ^ 2) / 4) * ∫ t in (-m s)..(m s), Real.sqrt (z ^ 2 - t ^ 2) := by
        have hcongr_t : (∫ t in (-m s)..(m s), heron ((s + t) / 2) ((s - t) / 2) z) =
            ∫ t in (-m s)..(m s), (Real.sqrt (s ^ 2 - z ^ 2) / 4) * Real.sqrt (z ^ 2 - t ^ 2) := by
          apply intervalIntegral.integral_congr
          intro t _
          dsimp only
          rw [heron_sum_diff, Real.sqrt_mul hs2]
          ring
        rw [hcongr_t, intervalIntegral.integral_const_mul]
      let k : ℝ := spanAt n z s
      have hk_def : k = min z (m s) := rfl
      have hk0 : 0 ≤ k := by rw [hk_def]; exact le_min (by linarith) hm_nn
      have hkz : k ≤ z := by rw [hk_def]; exact min_le_left z (m s)
      have hchord : (∫ t in (-m s)..(m s), Real.sqrt (z ^ 2 - t ^ 2)) = chordPrimitive z k := by
        by_cases hmz : m s ≤ z
        · have hk_eq : k = m s := by rw [hk_def]; exact min_eq_right hmz
          rw [← hk_eq]
          exact chord_integral hz1 hk0 hkz
        · have hzm : z < m s := lt_of_not_ge hmz
          have hk_eq : k = z := by rw [hk_def]; exact min_eq_left hzm.le
          let q : ℝ → ℝ := fun t => Real.sqrt (z ^ 2 - t ^ 2)
          have hq_cont : Continuous q :=
            Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
          have hq_int : ∀ u v : ℝ, IntervalIntegrable q volume u v :=
            fun u v => hq_cont.intervalIntegrable (μ := volume) u v
          have hsp1 := intervalIntegral.integral_add_adjacent_intervals
            (hq_int (-m s) (-z)) (hq_int (-z) (m s))
          have hsp2 := intervalIntegral.integral_add_adjacent_intervals
            (hq_int (-z) z) (hq_int z (m s))
          have hleft_q : (∫ t in (-m s)..(-z), q t) = 0 := by
            have hc1 : (∫ t in (-m s)..(-z), q t) = ∫ _ in (-m s)..(-z), (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              rw [uIcc_of_le (by linarith)] at ht
              exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [ht.2, hz1])
            rw [hc1, intervalIntegral.integral_zero]
          have hright_q : (∫ t in z..(m s), q t) = 0 := by
            have hc2 : (∫ t in z..(m s), q t) = ∫ _ in z..(m s), (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              rw [uIcc_of_le hzm.le] at ht
              exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [ht.1, hz1])
            rw [hc2, intervalIntegral.integral_zero]
          have hmid_q : (∫ t in (-m s)..(m s), q t) = ∫ t in (-z)..z, q t := by
            linarith
          change (∫ t in (-m s)..(m s), q t) = chordPrimitive z k
          rw [hmid_q, hk_eq]
          exact chord_integral hz1 (by linarith) le_rfl
      rw [hpull, hchord]
      dsimp only [k]
      ring
  have hcongr_IJ : (∫ s in (2 : ℝ)..(2 * n), I s) = ∫ s in (2 : ℝ)..(2 * n), J s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le h2n_ge] at hs
    exact hIJ s hs
  rw [hcongr_IJ]
  let c : ℝ := max z 2
  have h2c : 2 ≤ c := le_max_right z 2
  have hc2n : c ≤ 2 * n := max_le (by linarith) h2n_ge
  have hsplit_c := intervalIntegral.integral_add_adjacent_intervals
    (hJ_cont.intervalIntegrable (μ := volume) 2 c)
    (hJ_cont.intervalIntegrable (μ := volume) c (2 * n))
  have hleft_c : (∫ s in (2 : ℝ)..c, J s) = 0 := by
    by_cases hz2 : z ≤ 2
    · have hc_eq : c = 2 := max_eq_right hz2
      rw [hc_eq, intervalIntegral.integral_same]
    · have hc_eq : c = z := max_eq_left (le_of_not_ge hz2)
      rw [hc_eq]
      have hcongr_cz : (∫ s in (2 : ℝ)..z, J s) = ∫ _ in (2 : ℝ)..z, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (le_of_not_ge hz2)] at hs
        simp [J, hs.2]
      rw [hcongr_cz, intervalIntegral.integral_zero]
  have hright_c : (∫ s in c..(2 * n), J s) = face n z := by
    have hcongr_ae : (∫ s in c..(2 * n), J s) =
        ∫ s in c..(2 * n), Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8 := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun s hs => ?_)
      rw [uIoc_of_le hc2n] at hs
      have hzs : z < s := lt_of_le_of_lt (le_max_left z 2) hs.1
      simp [J, not_le_of_gt hzs]
    rw [hcongr_ae, intervalIntegral.integral_div]
    rfl
  linarith

end OMA.P_mo_277035_R1_H2

theorem OMA.solution : OMA.R_mo_277035_R1.H2 :=
  OMA.P_mo_277035_R1_H2.face_integral_eq
