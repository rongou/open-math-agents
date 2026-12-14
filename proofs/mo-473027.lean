import OMAStatements.S_mo_473027

open Filter Topology Set
open OMA.S_mo_473027

namespace OMA

noncomputable abbrev moT (ν x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) * Real.Gamma (ν + (k : ℝ) + 1))

noncomputable def besselSeries (ν x : ℝ) : ℝ := ∑' k, moT ν x k

noncomputable def besselRatio (ν x : ℝ) : ℝ := (x/2)*besselSeries (ν+1) x / besselSeries ν x

lemma moDen (ν : ℝ) (k : ℕ) (h : 0 < ν + 1) :
    0 < (Nat.factorial k : ℝ) * Real.Gamma (ν + (k : ℝ) + 1) := by
  apply mul_pos (by exact_mod_cast Nat.factorial_pos k)
  apply Real.Gamma_pos_of_pos
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma moTermNonneg (ν x : ℝ) (k : ℕ) (h : 0 < ν + 1) : 0 ≤ moT ν x k := by
  apply div_nonneg _ (moDen ν k h).le
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

lemma moTermShift (ν x : ℝ) (k : ℕ) :
    moT ν x (k + 1) = (x / 2)^2 * moT (ν + 1) x k / (k + 1 : ℝ) := by
  unfold moT
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.mul_add, pow_add]
  rw [show ν + ((k : ℝ) + 1) + 1 = ν + 1 + (k : ℝ) + 1 by ring]
  simp only [div_div, mul_div_assoc]
  ring_nf

lemma moTermOrder (ν x : ℝ) (k : ℕ) (h : 0 < ν + 1) :
    moT ν x k = (ν + (k : ℝ) + 1) * moT (ν + 1) x k := by
  unfold moT
  rw [show ν + 1 + (k : ℝ) + 1 = (ν + (k : ℝ) + 1) + 1 by ring]
  have hp : 0 < ν + (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.Gamma_add_one (ne_of_gt hp)]
  have hd := Real.Gamma_pos_of_pos hp
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma moSummable (ν x : ℝ) (h : 0 < ν + 1) : Summable (moT ν x) := by
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (x / 2)^2)
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  have hK : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (moTermNonneg ν x _ h), Real.norm_of_nonneg (moTermNonneg ν x _ h),
    moTermShift, ← div_mul_eq_mul_div]
  calc
    _ ≤ 1/2 * moT (ν+1) x k := by
      apply mul_le_mul_of_nonneg_right _ (moTermNonneg (ν+1) x k (by linarith))
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).2
      linarith
    _ ≤ _ := by
      rw [moTermOrder ν x k h]
      have hh : 0 ≤ moT (ν+1) x k := moTermNonneg _ _ _ (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ ν + (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) N]) hh]

lemma moSeriesPos (ν x : ℝ) (h : 0 < ν + 1) : 0 < besselSeries ν x := by
  change 0 < ∑' k, moT ν x k
  refine lt_of_lt_of_le ?_ ((moSummable ν x h).le_tsum 0 (fun k _ => moTermNonneg ν x k h))
  simpa [moT] using (inv_pos.mpr (Real.Gamma_pos_of_pos h))

lemma moSeriesRec (ν x : ℝ) (h : 0 < ν + 1) :
    besselSeries ν x = (ν + 1) * besselSeries (ν + 1) x +
      (x / 2)^2 * besselSeries (ν + 2) x := by
  let s : ℕ → ℝ := fun k => (k : ℝ) * moT (ν+1) x k
  have hs : ∀ k : ℕ, s (k+1) = (x/2)^2 * moT (ν+2) x k := by
    intro k
    change ((k+1 : ℕ) : ℝ) * moT (ν+1) x (k+1) = _
    rw [moTermShift, show ν + 1 + 1 = ν + 2 by ring, Nat.cast_succ]
    field_simp
  have hm : Summable (fun k => s (k+1)) := by
    simp_rw [hs]
    exact (moSummable (ν+2) x (by linarith)).mul_left _
  have hs0 : s 0 = 0 := by simp [s]
  have hsum : Summable s := (summable_nat_add_iff 1).mp hm
  change (∑' k, moT ν x k) = _
  calc
    (∑' k, moT ν x k) = ∑' k, ((ν + 1) * moT (ν+1) x k + s k) := by
      congr 1
      funext k
      rw [moTermOrder ν x k h]
      dsimp [s]
      ring
    _ = _ := by
      rw [((moSummable (ν+1) x (by linarith)).mul_left (ν+1)).tsum_add hsum,
        tsum_mul_left, ← hsum.sum_add_tsum_nat_add 1]
      simp only [Finset.sum_range_one, hs0, zero_add, hs, tsum_mul_left]
      rfl

noncomputable def moTD (ν : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => (x/2) * moT (ν+1) x k

lemma moTermDeriv (ν x : ℝ) (k : ℕ) : HasDerivAt (fun y => moT ν y k) (moTD ν k x) x := by
  cases k with
  | zero => simpa [moT, moTD] using hasDerivAt_const x (1 / Real.Gamma (ν+1))
  | succ k =>
    have he : 2 * (k+1) = (2*k+1)+1 := by omega
    have hd := (((hasDerivAt_id x).div_const 2).pow (2*(k+1))).div_const
      ((Nat.factorial (k+1) : ℝ) * Real.Gamma (ν + ((k+1 : ℕ) : ℝ) + 1))
    change HasDerivAt (fun y => moT ν y (k+1)) _ x at hd
    convert hd using 1
    simp only [moTD, moT, id_eq, he, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_add, pow_one]
    rw [show ν + ((k : ℝ) + 1) + 1 = ν + 1 + (k : ℝ) + 1 by ring]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma moSeriesDeriv (ν x : ℝ) (h : 0 < ν + 1) :
    HasDerivAt (besselSeries ν) ((x/2)*besselSeries (ν+1) x) x := by
  let R := |x|+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : x ∈ Ioo (-R) R := by
    dsimp [R]
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hs (z : ℝ) : Summable (fun k => moTD ν k z) := by
    apply (summable_nat_add_iff 1).mp
    exact (moSummable (ν+1) z (by linarith)).mul_left _
  have hb : ∀ k y, y ∈ Ioo (-R) R → ‖moTD ν k y‖ ≤ moTD ν k R := by
    intro k y hy
    cases k with
    | zero => simp [moTD]
    | succ k =>
      have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hh : |y / 2| ≤ R / 2 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact div_le_div_of_nonneg_right hyR (by norm_num)
      simp only [moTD, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (moTermNonneg (ν+1) y k (by linarith))]
      apply mul_le_mul hh _ (moTermNonneg (ν+1) y k (by linarith)) (by positivity)
      apply div_le_div_of_nonneg_right _ (moDen (ν+1) k (by linarith)).le
      have he (z : ℝ) : |z|^(2*k) = z^(2*k) := by rw [pow_mul, pow_mul, sq_abs]
      rw [← he (y/2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hh _
  have hd := hasDerivAt_tsum_of_isPreconnected (hs R) isOpen_Ioo
      (convex_Ioo (-R) R).isPreconnected (fun k y _ => moTermDeriv ν y k) hb hx (moSummable ν x h) hx
  have ht := (hs x).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, moTD, zero_add, tsum_mul_left] at ht
  change (x/2)*besselSeries (ν+1) x = ∑' k, moTD ν k x at ht
  change HasDerivAt (besselSeries ν) (∑' k, moTD ν k x) x at hd
  rwa [← ht] at hd

lemma moBessel (ν x : ℝ) : besselI ν x = (x/2)^ν * besselSeries ν x := by
  simp only [besselI, besselSeries, moT, add_comm ν]

lemma moRatioEq (ν x : ℝ) (hx : 0 < x) : ratio ν x = besselRatio ν x := by
  have hy : 0 < x/2 := by positivity
  rw [ratio, moBessel, moBessel, Real.rpow_add hy, Real.rpow_one, besselRatio, mul_assoc]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hy ν).ne'

lemma moCurvature (ν x : ℝ) (hx : 0 < x) :
    newtonCurvature ν x = -(deriv (deriv (besselRatio ν)) x) / deriv (besselRatio ν) x := by
  have he (y : ℝ) (hy : 0 < y) : ratio ν =ᶠ[𝓝 y] besselRatio ν := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact moRatioEq ν z hz
  rw [newtonCurvature, (he x hx).deriv.deriv_eq, (he x hx).deriv_eq]

lemma moRatioData (ν : ℝ) (h : 0 < ν + 1) :
    let r := besselRatio ν
    let p := deriv r
    r 0 = 0 ∧ 0 < p 0 ∧ ContinuousAt p 0 ∧ (∀ x, HasDerivAt r (p x) x) ∧
      (∀ x, 0 < x → 0 < r x) ∧ (∀ x, 0 < x → r x < x/(2*ν+1+1)) ∧
      (∀ x, 0 < x → p x = 1 - (2*ν+1) * (r x / x) - (r x)^2) := by
  dsimp only
  let r := besselRatio ν
  let p := deriv r
  let S := besselSeries ν
  let T := besselSeries (ν+1)
  let N := fun x : ℝ => (x/2)*T x
  have hs (x : ℝ) : 0 < S x := moSeriesPos ν x h
  have ht (x : ℝ) : 0 < T x := moSeriesPos (ν+1) x (by linarith)
  have hS (x : ℝ) : HasDerivAt S (N x) x := moSeriesDeriv ν x h
  have hT (x : ℝ) := moSeriesDeriv (ν+1) x (by linarith)
  have hN (x : ℝ) : HasDerivAt N (S x - (ν+1/2)*T x) x := by
    have hn := ((hasDerivAt_id x).div_const 2).mul (hT x)
    convert hn using 1 <;> try rfl
    dsimp [S,T]
    rw [moSeriesRec ν x h, show ν+1+1 = ν+2 by ring]
    ring
  have hrr (x : ℝ) : HasDerivAt r (1 - (ν+1/2)*(T x / S x) - (r x)^2) x := by
    convert (hN x).div (hS x) (hs x).ne' using 1 <;> try rfl
    change _ - _ - (N x / S x)^2 = _
    field_simp [(hs x).ne']
  have he (x : ℝ) : p x = 1 - (ν+1/2)*(T x / S x) - (r x)^2 := (hrr x).deriv
  have hr0 : r 0 = 0 := by simp [r,besselRatio]
  have hp0 : 0 < p 0 := by
    have hh := (((hasDerivAt_id (0:ℝ)).div_const 2).mul (hT 0)).div (hS 0) (hs 0).ne'
    have hres : HasDerivAt r ((T 0 / 2) / S 0) 0 := by
      convert hh using 1 <;> try rfl
      simp [N,T]
      field_simp [(hs 0).ne']
    change 0 < deriv r 0
    rw [hres.deriv]
    exact div_pos (div_pos (ht 0) (by norm_num)) (hs 0)
  have hc : ContinuousAt p 0 := by
    have he' : p = fun x => 1 - (ν+1/2)*(T x/S x) - (r x)^2 := funext he
    rw [he']
    exact (continuousAt_const.sub (continuousAt_const.mul
      ((hT 0).continuousAt.div (hS 0).continuousAt (hs 0).ne'))).sub ((hrr 0).continuousAt.pow 2)
  refine ⟨hr0, hp0, hc, fun x => (hrr x).differentiableAt.hasDerivAt, ?_, ?_, ?_⟩
  · intro x hx
    change 0 < (x/2)*T x/S x
    exact div_pos (mul_pos (by positivity) (ht x)) (hs x)
  · intro x hx
    change (x/2)*T x/S x < x/(2*ν+1+1)
    apply (div_lt_div_iff₀ (hs x) (by linarith : 0 < 2*ν+1+1)).2
    have hn : (ν+1)*T x < S x := by
      change _ < besselSeries ν x
      rw [moSeriesRec ν x h]
      have hv := moSeriesPos (ν+2) x (by linarith)
      exact lt_add_of_pos_right _ (mul_pos (by positivity) hv)
    nlinarith [mul_lt_mul_of_pos_left hn hx]
  · intro x hx
    change p x = _ - (2*ν+1)*(r x/x) - (r x)^2
    rw [he]
    change _ - _ - (r x)^2 = _ - (2*ν+1)*(N x/S x/x) - (r x)^2
    dsimp only [N]
    field_simp [hx.ne', (hs x).ne']

lemma moBarrier {f d : ℝ → ℝ} {l b : ℝ} (hlb : l ≤ b)
    (hd : ∀ x ∈ Ioc l b, HasDerivAt f (d x) x)
    (hc : ContinuousAt f l) (hl : 0 < f l)
    (hz : ∀ x ∈ Ioc l b, f x = 0 → 0 < d x) : 0 < f b := by
  by_contra! hb
  have hcont : ContinuousOn f (Icc l b) := by
    intro x hx
    rcases hx.1.eq_or_lt with he | he
    · rw [← he]; exact hc.continuousWithinAt
    · exact (hd x ⟨he,hx.2⟩).continuousAt.continuousWithinAt
  let s := (Icc l b) ∩ f ⁻¹' Iic 0
  have hcompact : IsCompact s := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨c, hc', hmin⟩ := hcompact.exists_isMinOn ⟨b, ⟨hlb,le_rfl⟩, hb⟩ continuous_id.continuousOn
  have hcl : l < c := lt_of_le_of_ne hc'.1.1 (by intro he; have h : f c ≤ 0 := hc'.2; linarith [he ▸ hl])
  have hnonpos : f c ≤ 0 := hc'.2
  have hleft : ∀ y ∈ Ioo l c, 0 < f y := by
    intro y hy
    by_contra! hh
    have := hmin (show y ∈ s from ⟨⟨hy.1.le, hy.2.le.trans hc'.1.2⟩,hh⟩)
    exact (not_le_of_gt hy.2) this
  have hder := hd c ⟨hcl,hc'.1.2⟩
  have hnb : (𝓝[Ioo l c] c).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hcl.ne]
    exact ⟨hcl.le,le_rfl⟩
  have hzero : f c = 0 := by
    apply le_antisymm hnonpos
    have hct : Tendsto f (𝓝[Ioo l c] c) (𝓝 (f c)) := hder.continuousAt.continuousWithinAt
    exact ge_of_tendsto hct (by filter_upwards [self_mem_nhdsWithin] with y hy using (hleft y hy).le)
  have hlim : Tendsto (slope f c) (𝓝[Ioo l c] c) (𝓝 (d c)) := by
    apply (HasDerivAt.tendsto_slope hder).mono_left
    apply nhdsWithin_mono
    intro y hy
    exact hy.2.ne
  have hnon : d c ≤ 0 := le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field, hzero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hleft y hy).le (sub_nonpos.mpr hy.2.le))
  exact (not_lt_of_ge hnon) (hz c ⟨hcl,hc'.1.2⟩ hzero)

lemma moWeakBarrier {f d : ℝ → ℝ} {l b : ℝ} (hlb : l ≤ b)
    (hd : ∀ x ∈ Ioc l b, HasDerivAt f (d x) x)
    (hc : ContinuousAt f l) (hl : 0 ≤ f l)
    (hz : ∀ x ∈ Ioc l b, f x < 0 → 0 < d x) : 0 ≤ f b := by
  by_contra! hb
  have h := moBarrier (f := fun y => f y - f b) hlb
    (fun y hy => (hd y hy).sub_const _) (hc.sub continuousAt_const) (by linarith)
    (fun y hy hh => hz y hy (by linarith))
  linarith

lemma moDifferential {a : ℝ} {r p : ℝ → ℝ}
    (hr : ∀ x, 0 < x → HasDerivAt r (p x) x)
    (he : ∀ x, 0 < x → p x = 1 - a * (r x / x) - (r x)^2) :
    ∀ x, 0 < x → HasDerivAt p (a*r x/x^2 - (a/x+2*r x)*p x) x := by
  intro x hx
  have hp := ((hasDerivAt_const x (1 : ℝ)).sub
    (((hr x hx).div (hasDerivAt_id x) hx.ne').const_mul a)).sub ((hr x hx).pow 2)
  have hh : HasDerivAt (fun y => 1 - a * (r y / y) - (r y)^2)
      (a*r x/x^2 - (a/x+2*r x)*p x) x := by
    convert hp using 1 <;> try rfl
    dsimp
    field_simp [hx.ne']
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact he y hy

lemma moSecondDifferential {a : ℝ} {r p d : ℝ → ℝ}
    (hr : ∀ x, 0 < x → HasDerivAt r (p x) x)
    (hp : ∀ x, 0 < x → HasDerivAt p (d x) x)
    (he : ∀ x, d x = a*r x/x^2 - (a/x+2*r x)*p x) :
    ∀ x, 0 < x → HasDerivAt d (2*(a/x^2-p x)*p x - 2*a*r x/x^3 - (a/x+2*r x)*d x) x := by
  intro x hx
  have hId := hasDerivAt_id x
  have hC := fun t : ℝ => hasDerivAt_const x t
  have hd := (((hr x hx).const_mul a).div (hId.pow 2) (pow_ne_zero _ hx.ne')).sub
    ((((hC a).div hId hx.ne').add ((hr x hx).const_mul 2)).mul (hp x hx))
  have hh : HasDerivAt (fun y => a*r y/y^2 - (a/y+2*r y)*p y)
      (2*(a/x^2-p x)*p x - 2*a*r x/x^3 - (a/x+2*r x)*d x) x := by
    convert hd using 1 <;> try rfl
    dsimp
    field_simp [hx.ne']
    ring
  exact hh.congr_of_eventuallyEq (Eventually.of_forall he)

noncomputable def moU (a : ℝ) : ℝ := if 2 ≤ a then 2 / Real.sqrt (a+1) else 2

lemma moLimit : Tendsto (fun ν : ℝ => moU (2*ν+1)) atTop (𝓝 0) := by
  have hs : Tendsto (fun ν : ℝ => Real.sqrt (2*ν+1+1)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b^2 + 1)] with ν hν
    have hv : 0 ≤ 2*ν+1+1 := by linarith [sq_nonneg b]
    have hc : b^2 ≤ (Real.sqrt (2*ν+1+1))^2 := by rw [Real.sq_sqrt hv]; linarith [sq_nonneg b]
    nlinarith [Real.sqrt_nonneg (2*ν+1+1)]
  have hu : Tendsto (fun ν : ℝ => 2 / Real.sqrt (2*ν+1+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul hs.inv_tendsto_atTop
  apply hu.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ν hν
  simp [moU, show (2 : ℝ) ≤ 2*ν+1 by linarith]

set_option maxHeartbeats 800000 in
lemma moODEBound {a : ℝ} {r p d : ℝ → ℝ} (ha : 0 ≤ a)
    (hr0 : r 0 = 0) (hp0 : 0 < p 0) (hcp : ContinuousAt p 0)
    (hr : ∀ x, HasDerivAt r (p x) x)
    (hrpos : ∀ x, 0 < x → 0 < r x)
    (hsmall : ∀ x, 0 < x → r x < x/(a+1))
    (he : ∀ x, 0 < x → p x = 1 - a * (r x / x) - (r x)^2)
    (hd : ∀ x, d x = a*r x/x^2 - (a/x+2*r x)*p x)
    (hp : ∀ x, 0 < x → HasDerivAt p (d x) x)
    (hdd : ∀ x, 0 < x → HasDerivAt d (2*(a/x^2-p x)*p x - 2*a*r x/x^3 - (a/x+2*r x)*d x) x) :
    ∀ x, 0 < x → -d x / p x ≤ moU a := by
  have hrlt : ∀ x, 0 < x → r x < 1 := by
    intro x hx
    let f := fun y : ℝ => Real.exp (2*y) * (1-r y)
    have hdf (y : ℝ) : HasDerivAt f
        (Real.exp (2*y)*2*(1-r y) + Real.exp (2*y)*(0-p y)) y := by
      convert (((hasDerivAt_id y).const_mul 2).exp.mul ((hasDerivAt_const y (1:ℝ)).sub (hr y))) using 1 <;> try rfl
      simp
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) x)
      (fun y _ => (hdf y).continuousAt.continuousWithinAt)
      (fun y _ => (hdf y).differentiableAt.differentiableWithinAt) (by
        intro y hy
        rw [interior_Icc] at hy
        rw [(hdf y).deriv, he y hy.1]
        have h₁ : 0 ≤ a * (r y / y) := mul_nonneg ha (div_nonneg (hrpos y hy.1).le hy.1.le)
        calc
          0 ≤ Real.exp (2*y) * ((1-r y)^2 + a*(r y/y)) :=
            mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) h₁)
          _ = _ := by ring)
    have h := hm (show 0 ∈ Icc 0 x from ⟨le_rfl,hx.le⟩) (show x ∈ Icc 0 x from ⟨hx.le,le_rfl⟩) hx.le
    have hf0 : f 0 = 1 := by simp [f, hr0]
    rw [hf0] at h
    have h' : 0 < Real.exp (2*x) * (1-r x) := lt_of_lt_of_le zero_lt_one h
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h')
  have hpp : ∀ x, 0 < x → 0 < p x := by
    intro x hx
    rcases ha.eq_or_lt with ha0 | hap
    · rw [he x hx, ← ha0, zero_mul, sub_zero]
      nlinarith [mul_pos (sub_pos.mpr (hrlt x hx)) (show 0 < 1+r x by linarith [hrpos x hx])]
    · refine moBarrier (f := p) hx.le (fun y hy => hp y hy.1) hcp hp0 ?_
      intro y hy hz
      rw [hd, hz, mul_zero, sub_zero]
      exact div_pos (mul_pos hap (hrpos y hy.1)) (sq_pos_of_pos hy.1)
  have hq : ∀ x, 0 < x → 0 ≤ r x - x*p x := by
    intro x hx
    let q := fun y => r y - y*p y
    have hqc : ContinuousAt q 0 := (hr 0).continuousAt.sub (continuousAt_id.mul hcp)
    have hqd (y : ℝ) (hy : 0 < y) : HasDerivAt q (-y*d y) y := by
      convert (hr y).sub ((hasDerivAt_id y).mul (hp y hy)) using 1 <;> try rfl
      dsimp
      ring
    refine moWeakBarrier (f := q) hx.le (fun y hy => hqd y hy.1) hqc (by simp [q,hr0]) ?_
    intro y hy hz
    have hy0 := hy.1
    have hit : -y*d y = 2*y*r y*p y - (a/y)*(r y-y*p y) := by
      rw [hd]
      field_simp [hy0.ne'] <;> ring
    rw [hit]
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (div_nonneg ha hy0.le) hz.le)
      (mul_pos (mul_pos (mul_pos (by norm_num) hy0) (hrpos y hy0)) (hpp y hy0)))
  have hdlo (x : ℝ) (hx : 0 < x) : -d x / p x ≤ 2*r x := by
    apply (div_le_iff₀ (hpp x hx)).2
    have h : d x + (2*r x)*p x = (a/x^2)*(r x - x*p x) := by
      rw [hd]
      field_simp [hx.ne'] <;> ring
    linarith [mul_nonneg (div_nonneg ha (sq_nonneg x)) (hq x hx)]
  intro x hx
  by_cases hA : 2 ≤ a
  · rw [moU, if_pos hA]
    let S := Real.sqrt (a+1)
    let H := 2/S
    change -d x / p x ≤ H
    have hS : 0 < S := Real.sqrt_pos.2 (by linarith)
    have hH : 0 < H := div_pos (by norm_num) hS
    have hS2 : S^2 = a+1 := Real.sq_sqrt (by linarith)
    have hHS : H*S = 2 := div_mul_cancel₀ _ hS.ne'
    have hnear (y : ℝ) (hy : 0 < y) (hyS : y ≤ S) : -d y / p y < H := by
      have hs : y/(a+1) ≤ 1/S := by
        rw [← hS2]
        calc
          y / S^2 ≤ S / S^2 := div_le_div_of_nonneg_right hyS (sq_nonneg _)
          _ = 1/S := by field_simp [hS.ne']
      have h₁ := hsmall y hy
      have h₂ := hdlo y hy
      change -d y / p y < 2/S
      rw [show (2:ℝ)/S = 2*(1/S) by ring]
      linarith
    by_cases hxS : x ≤ S
    · exact (hnear x hx hxS).le
    have hm : ∀ y, 0 < y → p y < a/y^2 := by
      intro y hy
      let f := fun z => a-z^2*p z
      have hdf (z : ℝ) (hz : 0 < z) : HasDerivAt f
          (-a*r z+(a-2)*z*p z+2*r z*(z^2*p z)) z := by
        have hh := (hasDerivAt_const z a).sub (((hasDerivAt_id z).pow 2).mul (hp z hz))
        convert hh using 1 <;> try rfl
        dsimp
        rw [hd]
        field_simp [hz.ne'] <;> ring
      have hf := moBarrier (f := f) hy.le (fun z hz => hdf z hz.1)
        (continuousAt_const.sub ((continuousAt_id.pow 2).mul hcp))
        (show 0 < f 0 by simpa [f] using (show 0 < a by linarith)) (by
          intro z hz hzero
          have hh : z^2*p z = a := by dsimp [f] at hzero; linarith
          rw [hh]
          have hz0 : 0 < z := hz.1
          nlinarith [mul_pos (show 0 < a by linarith) (hrpos z hz0),
            mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg hz0.le (hpp z hz0).le)])
      apply (lt_div_iff₀ (sq_pos_of_pos hy)).2
      dsimp [f] at hf
      linarith [mul_comm (p y) (y^2)]
    let g := fun y => d y + H*p y
    let D := fun y => 2*(a/y^2-p y)*p y - 2*a*r y/y^3 - (a/y+2*r y)*d y + H*d y
    have hg (y : ℝ) (hy : 0 < y) : HasDerivAt g (D y) y :=
      (hdd y hy).add ((hp y hy).const_mul H)
    have hinit : 0 < g S := by
      have hh := (div_lt_iff₀ (hpp S hS)).mp (hnear S hS le_rfl)
      dsimp [g]
      linarith
    have hh := moBarrier (f := g) (le_of_lt (lt_of_not_ge hxS))
      (fun y hy => hg y (hS.trans hy.1)) (hg S hS).continuousAt hinit (by
        intro y hy hz
        have hy0 : 0 < y := hS.trans hy.1
        have hdp : d y = -H*p y := by dsimp [g] at hz; linarith
        have hlin : (a/y+2*r y-H)*p y = a*r y/y^2 := by linarith [hd y]
        have h2 : 2/y ≤ H := (div_le_iff₀ hy0).2 (by
          rw [← hHS]; exact mul_le_mul_of_nonneg_left hy.1.le hH.le)
        have hD : D y = 2*(a/y^2-p y)*p y + (H-2/y)*(a*r y/y^2) := by
          dsimp [D]
          rw [hdp]
          calc
            _ = 2*(a/y^2-p y)*p y - 2*a*r y/y^3 + H*((a/y+2*r y-H)*p y) := by ring
            _ = _ := by rw [hlin]; field_simp [hy0.ne'] <;> ring
        rw [hD]
        exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hm y hy0))) (hpp y hy0))
          (mul_nonneg (sub_nonneg.mpr h2) (div_nonneg (mul_nonneg ha (hrpos y hy0).le) (sq_nonneg y))))
    apply (div_le_iff₀ (hpp x hx)).2
    dsimp [g] at hh
    linarith
  · rw [moU, if_neg hA]
    linarith [hdlo x hx, hrlt x hx]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_473027.main := by
  refine ⟨fun ν => OMA.moU (2*ν+1), ?_, OMA.moLimit⟩
  intro ν hν x hx
  rw [OMA.moCurvature ν x hx]
  obtain ⟨hr0,hp0,hcp,hr,hrpos,hsmall,he⟩ := OMA.moRatioData ν (by linarith)
  let r := OMA.besselRatio ν
  let p := deriv r
  let a := 2*ν+1
  let d := fun y : ℝ => a*r y/y^2 - (a/y+2*r y)*p y
  have hp (y : ℝ) (hy : 0 < y) : HasDerivAt p (d y) y :=
    OMA.moDifferential (fun z _ => hr z) he y hy
  have hdd := OMA.moSecondDifferential (fun z _ => hr z) hp (a := a) (fun _ => rfl)
  have h := OMA.moODEBound (show 0 ≤ a by dsimp [a]; linarith) hr0 hp0 hcp hr hrpos hsmall he (fun _ => rfl) hp hdd x hx
  change -deriv p x / p x ≤ OMA.moU a
  rw [(hp x hx).deriv]
  exact h
