import OMAStatements.S_mo_412633

open OMA.S_mo_412633
open Filter Topology

section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [TopologicalSpace K] [OrderTopology K]

private lemma mo412633_diverge (P : K → ℚ → K)
    (hP : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    {q : ℚ} (hq : 0 < q) (c : K) :
    ∀ᶠ x in atTop, c < P x q := by
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  have hnat : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hn.le
  have hpos : 0 < q.num.toNat := by omega
  let d : K := max c 1
  have hd : 1 ≤ d := le_max_right _ _
  have hcd : c ≤ d := le_max_left _ _
  filter_upwards [eventually_gt_atTop (d ^ q.den + 1)] with x hx
  have hd0 : 0 ≤ d := by linarith
  have hx1 : 1 < x := by linarith [pow_nonneg hd0 q.den]
  have hx0 : 0 < x := by linarith
  have heq : P x q ^ q.den = x ^ q.num.toNat := by
    rw [← zpow_natCast x, hnat]
    exact (hP x hx0 q).2
  have hxp : x ≤ x ^ q.num.toNat := by
    calc
      x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ q.num.toNat := pow_le_pow_right₀ hx1.le hpos
  apply lt_of_le_of_lt hcd
  by_contra! h
  have hh := pow_le_pow_left₀ (hP x hx0 q).1.le h q.den
  rw [heq] at hh
  linarith

private lemma mo412633_zero (P : K → ℚ → K)
    (hP : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    {x : K} (hx : 0 < x) : P x 0 = 1 := by
  simpa using (hP x hx 0).2

private lemma mo412633_cancel (P : K → ℚ → K)
    (hP : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    (hA : ∀ x > 0, ∀ q r, P x (q+r) = P x q * P x r)
    {x : K} (hx : 0 < x) (q : ℚ) : P x q * P x (-q) = 1 := by
  rw [← hA x hx, add_neg_cancel, mo412633_zero P hP hx]

private lemma mo412633_small (P : K → ℚ → K)
    (hP : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
    (hA : ∀ x > 0, ∀ q r, P x (q+r) = P x q * P x r)
    {q : ℚ} (hq : 0 < q) {f : K → K} {M : K}
    (hM : ∀ᶠ x in atTop, |f x| ≤ M) :
    Tendsto (fun x => f x * P x (-q)) atTop (𝓝 0) := by
  have small : ∀ ε : K, 0 < ε → ∀ᶠ x in atTop, |f x * P x (-q)| < ε := by
    intro ε hε
    filter_upwards [hM, mo412633_diverge P hP hq (M / ε),
      eventually_gt_atTop (0 : K)] with x hx hlarge hx0
    rw [div_lt_iff₀ hε] at hlarge
    have hp := (hP x hx0 (-q)).1
    rw [abs_mul, abs_of_pos hp]
    calc
      |f x| * P x (-q) ≤ M * P x (-q) := mul_le_mul_of_nonneg_right hx hp.le
      _ < (P x q * ε) * P x (-q) := mul_lt_mul_of_pos_right (by simpa [mul_comm] using hlarge) hp
      _ = ε := by rw [mul_right_comm, mo412633_cancel P hP hA hx0 q, one_mul]
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [small (-a) (neg_pos.mpr ha)] with x hx
    simpa only [neg_neg] using (abs_lt.mp hx).1
  · intro a ha
    filter_upwards [small a ha] with x hx
    exact (abs_lt.mp hx).2

private lemma mo412633_bound {f : K → K} {b : K}
    (h : Tendsto f atTop (𝓝 b)) : ∃ M : K, ∀ᶠ x in atTop, |f x| ≤ M := by
  refine ⟨|b| + 1, ?_⟩
  have hl : -(|b| + 1) < b := by linarith [neg_abs_le b]
  have hu : b < |b| + 1 := by linarith [le_abs_self b]
  filter_upwards [(tendsto_order.1 h).1 _ hl, (tendsto_order.1 h).2 _ hu] with x hx hy
  exact abs_le.mpr ⟨hx.le, hy.le⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_412633.main := by
  intro K _ _ _ _ _ _ P hP hA D hD hL ψ hψ hbounded
  classical
  by_cases hzero : ∀ᶠ x in atTop, ψ x = 0
  · refine ⟨0, ?_, 1, by norm_num, ?_⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [hzero] with x hx
      exact hx.symm
    · filter_upwards [hzero, eventually_gt_atTop (0 : K)] with x hx hx0
      simpa [hx] using (hP x hx0 (-(1 : ℚ))).1
  obtain ⟨s, b, hb, hlim⟩ := hL ψ hψ hzero
  obtain ⟨M, hM⟩ := hbounded
  have hs : 0 ≤ s := by
    by_contra! hs
    have hz := mo412633_small P hP hA (neg_pos.mpr hs) hM
    rw [neg_neg] at hz
    exact hb (tendsto_nhds_unique hlim hz)
  have he : ∀ᶠ x : K in atTop, P x 0 = 1 := by
    filter_upwards [eventually_gt_atTop (0 : K)] with x hx
    exact mo412633_zero P hP hx
  have ha : ∃ a : K, Tendsto ψ atTop (𝓝 a) := by
    rcases hs.eq_or_lt with hs | hs
    · refine ⟨b, hlim.congr' ?_⟩
      filter_upwards [he] with x hx
      simp [← hs, hx]
    · obtain ⟨C, hC⟩ := mo412633_bound hlim
      refine ⟨0, (mo412633_small P hP hA hs hC).congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0 : K)] with x hx
      change ψ x * P x s * P x (-s) = ψ x
      rw [mul_assoc, mo412633_cancel P hP hA hx s, mul_one]
  obtain ⟨a, ha⟩ := ha
  refine ⟨a, ha, ?_⟩
  by_cases hz : ∀ᶠ x in atTop, ψ x - a = 0
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [hz, eventually_gt_atTop (0 : K)] with x hx hx0
    simpa [hx] using (hP x hx0 (-(1 : ℚ))).1
  obtain ⟨t, c, hc, hlim'⟩ := hL (fun x => ψ x - a) (hD ψ hψ a) hz
  have hsub : Tendsto (fun x => ψ x - a) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : K => a) atTop (𝓝 a) := tendsto_const_nhds
    simpa using ha.sub hconst
  have ht : 0 < t := by
    by_contra! ht
    rcases ht.eq_or_lt with ht | ht
    · have hlim0 : Tendsto (fun x => (ψ x - a) * P x t) atTop (𝓝 0) := by
        apply hsub.congr'
        filter_upwards [he] with x hx
        simp [ht, hx]
      exact hc (tendsto_nhds_unique hlim' hlim0)
    · obtain ⟨C, hC⟩ := mo412633_bound hsub
      have hlim0 := mo412633_small P hP hA (neg_pos.mpr ht) hC
      rw [neg_neg] at hlim0
      exact hc (tendsto_nhds_unique hlim' hlim0)
  refine ⟨t / 2, by positivity, ?_⟩
  obtain ⟨C, hC⟩ := mo412633_bound hlim'
  have ht' : 0 < t / 2 := by positivity
  filter_upwards [hC, mo412633_diverge P hP ht' C,
    eventually_gt_atTop (0 : K)] with x hx hlarge hx0
  have hp := (hP x hx0 t).1
  have heq : P x t * P x (-(t / 2)) = P x (t / 2) := by
    rw [← hA x hx0]
    congr 1
    ring
  apply (mul_lt_mul_iff_right₀ hp).mp
  calc
    P x t * |ψ x - a| = |(ψ x - a) * P x t| := by rw [abs_mul, abs_of_pos hp, mul_comm]
    _ ≤ C := hx
    _ < P x (t / 2) := hlarge
    _ = P x t * P x (-(t / 2)) := heq.symm
