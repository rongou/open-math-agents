import OMAStatements.S_mo_433173

-- Crux: for every real normed space D, every bounded real linear map T :
-- D → ℓ²(ℕ, ℓ⁴(ℕ, ℂ)), and every real c > 0 with c * ‖x‖ ≤ ‖T x‖
-- for all x in D, there is no array (uᵢⱼ)ᵢ,ⱼ∈ℕ in D satisfying both:
-- for every i ∈ ℕ, finite s ⊆ ℕ and a : ℕ → ℝ,
-- ‖∑ j ∈ s, a j • uᵢⱼ‖² = ∑ j ∈ s, (a j)²;
-- for every n ∈ ℕ and sequence (sᵢ)ᵢ∈ℕ of nonempty finite subsets of ℕ,
-- ‖∑ i < n, |sᵢ|⁻¹ᐟ² • ∑ j ∈ sᵢ, uᵢⱼ‖⁴ ≤ 4 * n.

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators InnerProductSpace

namespace OMA.MO433173

open OMA.S_mo_433173

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev X4 := lp (fun _ : ℕ => ℂ) 4
private abbrev Target := lp (fun _ : ℕ => X4) 2
private abbrev μ := volume.restrict (Icc (0 : ℝ) 1)

private theorem lp_power {ι E : Type*} [NormedAddCommGroup E] (p : ℕ) (hp : p ≠ 0)
    (x : lp (fun _ : ι => E) (p : ℝ≥0∞)) :
    ‖x‖ ^ p = ∑' i, ‖x i‖ ^ p := by
  have h : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  simpa [Real.rpow_natCast] using lp.norm_rpow_eq_tsum (by simpa using h) x

private theorem lp_summable_power {ι E : Type*} [NormedAddCommGroup E] (p : ℕ)
    (hp : p ≠ 0) (x : lp (fun _ : ι => E) (p : ℝ≥0∞)) :
    Summable (fun i => ‖x i‖ ^ p) := by
  have h : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  simpa [Real.rpow_natCast] using
    (memℓp_gen_iff (by simpa using h)).1 x.property

private theorem clarkson_scalar (z w : ℂ) :
    ‖z + w‖ ^ 4 + ‖z - w‖ ^ 4 ≤ 8 * (‖z‖ ^ 4 + ‖w‖ ^ 4) := by
  have hp := parallelogram_law_with_norm ℂ z w
  nlinarith [sq_nonneg (‖z‖ ^ 2 - ‖w‖ ^ 2),
    mul_nonneg (sq_nonneg ‖z + w‖) (sq_nonneg ‖z - w‖),
    congrArg (fun t : ℝ => t ^ 2) hp]

private theorem clarkson_x4 (x y : X4) :
    ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
  have h (z : X4) := lp_summable_power 4 (by decide) z
  simp only [lp_power 4 (by decide : (4 : ℕ) ≠ 0)]
  rw [← (h (x + y)).tsum_add (h (x - y)), ← (h x).tsum_add (h y),
    ← ((h x).add (h y)).tsum_mul_left]
  exact Summable.tsum_le_tsum (fun i => by simpa using clarkson_scalar (x i) (y i))
    ((h (x + y)).add (h (x - y))) (((h x).add (h y)).mul_left 8)

private theorem transfer_clarkson {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : IsFinitelyRepresentable Y X4) (x y : Y) :
    ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
  let F : Submodule ℝ Y := Submodule.span ℝ {x, y}
  have hF : FiniteDimensional ℝ F :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite {x, y})
  let u : F := ⟨x, Submodule.subset_span (by simp)⟩
  let v : F := ⟨y, Submodule.subset_span (by simp)⟩
  have hb (η : ℝ) (hη : 0 < η) :
      ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤ 8 * (((1 + η) * ‖x‖) ^ 4 + ((1 + η) * ‖y‖) ^ 4) := by
    obtain ⟨T, hT⟩ := h F hF η hη
    have h₁ := pow_le_pow_left₀ (norm_nonneg (u + v)) (hT (u + v)).1 4
    have h₂ := pow_le_pow_left₀ (norm_nonneg (u - v)) (hT (u - v)).1 4
    have h₃ := pow_le_pow_left₀ (norm_nonneg (T u)) (hT u).2 4
    have h₄ := pow_le_pow_left₀ (norm_nonneg (T v)) (hT v).2 4
    rw [map_add] at h₁
    rw [map_sub] at h₂
    exact (add_le_add h₁ h₂).trans ((clarkson_x4 (T u) (T v)).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by norm_num)))
  have ht : Tendsto (fun η : ℝ => 8 * (((1 + η) * ‖x‖) ^ 4 + ((1 + η) * ‖y‖) ^ 4))
      (𝓝[>] 0) (𝓝 (8 * (‖x‖ ^ 4 + ‖y‖ ^ 4))) := by
    have hc : Continuous fun η : ℝ =>
        8 * (((1 + η) * ‖x‖) ^ 4 + ((1 + η) * ‖y‖) ^ 4) := by fun_prop
    simpa [ContinuousWithinAt] using
      (hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with η hη
  exact hb η hη

private theorem approx_pair {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : StrongDual ℝ (StrongDual ℝ Y)) (hφ : ‖φ‖ ≤ 1)
    (f g : StrongDual ℝ Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Y, ‖y‖ ≤ 1 ∧ |f y - φ f| < ε ∧ |g y - φ g| < ε := by
  let P := f.prod g
  let s := P '' Metric.closedBall 0 1
  have hc : (φ f, φ g) ∈ closure s := by
    by_contra hn
    have hconv : Convex ℝ s := (convex_closedBall (0 : Y) 1).linear_image P.toLinearMap
    obtain ⟨l, u, hlu, hul⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure hn
    let k : StrongDual ℝ Y := l.comp P
    have hk : φ k = l (φ f, φ g) := by
      have he : k = (l (1, 0)) • f + (l (0, 1)) • g := by
        ext y
        change l (f y, g y) = l (1, 0) * f y + l (0, 1) * g y
        have he' : (f y, g y) = f y • ((1, 0) : ℝ × ℝ) + g y • ((0, 1) : ℝ × ℝ) := by simp
        conv_lhs => rw [he', map_add, map_smul, map_smul]
        simp [mul_comm]
      rw [he, map_add, map_smul, map_smul]
      have he' : (φ f, φ g) =
          φ f • ((1, 0) : ℝ × ℝ) + φ g • ((0, 1) : ℝ × ℝ) := by simp
      conv_rhs => rw [he', map_add, map_smul, map_smul]
      simp [mul_comm]
    have hu : ‖k‖ ≤ u := by
      have hu0 : 0 < u := by
        apply lt_of_eq_of_lt (map_zero l).symm
        apply hlu 0 (subset_closure _)
        exact ⟨0, by simp, map_zero P⟩
      apply k.opNorm_le_bound hu0.le
      intro y
      by_cases hy : y = 0
      · simp [hy]
      have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hs (v : Y) (hv : ‖v‖ ≤ 1) : k v < u :=
        hlu _ (subset_closure ⟨v, by simpa [Metric.mem_closedBall, dist_zero_right] using hv, rfl⟩)
      have hs₁ := hs (‖y‖⁻¹ • y) (by simp [norm_smul, abs_of_pos hy0, hy0.ne'])
      have hs₂ := hs (‖y‖⁻¹ • -y) (by simp [norm_smul, abs_of_pos hy0, hy0.ne'])
      rw [map_smul, smul_eq_mul] at hs₁
      rw [map_smul, map_neg, smul_eq_mul] at hs₂
      rw [← div_eq_inv_mul, div_lt_iff₀ hy0] at hs₁ hs₂
      simpa [Real.norm_eq_abs, abs_le] using
        (show - (u * ‖y‖) ≤ k y ∧ k y ≤ u * ‖y‖ by constructor <;> linarith)
    have hb := (φ.le_opNorm k).trans (mul_le_of_le_one_left (norm_nonneg k) hφ)
    rw [Real.norm_eq_abs, hk] at hb
    exact (not_lt_of_ge ((le_abs_self _).trans (hb.trans hu))) hul
  obtain ⟨_, ⟨y, hy, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hc ε hε
  rw [Prod.dist_eq, max_lt_iff] at hd
  exact ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hy,
    by simpa [P, Real.dist_eq, abs_sub_comm] using hd.1,
    by simpa [P, Real.dist_eq, abs_sub_comm] using hd.2⟩

private theorem opnorm_le_of_ball {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : StrongDual ℝ Y) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y : Y, ‖y‖ ≤ 1 → f y ≤ r) : ‖f‖ ≤ r := by
  apply f.opNorm_le_bound hr
  intro y
  by_cases hy : y = 0
  · simp [hy]
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h₁ := h (‖y‖⁻¹ • y) (by simp [norm_smul, abs_of_pos hy0, hy0.ne'])
  have h₂ := h (‖y‖⁻¹ • -y) (by simp [norm_smul, abs_of_pos hy0, hy0.ne'])
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hy0] at h₁
  rw [map_smul, map_neg, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hy0] at h₂
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h₁⟩

private theorem reflexive_clarkson {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y]
    (h : ∀ x y : Y, ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4)) :
    IsReflexiveSpace Y := by
  have unit (φ : StrongDual ℝ (StrongDual ℝ Y)) (hφ : ‖φ‖ = 1) :
      ∃ y, NormedSpace.inclusionInDoubleDual ℝ Y y = φ := by
    let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
    have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hδle (n : ℕ) : δ n ≤ 1 / 2 := by
      dsimp [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hn : (0 : ℝ) ≤ n := by positivity
      linarith
    have hδ : Tendsto δ atTop (𝓝 0) := by
      simpa [δ, one_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2
          tendsto_natCast_atTop_atTop))
    have hf (n : ℕ) : ∃ f : StrongDual ℝ Y, ‖f‖ ≤ 1 ∧ 1 - δ n < φ f := by
      by_contra! hn
      have hb := opnorm_le_of_ball φ (r := 1 - δ n) (by linarith [hδle n]) hn
      linarith [hδpos n]
    choose f hfn hfφ using hf
    choose x hxn hxf _ using fun n => approx_pair φ hφ.le (f n) (f n) (hδpos n)
    have near (n : ℕ) (y z : Y) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
        (hyf : 1 - 2 * δ n < f n y) (hzf : 1 - 2 * δ n < f n z) :
        ‖y - z‖ ^ 4 ≤ 128 * δ n := by
      have hs := ((le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using (f n).le_opNorm (y + z)))
      have hs' := hs.trans (mul_le_of_le_one_left (norm_nonneg _) (hfn n))
      have h0 : 0 ≤ 2 - 4 * δ n := by linarith [hδle n]
      have hpow := pow_le_pow_left₀ h0 (show 2 - 4 * δ n ≤ ‖y + z‖ by linarith) 4
      have hb := h y z
      have hpy := pow_le_pow_left₀ (norm_nonneg y) hy 4
      have hpz := pow_le_pow_left₀ (norm_nonneg z) hz 4
      have hbern : 16 - 128 * δ n ≤ (2 - 4 * δ n) ^ 4 := by
        nlinarith [mul_nonneg (sq_nonneg (δ n)) (sq_nonneg (δ n - 1))]
      norm_num at hpy hpz
      linarith
    have hxnear (n : ℕ) : 1 - 2 * δ n < f n (x n) := by
      have := (abs_lt.mp (hxf n)).1
      linarith [hfφ n]
    have small {ε : ℝ} (hε : 0 < ε) :
        ∀ᶠ n in atTop, 128 * δ n < ε ^ 4 := by
      exact (tendsto_order.mp (by simpa using (tendsto_const_nhds (x := (128 : ℝ))).mul hδ :
        Tendsto (fun n => 128 * δ n) atTop (𝓝 0))).2 _ (pow_pos hε _)
    have close {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 128 * δ n < ε ^ 4)
        (y : Y) (hy : ‖y‖ ≤ 1) (hyf : 1 - 2 * δ n < f n y) :
        dist (x n) y < ε := by
      rw [dist_eq_norm]
      by_contra! hh
      exact (not_le_of_gt ((near n _ _ (hxn n) hy (hxnear n) hyf).trans_lt hn))
        (pow_le_pow_left₀ hε.le hh 4)
    have hC : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (small (by linarith : 0 < ε / 2))
      refine ⟨N, ?_⟩
      intro m hm n hn
      obtain ⟨y, hy, hym, hyn⟩ := approx_pair φ hφ.le (f m) (f n) (lt_min (hδpos m) (hδpos n))
      have hm' : 1 - 2 * δ m < f m y := by
        have := (abs_lt.mp (hym.trans_le (min_le_left _ _))).1
        linarith [hfφ m]
      have hn' : 1 - 2 * δ n < f n y := by
        have := (abs_lt.mp (hyn.trans_le (min_le_right _ _))).1
        linarith [hfφ n]
      have hm'' := close (by linarith : 0 < ε / 2) m (hN m hm) y hy hm'
      have hn'' := close (by linarith : 0 < ε / 2) n (hN n hn) y hy hn'
      have ht := dist_triangle (x m) y (x n)
      rw [dist_comm y] at ht
      linarith
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨z, ?_⟩
    ext g
    change g z = φ g
    choose y hyn hyf hyg using fun n => approx_pair φ hφ.le (f n) g (hδpos n)
    have hyz : Tendsto y atTop (𝓝 z) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [small (by linarith : 0 < ε / 2),
        Metric.tendsto_nhds.mp hz (ε / 2) (by linarith)] with n hn hnz
      have hf' : 1 - 2 * δ n < f n (y n) := by
        have := (abs_lt.mp (hyf n)).1
        linarith [hfφ n]
      have hxy := close (by linarith : 0 < ε / 2) n hn (y n) (hyn n) hf'
      have ht := dist_triangle (y n) (x n) z
      rw [dist_comm (y n) (x n)] at ht
      linarith
    have hgy : Tendsto (fun n => g (y n)) atTop (𝓝 (φ g)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(tendsto_order.mp hδ).2 ε hε] with n hn
      exact (by simpa [Real.dist_eq] using (hyg n).trans hn)
    exact tendsto_nhds_unique (g.continuous.continuousAt.tendsto.comp hyz) hgy
  change Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)
  intro φ
  change StrongDual ℝ (StrongDual ℝ Y) at φ
  by_cases hφ : φ = 0
  · exact ⟨0, by simp [hφ]⟩
  have hp : 0 < ‖φ‖ := by
    refine lt_of_le_of_ne φ.opNorm_nonneg (fun hn => hφ ?_)
    ext g
    have hb := φ.le_opNorm g
    rw [← hn, zero_mul] at hb
    simpa using norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  let ψ : StrongDual ℝ (StrongDual ℝ Y) := ‖φ‖⁻¹ • φ
  have hψ : ‖ψ‖ = 1 := by
    apply le_antisymm
    · have hb := ContinuousLinearMap.opNorm_smul_le ‖φ‖⁻¹ φ
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'] at hb
      exact hb
    · have hr : ‖φ‖ • ψ = φ := by
        dsimp [ψ]
        rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
      have hb := ContinuousLinearMap.opNorm_smul_le ‖φ‖ ψ
      rw [hr, Real.norm_of_nonneg hp.le] at hb
      exact (le_mul_iff_one_le_right hp).mp hb
  obtain ⟨y, hy⟩ := unit ψ hψ
  refine ⟨‖φ‖ • y, ?_⟩
  rw [map_smul, hy]
  dsimp [ψ]
  rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private theorem super_x4 : IsSuperreflexive X4 := by
  intro Y _ _ _ h
  exact reflexive_clarkson (transfer_clarkson h)

section Cuts

variable {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    [Fact (1 ≤ (p : ℝ≥0∞))]

private def cut (s : Set ℕ) (x : (lp (fun _ : ℕ => E) (p : ℝ≥0∞))) : (lp (fun _ : ℕ => E) (p : ℝ≥0∞)) := by
  classical
  refine ⟨s.indicator x, ?_⟩
  apply memℓp_gen
  have hx : Summable (fun i : ℕ => ‖x i‖ ^ (p : ℝ≥0∞).toReal) := by
    have hpos : 0 < (p : ℝ≥0∞).toReal := by
      have hp : 1 ≤ (p : ℝ≥0∞) := Fact.out
      have hn : p ≠ 0 := by intro h; simp [h] at hp
      simp [Nat.pos_of_ne_zero hn]
    exact (memℓp_gen_iff hpos).mp x.property
  exact hx.of_nonneg_of_le (fun i => by positivity) (fun i => by
    by_cases hi : i ∈ s
    · simp [Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem hi]
      simp only [norm_zero]
      exact Real.rpow_le_rpow (by positivity) (norm_nonneg _) ENNReal.toReal_nonneg)

private theorem cut_apply (s : Set ℕ) (x : (lp (fun _ : ℕ => E) (p : ℝ≥0∞))) (i : ℕ) :
    cut s x i = s.indicator x i := by classical rfl

private theorem cut_norm_le (s : Set ℕ) (x : (lp (fun _ : ℕ => E) (p : ℝ≥0∞))) : ‖cut s x‖ ≤ ‖x‖ := by
  classical
  apply lp.norm_le_of_forall_sum_le (C := ‖x‖)
  · have hp : 1 ≤ (p : ℝ≥0∞) := Fact.out
    have hn : p ≠ 0 := by intro h; simp [h] at hp
    simp [Nat.pos_of_ne_zero hn]
  · exact norm_nonneg _
  · intro t
    have hp : p ≠ 0 := by
      have hh : 1 ≤ (p : ℝ≥0∞) := Fact.out
      intro h
      simp [h] at hh
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, lp_power p hp]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      ((lp_summable_power p hp x).sum_le_tsum t (fun _ _ => by positivity))
    rw [cut_apply]
    by_cases hi : i ∈ s <;> simp [Set.indicator, hi, zero_pow hp]

private theorem cut_tail (hp : p ≠ 0) (x : (lp (fun _ : ℕ => E) (p : ℝ≥0∞))) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ l ≥ k, ‖cut (Ici l) x‖ < ε := by
  have hs (l : ℕ) : ‖cut (Ici l) x‖ ^ p = ∑' j, ‖x (j + l)‖ ^ p := by
    rw [lp_power p hp, ← (lp_summable_power p hp (cut (Ici l) x)).sum_add_tsum_nat_add l]
    simp only [cut_apply]
    have h0 : ∑ j ∈ Finset.range l, ‖(Ici l).indicator (⇑x) j‖ ^ p = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : ¬ l ≤ j := by simpa using (Finset.mem_range.mp hj).not_ge
      simp [Set.indicator, hj', zero_pow hp]
    rw [h0, zero_add]
    simp [Set.indicator]
  have ht := tendsto_sum_nat_add (fun i => ‖x i‖ ^ p)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 _ (pow_pos hε p))
  refine ⟨max N k, le_max_right _ _, ?_⟩
  by_contra! hh
  have hb := pow_le_pow_left₀ hε.le hh p
  rw [hs] at hb
  exact (hN _ (le_max_left _ _)).not_ge hb

private theorem cut_head_small (hp : p ≠ 0) (u : ℕ → (lp (fun _ : ℕ => E) (p : ℝ≥0∞)))
    (hu : ∀ i, Tendsto (fun j => ‖u j i‖) atTop (𝓝 0)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ‖cut (Iio k) (u j)‖ < ε := by
  have heq (j : ℕ) :
      ‖cut (Iio k) (u j)‖ ^ p = ∑ i ∈ Finset.range k, ‖u j i‖ ^ p := by
    rw [lp_power p hp]
    rw [← (lp_summable_power p hp (cut (Iio k) (u j))).sum_add_tsum_nat_add k]
    simp [cut_apply, Set.indicator, zero_pow hp]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  have ht : Tendsto (fun j => ∑ i ∈ Finset.range k, ‖u j i‖ ^ p) atTop (𝓝 0) := by
    simpa [zero_pow hp] using tendsto_finset_sum (Finset.range k) (fun i _ => (hu i).pow p)
  filter_upwards [(tendsto_order.mp ht).2 _ (pow_pos hε p)] with j hj
  by_contra! h
  have := pow_le_pow_left₀ hε.le h p
  rw [heq] at this
  exact hj.not_ge this

private theorem cut_block_error (x : (lp (fun _ : ℕ => E) (p : ℝ≥0∞))) {k l : ℕ} (hkl : k ≤ l) :
    x - cut (Ico k l) x = cut (Iio k) x + cut (Ici l) x := by
  ext i
  simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, cut_apply, Set.indicator]
  by_cases h₁ : i < k
  · have h₂ := h₁.trans_le hkl
    simp [h₁, h₂, h₁.not_ge, h₂.not_ge]
  · by_cases h₂ : i < l
    · simp [h₁, h₂, Nat.le_of_not_gt h₁, h₂.not_ge]
    · simp [h₁, h₂, Nat.le_of_not_gt h₂]

private theorem block_select (hp : p ≠ 0) (u : ℕ → ℕ → (lp (fun _ : ℕ => E) (p : ℝ≥0∞)))
    {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ i k, ∀ᶠ j in atTop, ‖cut (Iio k) (u i j)‖ < ε / 2) :
    ∃ (j : ℕ → ℕ) (k : ℕ → ℕ), StrictMono j ∧ Monotone k ∧
      ∀ i, ‖u i (j i) - cut (Ico (k i) (k (i + 1))) (u i (j i))‖ ≤ ε := by
  have step (i k m : ℕ) :
      ∃ j ≥ m, ∃ l ≥ k, ‖u i j - cut (Ico k l) (u i j)‖ ≤ ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu i k)
    let j := max N m
    obtain ⟨l, hl, hlt⟩ := cut_tail hp (u i j) (show 0 < ε / 2 by positivity) k
    refine ⟨j, le_max_right _ _, l, hl, ?_⟩
    rw [cut_block_error _ hl]
    have hhead := hN j (le_max_left _ _)
    exact (norm_add_le _ _).trans (by linarith)
  choose a ha b hb herr using step
  let L : ℕ → ℕ × ℕ := Nat.rec (0, 0) (fun i v => (b i v.1 v.2, a i v.1 v.2 + 1))
  let k (i : ℕ) := (L i).1
  let j (i : ℕ) := a i (L i).1 (L i).2
  have hk (i : ℕ) : k i ≤ k (i + 1) := hb i (L i).1 (L i).2
  have hj (i : ℕ) : j i < j (i + 1) := by
    have hh := ha (i + 1) (L (i + 1)).1 (L (i + 1)).2
    change j i + 1 ≤ j (i + 1) at hh
    omega
  exact ⟨j, k, strictMono_nat_of_lt_succ hj, monotone_nat_of_le_succ hk,
    fun i => herr i (L i).1 (L i).2⟩

private theorem power_sum_blocks (hp : p ≠ 0) (v : ℕ → (lp (fun _ : ℕ => E) (p : ℝ≥0∞)))
    (k : ℕ → ℕ) (hk : Monotone k) (n : ℕ)
    :
    let w : ℕ → (lp (fun _ : ℕ => E) (p : ℝ≥0∞)) := fun i => cut (Ico (k i) (k (i + 1))) (v i)
    ‖∑ i ∈ Finset.range n, w i‖ ^ p = ∑ i ∈ Finset.range n, ‖w i‖ ^ p := by
  classical
  intro w
  induction n with
  | zero => simp [zero_pow hp]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    let a := ∑ i ∈ Finset.range n, w i
    have hs (j : ℕ) : a j = 0 ∨ w n j = 0 := by
      by_cases hj : j < k n
      · right
        simp [w, cut_apply, Set.indicator, hj.not_ge]
      · left
        rw [show a = ∑ i ∈ Finset.range n, w i by rfl, lp.coeFn_sum, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro i hi
        have hh := hk (show i + 1 ≤ n by simpa using Finset.mem_range.mp hi)
        have hnot : ¬ j < k (i + 1) := fun h => hj (h.trans_le hh)
        simp [w, cut_apply, Set.indicator, hnot]
    change ‖a + w n‖ ^ p = ‖a‖ ^ p + ‖w n‖ ^ p
    simp only [lp_power p hp]
    rw [← (lp_summable_power p hp a).tsum_add (lp_summable_power p hp (w n))]
    apply tsum_congr
    intro j
    rcases hs j with h | h <;> simp [h, zero_pow hp]

end Cuts

private theorem sum_error {E : Type*} [NormedAddCommGroup E] (x y : ℕ → E)
    (n : ℕ) (ε : ℝ) (h : ∀ i, ‖x i - y i‖ ≤ ε) :
    ‖(∑ i ∈ Finset.range n, x i) - ∑ i ∈ Finset.range n, y i‖ ≤ (n : ℝ) * ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖x i - y i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, ε := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem flat_summable (x : Target) :
    Summable (fun j : ℕ => ‖x (Nat.unpair j).1 (Nat.unpair j).2‖ ^ 4) ∧
    (∑' j : ℕ, ‖x (Nat.unpair j).1 (Nat.unpair j).2‖ ^ 4) ≤ ‖x‖ ^ 4 := by
  let f (j : ℕ × ℕ) := ‖x j.1 j.2‖ ^ 4
  have hrow (i : ℕ) : Summable (fun j => f (i, j)) :=
    lp_summable_power 4 (by decide) (x i)
  have heq (i : ℕ) : (∑' j, f (i, j)) = ‖x i‖ ^ 4 :=
    (lp_power 4 (by decide) (x i)).symm
  have h₂ := lp_summable_power 2 (by decide) x
  have hb (i : ℕ) : ‖x i‖ ^ 4 ≤ ‖x‖ ^ 2 * ‖x i‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (x i)) (lp.norm_apply_le_norm (by norm_num) x i) 2
    calc
      _ = ‖x i‖ ^ 2 * ‖x i‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have h₄ := (h₂.mul_left (‖x‖ ^ 2)).of_nonneg_of_le (fun i => by positivity) hb
  have hprod : Summable f := (summable_prod_of_nonneg (fun i => by positivity)).2
    ⟨hrow, by simpa only [heq] using h₄⟩
  constructor
  · exact hprod.comp_injective Nat.pairEquiv.symm.injective
  · change (∑' j, f (Nat.pairEquiv.symm j)) ≤ ‖x‖ ^ 4
    rw [Nat.pairEquiv.symm.tsum_eq, hprod.tsum_prod', show (∑' i, ∑' j, f (i, j)) =
      ∑' i, ‖x i‖ ^ 4 from tsum_congr heq]
    · calc
        _ ≤ ∑' i, ‖x‖ ^ 2 * ‖x i‖ ^ 2 :=
          Summable.tsum_le_tsum hb h₄ (h₂.mul_left _)
        _ = _ := by rw [h₂.tsum_mul_left, ← lp_power 2 (by decide) x]; ring
    · exact hrow

private def flat : Target →ₗ[ℝ] X4 where
  toFun x := ⟨fun j => x (Nat.unpair j).1 (Nat.unpair j).2, memℓp_gen (by
    norm_num [Real.rpow_natCast, (flat_summable x).1])⟩
  map_add' x y := by ext j; rfl
  map_smul' r x := by ext j; rfl

private theorem flat_le (x : Target) : ‖flat x‖ ≤ ‖x‖ := by
  have h := (flat_summable x).2
  rw [← show ‖flat x‖ ^ 4 = ∑' j : ℕ, ‖x (Nat.unpair j).1 (Nat.unpair j).2‖ ^ 4
    from lp_power 4 (by decide) (flat x)] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide)).mp h

private theorem row_le_flat (x : Target) (i : ℕ) : ‖x i‖ ≤ ‖flat x‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg (x i)) (norm_nonneg (flat x)) (by decide : (4 : ℕ) ≠ 0)]
  rw [lp_power 4 (by decide) (x i), lp_power 4 (by decide) (flat x)]
  have hs := (flat_summable x).1
  let f (j : ℕ) := ‖x (Nat.unpair j).1 (Nat.unpair j).2‖ ^ 4
  have he : Function.Injective (fun j => Nat.pair i j) := by
    intro j k hj
    have h := congrArg Nat.unpair hj
    simpa using h
  calc
    (∑' j : ℕ, ‖x i j‖ ^ 4) = ∑' j, f (Nat.pair i j) := by simp [f]
    _ ≤ ∑' j, f j := tsum_comp_le_tsum_of_inj hs (fun _ => by positivity) he
    _ = _ := rfl

private theorem normalize_row_small (u : ℕ → X4) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ‖u j‖ ≤ C) (hweak : ∀ i, Tendsto (fun j => ‖u j i‖) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ℕ, s.Nonempty ∧
      ‖(Real.sqrt (s.card : ℝ))⁻¹ • ∑ j ∈ s, u j‖ < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 4 / (δ / 2) ^ 4)
  have hn' : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    subst n
    have hnon : 0 ≤ C ^ 4 / (δ / 2) ^ 4 := by positivity
    exact hnon.not_gt (by simpa using hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  let ε := δ / (2 * (n + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨j, k, hj, hk, herr⟩ := block_select (p := 4) (by decide) (fun _ => u) hε
    (fun _ l => cut_head_small (by decide) u hweak l (by positivity))
  let w := fun i => cut (Ico (k i) (k (i + 1))) (u (j i))
  let s := (Finset.range n).image j
  have hcard : s.card = n := by simp [s, Finset.card_image_of_injective _ hj.injective]
  have hsn : s.Nonempty := Finset.card_pos.mp (hcard ▸ hn')
  have hs : ∑ a ∈ s, u a = ∑ i ∈ Finset.range n, u (j i) := by
    exact Finset.sum_image (fun a _ b _ h => hj.injective h)
  have hw := power_sum_blocks (p := 4) (by decide) (fun i => u (j i)) k hk n
  change ‖∑ i ∈ Finset.range n, w i‖ ^ 4 = _ at hw
  have hwp : ‖∑ i ∈ Finset.range n, w i‖ ^ 4 ≤ (n : ℝ) * C ^ 4 := by
    rw [hw]
    calc
      _ ≤ ∑ _i ∈ Finset.range n, C ^ 4 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((cut_norm_le _ _).trans (hb (j i))) 4
      _ = _ := by simp
  have hsmall : ‖∑ i ∈ Finset.range n, w i‖ < (δ / 2) * Real.sqrt n := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
    have hn'' := (div_lt_iff₀ (by positivity : 0 < (δ / 2) ^ 4)).mp hn
    have hr : (Real.sqrt n) ^ 4 = (n : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hnR.le]
    rw [mul_pow, hr]
    exact hwp.trans_lt (by nlinarith [mul_lt_mul_of_pos_left hn'' hnR])
  have he := sum_error (fun i => u (j i)) w n ε herr
  have hen : (n : ℝ) * ε ≤ δ / 2 := by
    dsimp [ε]
    rw [mul_div, div_le_iff₀ (by positivity)]
    ring_nf
    linarith
  have hroot : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn')
  have hadd := norm_sub_le (∑ i ∈ Finset.range n, u (j i) - ∑ i ∈ Finset.range n, w i)
    (-(∑ i ∈ Finset.range n, w i))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hadd
  refine ⟨s, hsn, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hcard, hs,
    inv_mul_eq_div, div_lt_iff₀ (Real.sqrt_pos.2 hnR)]
  nlinarith [he.trans hen, mul_le_mul_of_nonneg_left hroot (show 0 ≤ δ / 2 by positivity)]

private def normalized {D : Type*} [AddCommMonoid D] [Module ℝ D]
    (u : ℕ → D) (s : Finset ℕ) : D :=
    (Real.sqrt (s.card : ℝ))⁻¹ • ∑ j ∈ s, u j

private theorem scalar_weak_null {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (u : ℕ → D) (hu : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ j ∈ s, a j • u j‖ ^ 2 = ∑ j ∈ s, (a j) ^ 2) (f : D →L[ℝ] ℝ) :
    Tendsto (fun j => |f (u j)|) atTop (𝓝 0) := by
  have hj : Summable (fun j => (f (u j)) ^ 2) := by
    apply summable_of_sum_le (c := ‖f‖ ^ 2) (fun j => by positivity)
    intro s
    let a (j : ℕ) := f (u j)
    let r := ∑ j ∈ s, a j ^ 2
    have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmap : f (∑ j ∈ s, a j • u j) = r := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      exact (pow_two (a j)).symm
    have hh := f.le_opNorm (∑ j ∈ s, a j • u j)
    rw [hmap, Real.norm_eq_abs, abs_of_nonneg hr] at hh
    have hb := pow_le_pow_left₀ hr hh 2
    rw [mul_pow, hu s a] at hb
    change r ^ 2 ≤ ‖f‖ ^ 2 * r at hb
    change r ≤ ‖f‖ ^ 2
    by_contra! h
    nlinarith [mul_pos ((sq_nonneg ‖f‖).trans_lt h) (sub_pos.mpr h)]
  have ht := hj.tendsto_atTop_zero
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le (abs_nonneg _)), ?_⟩
  intro b hb
  filter_upwards [(tendsto_order.mp ht).2 _ (sq_pos_of_pos hb)] with i hi
  exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hb.le (by decide : (2 : ℕ) ≠ 0)).mp
    ((sq_abs _).trans_lt hi)

private theorem flat_coord_weak_null {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (T : D →L[ℝ] Target) (u : ℕ → D) (hu : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ j ∈ s, a j • u j‖ ^ 2 = ∑ j ∈ s, (a j) ^ 2) (k : ℕ) :
    Tendsto (fun j => ‖flat (T (u j)) k‖) atTop (𝓝 0) := by
  let g : D →L[ℝ] ℂ := (lp.evalCLM ℝ (fun _ : ℕ => ℂ) 4 (Nat.unpair k).2).comp
    ((lp.evalCLM ℝ (fun _ : ℕ => X4) 2 (Nat.unpair k).1).comp T)
  change Tendsto (fun j => ‖g (u j)‖) atTop (𝓝 0)
  have h₁ := scalar_weak_null u hu (Complex.reCLM.comp g)
  have h₂ := scalar_weak_null u hu (Complex.imCLM.comp g)
  change Tendsto (fun j => |(g (u j)).re|) atTop (𝓝 0) at h₁
  change Tendsto (fun j => |(g (u j)).im|) atTop (𝓝 0) at h₂
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => Complex.norm_le_abs_re_add_abs_im _) ?_
  simpa only [zero_add] using h₁.add h₂

private theorem no_array {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (T : D →L[ℝ] Target) {c : ℝ} (hc : 0 < c) (hl : ∀ x, c * ‖x‖ ≤ ‖T x‖)
    (u : ℕ → ℕ → D)
    (hsq : ∀ i (s : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ j ∈ s, a j • u i j‖ ^ 2 = ∑ j ∈ s, (a j) ^ 2)
    (h4 : ∀ n (s : ℕ → Finset ℕ), (∀ i, (s i).Nonempty) →
      ‖∑ i ∈ Finset.range n, normalized (u i) (s i)‖ ^ 4 ≤ 4 * n) :
    False := by
  have hnorm (i : ℕ) (s : Finset ℕ) (hs : s.Nonempty) : ‖normalized (u i) s‖ = 1 := by
    have hcard : (0 : ℝ) < s.card := by exact_mod_cast (Finset.card_pos.mpr hs)
    have hsq' := hsq i s (fun _ => 1)
    simp at hsq'
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [normalized, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hcard.le, hsq', inv_mul_cancel₀ hcard.ne', one_pow]
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hδ (j) : 0 < δ j := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop))
  have hb i j : ‖flat (T (u i j))‖ ≤ ‖T‖ := by
    have hh := hsq i {j} (fun _ => 1)
    simp at hh
    have hnorm' : ‖u i j‖ = 1 :=
      (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp (by simpa using hh)
    exact (flat_le _).trans (by simpa [hnorm'] using T.le_opNorm (u i j))
  have hs (i j : ℕ) : ∃ s : Finset ℕ, s.Nonempty ∧ ‖flat (T (normalized (u i) s))‖ < δ j := by
    obtain ⟨s, hsn, hh⟩ := normalize_row_small (fun k => flat (T (u i k))) (norm_nonneg _)
      (hb i) (flat_coord_weak_null T (u i) (hsq i)) (hδ j)
    exact ⟨s, hsn, by simpa [normalized, map_smul, map_sum] using hh⟩
  choose s hsn hsm using hs
  let v i j := T (normalized (u i) (s i j))
  have hco (i k : ℕ) : Tendsto (fun j => ‖v i j k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun j => (row_le_flat _ _).trans (hsm i j).le) hδlim
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * ‖T‖ ^ 4 / (c / 4) ^ 4)
  have hn' : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    subst n
    have hnon : 0 ≤ 4 * ‖T‖ ^ 4 / (c / 4) ^ 4 := by positivity
    exact hnon.not_gt (by simpa using hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  let ε := c / (4 * (n + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨j, k, _, hk, herr⟩ := block_select (p := 2) (by decide) v hε
    (fun i l => cut_head_small (by decide) (v i) (hco i) l (by positivity))
  let z i := v i (j i)
  let w i := cut (Ico (k i) (k (i + 1))) (z i)
  have hεn : (n : ℝ) * ε ≤ c / 4 := by
    dsimp [ε]
    rw [mul_div, div_le_iff₀ (by positivity)]
    ring_nf
    linarith
  have hεle : ε ≤ c / 2 := by
    have hh : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
    linarith [mul_le_mul_of_nonneg_right hh hε.le]
  have hwl (i : ℕ) : c / 2 ≤ ‖w i‖ := by
    have hc' := hl (normalized (u i) (s i (j i)))
    rw [hnorm _ _ (hsn _ _), mul_one] at hc'
    change c ≤ ‖z i‖ at hc'
    have ht := norm_sub_le (z i - w i) (-w i)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
    linarith [herr i]
  have hw := power_sum_blocks (p := 2) (by decide) z k hk n
  change ‖∑ i ∈ Finset.range n, w i‖ ^ 2 = _ at hw
  have hw' : (c / 2) * Real.sqrt n ≤ ‖∑ i ∈ Finset.range n, w i‖ := by
    apply (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt hnR.le, hw]
    calc
      _ = ∑ _i ∈ Finset.range n, (c / 2) ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hwl i) 2
  have he := (sum_error z w n ε herr).trans hεn
  have htri := norm_sub_le (∑ i ∈ Finset.range n, z i)
    ((∑ i ∈ Finset.range n, z i) - ∑ i ∈ Finset.range n, w i)
  rw [sub_sub_cancel] at htri
  have hroot : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn')
  have hlow : c / 4 * Real.sqrt n ≤ ‖∑ i ∈ Finset.range n, z i‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ c / 4 by positivity)]
  have hhigh : ‖∑ i ∈ Finset.range n, z i‖ ^ 4 ≤ ‖T‖ ^ 4 * (4 * n) := by
    change ‖∑ i ∈ Finset.range n, T (normalized (u i) (s i (j i)))‖ ^ 4 ≤ _
    rw [← map_sum]
    have hT := T.le_opNorm (∑ i ∈ Finset.range n, normalized (u i) (s i (j i)))
    exact (pow_le_pow_left₀ (norm_nonneg _) hT 4).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (h4 n _ (fun i => hsn i (j i))) (by positivity))
  have hh := (pow_le_pow_left₀ (by positivity) hlow 4).trans hhigh
  rw [mul_pow, show (Real.sqrt n) ^ 4 = (n : ℝ) ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hnR.le]] at hh
  have hn'' := (div_lt_iff₀ (by positivity : 0 < (c / 4) ^ 4)).mp hn
  nlinarith [mul_lt_mul_of_pos_left hn'' hnR]

private abbrev Circle1 := AddCircle (1 : ℝ)
private abbrev ν := AddCircle.haarAddCircle (T := 1)

private def freq (n : ℕ) : ℤ := 4 ^ n

private theorem freq_strict : StrictMono freq := by
  intro i j hij
  exact pow_lt_pow_right₀ (by norm_num) hij

private theorem freq_gap {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
    freq a + freq b < freq c := by
  have h := freq_strict.monotone hab
  have h' := freq_strict.monotone (show b + 1 ≤ c by omega)
  change 4 ^ (b + 1) ≤ freq c at h'
  rw [pow_succ, ← show freq b = 4 ^ b by rfl] at h'
  have hp : 0 < freq b := by unfold freq; positivity
  linarith

private theorem freq_pair {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : freq a + freq b = freq c + freq d) : a = c ∧ b = d := by
  have hb : b = d := by
    rcases lt_trichotomy b d with hbd | he | hdb
    · have h' := freq_gap hab hbd
      have hp : 0 < freq c := by unfold freq; positivity
      linarith
    · exact he
    · have h' := freq_gap hcd hdb
      have hp : 0 < freq a := by unfold freq; positivity
      linarith
  subst d
  exact ⟨freq_strict.injective (add_right_cancel h), rfl⟩

private theorem fourier_sq_norm {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : Function.Injective f) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i • fourierLp (T := 1) 2 (f i)‖ ^ 2 =
      ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h := ((orthonormal_fourier (T := 1)).comp f hf).inner_sum a a s
  rw [inner_self_eq_norm_sq_to_K] at h
  have hh := congrArg Complex.re h
  calc
    _ = ∑ i ∈ s, Complex.normSq (a i) := by
      simpa [Complex.mul_re, Complex.normSq_apply, pow_two, mul_comm] using hh
    _ = _ := by simp [Complex.sq_norm]

set_option maxHeartbeats 1200000 in
private theorem mapLp_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(Circle1, E)) (p : ℕ) [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) :
    ‖ContinuousMap.toLp (p : ℝ≥0∞) ν ℝ f‖ ^ p = ∫ x, ‖f x‖ ^ p ∂ν := by
  let hf : MemLp f (p : ℝ≥0∞) ν := f.memLp ν ℝ
  change ‖hf.toLp f‖ ^ p = _
  rw [Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm (by simpa using hp) (by simp) hf]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ p ∂ν := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_natCast,
    ← Real.rpow_mul hI, inv_mul_cancel₀ (by exact_mod_cast hp), Real.rpow_one]

private theorem mapLp_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(Circle1, E)) :
    ‖ContinuousMap.toLp 2 ν ℝ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  simpa only [Nat.cast_ofNat] using mapLp_power f 2 (by decide)

private theorem mapLp_fourth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(Circle1, E)) :
    ‖ContinuousMap.toLp 4 ν ℝ f‖ ^ 4 = ∫ x, ‖f x‖ ^ 4 ∂ν := by
  simpa only [Nat.cast_ofNat] using mapLp_power f 4 (by decide)

private theorem fourier_toLp (k : ℤ) :
    ContinuousMap.toLp 2 ν ℝ (fourier k) = fourierLp 2 k := by
  rfl

set_option maxHeartbeats 1200000 in
private theorem finite_fourier_moment (s : Finset ℕ) :
    (∫ x : Circle1, ‖∑ j ∈ s, fourier (T := 1) (freq j) x‖ ^ 4 ∂ν) ≤ 4 * (s.card : ℝ) ^ 2 := by
  classical
  let F : C(Circle1, ℂ) := ∑ j ∈ s, fourier (T := 1) (freq j)
  let t := s ×ˢ s
  let w (ij : ℕ × ℕ) := freq ij.1 + freq ij.2
  let t₁ := t.filter (fun ij => ij.1 ≤ ij.2)
  let t₂ := t.filter (fun ij => ¬ ij.1 ≤ ij.2)
  have hF : F * F = ∑ ij ∈ t, fourier (T := 1) (w ij) := by
    ext x
    change F x * F x = _
    simp only [F, ContinuousMap.sum_apply, Finset.sum_mul, Finset.mul_sum, t, Finset.sum_product,
      w, fourier_add]
    simp only [mul_comm]
  have hsplit : (∑ ij ∈ t₁, fourier (T := 1) (w ij)) + ∑ ij ∈ t₂, fourier (T := 1) (w ij) =
      ∑ ij ∈ t, fourier (T := 1) (w ij) := Finset.sum_filter_add_sum_filter_not _ _ _
  have hsub (q : Finset (ℕ × ℕ)) (hq : q ⊆ t) (h : Set.InjOn w q) :
      ‖∑ ij ∈ q, fourierLp (T := 1) 2 (w ij)‖ ≤ s.card := by
    let v : {ij // ij ∈ q} → ℤ := fun ij => w ij
    have hv : Function.Injective v := fun a b hab => Subtype.ext (h a.2 b.2 hab)
    have hb := fourier_sq_norm Finset.univ v hv (fun _ => 1)
    have hsum : (∑ ij : {ij // ij ∈ q}, fourierLp (T := 1) 2 (v ij)) =
        ∑ ij ∈ q, fourierLp (T := 1) 2 (w ij) := by
      exact Finset.sum_attach q (fun ij => fourierLp (T := 1) 2 (w ij))
    simp only [one_smul, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, mul_one, hsum] at hb
    have hcard : (q.card : ℝ) ≤ (s.card : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_card hq).trans_eq (by simp [t, pow_two])
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
      (hb.le.trans hcard)
  have h₁ := hsub t₁ (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    exact Prod.ext (freq_pair (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab).1
      (freq_pair (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab).2)
  have h₂ := hsub t₂ (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    have he := freq_pair (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2))
      (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hb).2)) (by simpa [w, add_comm] using hab)
    exact Prod.ext he.2 he.1)
  have hb : ‖ContinuousMap.toLp 2 ν ℝ (F * F)‖ ≤ 2 * s.card := by
    rw [hF, ← hsplit, map_add, map_sum, map_sum]
    simp only [fourier_toLp]
    exact (norm_add_le _ _).trans (by linarith)
  have hp := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mapLp_sq] at hp
  calc
    _ = ∫ x, ‖(F * F) x‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      change ‖∑ j ∈ s, fourier (T := 1) (freq j) x‖ ^ 4 = ‖F x * F x‖ ^ 2
      simp [F, norm_mul] <;> ring
    _ ≤ (2 * (s.card : ℝ)) ^ 2 := hp
    _ = _ := by ring

private theorem interval_circle :
    MeasurePreserving (QuotientAddGroup.mk : ℝ → Circle1) μ ν := by
  have hp := AddCircle.measurePreserving_mk 1 0
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hp
  have hμ : volume.restrict (Ioc (0 : ℝ) 1) = μ :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  simpa [hμ] using hp

private def single4 (i : ℕ) := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℂ) 4 i

private def liftRow (i : ℕ) (f : C(Circle1, ℂ)) : C(Circle1, X4) :=
  ⟨fun x => single4 i (f x), (single4 i).continuous.comp f.continuous⟩

private def row (i j : ℕ) : Lp X4 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ interval_circle
    (ContinuousMap.toLp 2 ν ℝ (liftRow i (fourier (T := 1) (freq j))))

set_option maxHeartbeats 1200000 in
private theorem liftRow_norm (i : ℕ) (f : C(Circle1, ℂ)) (x : Circle1) :
    ‖liftRow i f x‖ = ‖f x‖ := by
  change ‖lp.single (E := fun _ : ℕ => ℂ) 4 i (f x)‖ = ‖f x‖
  exact lp.norm_single (E := fun _ : ℕ => ℂ) (p := 4) (by norm_num) i (f x)

set_option maxHeartbeats 1200000 in
private theorem row_sq (i : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ j ∈ s, a j • row i j‖ ^ 2 = ∑ j ∈ s, (a j) ^ 2 := by
  let F : C(Circle1, ℂ) := ∑ j ∈ s, a j • fourier (T := 1) (freq j)
  have hF : liftRow i F = ∑ j ∈ s, a j • liftRow i (fourier (T := 1) (freq j)) := by
    apply ContinuousMap.ext
    intro x
    simp only [liftRow, F, ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      map_sum, map_smul]
  have he : ∑ j ∈ s, a j • row i j =
      Lp.compMeasurePreservingₗᵢ ℝ _ interval_circle (ContinuousMap.toLp 2 ν ℝ (liftRow i F)) := by
    rw [hF, map_sum, map_sum]
    simp [row, map_smul]
  rw [he, LinearIsometry.norm_map, mapLp_sq]
  simp only [liftRow_norm]
  rw [← mapLp_sq F]
  have h := fourier_sq_norm s freq freq_strict.injective (fun j => (a j : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← RCLike.real_smul_eq_coe_smul] at h
  dsimp only [F]
  rw [map_sum]
  simp only [map_smul, fourier_toLp]
  exact h

set_option maxHeartbeats 1200000 in
private theorem row_upper (n : ℕ) (s : ℕ → Finset ℕ) (hs : ∀ i, (s i).Nonempty) :
    ‖∑ i ∈ Finset.range n, normalized (row i) (s i)‖ ^ 4 ≤ 4 * n := by
  let F (i : ℕ) : C(Circle1, ℂ) := normalized (fun j => fourier (T := 1) (freq j)) (s i)
  let G : C(Circle1, X4) := ∑ i ∈ Finset.range n, liftRow i (F i)
  have hFr (i : ℕ) : liftRow i (F i) = normalized (fun j => liftRow i (fourier (T := 1) (freq j))) (s i) := by
    apply ContinuousMap.ext
    intro x
    simp only [liftRow, F, normalized, ContinuousMap.coe_mk, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, map_sum, map_smul]
  have hG : ∑ i ∈ Finset.range n, normalized (row i) (s i) =
      Lp.compMeasurePreservingₗᵢ ℝ _ interval_circle (ContinuousMap.toLp 2 ν ℝ G) := by
    simp [G, map_sum, hFr, normalized, map_smul, row]
  have hmon : ‖ContinuousMap.toLp 2 ν ℝ G‖ ≤ ‖ContinuousMap.toLp 4 ν ℝ G‖ := by
    have h2 : MemLp G 2 ν := G.memLp ν ℝ
    have h4 : MemLp G 4 ν := G.memLp ν ℝ
    change ‖h2.toLp G‖ ≤ ‖h4.toLp G‖
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono h4.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) h4.1)
  rw [hG, LinearIsometry.norm_map]
  refine (pow_le_pow_left₀ (norm_nonneg _) hmon 4).trans ?_
  rw [mapLp_fourth G]
  have hpoint (x : Circle1) : ‖G x‖ ^ 4 = ∑ i ∈ Finset.range n, ‖F i x‖ ^ 4 := by
    have hcoord (i : ℕ) : G x i = if i < n then F i x else 0 := by
      simp only [G, ContinuousMap.sum_apply, lp.coeFn_sum, Finset.sum_apply, liftRow,
        ContinuousMap.coe_mk, single4, lp.singleContinuousLinearMap_apply, lp.single_apply]
      simp [Finset.sum_ite_eq', Finset.mem_range, eq_comm]
    have hp : ‖G x‖ ^ 4 = ∑' i, ‖G x i‖ ^ 4 := by
      simpa [Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p := 4) (by norm_num) (G x)
    rw [hp]
    simp only [hcoord]
    rw [tsum_eq_sum (s := Finset.range n)]
    · exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
    · intro i hi
      simp [show ¬ i < n by simpa using hi]
  have hint (i : ℕ) : Integrable (fun x => ‖F i x‖ ^ 4) ν :=
    (by fun_prop : Continuous (fun x => ‖F i x‖ ^ 4)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hpoint]
  rw [integral_finset_sum _ (fun i _ => hint i)]
  have hbound (i : ℕ) : (∫ x, ‖F i x‖ ^ 4 ∂ν) ≤ 4 := by
    have hcard : (0 : ℝ) < (s i).card := by exact_mod_cast (Finset.card_pos.mpr (hs i))
    have hr : (Real.sqrt (s i).card) ^ 4 = ((s i).card : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hcard.le]
    simp only [F, normalized, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
      integral_const_mul, inv_pow, hr]
    calc
      _ ≤ (((s i).card : ℝ) ^ 2)⁻¹ * (4 * ((s i).card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (finite_fourier_moment (s i)) (by positivity)
      _ = 4 := by field_simp
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (4 : ℝ) := Finset.sum_le_sum fun i _ => hbound i
    _ = _ := by simp [mul_comm]

end
end OMA.MO433173

open OMA.MO433173 in
set_option maxHeartbeats 1200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433173.main) := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  intro hm
  obtain ⟨e⟩ := hm (X := X4) super_x4
  let d := 1 + ‖e.symm.toContinuousLinearMap‖
  have hd : 0 < d := by dsimp [d]; positivity
  refine no_array e.toContinuousLinearMap (inv_pos.mpr hd) ?_ row row_sq row_upper
  intro x
  change d⁻¹ * ‖x‖ ≤ ‖e x‖
  rw [inv_mul_eq_div, div_le_iff₀ hd]
  have hh := e.symm.toContinuousLinearMap.le_opNorm (e x)
  have he : e.symm.toContinuousLinearMap (e x) = x := e.symm_apply_apply _
  rw [he] at hh
  have hd' : ‖e.symm.toContinuousLinearMap‖ ≤ d := by dsimp [d]; linarith
  rw [mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_right hd' (norm_nonneg _))
