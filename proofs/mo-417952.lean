import OMAStatements.S_mo_417952
import Mathlib

open OMA.S_mo_417952 Filter Topology

namespace OMA.Aux417952

theorem char_bound (φ : WeakDual.characterSpace ℂ Hinf) (h : Hinf) : ‖φ h‖ ≤ ‖h‖ := by
  set C := ‖WeakDual.CharacterSpace.toCLM φ‖
  have hk : ∀ k : ℕ, 0 < k → ‖φ h‖ ^ k ≤ C * ‖h‖ ^ k := by
    intro k hk
    have e : φ (h ^ k) = φ h ^ k := map_pow φ h k
    calc ‖φ h‖ ^ k = ‖φ (h ^ k)‖ := by rw [e, norm_pow]
      _ = ‖WeakDual.CharacterSpace.toCLM φ (h ^ k)‖ := rfl
      _ ≤ C * ‖h ^ k‖ := (WeakDual.CharacterSpace.toCLM φ).le_opNorm _
      _ ≤ C * ‖h‖ ^ k := by gcongr; exact norm_pow_le' h hk
  by_contra hc
  push_neg at hc
  rcases (norm_nonneg h).eq_or_lt with h0 | h0
  · have := hk 1 one_pos
    rw [← h0] at this; simp at this
    rw [this, norm_zero] at hc; linarith [norm_nonneg h]
  · have hr : 1 < ‖φ h‖ / ‖h‖ := by rw [one_lt_div h0]; exact hc
    have ht := tendsto_pow_atTop_atTop_of_one_lt hr
    obtain ⟨k, hk'⟩ := (ht.eventually_gt_atTop C).and (eventually_gt_atTop 0) |>.exists
    have := hk k hk'.2
    rw [div_pow, lt_div_iff₀ (by positivity)] at hk'
    linarith [hk'.1]


theorem a_norm_sq (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) :
    ‖(1 + (starRingEnd ℂ) z * w) / 2‖ ^ 2 ≤ 1 - ‖w - z‖ ^ 2 / 4 := by
  have h1 : ‖1 + (starRingEnd ℂ) z * w‖ = ‖z + w‖ := by
    have hzz : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj', hz]; simp
    calc ‖1 + (starRingEnd ℂ) z * w‖ = ‖z‖ * ‖1 + (starRingEnd ℂ) z * w‖ := by rw [hz, one_mul]
      _ = ‖z * (1 + (starRingEnd ℂ) z * w)‖ := (norm_mul _ _).symm
      _ = ‖z + w‖ := by congr 1; rw [mul_add, mul_one, ← mul_assoc, hzz, one_mul]
  have hp := parallelogram_law_with_norm ℝ z w
  rw [norm_div, h1, norm_sub_rev w z]
  simp only [RCLike.norm_ofNat]
  rw [div_pow]
  have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  rw [hz] at hp
  nlinarith

theorem fiber_bound (ι : Hinf) (hι : ∀ w : Disk, (ι : BoundedContinuousFunction Disk ℂ) w = (w : ℂ))
    (z : ℂ) (hz : ‖z‖ = 1) (φ : WeakDual.characterSpace ℂ Hinf) (hφ : φ ∈ fiber ι z) (g : Hinf)
    (δ η : ℝ) (hδ : 0 < δ)
    (hg : ∀ w : Disk, ‖(w : ℂ) - z‖ < δ → ‖(g : BoundedContinuousFunction Disk ℂ) w‖ ≤ η) :
    ‖φ g‖ ≤ η := by
  -- η ≥ 0
  have hη : 0 ≤ η := by
    set t : ℝ := min (δ / 2) (1 / 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have htd : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hw : ((1 - t : ℝ) : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have := hg ⟨_, hw⟩ (by
      show ‖((1 - t : ℝ) : ℂ) * z - z‖ < δ
      have e : ((1 - t : ℝ) : ℂ) * z - z = (-t : ℝ) * z := by push_cast; ring
      rw [e, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
      exact htd)
    exact le_trans (norm_nonneg _) this
  set a : Hinf := algebraMap ℂ Hinf (1 / 2) + ((starRingEnd ℂ) z / 2) • ι with ha
  have hφι : φ ι = z := hφ
  have hφa : φ a = 1 := by
    rw [ha, map_add, map_smul, AlgHomClass.commutes, hφι, smul_eq_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    have : (starRingEnd ℂ) z * z = 1 := by rw [Complex.conj_mul', hz]; simp
    linear_combination this / 2
  have hapt : ∀ w : Disk, (a : BoundedContinuousFunction Disk ℂ) w = (1 + (starRingEnd ℂ) z * w) / 2 := by
    intro w
    rw [ha]
    simp [hι]
    ring
  set q : ℝ := max (1 - δ ^ 2 / 4) 0
  have hq0 : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := max_lt (by nlinarith) one_pos
  have key : ∀ N : ℕ, ‖φ g‖ ≤ max η (‖g‖ * q ^ N) := by
    intro N
    have e : φ g = φ (g * a ^ (2 * N)) := by rw [map_mul, map_pow, hφa, one_pow, mul_one]
    rw [e]
    refine (char_bound φ _).trans ?_
    have hM : 0 ≤ max η (‖g‖ * q ^ N) := le_trans hη (le_max_left _ _)
    show ‖((g * a ^ (2 * N) : Hinf) : BoundedContinuousFunction Disk ℂ)‖ ≤ _
    rw [BoundedContinuousFunction.norm_le hM]
    intro w
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, BoundedContinuousFunction.mul_apply,
      BoundedContinuousFunction.pow_apply, hapt, norm_mul, norm_pow, pow_mul]
    have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
    have hs := a_norm_sq z w hz hw1
    have hs1 : ‖(1 + (starRingEnd ℂ) z * (w : ℂ)) / 2‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg ((w : ℂ) - z)]
    by_cases hc : ‖(w : ℂ) - z‖ < δ
    · calc ‖(g : BoundedContinuousFunction Disk ℂ) w‖ * (‖(1 + (starRingEnd ℂ) z * (w : ℂ)) / 2‖ ^ 2) ^ N
          ≤ η * 1 := by
            apply mul_le_mul (hg w hc) (pow_le_one₀ (by positivity) hs1) (by positivity) hη
        _ ≤ _ := by rw [mul_one]; exact le_max_left _ _
    · push_neg at hc
      have hsq : ‖(1 + (starRingEnd ℂ) z * (w : ℂ)) / 2‖ ^ 2 ≤ q := by
        refine le_trans ?_ (le_max_left _ _)
        have : δ ^ 2 ≤ ‖(w : ℂ) - z‖ ^ 2 := by nlinarith
        linarith
      calc ‖(g : BoundedContinuousFunction Disk ℂ) w‖ * (‖(1 + (starRingEnd ℂ) z * (w : ℂ)) / 2‖ ^ 2) ^ N
          ≤ ‖g‖ * q ^ N := by
            apply mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm _ w)
              (pow_le_pow_left₀ (by positivity) hsq N) (by positivity) (norm_nonneg _)
        _ ≤ _ := le_max_right _ _
  have ht : Tendsto (fun N : ℕ => max η (‖g‖ * q ^ N)) atTop (𝓝 (max η (‖g‖ * 0))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
  rw [mul_zero, max_eq_left hη] at ht
  exact ge_of_tendsto' ht key

theorem exists_lim (U : Ultrafilter ℕ) (g : Hinf) (w : ℕ → Disk) :
    ∃ L : ℂ, Tendsto (fun n => (g : BoundedContinuousFunction Disk ℂ) (w n)) (U : Filter ℕ) (𝓝 L) := by
  have hc : IsCompact (Metric.closedBall (0 : ℂ) ‖g‖) := isCompact_closedBall _ _
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds (U.map fun n => (g : BoundedContinuousFunction Disk ℂ) (w n))
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Filter.Eventually.of_forall fun n => by
        simp only [Set.mem_preimage, mem_closedBall_zero_iff]
        exact BoundedContinuousFunction.norm_coe_le_norm _ _)
  exact ⟨x, hx⟩

theorem exists_char (ι : Hinf) (hι : ∀ w : Disk, (ι : BoundedContinuousFunction Disk ℂ) w = (w : ℂ))
    (z : ℂ) (w : ℕ → Disk) (hw : Tendsto (fun n => (w n : ℂ)) atTop (𝓝 z)) (A : Set ℕ)
    (hA : A.Infinite) :
    ∃ φ : WeakDual.characterSpace ℂ Hinf, φ ∈ fiber ι z ∧ ∀ g : Hinf, ∀ c : ℝ,
      (∀ n ∈ A, c ≤ ((g : BoundedContinuousFunction Disk ℂ) (w n)).re) → c ≤ (φ g).re := by
  have hne : (atTop ⊓ 𝓟 A).NeBot := by
    rw [inf_principal_neBot_iff]
    intro V hV
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hV
    obtain ⟨n, hnA, hn⟩ := hA.exists_gt N
    exact ⟨n, hN n hn.le, hnA⟩
  set U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 A)
  have hU : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 A := Ultrafilter.of_le _
  have hUt : (U : Filter ℕ) ≤ atTop := hU.trans inf_le_left
  have hUA : (U : Filter ℕ) ≤ 𝓟 A := hU.trans inf_le_right
  set seq : Hinf → ℕ → ℂ := fun g n => (g : BoundedContinuousFunction Disk ℂ) (w n)
  set L : Hinf → ℂ := fun g => limUnder (U : Filter ℕ) (seq g)
  have hL : ∀ g, Tendsto (seq g) (U : Filter ℕ) (𝓝 (L g)) := fun g =>
    tendsto_nhds_limUnder (exists_lim U g w)
  have Ladd : ∀ g h, L (g + h) = L g + L h := by
    intro g h
    refine tendsto_nhds_unique (hL (g + h)) ?_
    have := (hL g).add (hL h)
    refine this.congr fun n => ?_
    simp [seq]
  have Lsmul : ∀ (c : ℂ) g, L (c • g) = c * L g := by
    intro c g
    refine tendsto_nhds_unique (hL (c • g)) ?_
    have := (hL g).const_mul c
    refine this.congr fun n => ?_
    simp [seq]
  have Lmul : ∀ g h, L (g * h) = L g * L h := by
    intro g h
    refine tendsto_nhds_unique (hL (g * h)) ?_
    have := (hL g).mul (hL h)
    refine this.congr fun n => ?_
    simp [seq]
  have Lone : L 1 = 1 := by
    refine tendsto_nhds_unique (hL 1) ?_
    have : seq 1 = fun _ => (1 : ℂ) := by funext n; simp [seq]
    rw [this]; exact tendsto_const_nhds
  have Lbd : ∀ g, ‖L g‖ ≤ 1 * ‖g‖ := by
    intro g
    rw [one_mul]
    refine le_of_tendsto (hL g).norm (Filter.Eventually.of_forall fun n => ?_)
    exact BoundedContinuousFunction.norm_coe_le_norm _ _
  let lin : Hinf →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := Ladd
      map_smul' := fun c g => by rw [Lsmul]; rfl }
  let ψ : WeakDual ℂ Hinf := lin.mkContinuous 1 Lbd
  have hψ : ∀ g, ψ g = L g := fun g => rfl
  have hmem : ψ ∈ WeakDual.characterSpace ℂ Hinf := by
    refine ⟨fun h0 => ?_, fun x y => by rw [hψ, hψ, hψ, Lmul]⟩
    have h1 : ψ 1 = (0 : WeakDual ℂ Hinf) 1 := by rw [h0]
    rw [hψ, Lone] at h1
    exact one_ne_zero h1
  refine ⟨⟨ψ, hmem⟩, ?_, ?_⟩
  · show ψ ι = z
    rw [hψ]
    refine tendsto_nhds_unique (hL ι) ?_
    have : seq ι = fun n => (w n : ℂ) := by funext n; simp [seq, hι]
    rw [this]; exact hw.mono_left hUt
  · intro g c hc
    show c ≤ (ψ g).re
    rw [hψ]
    have ht := (Complex.continuous_re.tendsto _).comp (hL g)
    refine ge_of_tendsto ht ?_
    filter_upwards [hUA (mem_principal_self A)] with n hn
    exact hc n hn


section BumpPart
open Filter Topology


/-- `μ ρ n = min (q^n/ρ) (ρ/q^n)` with `q = 1024` -/
noncomputable def mu (ρ : ℝ) (n : ℕ) : ℝ := min ((1024:ℝ) ^ n / ρ) (ρ / (1024:ℝ) ^ n)

theorem mu_nonneg {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : 0 ≤ mu ρ n := by
  unfold mu; apply le_min <;> positivity

theorem mu_le_left (ρ : ℝ) (n : ℕ) : mu ρ n ≤ (1024:ℝ) ^ n / ρ := min_le_left _ _
theorem mu_le_right (ρ : ℝ) (n : ℕ) : mu ρ n ≤ ρ / (1024:ℝ) ^ n := min_le_right _ _

theorem mu_le_one {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : mu ρ n ≤ 1 := by
  have hq : (0:ℝ) < 1024 ^ n := by positivity
  rcases le_total ((1024:ℝ) ^ n) ρ with h | h
  · exact (mu_le_left ρ n).trans (by rw [div_le_one hρ]; exact h)
  · exact (mu_le_right ρ n).trans (by rw [div_le_one hq]; exact h)

theorem mu_mul_le {ρ : ℝ} (hρ : 0 < ρ) {n m : ℕ} (h : n < m) : mu ρ n * mu ρ m ≤ 1 / 1024 := by
  have h1 : mu ρ n * mu ρ m ≤ ((1024:ℝ) ^ n / ρ) * (ρ / (1024:ℝ) ^ m) :=
    mul_le_mul (mu_le_left ρ n) (mu_le_right ρ m) (mu_nonneg hρ m) (by positivity)
  have e : ((1024:ℝ) ^ n / ρ) * (ρ / (1024:ℝ) ^ m) = (1024:ℝ) ^ n / (1024:ℝ) ^ m := by
    field_simp
  rw [e] at h1
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1024:ℝ) ^ (n + 1) ≤ 1024 ^ m := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at this; linarith

theorem mu_mul_le' {ρ : ℝ} (hρ : 0 < ρ) {n m : ℕ} (h : n ≠ m) : mu ρ n * mu ρ m ≤ 1 / 1024 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact mu_mul_le hρ h
  · rw [mul_comm]; exact mu_mul_le hρ h

theorem geom_summ (ρ : ℝ) : Summable (fun n : ℕ => ρ / (1024:ℝ) ^ n) := by
  have := (summable_geometric_of_lt_one (r := (1/1024 : ℝ)) (by norm_num) (by norm_num)).mul_left ρ
  refine this.congr fun n => ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

theorem mu_summable {ρ : ℝ} (hρ : 0 < ρ) : Summable (mu ρ) :=
  (geom_summ ρ).of_nonneg_of_le (mu_nonneg hρ) (mu_le_right ρ)

theorem mu_tsum_le {ρ : ℝ} (hρ : 0 < ρ) : ∑' n, mu ρ n ≤ 3 := by
  have hex : ∃ n : ℕ, ρ < (1024:ℝ) ^ n := pow_unbounded_of_one_lt ρ (by norm_num)
  classical
  set m := Nat.find hex with hm
  have hmspec : ρ < (1024:ℝ) ^ m := Nat.find_spec hex
  have hlow : ∀ i < m, (1024:ℝ) ^ i ≤ ρ := fun i hi => not_lt.1 (Nat.find_min hex hi)
  rw [← (mu_summable hρ).sum_add_tsum_nat_add m]
  have h1 : ∑ i ∈ Finset.range m, mu ρ i ≤ 3 / 2 := by
    calc ∑ i ∈ Finset.range m, mu ρ i ≤ ∑ i ∈ Finset.range m, (1024:ℝ) ^ i / ρ :=
          Finset.sum_le_sum fun i _ => mu_le_left ρ i
      _ = (∑ i ∈ Finset.range m, (1024:ℝ) ^ i) / ρ := by rw [Finset.sum_div]
      _ ≤ 3 / 2 := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0]; norm_num
        · have hm1 : (1024:ℝ) ^ (m - 1) ≤ ρ := hlow (m - 1) (by omega)
          rw [geom_sum_eq (by norm_num), div_le_iff₀ hρ]
          have : (1024:ℝ) ^ m = 1024 * 1024 ^ (m - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]
          have : (0:ℝ) ≤ 1024 ^ (m - 1) := by positivity
          rw [div_le_iff₀ (by norm_num)]
          nlinarith
  have h2 : ∑' i, mu ρ (i + m) ≤ 3 / 2 := by
    have hs : Summable (fun i : ℕ => ρ / (1024:ℝ) ^ (i + m)) :=
      (geom_summ ρ).comp_injective (add_left_injective m)
    calc ∑' i, mu ρ (i + m) ≤ ∑' i, ρ / (1024:ℝ) ^ (i + m) :=
          ((mu_summable hρ).comp_injective (add_left_injective m)).tsum_le_tsum
            (fun i => mu_le_right ρ (i + m)) hs
      _ = (ρ / 1024 ^ m) * ∑' i : ℕ, (1 / 1024 : ℝ) ^ i := by
          rw [← tsum_mul_left]; congr 1; funext i
          rw [pow_add, one_div, inv_pow]; field_simp
      _ ≤ 1 * (1024 / 1023) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          gcongr
          · rw [div_le_one (by positivity)]; exact hmspec.le
          · norm_num
      _ ≤ 3 / 2 := by norm_num
  linarith


/-- bump at `c_n = (1024^n)^2` in the right half plane -/
noncomputable def bt (s : ℂ) (n : ℕ) : ℂ :=
  4 * (((1024:ℝ) ^ n) ^ 2 : ℝ) * s / (s + (((1024:ℝ) ^ n) ^ 2 : ℝ)) ^ 2

theorem bt_bound {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (n : ℕ) :
    ‖bt s n‖ ≤ 4 * mu (Real.sqrt ‖s‖) n ^ 2 := by
  set a : ℝ := (1024:ℝ) ^ n with ha
  have hapos : 0 < a := by positivity
  set ρ := Real.sqrt ‖s‖ with hρ
  have hr : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hρpos : 0 < ρ := Real.sqrt_pos.2 hr
  have hρsq : ρ ^ 2 = ‖s‖ := Real.sq_sqrt hr.le
  -- ‖s + a^2‖^2 ≥ ‖s‖^2 + a^4
  have hden : ‖s‖ ^ 2 + (a ^ 2) ^ 2 ≤ ‖s + ((a ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith [mul_nonneg hs (sq_nonneg a)]
  have hnorm : ‖bt s n‖ = 4 * a ^ 2 * ‖s‖ / ‖s + ((a ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
    unfold bt
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    norm_num
    simp [ha]
  rw [hnorm]
  have hden0 : 0 < ‖s‖ ^ 2 + (a ^ 2) ^ 2 := by positivity
  calc 4 * a ^ 2 * ‖s‖ / ‖s + ((a ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ 4 * a ^ 2 * ‖s‖ / (‖s‖ ^ 2 + (a ^ 2) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hden
    _ ≤ 4 * mu ρ n ^ 2 := by
        rw [← hρsq]
        unfold mu
        rw [← ha]
        rcases le_total (a / ρ) (ρ / a) with h | h
        · rw [min_eq_left h, div_le_iff₀ (by positivity)]
          have : (a / ρ) ^ 2 * ρ ^ 2 = a ^ 2 := by field_simp
          have h4 : 0 ≤ (a / ρ) ^ 2 * (ρ ^ 2) ^ 2 := by positivity
          nlinarith [sq_nonneg (a ^ 2), mul_nonneg (sq_nonneg (a / ρ)) (sq_nonneg (a ^ 2))]
        · rw [min_eq_right h, div_le_iff₀ (by positivity)]
          have : (ρ / a) ^ 2 * a ^ 2 = ρ ^ 2 := by field_simp
          nlinarith [sq_nonneg (ρ ^ 2), mul_nonneg (sq_nonneg (ρ / a)) (sq_nonneg (ρ ^ 2))]

theorem mu_sq_le {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : mu ρ n ^ 2 ≤ mu ρ n := by
  have := mu_le_one hρ n; have := mu_nonneg hρ n; nlinarith

/-- the bump sum over `A` -/
noncomputable def fA (A : Set ℕ) (s : ℂ) : ℂ := ∑' n, A.indicator (bt s) n

theorem ind_norm_le {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (A : Set ℕ) (n : ℕ) :
    ‖A.indicator (bt s) n‖ ≤ 4 * mu (Real.sqrt ‖s‖) n := by
  have hρ : 0 < Real.sqrt ‖s‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hs0)
  by_cases h : n ∈ A
  · rw [Set.indicator_of_mem h]
    exact (bt_bound hs hs0 n).trans (by have := mu_sq_le hρ n; linarith)
  · rw [Set.indicator_of_notMem h, norm_zero]; have := mu_nonneg hρ n; linarith

theorem ind_summable {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (A : Set ℕ) :
    Summable (fun n => ‖A.indicator (bt s) n‖) := by
  have hρ : 0 < Real.sqrt ‖s‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hs0)
  exact ((mu_summable hρ).mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _) (ind_norm_le hs hs0 A)

theorem fA_norm_le {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (A : Set ℕ) : ‖fA A s‖ ≤ 12 := by
  have hρ : 0 < Real.sqrt ‖s‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hs0)
  calc ‖fA A s‖ ≤ ∑' n, ‖A.indicator (bt s) n‖ := norm_tsum_le_tsum_norm (ind_summable hs hs0 A)
    _ ≤ ∑' n, 4 * mu (Real.sqrt ‖s‖) n :=
        (ind_summable hs hs0 A).tsum_le_tsum (ind_norm_le hs hs0 A) ((mu_summable hρ).mul_left 4)
    _ = 4 * ∑' n, mu (Real.sqrt ‖s‖) n := tsum_mul_left
    _ ≤ 12 := by have := mu_tsum_le hρ; linarith

theorem fA_split (s : ℂ) (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (A : Set ℕ) (F : Set ℕ) :
    fA A s = fA (A \ F) s + fA (A ∩ F) s := by
  unfold fA
  rw [← (ind_summable hs hs0 (A \ F)).of_norm.tsum_add (ind_summable hs hs0 (A ∩ F)).of_norm]
  congr 1; funext n
  have hd : Disjoint (A \ F) (A ∩ F) := by
    rw [Set.disjoint_iff]; rintro x ⟨⟨_, hx⟩, ⟨_, hx'⟩⟩; exact hx hx'
  have := congrFun (Set.indicator_union_of_disjoint hd (bt s)) n
  rw [Set.diff_union_inter] at this
  exact this

theorem prod_far {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (A B : Set ℕ) (hAB : Disjoint A B) :
    ‖fA A s‖ * ‖fA B s‖ ≤ 9 / 64 := by
  set ρ := Real.sqrt ‖s‖
  have hρ : 0 < ρ := Real.sqrt_pos.2 (norm_pos_iff.2 hs0)
  have hSA := ind_summable hs hs0 A
  have hSB := ind_summable hs hs0 B
  have hmu := mu_summable hρ
  -- termwise
  have key : ∀ n, ‖A.indicator (bt s) n‖ * ∑' m, ‖B.indicator (bt s) m‖ ≤
      (16 / 1024) * mu ρ n * ∑' m, mu ρ m := by
    intro n
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine (hSB.mul_left _).tsum_le_tsum (fun m => ?_) (hmu.mul_left _)
    by_cases hn : n ∈ A
    · by_cases hm : m ∈ B
      · have hnm : n ≠ m := fun h => Set.disjoint_left.1 hAB hn (h ▸ hm)
        rw [Set.indicator_of_mem hn, Set.indicator_of_mem hm]
        have h1 := bt_bound hs hs0 n; have h2 := bt_bound hs hs0 m
        have h3 := mu_mul_le' hρ hnm
        have h4 := mu_nonneg hρ n; have h5 := mu_nonneg hρ m
        calc ‖bt s n‖ * ‖bt s m‖ ≤ (4 * mu ρ n ^ 2) * (4 * mu ρ m ^ 2) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 16 * (mu ρ n * mu ρ m) * (mu ρ n * mu ρ m) := by ring
          _ ≤ 16 * (1 / 1024) * (mu ρ n * mu ρ m) := by gcongr
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hm, norm_zero, mul_zero]
        have := mu_nonneg hρ n; have := mu_nonneg hρ m; positivity
    · rw [Set.indicator_of_notMem hn, norm_zero, zero_mul]
      have := mu_nonneg hρ n; have := mu_nonneg hρ m; positivity
  have hT := mu_tsum_le hρ
  have hT0 : 0 ≤ ∑' m, mu ρ m := tsum_nonneg (mu_nonneg hρ)
  calc ‖fA A s‖ * ‖fA B s‖ ≤ (∑' n, ‖A.indicator (bt s) n‖) * ∑' m, ‖B.indicator (bt s) m‖ :=
        mul_le_mul (norm_tsum_le_tsum_norm hSA) (norm_tsum_le_tsum_norm hSB) (norm_nonneg _)
          (tsum_nonneg fun _ => norm_nonneg _)
    _ = ∑' n, ‖A.indicator (bt s) n‖ * ∑' m, ‖B.indicator (bt s) m‖ := tsum_mul_right.symm
    _ ≤ ∑' n, (16 / 1024) * mu ρ n * ∑' m, mu ρ m :=
        (hSA.mul_right _).tsum_le_tsum key ((hmu.mul_left _).mul_right _)
    _ = (16 / 1024) * (∑' n, mu ρ n) * ∑' m, mu ρ m := by rw [tsum_mul_right, tsum_mul_left]
    _ ≤ (16 / 1024) * 3 * 3 := by gcongr
    _ = 9 / 64 := by norm_num

theorem prod_near {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (A : Set ℕ) (F : Finset ℕ) :
    ‖fA (A ∩ ↑F) s‖ ≤ ∑ n ∈ F, 4 * mu (Real.sqrt ‖s‖) n := by
  have hρ : 0 < Real.sqrt ‖s‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hs0)
  have hsupp : ∀ n ∉ F, (A ∩ ↑F).indicator (bt s) n = 0 := fun n hn =>
    Set.indicator_of_notMem (fun h => hn h.2) _
  unfold fA
  rw [tsum_eq_sum hsupp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ind_norm_le hs hs0 _ n)


noncomputable def sfun (z w : ℂ) : ℂ := (z + w) / (z - w)
noncomputable def Ff (A : Set ℕ) (z w : ℂ) : ℂ := fA A (sfun z w)

theorem sub_ne_of (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) : z - w ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; rw [h] at hz; linarith

theorem sfun_re_pos {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) : 0 < (sfun z w).re := by
  unfold sfun
  have hne := sub_ne_of z w hz hw
  have hn : 0 < Complex.normSq (z - w) := Complex.normSq_pos.2 hne
  rw [Complex.div_re]
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; nlinarith
  have hw2 : w.re ^ 2 + w.im ^ 2 < 1 := by
    have := Complex.sq_norm w; rw [Complex.normSq_apply] at this
    have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    nlinarith
  rw [← add_div]
  apply div_pos _ hn
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  nlinarith

theorem sfun_ne {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) : sfun z w ≠ 0 := by
  intro h; have := sfun_re_pos hz hw; rw [h, Complex.zero_re] at this; exact lt_irrefl _ this

theorem sfun_large {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ‖w - z‖ < δ) : 1 / δ ≤ ‖sfun z w‖ := by
  unfold sfun
  have hne := sub_ne_of z w hz hw
  have h1 : ‖z - w‖ < δ := by rw [norm_sub_rev]; exact h
  have h2 : 2 - δ ≤ ‖z + w‖ := by
    have : z + w = 2 * z - (z - w) := by ring
    rw [this]
    have := norm_sub_norm_le (2 * z) (z - w)
    rw [norm_mul, hz] at this; norm_num at this; linarith
  rw [norm_div, le_div_iff₀ (norm_pos_iff.2 hne)]
  have : 1 / δ * ‖z - w‖ ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hδ]; exact h1.le
  linarith

theorem bt_diffOn (n : ℕ) (U : Set ℂ) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (hre : ∀ w ∈ U, 0 < (g w).re) : DifferentiableOn ℂ (fun w => bt (g w) n) U := by
  unfold bt
  apply DifferentiableOn.div
  · exact (differentiableOn_const _).mul hg
  · exact (hg.add (differentiableOn_const _)).pow 2
  · intro w hw
    apply pow_ne_zero
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    have := hre w hw
    have : (0:ℝ) ≤ ((1024:ℝ) ^ n) ^ 2 := by positivity
    linarith

theorem Ff_diff (A : Set ℕ) {z : ℂ} (hz : ‖z‖ = 1) : DifferentiableOn ℂ (Ff A z) (Metric.ball 0 1) := by
  have hsd : DifferentiableOn ℂ (sfun z) (Metric.ball 0 1) := by
    unfold sfun
    apply DifferentiableOn.div (by fun_prop) (by fun_prop)
    intro w hw; exact sub_ne_of z w hz (by simpa using hw)
  intro w0 hw0
  set R := ‖sfun z w0‖ + 1
  set U := Metric.ball (0:ℂ) 1 ∩ sfun z ⁻¹' Metric.ball 0 R
  have hUo : IsOpen U := hsd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hw0U : w0 ∈ U := ⟨hw0, by simp [R]⟩
  have hD : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, A.indicator (bt (sfun z w)) n) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n => 4 * Real.sqrt R / (1024:ℝ) ^ n)
      (geom_summ _) (fun n => ?_) hUo (fun n w hw => ?_)
    · by_cases hn : n ∈ A
      · simp only [Set.indicator_of_mem hn]
        exact bt_diffOn n U (sfun z) (hsd.mono Set.inter_subset_left)
          (fun w hw => sfun_re_pos hz (by simpa using hw.1))
      · simp only [Set.indicator_of_notMem hn]; exact differentiableOn_const _
    · have hw1 : ‖w‖ < 1 := by simpa using hw.1
      have hs := sfun_re_pos hz hw1
      have hs0 := sfun_ne hz hw1
      refine (ind_norm_le hs.le hs0 A n).trans ?_
      have hR : ‖sfun z w‖ ≤ R := by have := hw.2; simp at this; exact this.le
      have := mu_le_right (Real.sqrt ‖sfun z w‖) n
      have hq : (0:ℝ) < 1024 ^ n := by positivity
      have : Real.sqrt ‖sfun z w‖ / 1024 ^ n ≤ Real.sqrt R / 1024 ^ n :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hR) hq.le
      rw [mul_div_assoc]; linarith
  exact (hD.differentiableAt (hUo.mem_nhds hw0U)).differentiableWithinAt

theorem Ff_bound (A : Set ℕ) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) : ‖Ff A z w‖ ≤ 12 :=
  fA_norm_le (sfun_re_pos hz hw).le (sfun_ne hz hw) A

theorem Ff_near (A B : Set ℕ) (F : Finset ℕ) (hAB : A ∩ B ⊆ ↑F) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ < 1 → ‖w - z‖ < δ → ‖Ff A z w * Ff B z w‖ ≤ 13 / 64 := by
  set K0 : ℝ := 768 * ∑ n ∈ F, (1024:ℝ) ^ n
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨min 1 (1 / (K0 ^ 2 + 1)), by positivity, fun w hw hwz => ?_⟩
  set s := sfun z w
  have hs := (sfun_re_pos hz hw).le
  have hs0 := sfun_ne hz hw
  have hr : 1 / min 1 (1 / (K0 ^ 2 + 1)) ≤ ‖s‖ :=
    sfun_large hz hw (by positivity) (min_le_left _ _) hwz
  have hr2 : K0 ^ 2 + 1 ≤ ‖s‖ := by
    refine le_trans ?_ hr
    rw [le_div_iff₀ (by positivity)]
    calc (K0 ^ 2 + 1) * min 1 (1 / (K0 ^ 2 + 1)) ≤ (K0 ^ 2 + 1) * (1 / (K0 ^ 2 + 1)) := by
          gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  set ρ := Real.sqrt ‖s‖
  have hρ : K0 ≤ ρ := by
    rw [show K0 = Real.sqrt (K0 ^ 2) from (Real.sqrt_sq hK0).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hρpos : 0 < ρ := Real.sqrt_pos.2 (norm_pos_iff.2 hs0)
  unfold Ff
  rw [norm_mul, fA_split s hs hs0 A ↑F]
  have hfar := prod_far hs hs0 (A \ ↑F) B (by
    rw [Set.disjoint_left]; intro x hx hxB; exact hx.2 (hAB ⟨hx.1, hxB⟩))
  have hnear := prod_near hs hs0 A F
  have hB := fA_norm_le hs hs0 B
  have hsum : ∑ n ∈ F, 4 * mu ρ n ≤ 1 / 192 := by
    calc ∑ n ∈ F, 4 * mu ρ n ≤ ∑ n ∈ F, 4 * ((1024:ℝ) ^ n / ρ) :=
          Finset.sum_le_sum fun n _ => by have := mu_le_left ρ n; linarith
      _ = (4 / ρ) * ∑ n ∈ F, (1024:ℝ) ^ n := by
          rw [Finset.mul_sum]; congr 1; funext n; ring
      _ ≤ 1 / 192 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hρpos (by norm_num)]
          have : 768 * ∑ n ∈ F, (1024:ℝ) ^ n ≤ ρ := hρ
          linarith
  calc ‖fA (A \ ↑F) s + fA (A ∩ ↑F) s‖ * ‖fA B s‖
      ≤ (‖fA (A \ ↑F) s‖ + ‖fA (A ∩ ↑F) s‖) * ‖fA B s‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ = ‖fA (A \ ↑F) s‖ * ‖fA B s‖ + ‖fA (A ∩ ↑F) s‖ * ‖fA B s‖ := by ring
    _ ≤ 9 / 64 + (1 / 192) * 12 := by
        gcongr
        exact hnear.trans hsum
    _ = 13 / 64 := by norm_num



theorem cpos (a : ℕ) : (1:ℝ) ≤ ((1024:ℝ) ^ a) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))

noncomputable def tpt (a : ℕ) : ℝ := (((1024:ℝ) ^ a) ^ 2 - 1) / (((1024:ℝ) ^ a) ^ 2 + 1)
noncomputable def wpt (z : ℂ) (a : ℕ) : ℂ := z * (tpt a : ℂ)

theorem tpt_nonneg (a : ℕ) : 0 ≤ tpt a := by
  unfold tpt; have := cpos a; apply div_nonneg <;> linarith
theorem tpt_lt (a : ℕ) : tpt a < 1 := by
  unfold tpt; have := cpos a; rw [div_lt_one (by linarith)]; linarith

theorem wpt_norm {z : ℂ} (hz : ‖z‖ = 1) (a : ℕ) : ‖wpt z a‖ < 1 := by
  unfold wpt; rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (tpt_nonneg a)]
  exact tpt_lt a

theorem sfun_wpt {z : ℂ} (hz : ‖z‖ = 1) (a : ℕ) :
    sfun z (wpt z a) = ((((1024:ℝ) ^ a) ^ 2 : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  unfold sfun wpt tpt
  have hc := cpos a
  set c : ℝ := ((1024:ℝ) ^ a) ^ 2
  have h1 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast (show c + 1 ≠ 0 by linarith)
  push_cast
  field_simp
  ring

theorem wpt_tendsto (z : ℂ) : Tendsto (fun a => wpt z a) atTop (𝓝 z) := by
  have h : Tendsto (fun a : ℕ => tpt a) atTop (𝓝 1) := by
    have hc : Tendsto (fun a : ℕ => ((1024:ℝ) ^ a) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h2 : Tendsto (fun a : ℕ => 2 / (((1024:ℝ) ^ a) ^ 2 + 1)) atTop (𝓝 0) :=
      (hc.atTop_add tendsto_const_nhds).const_div_atTop 2
    have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h2
    rw [sub_zero] at h3
    refine h3.congr fun a => ?_
    unfold tpt; have := cpos a; field_simp; ring
  have := (Complex.continuous_ofReal.tendsto 1).comp h
  have h4 := this.const_mul z
  simp only [Complex.ofReal_one, mul_one] at h4
  exact h4

theorem Ff_wpt_re {z : ℂ} (hz : ‖z‖ = 1) (A : Set ℕ) {a : ℕ} (ha : a ∈ A) :
    1 ≤ (Ff A z (wpt z a)).re := by
  unfold Ff
  rw [sfun_wpt hz a]
  set c : ℝ := ((1024:ℝ) ^ a) ^ 2
  have hc := cpos a
  have hs : (0:ℝ) ≤ ((c : ℂ)).re := by simp; linarith
  have hs0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by linarith)
  have hsum := (ind_summable hs hs0 A).of_norm
  unfold fA
  rw [Complex.re_tsum hsum]
  have hre : ∀ n, (A.indicator (bt (c : ℂ)) n).re =
      A.indicator (fun n => 4 * ((1024:ℝ) ^ n) ^ 2 * c / (c + ((1024:ℝ) ^ n) ^ 2) ^ 2) n := by
    intro n
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn]
      unfold bt
      have e : (4 * ((((1024:ℝ) ^ n) ^ 2 : ℝ) : ℂ) * (c : ℂ) / ((c : ℂ) + ((((1024:ℝ) ^ n) ^ 2 : ℝ) : ℂ)) ^ 2) =
          ((4 * ((1024:ℝ) ^ n) ^ 2 * c / (c + ((1024:ℝ) ^ n) ^ 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.ofReal_re]
    · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, Complex.zero_re]
  have hsr : Summable (fun n => (A.indicator (bt (c : ℂ)) n).re) := Complex.reCLM.summable hsum
  calc (1:ℝ) = (A.indicator (bt (c : ℂ)) a).re := by
        rw [hre, Set.indicator_of_mem ha]
        change (1:ℝ) = 4 * c * c / (c + c) ^ 2
        have : 0 < c := by linarith
        field_simp; ring
    _ ≤ ∑' n, (A.indicator (bt (c : ℂ)) n).re := by
        refine hsr.le_tsum a (fun n _ => ?_)
        rw [hre]
        apply Set.indicator_nonneg
        intro n _; positivity

/-- the element of `Hinf` -/
noncomputable def gA (A : Set ℕ) (z : ℂ) (hz : ‖z‖ = 1) : Hinf :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun w : Disk => Ff A z w)
    ((Ff_diff A hz).continuousOn.comp_continuous continuous_subtype_val (fun w => w.2)) 12
    (fun w => Ff_bound A hz (mem_ball_zero_iff.1 w.2)),
   ⟨Ff A z, Ff_diff A hz, fun w => rfl⟩⟩

theorem gA_apply (A : Set ℕ) (z : ℂ) (hz : ‖z‖ = 1) (w : Disk) :
    ((gA A z hz : Hinf) : BoundedContinuousFunction Disk ℂ) w = Ff A z w := rfl

/-- almost disjoint family indexed by subsets of ℕ -/
noncomputable def code (S : Set ℕ) (n : ℕ) : ℕ := by
  classical exact Encodable.encode ((List.range n).map (fun i => decide (i ∈ S)))

def AD (S : Set ℕ) : Set ℕ := Set.range (code S)

theorem code_eq {S T : Set ℕ} {n m : ℕ} (h : code S n = code T m) :
    n = m ∧ ∀ i < n, (i ∈ S ↔ i ∈ T) := by
  classical
  unfold code at h
  have hl := Encodable.encode_injective h
  have hlen := congrArg List.length hl
  simp only [List.length_map, List.length_range] at hlen
  refine ⟨hlen, fun i hi => ?_⟩
  have := congrArg (fun l => l[i]?) hl
  simp only [List.getElem?_map, List.getElem?_range hi, List.getElem?_range (hlen ▸ hi),
    Option.map_some, Option.some.injEq, decide_eq_decide] at this
  exact this

theorem AD_infinite (S : Set ℕ) : (AD S).Infinite :=
  Set.infinite_range_of_injective fun n m h => (code_eq h).1

theorem AD_inter {S T : Set ℕ} (hST : S ≠ T) : ∃ F : Finset ℕ, AD S ∩ AD T ⊆ ↑F := by
  obtain ⟨i0, hi0⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra h; push_neg at h; exact hST (Set.ext h)
  refine ⟨(Finset.range (i0 + 1)).image (code S), ?_⟩
  rintro x ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  have hm' := code_eq hm
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  refine ⟨n, ?_, rfl⟩
  by_contra hn
  exact hi0 (hm'.2 i0 (by omega)).symm

theorem final_main : ∀ (ι : Hinf), (∀ w : Disk, (ι : BoundedContinuousFunction Disk ℂ) w = (w : ℂ)) →
    ∀ z : ℂ, ‖z‖ = 1 → ¬ TopologicalSpace.SeparableSpace (fiber ι z) := by
  intro ι hι z hz hsep
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (fiber ι z)
  set g : Set ℕ → Hinf := fun S => gA (AD S) z hz
  set U : Set ℕ → Set (fiber ι z) := fun S => {φ | 1 / 2 < ((φ : WeakDual.characterSpace ℂ Hinf) (g S)).re}
  have hUo : ∀ S, IsOpen (U S) := by
    intro S
    apply isOpen_lt continuous_const
    exact Complex.continuous_re.comp ((WeakDual.eval_continuous (g S)).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hUn : ∀ S, (U S).Nonempty := by
    intro S
    let w : ℕ → Disk := fun n => ⟨wpt z n, by simpa using wpt_norm hz n⟩
    obtain ⟨φ, hφ, hre⟩ := exists_char ι hι z w (wpt_tendsto z) (AD S) (AD_infinite S)
    refine ⟨⟨φ, hφ⟩, ?_⟩
    have := hre (g S) 1 (fun n hn => by
      rw [gA_apply]; exact Ff_wpt_re hz (AD S) hn)
    show 1 / 2 < (φ (g S)).re
    linarith
  have hpick : ∀ S, ∃ d ∈ D, d ∈ U S := fun S => hDd.exists_mem_open (hUo S) (hUn S)
  choose d hdD hdU using hpick
  have hinj : Function.Injective d := by
    intro S T hST
    by_contra hne
    obtain ⟨F, hF⟩ := AD_inter hne
    obtain ⟨δ, hδ, hnear⟩ := Ff_near (AD S) (AD T) F hF hz
    set φ : WeakDual.characterSpace ℂ Hinf := (d S : WeakDual.characterSpace ℂ Hinf)
    have hφ : φ ∈ fiber ι z := (d S).2
    have h1 : 1 / 2 < (φ (g S)).re := hdU S
    have h2 : 1 / 2 < (φ (g T)).re := by
      have := hdU T; rw [← hST] at this; exact this
    have hb := fiber_bound ι hι z hz φ hφ (g S * g T) δ (13 / 64) hδ (fun w hw => by
      have e : ((g S * g T : Hinf) : BoundedContinuousFunction Disk ℂ) w =
          Ff (AD S) z w * Ff (AD T) z w := rfl
      rw [e]; exact hnear w (mem_ball_zero_iff.1 w.2) hw)
    rw [map_mul, norm_mul] at hb
    have a1 : 1 / 2 < ‖φ (g S)‖ := h1.trans_le (Complex.re_le_norm _)
    have a2 : 1 / 2 < ‖φ (g T)‖ := h2.trans_le (Complex.re_le_norm _)
    nlinarith
  have hcount : Countable (Set ℕ) := by
    have : Countable D := hDc.to_subtype
    exact Function.Injective.countable (f := fun S => (⟨d S, hdD S⟩ : D))
      (fun S T h => hinj (congrArg Subtype.val h))
  obtain ⟨f, hf⟩ := hcount.exists_injective_nat
  exact Function.cantor_injective f hf

end BumpPart

end OMA.Aux417952

theorem OMA.solution : type_of% @OMA.S_mo_417952.main := OMA.Aux417952.final_main
