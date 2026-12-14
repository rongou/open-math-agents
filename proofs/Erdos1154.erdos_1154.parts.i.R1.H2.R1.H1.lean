import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Small Ambient Set with High-Dimensional Ring-Extension Fibers

Given `0 < x < 1`, define the dyadic well-approximable set
`D x = {z : ℝ | ∀ M, ∃ k ≥ M, ∃ p : ℤ, |z - p / 2^k| ≤ (2^k)^(-(1 / x))}`.

1. `dimH (D x) ≤ ENNReal.ofReal x`: on each unit interval `[a, a + 1]`, covering by
   the dyadic intervals of scale `k ≥ M` gives a geometric series `∑ (2^(1 - s/x))^k`
   that converges for every `s > x`, so `μH[s] (D x ∩ [a, a + 1]) < ∞`.
2. `((⊥ : Subring ℝ) : Set ℝ) ⊆ D x`: every integer `n` has exact approximation
   `p = n * 2^k` at every scale `k`.
3. For every countable subring `R ⊆ D x`, enumerate all nonconstant polynomials over `R`
   with infinite repetition and construct a nested Cantor family of equal-length closed
   intervals avoiding the critical points of the next polynomial before choosing a huge
   dyadic scale `2^k`. A finite combinatorial mass-distribution bound on compact covers
   shows `μH[s] K > 0` for every `0 < s < x`, hence `ENNReal.ofReal x ≤ dimH K`.
-/

namespace Erdos1154H1

open Set MeasureTheory Filter Polynomial
open scoped ENNReal NNReal Topology

private def D (x : ℝ) : Set ℝ :=
  {z : ℝ | ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧ ∃ p : ℤ,
    |z - (p : ℝ) / (2 : ℝ) ^ k| ≤ ((2 : ℝ) ^ k) ^ (-(1 / x))}

private lemma bot_subset_D {x : ℝ} (_hx : 0 < x) :
    ((⊥ : Subring ℝ) : Set ℝ) ⊆ D x := by
  intro z hz M
  rw [SetLike.mem_coe, Subring.mem_bot] at hz
  obtain ⟨n, rfl⟩ := hz
  refine ⟨M, le_rfl, n * (2 ^ M : ℤ), ?_⟩
  have h2 : ((2 : ℝ) ^ M) ≠ 0 := by positivity
  have hcast : ((n * (2 ^ M : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ M = (n : ℝ) := by
    push_cast
    exact mul_div_cancel_right₀ (n : ℝ) h2
  rw [hcast, sub_self, abs_zero]
  exact Real.rpow_nonneg (by positivity) _

private lemma rpow_neg_inv_eq {x : ℝ} (k : ℕ) :
    ((2 : ℝ) ^ k) ^ (-(1 / x)) = ((2 : ℝ) ^ (-(1 / x))) ^ k := by
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma dimH_D_inter_Icc_le {x : ℝ} (hx : 0 < x) (a : ℤ) :
    dimH (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1)) ≤ ENNReal.ofReal x := by
  by_contra hlt
  push Not at hlt
  have hx_lt : ENNReal.ofReal x < dimH (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1)) := hlt
  obtain ⟨d, hxd, hd_lt⟩ : ∃ d : ℝ≥0, x < (d : ℝ) ∧ (d : ℝ≥0∞) < dimH (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1)) := by
    cases hdim : dimH (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1)) with
    | top =>
      let d : ℝ≥0 := ⟨x + 1, by linarith⟩
      exact ⟨d, by change x < x + 1; linarith, ENNReal.coe_lt_top⟩
    | coe r =>
      rw [hdim] at hx_lt
      have hxr : x < (r : ℝ) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hx.le, ENNReal.coe_lt_coe] at hx_lt
        exact hx_lt
      let d : ℝ≥0 := ⟨(x + (r : ℝ)) / 2, by linarith [r.2]⟩
      refine ⟨d, by change x < (x + (r : ℝ)) / 2; linarith, ?_⟩
      rw [ENNReal.coe_lt_coe]
      change (x + (r : ℝ)) / 2 < (r : ℝ)
      linarith
  have hd_pos : 0 < (d : ℝ) := lt_trans hx hxd
  have hs_ne_top : μH[(d : ℝ)] (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1)) ≠ ⊤ := by
    let ρ : ℕ → ℝ := fun k => ((2 : ℝ) ^ k) ^ (-(1 / x))
    have hρ_pos (k : ℕ) : 0 < ρ k := Real.rpow_pos_of_pos (by positivity) _
    have hρ_le_one (k : ℕ) : ρ k ≤ 1 := by
      dsimp only [ρ]
      rw [rpow_neg_inv_eq]
      have h2le : (2 : ℝ) ^ (-(1 / x)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          have : 0 < 1 / x := one_div_pos.mpr hx
          linarith)
      exact pow_le_one₀ (Real.rpow_nonneg (by positivity) _) h2le
    have hρ_anti : Antitone ρ := by
      intro i j hij
      dsimp only [ρ]
      rw [rpow_neg_inv_eq, rpow_neg_inv_eq]
      have h2le : (2 : ℝ) ^ (-(1 / x)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          have : 0 < 1 / x := one_div_pos.mpr hx
          linarith)
      exact pow_le_pow_of_le_one (Real.rpow_nonneg (by positivity) _) h2le hij
    have hρ_tendsto : Tendsto (fun M : ℕ => ENNReal.ofReal (2 * ρ M)) atTop (𝓝 0) := by
      have h2lt : (2 : ℝ) ^ (-(1 / x)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
          have : 0 < 1 / x := one_div_pos.mpr hx
          linarith)
      have ht1 : Tendsto (fun M : ℕ => ((2 : ℝ) ^ (-(1 / x))) ^ M) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by positivity) _) h2lt
      have ht2 : Tendsto (fun M : ℕ => 2 * ρ M) atTop (𝓝 0) := by
        have hmul := ht1.const_mul 2
        rw [mul_zero] at hmul
        exact hmul.congr (fun M => by dsimp only [ρ]; rw [rpow_neg_inv_eq])
      have ht3 := (ENNReal.continuous_ofReal.tendsto 0).comp ht2
      rw [ENNReal.ofReal_zero] at ht3
      exact ht3
    let idx (k : ℕ) := Finset.Icc ((a - 1) * (2 ^ k : ℤ)) ((a + 2) * (2 ^ k : ℤ))
    let cover (M : ℕ) (i : Σ k : {k : ℕ // M ≤ k}, {p : ℤ // p ∈ idx k.1}) : Set ℝ :=
      Icc ((i.2.1 : ℝ) / (2 : ℝ) ^ i.1.1 - ρ i.1.1) ((i.2.1 : ℝ) / (2 : ℝ) ^ i.1.1 + ρ i.1.1)
    have hcov_diam (M : ℕ) (i : Σ k : {k : ℕ // M ≤ k}, {p : ℤ // p ∈ idx k.1}) :
        Metric.ediam (cover M i) ≤ ENNReal.ofReal (2 * ρ M) := by
      dsimp only [cover]
      rw [Real.ediam_Icc]
      have hsub : ((i.2.1 : ℝ) / (2 : ℝ) ^ i.1.1 + ρ i.1.1) -
          ((i.2.1 : ℝ) / (2 : ℝ) ^ i.1.1 - ρ i.1.1) = 2 * ρ i.1.1 := by ring
      rw [hsub]
      exact ENNReal.ofReal_le_ofReal (by linarith [hρ_anti i.1.2])
    have hcov_sub (M : ℕ) : D x ∩ Icc (a : ℝ) ((a : ℝ) + 1) ⊆ ⋃ i, cover M i := by
      intro z ⟨hzD, hza1, hza2⟩
      obtain ⟨k, hkM, p, hp⟩ := hzD M
      have hp_mem : p ∈ idx k := by
        dsimp only [idx]
        rw [Finset.mem_Icc]
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hlo : (a : ℝ) - 1 ≤ (p : ℝ) / (2 : ℝ) ^ k := by
          have := (abs_sub_le_iff.mp hp).1
          linarith [hρ_le_one k]
        have hhi : (p : ℝ) / (2 : ℝ) ^ k ≤ (a : ℝ) + 2 := by
          have := (abs_sub_le_iff.mp hp).2
          linarith [hρ_le_one k]
        constructor
        · have h1 : ((a : ℝ) - 1) * (2 : ℝ) ^ k ≤ (p : ℝ) := (le_div_iff₀ h2k).mp hlo
          exact_mod_cast (show (((a - 1) * (2 ^ k : ℤ) : ℤ) : ℝ) ≤ (p : ℝ) by
            push_cast; linarith)
        · have h2 : (p : ℝ) ≤ ((a : ℝ) + 2) * (2 : ℝ) ^ k := (div_le_iff₀ h2k).mp hhi
          exact_mod_cast (show (p : ℝ) ≤ (((a + 2) * (2 ^ k : ℤ) : ℤ) : ℝ) by
            push_cast; linarith)
      refine mem_iUnion.mpr ⟨⟨⟨k, hkM⟩, ⟨p, hp_mem⟩⟩, ?_⟩
      dsimp only [cover]
      rw [mem_Icc]
      have habs := abs_sub_le_iff.mp hp
      constructor <;> linarith
    have hle := Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1))
      (fun M => ENNReal.ofReal (2 * ρ M)) hρ_tendsto cover
      (Eventually.of_forall hcov_diam) (Eventually.of_forall hcov_sub)
    let r : ℝ := (2 : ℝ) ^ (1 - (d : ℝ) / x)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
    have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      have : 1 < (d : ℝ) / x := (one_lt_div hx).mpr hxd
      linarith)
    let B : ℝ := 4 * (2 : ℝ) ^ (d : ℝ) / (1 - r)
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      have : 0 < 1 - r := by linarith
      positivity
    have hterm_le (M : ℕ) :
        (∑' i : Σ k : {k : ℕ // M ≤ k}, {p : ℤ // p ∈ idx k.1},
          Metric.ediam (cover M i) ^ (d : ℝ)) ≤ ENNReal.ofReal B := by
      rw [ENNReal.tsum_sigma']
      have hinner (k : {k : ℕ // M ≤ k}) :
          (∑' p : {p : ℤ // p ∈ idx k.1}, Metric.ediam (cover M ⟨k, p⟩) ^ (d : ℝ)) ≤
            ENNReal.ofReal (4 * (2 : ℝ) ^ (d : ℝ) * r ^ k.1) := by
        rw [tsum_fintype]
        have hcard : Fintype.card {p : ℤ // p ∈ idx k.1} ≤ 4 * 2 ^ k.1 := by
          rw [Fintype.card_coe]
          dsimp only [idx]
          rw [Int.card_Icc]
          have h2p : (1 : ℤ) ≤ (2 ^ k.1 : ℤ) := by
            have : 1 ≤ 2 ^ k.1 := Nat.one_le_two_pow
            exact_mod_cast this
          have hsub : (a + 2) * (2 ^ k.1 : ℤ) + 1 - (a - 1) * (2 ^ k.1 : ℤ) =
              3 * (2 ^ k.1 : ℤ) + 1 := by ring
          rw [hsub]
          have h2eq : (2 ^ k.1 : ℤ) = ((2 ^ k.1 : ℕ) : ℤ) := by push_cast; rfl
          have hle4 : (3 * (2 ^ k.1 : ℤ) + 1).toNat ≤ 4 * 2 ^ k.1 := by rw [h2eq]; omega
          exact hle4
        have hdiam_eq (p : {p : ℤ // p ∈ idx k.1}) :
            Metric.ediam (cover M ⟨k, p⟩) ^ (d : ℝ) = ENNReal.ofReal ((2 * ρ k.1) ^ (d : ℝ)) := by
          dsimp only [cover]
          rw [Real.ediam_Icc]
          have hsub : ((p.1 : ℝ) / (2 : ℝ) ^ k.1 + ρ k.1) -
              ((p.1 : ℝ) / (2 : ℝ) ^ k.1 - ρ k.1) = 2 * ρ k.1 := by ring
          rw [hsub, ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos.le]
        simp_rw [hdiam_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc
          (Fintype.card {p : ℤ // p ∈ idx k.1} : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ k.1) ^ (d : ℝ))
              ≤ ((4 * 2 ^ k.1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ k.1) ^ (d : ℝ)) := by
                gcongr
          _ = ENNReal.ofReal ((4 * (2 : ℝ) ^ k.1) * (2 * ρ k.1) ^ (d : ℝ)) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                push_cast
                rfl
          _ = ENNReal.ofReal (4 * (2 : ℝ) ^ (d : ℝ) * r ^ k.1) := by
                congr 1
                rw [Real.mul_rpow (by positivity) (hρ_pos k.1).le]
                have hrpow : (2 : ℝ) ^ k.1 * (ρ k.1) ^ (d : ℝ) = r ^ k.1 := by
                  dsimp only [ρ, r]
                  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k.1),
                    ← Real.rpow_natCast (2 : ℝ) k.1,
                    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                    ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
                    ← Real.rpow_natCast ((2 : ℝ) ^ (1 - (d : ℝ) / x)) k.1,
                    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
                  congr 1
                  ring
                calc
                  4 * (2 : ℝ) ^ k.1 * ((2 : ℝ) ^ (d : ℝ) * (ρ k.1) ^ (d : ℝ))
                      = 4 * (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ k.1 * (ρ k.1) ^ (d : ℝ)) := by ring
                  _ = 4 * (2 : ℝ) ^ (d : ℝ) * r ^ k.1 := by rw [hrpow]
      calc
        (∑' k : {k : ℕ // M ≤ k},
          ∑' p : {p : ℤ // p ∈ idx k.1}, Metric.ediam (cover M ⟨k, p⟩) ^ (d : ℝ))
            ≤ ∑' k : {k : ℕ // M ≤ k}, ENNReal.ofReal (4 * (2 : ℝ) ^ (d : ℝ) * r ^ k.1) :=
              ENNReal.tsum_le_tsum hinner
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * (2 : ℝ) ^ (d : ℝ) * r ^ k) :=
              ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
        _ = ENNReal.ofReal (∑' k : ℕ, 4 * (2 : ℝ) ^ (d : ℝ) * r ^ k) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
              exact (hasSum_geometric_of_lt_one hr_pos.le hr_lt).mul_left _ |>.summable
        _ = ENNReal.ofReal B := by
              congr 1
              rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
              dsimp only [B]
              ring
    have hlim : liminf (fun M => ∑' i, Metric.ediam (cover M i) ^ (d : ℝ)) atTop ≤
        ENNReal.ofReal B := by
      calc
        liminf (fun M => ∑' i, Metric.ediam (cover M i) ^ (d : ℝ)) atTop
            ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
              liminf_le_liminf (Eventually.of_forall hterm_le)
        _ = ENNReal.ofReal B := liminf_const _
    exact ne_of_lt ((hle.trans hlim).trans_lt ENNReal.ofReal_lt_top)
  exact not_le_of_gt hd_lt (dimH_le_of_hausdorffMeasure_ne_top hs_ne_top)

private lemma dimH_D_le {x : ℝ} (hx : 0 < x) : dimH (D x) ≤ ENNReal.ofReal x := by
  have hsub : D x ⊆ ⋃ a : ℤ, (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1)) := by
    intro z hz
    refine mem_iUnion.mpr ⟨⌊z⌋, hz, Int.floor_le z, (Int.lt_floor_add_one z).le⟩
  calc
    dimH (D x) ≤ dimH (⋃ a : ℤ, (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1))) := dimH_mono hsub
    _ = ⨆ a : ℤ, dimH (D x ∩ Icc (a : ℝ) ((a : ℝ) + 1)) := dimH_iUnion _
    _ ≤ ENNReal.ofReal x := iSup_le (dimH_D_inter_Icc_le hx)

private lemma mem_closure_insert_eq_eval {R : Subring ℝ} {y z : ℝ}
    (hz : z ∈ Subring.closure (insert y (R : Set ℝ))) :
    ∃ p : Polynomial ℝ, (∀ i, p.coeff i ∈ R) ∧ p.eval y = z := by
  refine Subring.closure_induction (p := fun w _ => ∃ p : Polynomial ℝ, (∀ i, p.coeff i ∈ R) ∧ p.eval y = w)
    ?_ ?_ ?_ ?_ ?_ ?_ hz
  · intro w hw
    rcases mem_insert_iff.mp hw with rfl | hwR
    · refine ⟨Polynomial.X, fun i => ?_, Polynomial.eval_X⟩
      rw [Polynomial.coeff_X]
      split_ifs
      · exact R.one_mem
      · exact R.zero_mem
    · refine ⟨Polynomial.C w, fun i => ?_, Polynomial.eval_C⟩
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hwR
      · exact R.zero_mem
  · refine ⟨0, fun i => by simp [R.zero_mem], by simp⟩
  · refine ⟨1, fun i => ?_, by simp⟩
    rw [Polynomial.coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  · rintro _ _ _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, fun i => by rw [Polynomial.coeff_add]; exact R.add_mem (hp i) (hq i),
      by rw [Polynomial.eval_add]⟩
  · rintro _ _ ⟨p, hp, rfl⟩
    exact ⟨-p, fun i => by rw [Polynomial.coeff_neg]; exact R.neg_mem (hp i),
      by rw [Polynomial.eval_neg]⟩
  · rintro _ _ _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine ⟨p * q, fun i => ?_, by rw [Polynomial.eval_mul]⟩
    rw [Polynomial.coeff_mul]
    exact R.sum_mem (fun k _ => R.mul_mem (hp k.1) (hq k.2))

private lemma countable_poly_over_subring {R : Subring ℝ} (hR : (R : Set ℝ).Countable) :
    {p : Polynomial ℝ | (∀ i, p.coeff i ∈ R) ∧ 1 ≤ p.natDegree}.Countable := by
  have : Countable R := hR.to_subtype
  have hcount_poly : Countable (Polynomial R) := by
    have hinj : Function.Injective (fun q : Polynomial R =>
        q.support.image (fun i => (i, q.coeff i))) := by
      intro q₁ q₂ h
      dsimp only at h
      apply Polynomial.ext
      intro i
      by_cases h1 : i ∈ q₁.support
      · have hm : (i, q₁.coeff i) ∈ q₂.support.image (fun j => (j, q₂.coeff j)) := by
          rw [← h]; exact Finset.mem_image_of_mem _ h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        obtain ⟨rfl, hc⟩ := Prod.mk.inj hj
        exact hc.symm
      · by_cases h2 : i ∈ q₂.support
        · have hm : (i, q₂.coeff i) ∈ q₁.support.image (fun j => (j, q₁.coeff j)) := by
            rw [h]; exact Finset.mem_image_of_mem _ h2
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
          obtain ⟨rfl, hc⟩ := Prod.mk.inj hj
          exact hc
        · rw [Polynomial.notMem_support_iff.mp h1, Polynomial.notMem_support_iff.mp h2]
    exact hinj.countable
  have hsub : {p : Polynomial ℝ | (∀ i, p.coeff i ∈ R) ∧ 1 ≤ p.natDegree} ⊆
      range (Polynomial.map R.subtype) := by
    intro p ⟨hp, _⟩
    let q : Polynomial R :=
      ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i ⟨p.coeff i, hp i⟩
    refine ⟨q, ?_⟩
    ext i
    rw [Polynomial.coeff_map]
    dsimp only [q]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i < p.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
      · intro j hj
        have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
        simp [hji]
  exact (Set.countable_range _).mono hsub

private lemma exists_poly_seq {R : Subring ℝ} (hR : (R : Set ℝ).Countable) :
    ∃ f : ℕ → Polynomial ℝ,
      (∀ m, 1 ≤ (f m).natDegree) ∧
      ∀ p : Polynomial ℝ, (∀ i, p.coeff i ∈ R) → 1 ≤ p.natDegree →
        ∀ M : ℕ, ∃ m ≥ M, f m = p := by
  let S : Set (Polynomial ℝ) := {p : Polynomial ℝ | (∀ i, p.coeff i ∈ R) ∧ 1 ≤ p.natDegree}
  have hS_ne : S.Nonempty := by
    refine ⟨Polynomial.X, fun i => ?_, by simp⟩
    rw [Polynomial.coeff_X]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  obtain ⟨g, hg⟩ := (countable_poly_over_subring hR).exists_eq_range hS_ne
  refine ⟨fun m => g (Nat.unpair m).1, ?_, ?_⟩
  · intro m
    have hmem : g (Nat.unpair m).1 ∈ S := by dsimp only [S]; rw [hg]; exact mem_range_self _
    exact hmem.2
  · intro p hp hdeg M
    have hmem : p ∈ range g := by rw [← hg]; exact ⟨hp, hdeg⟩
    obtain ⟨n, rfl⟩ := hmem
    refine ⟨Nat.pair n M, ?_, by simp [Nat.unpair_pair]⟩
    exact Nat.right_le_pair n M

private lemma exists_disjoint_subinterval (Z : Finset ℝ) {a L : ℝ} (hL : 0 < L) :
    ∃ a' : ℝ,
      a ≤ a' ∧ a' + L / (2 * (Z.card : ℝ) + 2) ≤ a + L ∧
      Disjoint (Icc a' (a' + L / (2 * (Z.card : ℝ) + 2))) (Z : Set ℝ) := by
  let N : ℕ := Z.card + 1
  let δ : ℝ := L / (2 * (Z.card : ℝ) + 2)
  have hδ : 0 < δ := by
    dsimp only [δ]
    have : (0 : ℝ) < 2 * (Z.card : ℝ) + 2 := by positivity
    exact div_pos hL this
  let seg (j : Fin N) : Set ℝ := Icc (a + (2 * (j.1 : ℝ)) * δ) (a + (2 * (j.1 : ℝ) + 1) * δ)
  have hdisj (i j : Fin N) (hij : i ≠ j) : Disjoint (seg i) (seg j) := by
    rw [Set.disjoint_left]
    intro y hyi hyj
    dsimp only [seg] at hyi hyj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      nlinarith [hyi.2, hyj.1, h1, hδ]
    · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      nlinarith [hyj.2, hyi.1, h1, hδ]
  have hex : ∃ j : Fin N, Disjoint (seg j) (Z : Set ℝ) := by
    by_contra hall
    push Not at hall
    have hpick : ∀ j : Fin N, ∃ z ∈ Z, z ∈ seg j := by
      intro j
      obtain ⟨z, hzs, hzZ⟩ := Set.not_disjoint_iff.mp (hall j)
      exact ⟨z, hzZ, hzs⟩
    choose φ hφZ hφs using hpick
    have hinj : Function.Injective φ := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hdisj i j hne) (hφs i) (hij ▸ hφs j)
    have hcard := Fintype.card_le_of_injective (fun j : Fin N => (⟨φ j, hφZ j⟩ : {z // z ∈ Z}))
      (fun i j h => hinj (congrArg Subtype.val h))
    simp only [Fintype.card_fin, Fintype.card_coe, N] at hcard
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨a + (2 * (j.1 : ℝ)) * δ, ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ (2 * (j.1 : ℝ)) * δ := by positivity
    linarith
  · have hjle : (j.1 : ℝ) + 1 ≤ (Z.card : ℝ) + 1 := by exact_mod_cast j.2
    have hmul : (2 * (j.1 : ℝ) + 1) * δ ≤ (2 * (Z.card : ℝ) + 2) * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ.le
      linarith
    have hcancel : (2 * (Z.card : ℝ) + 2) * δ = L := by
      dsimp only [δ]
      have hpos : (2 * (Z.card : ℝ) + 2) ≠ 0 := by positivity
      exact mul_div_cancel₀ L hpos
    linarith
  · convert hj using 2
    ring

private lemma deriv_ne_zero_of_one_le_natDegree {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree) :
    p.derivative ≠ 0 := by
  intro h0
  have hdeg : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
  omega

private lemma exists_deriv_bounds_on_finset (p : Polynomial ℝ) (hp : 1 ≤ p.natDegree)
    (S : Finset ℝ) (hSne : S.Nonempty) {L : ℝ} (hL : 0 < L)
    (hdisj : ∀ a ∈ S, Disjoint (Icc a (a + L)) (p.derivative.roots.toFinset : Set ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ a ∈ S, ∀ y ∈ Icc a (a + L), c ≤ |p.derivative.eval y| ∧ |p.derivative.eval y| ≤ C := by
  let K : Set ℝ := ⋃ a ∈ S, Icc a (a + L)
  have hK_comp : IsCompact K := S.isCompact_biUnion (fun a _ => isCompact_Icc)
  have hK_ne : K.Nonempty := by
    obtain ⟨a, ha⟩ := hSne
    exact ⟨a, mem_biUnion ha ⟨le_rfl, by linarith⟩⟩
  have hcont : Continuous (fun y : ℝ => |p.derivative.eval y|) :=
    continuous_abs.comp p.derivative.continuous
  obtain ⟨y_min, hy_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  obtain ⟨y_max, hy_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont.continuousOn
  have hne0 : p.derivative.eval y_min ≠ 0 := by
    intro h0
    obtain ⟨a, ha, hyI⟩ := mem_iUnion₂.mp hy_min
    have hroot : y_min ∈ p.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (deriv_ne_zero_of_one_le_natDegree hp)]
      exact h0
    exact Set.disjoint_left.mp (hdisj a ha) hyI hroot
  have hc_pos : 0 < |p.derivative.eval y_min| := abs_pos.mpr hne0
  have hC_pos : 0 < |p.derivative.eval y_max| := lt_of_lt_of_le hc_pos (hmin hy_max)
  refine ⟨|p.derivative.eval y_min|, |p.derivative.eval y_max|, hc_pos, hC_pos, ?_⟩
  intro a ha y hy
  have hyK : y ∈ K := mem_biUnion ha hy
  exact ⟨hmin hyK, hmax hyK⟩

private lemma poly_bilipschitz {p : Polynomial ℝ} {a b c C : ℝ} (_hab : a ≤ b)
    (_hc : 0 < c)
    (hderiv : ∀ y ∈ Icc a b, c ≤ |p.derivative.eval y| ∧ |p.derivative.eval y| ≤ C) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      c * |u - v| ≤ |p.eval u - p.eval v| ∧ |p.eval u - p.eval v| ≤ C * |u - v| := by
  have hderiv_at (y : ℝ) : HasDerivAt (fun t => p.eval t) (p.derivative.eval y) y :=
    p.hasDerivAt y
  have hstep : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      c * (v - u) ≤ |p.eval v - p.eval u| ∧ |p.eval v - p.eval u| ≤ C * (v - u) := by
    intro u v hau huv hvb
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t => p.eval t) (Icc u v) := p.continuous.continuousOn
      have hdiff : ∀ t ∈ Ioo u v, HasDerivAt (fun s => p.eval s) (p.derivative.eval t) t :=
        fun t _ => hderiv_at t
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t => p.eval t)
        (fun t => p.derivative.eval t) hlt hcont hdiff
      have hξI : ξ ∈ Icc a b := ⟨le_trans hau hξ.1.le, le_trans hξ.2.le hvb⟩
      have hbd := hderiv ξ hξI
      have hvu_pos : 0 < v - u := sub_pos.mpr hlt
      have heq : p.eval v - p.eval u = p.derivative.eval ξ * (v - u) := by
        rw [hmvt, div_mul_cancel₀ _ hvu_pos.ne']
      rw [heq, abs_mul, abs_of_pos hvu_pos]
      exact ⟨mul_le_mul_of_nonneg_right hbd.1 hvu_pos.le,
        mul_le_mul_of_nonneg_right hbd.2 hvu_pos.le⟩
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · have h := hstep u v hu.1 huv hv.2
    rw [abs_sub_comm u v, abs_sub_comm (p.eval u) (p.eval v), abs_of_nonneg (sub_nonneg.mpr huv)]
    exact h
  · have h := hstep v u hv.1 hvu hu.2
    rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact h

private lemma deriv_const_sign_image {p : Polynomial ℝ} {a b c C : ℝ} (hab : a < b)
    (hc : 0 < c)
    (hderiv : ∀ y ∈ Icc a b, c ≤ |p.derivative.eval y| ∧ |p.derivative.eval y| ≤ C) :
    ∃ u v : ℝ, c * (b - a) ≤ v - u ∧
      Icc u v ⊆ (fun t => p.eval t) '' Icc a b ∧
      ((p.eval a = u ∧ p.eval b = v) ∨ (p.eval a = v ∧ p.eval b = u)) := by
  have hne0 (y : ℝ) (hy : y ∈ Icc a b) : p.derivative.eval y ≠ 0 := by
    have := (hderiv y hy).1
    exact abs_pos.mp (lt_of_lt_of_le hc this)
  have hcont_d : ContinuousOn (fun t => p.derivative.eval t) (Icc a b) :=
    p.derivative.continuous.continuousOn
  have hcont_p : ContinuousOn (fun t => p.eval t) (Icc a b) := p.continuous.continuousOn
  have hconn : IsPreconnected (Icc a b) := isPreconnected_Icc
  have himg : IsPreconnected ((fun t => p.eval t) '' Icc a b) := hconn.image _ hcont_p
  have hbi := poly_bilipschitz hab.le hc hderiv a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩
  have hab_abs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
  rcases le_or_gt (p.eval a) (p.eval b) with hle | hgt
  · refine ⟨p.eval a, p.eval b, ?_, himg.Icc_subset (mem_image_of_mem _ ⟨le_rfl, hab.le⟩)
        (mem_image_of_mem _ ⟨hab.le, le_rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
    have h1 := hbi.1
    rw [hab_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h1
    exact h1
  · refine ⟨p.eval b, p.eval a, ?_, himg.Icc_subset (mem_image_of_mem _ ⟨hab.le, le_rfl⟩)
        (mem_image_of_mem _ ⟨le_rfl, hab.le⟩), Or.inr ⟨rfl, rfl⟩⟩
    have h1 := hbi.1
    rw [hab_abs, abs_of_pos (sub_pos.mpr hgt)] at h1
    exact h1

private lemma exists_children_in_interval {p : Polynomial ℝ} {a L c C q rlen : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hC : 0 < C) (hq : 0 < q) (hrlen : 0 < rlen)
    (hderiv : ∀ y ∈ Icc a (a + L), c ≤ |p.derivative.eval y| ∧ |p.derivative.eval y| ≤ C)
    (hsmall_r : 2 * rlen ≤ c * L / 4)
    (hsmall_q : 4 / q ≤ c * L / 4)
    (hgap_r : rlen ≤ 2 / q)
    (M : ℕ) (hM : (M : ℝ) ≤ c * L * q / 4) :
    let L' := rlen / (2 * C)
    let G' := 1 / (C * q)
    ∃ B : Finset ℝ,
      B.card = M ∧
      (∀ b ∈ B, a ≤ b ∧ b + L' ≤ a + L) ∧
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → L' + G' ≤ |b₁ - b₂|) ∧
      (∀ b ∈ B, ∀ y ∈ Icc b (b + L'), ∃ z : ℤ, |p.eval y - (z : ℝ) / q| ≤ rlen) := by
  intro L' G'
  obtain ⟨u, v, huv_len, huv_img, huv_ends⟩ :=
    deriv_const_sign_image (by linarith : a < a + L) hc hderiv
  have huv_len' : c * L ≤ v - u := by linarith
  let j0 : ℤ := ⌈(u + rlen) * q / 2⌉
  have hj0_lo : u + rlen ≤ (2 * (j0 : ℝ)) / q := by
    have h1 : (u + rlen) * q / 2 ≤ (j0 : ℝ) := Int.le_ceil _
    have h2 : (u + rlen) * q ≤ 2 * (j0 : ℝ) := by linarith
    exact (le_div_iff₀ hq).mpr h2
  have hj0_hi : (2 * (j0 : ℝ)) / q < u + rlen + 2 / q := by
    have h1 : (j0 : ℝ) < (u + rlen) * q / 2 + 1 := Int.ceil_lt_add_one _
    have h2 : 2 * (j0 : ℝ) < (u + rlen) * q + 2 := by linarith
    calc
      (2 * (j0 : ℝ)) / q < ((u + rlen) * q + 2) / q := div_lt_div_of_pos_right h2 hq
      _ = u + rlen + 2 / q := by field_simp [hq.ne']
  have hval_mem (i : Fin M) : (2 * ((j0 + (i.1 : ℤ)) : ℝ)) / q ∈ Icc (u + rlen) (v - rlen) := by
    constructor
    · have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
      have : (2 * (j0 : ℝ)) / q ≤ (2 * ((j0 + (i.1 : ℤ)) : ℝ)) / q := by
        apply div_le_div_of_nonneg_right _ hq.le
        push_cast
        linarith
      linarith
    · have hi_lt : (i.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.2
      have h2i' : (2 * (i.1 : ℝ)) / q ≤ (2 * (M : ℝ)) / q := by
        apply div_le_div_of_nonneg_right _ hq.le
        linarith
      have hMq : (2 * (M : ℝ)) / q ≤ c * L / 2 := by
        rw [div_le_iff₀ hq]
        linarith
      have hstep : (2 * ((j0 + (i.1 : ℤ)) : ℝ)) / q = (2 * (j0 : ℝ)) / q + (2 * (i.1 : ℝ)) / q := by
        push_cast; ring
      rw [hstep]
      have h2q : 2 / q ≤ c * L / 8 := by
        have hhalf : 2 / q = (4 / q) / 2 := by ring
        linarith
      linarith [hj0_hi, h2i', hMq, h2q, hsmall_r, huv_len']
  have hex_y (i : Fin M) : ∃ y ∈ Icc a (a + L), p.eval y = (2 * ((j0 + (i.1 : ℤ)) : ℝ)) / q := by
    have hmem := hval_mem i
    exact huv_img ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  choose ys hys_mem hys_eq using hex_y
  have hbi := poly_bilipschitz (by linarith : a ≤ a + L) hc hderiv
  have hL'_pos : 0 < L' := by dsimp only [L']; positivity
  have hL'_le_G' : L' ≤ G' := by
    dsimp only [L', G']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : rlen * q ≤ 2 := (le_div_iff₀ hq).mp hgap_r
    nlinarith
  let bs : Fin M → ℝ := fun i => ys i - L' / 2
  have hbs_sep (i₁ i₂ : Fin M) (hne : i₁ ≠ i₂) : L' + G' ≤ |bs i₁ - bs i₂| := by
    have hdiff_bs : bs i₁ - bs i₂ = ys i₁ - ys i₂ := by dsimp only [bs]; ring
    rw [hdiff_bs]
    have hpe : |p.eval (ys i₁) - p.eval (ys i₂)| = (2 * |(i₁.1 : ℝ) - (i₂.1 : ℝ)|) / q := by
      rw [hys_eq i₁, hys_eq i₂]
      have hsub : (2 * ((j0 + (i₁.1 : ℤ)) : ℝ)) / q - (2 * ((j0 + (i₂.1 : ℤ)) : ℝ)) / q =
          (2 * ((i₁.1 : ℝ) - (i₂.1 : ℝ))) / q := by push_cast; ring
      rw [hsub, abs_div, abs_of_pos hq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1le : (1 : ℝ) ≤ |(i₁.1 : ℝ) - (i₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have h2q : 2 / q ≤ |p.eval (ys i₁) - p.eval (ys i₂)| := by
      rw [hpe]
      exact div_le_div_of_nonneg_right (by linarith) hq.le
    have hlip := (hbi (ys i₁) (hys_mem i₁) (ys i₂) (hys_mem i₂)).2
    have hysep : 2 / (C * q) ≤ |ys i₁ - ys i₂| := by
      rw [div_le_iff₀ (by positivity)]
      have h2le : 2 ≤ C * |ys i₁ - ys i₂| * q := by
        have := (div_le_iff₀ hq).mp (h2q.trans hlip)
        linarith
      linarith
    have h2G : L' + G' ≤ 2 / (C * q) := by
      have : 2 * G' = 2 / (C * q) := by dsimp only [G']; ring
      linarith
    exact h2G.trans hysep
  have hbs_inj : Function.Injective bs := by
    intro i₁ i₂ h
    by_contra hne
    have hpos : 0 < L' + G' := by dsimp only [L', G']; positivity
    have hsep := hbs_sep i₁ i₂ hne
    rw [h, sub_self, abs_zero] at hsep
    linarith
  have hbs_in (i : Fin M) : a ≤ bs i ∧ bs i + L' ≤ a + L := by
    have hval := hval_mem i
    have ha_dist : rlen ≤ |p.eval (ys i) - p.eval a| := by
      rw [hys_eq i]
      rcases huv_ends with ⟨ha_u, _⟩ | ⟨ha_v, _⟩
      · rw [ha_u, abs_of_nonneg (by linarith [hval.1])]; linarith [hval.1]
      · rw [ha_v, abs_sub_comm, abs_of_nonneg (by linarith [hval.2])]; linarith [hval.2]
    have hb_dist : rlen ≤ |p.eval (ys i) - p.eval (a + L)| := by
      rw [hys_eq i]
      rcases huv_ends with ⟨_, hb_v⟩ | ⟨_, hb_u⟩
      · rw [hb_v, abs_sub_comm, abs_of_nonneg (by linarith [hval.2])]; linarith [hval.2]
      · rw [hb_u, abs_of_nonneg (by linarith [hval.1])]; linarith [hval.1]
    have hlip_a := (hbi (ys i) (hys_mem i) a ⟨le_rfl, by linarith⟩).2
    have hlip_b := (hbi (ys i) (hys_mem i) (a + L) ⟨by linarith, le_rfl⟩).2
    have hya : L' / 2 ≤ ys i - a := by
      have h1 : rlen / C ≤ |ys i - a| := (div_le_iff₀ hC).mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr (hys_mem i).1)] at h1
      have : L' / 2 ≤ rlen / C := by
        dsimp only [L']; rw [div_div]
        exact div_le_div_of_nonneg_left hrlen.le hC (by linarith)
      linarith
    have hyb : L' / 2 ≤ (a + L) - ys i := by
      have h1 : rlen / C ≤ |ys i - (a + L)| := (div_le_iff₀ hC).mpr (by linarith)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hys_mem i).2)] at h1
      have : L' / 2 ≤ rlen / C := by
        dsimp only [L']; rw [div_div]
        exact div_le_div_of_nonneg_left hrlen.le hC (by linarith)
      linarith
    dsimp only [bs]
    constructor <;> linarith
  refine ⟨Finset.univ.image bs, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hbs_inj, Finset.card_univ, Fintype.card_fin]
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact hbs_in i
  · intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb₂
    exact hbs_sep i₁ i₂ (fun h => hne (congrArg bs h))
  · intro b hb y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    have hyI : y ∈ Icc a (a + L) := ⟨le_trans (hbs_in i).1 hy.1, le_trans hy.2 (hbs_in i).2⟩
    have hydist : |y - ys i| ≤ L' / 2 := by
      dsimp only [bs] at hy
      exact abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hlip := (hbi y hyI (ys i) (hys_mem i)).2
    refine ⟨2 * (j0 + (i.1 : ℤ)), ?_⟩
    have hcast : ((2 * (j0 + (i.1 : ℤ)) : ℤ) : ℝ) / q = p.eval (ys i) := by
      rw [hys_eq i]; push_cast; ring
    rw [hcast]
    have hCL : C * (L' / 2) = rlen / 4 := by dsimp only [L']; field_simp [hC.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hydist hC.le]

private noncomputable def stageExp (x : ℝ) (m : ℕ) : ℝ :=
  x - min (x / 2) (1 / ((m : ℝ) + 1))

private lemma stageExp_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : 0 < stageExp x m := by
  dsimp only [stageExp]
  have : min (x / 2) (1 / ((m : ℝ) + 1)) ≤ x / 2 := min_le_left _ _
  linarith

private lemma stageExp_lt {x : ℝ} (hx : 0 < x) (m : ℕ) : stageExp x m < x := by
  dsimp only [stageExp]
  have h1 : 0 < x / 2 := by linarith
  have h2 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hmin : 0 < min (x / 2) (1 / ((m : ℝ) + 1)) := lt_min h1 h2
  linarith

private structure Stage (x : ℝ) (f : ℕ → Polynomial ℝ) (m : ℕ) where
  pts : Finset ℝ
  len : ℝ
  gap : ℝ
  c : ℝ
  C : ℝ
  k : ℕ
  M_prev : ℕ
  h_ne : pts.Nonempty
  h_len : 0 < len
  h_len_le : len ≤ 1
  h_gap : 0 < gap
  h_len_le_gap : len ≤ gap
  h_sep : ∀ a ∈ pts, ∀ b ∈ pts, a ≠ b → len + gap ≤ |a - b|
  h_c_pos : 0 < c
  h_C_pos : 0 < C
  h_deriv : ∀ a ∈ pts, ∀ y ∈ Icc a (a + len), c ≤ |(f m).derivative.eval y| ∧ |(f m).derivative.eval y| ≤ C
  h_k_ge : m ≤ k
  h_approx : 0 < m → ∀ a ∈ pts, ∀ y ∈ Icc a (a + len),
    ∃ z : ℤ, |(f (m - 1)).eval y - (z : ℝ) / (2 : ℝ) ^ k| ≤ ((2 : ℝ) ^ k) ^ (-(1 / x))
  h_weight : 0 < m →
    let N_next : ℝ := 2 * (((f (m + 1)).derivative.roots.toFinset.card : ℝ)) + 2
    let β : ℝ := c / (8 * C * N_next)
    (2 / min 1 β) * (1 / (pts.card : ℝ)) ≤ len ^ (stageExp x m)

private noncomputable def stageZero {x : ℝ} (_hx : 0 < x) (f : ℕ → Polynomial ℝ)
    (hf : ∀ m, 1 ≤ (f m).natDegree) : Stage x f 0 := by
  classical
  let Z := (f 0).derivative.roots.toFinset
  let hsub := exists_disjoint_subinterval Z (a := 0) (L := 1) (by norm_num)
  let a0 := Classical.choose hsub
  have ha0 := Classical.choose_spec hsub
  let L0 := 1 / (2 * (Z.card : ℝ) + 2)
  have hL0_pos : 0 < L0 := by dsimp only [L0]; positivity
  have hL0_le : L0 ≤ 1 := by
    dsimp only [L0]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hdisj : ∀ a ∈ ({a0} : Finset ℝ), Disjoint (Icc a (a + L0)) (Z : Set ℝ) := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ha0.2.2
  have hbd := exists_deriv_bounds_on_finset (f 0) (hf 0) {a0} (Finset.singleton_nonempty a0) hL0_pos hdisj
  let c0 := Classical.choose hbd
  let C0 := Classical.choose (Classical.choose_spec hbd)
  have hcC := Classical.choose_spec (Classical.choose_spec hbd)
  exact
    { pts := {a0}
      len := L0
      gap := L0
      c := c0
      C := C0
      k := 0
      M_prev := 1
      h_ne := Finset.singleton_nonempty a0
      h_len := hL0_pos
      h_len_le := hL0_le
      h_gap := hL0_pos
      h_len_le_gap := le_rfl
      h_sep := by
        intro a ha b hb hne
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hne
        exact (hne rfl).elim
      h_c_pos := hcC.1
      h_C_pos := hcC.2.1
      h_deriv := hcC.2.2
      h_k_ge := le_rfl
      h_approx := fun h => (Nat.not_lt_zero 0 h).elim
      h_weight := fun h => (Nat.not_lt_zero 0 h).elim }

private lemma choose_next_scale {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (m : ℕ)
    {c C len Lsub K_const : ℝ} (hc : 0 < c) (hC : 0 < C) (hlen : 0 < len) (hLsub : 0 < Lsub)
    (hLsub_le : Lsub ≤ len) (hc_le_C : c ≤ C) :
    let e1 := stageExp x (m + 1)
    ∃ k M : ℕ,
      let q : ℝ := (2 : ℝ) ^ k
      let rlen : ℝ := q ^ (-(1 / x))
      let L1 : ℝ := rlen / (2 * C)
      let G1 : ℝ := 1 / (C * q)
      m + 1 ≤ k ∧
      K_const ≤ q ^ (1 - e1 / x) ∧
      2 * rlen ≤ c * Lsub / 4 ∧
      4 / q ≤ c * Lsub / 4 ∧
      rlen ≤ 2 / q ∧
      0 < M ∧
      (M : ℝ) ≤ c * Lsub * q / 4 ∧
      c * Lsub * q / 8 ≤ (M : ℝ) ∧
      L1 ≤ 1 ∧
      L1 ≤ len / 2 ∧
      L1 ≤ G1 ∧
      G1 ≤ len / 2 := by
  intro e1
  have he1_pos : 0 < e1 := stageExp_pos hx (m + 1)
  have he1_lt : e1 < x := stageExp_lt hx (m + 1)
  have hexp_pos : 0 < 1 - e1 / x := by
    have : e1 / x < 1 := (div_lt_one hx).mpr he1_lt
    linarith
  have h1x_gt : 1 < 1 / x := (one_lt_div hx).mpr hx1
  have hlim_q : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k) ^ (1 - e1 / x)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (1 - e1 / x)) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hexp_pos)
    refine h1.congr (fun k => ?_)
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
      mul_comm, Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hlim_inv : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k) ^ (-(1 / x))) atTop (𝓝 0) := by
    have hlt : (2 : ℝ) ^ (-(1 / x)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by positivity) _) hlt
    exact h1.congr (fun k => (rpow_neg_inv_eq k).symm)
  have hlim_pow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlim_inv_q : Tendsto (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim_pow
  have h1 : ∀ᶠ k : ℕ in atTop, m + 1 ≤ k := eventually_ge_atTop (m + 1)
  have h2 : ∀ᶠ k : ℕ in atTop, K_const ≤ ((2 : ℝ) ^ k) ^ (1 - e1 / x) :=
    hlim_q.eventually_ge_atTop K_const
  have h3 : ∀ᶠ k : ℕ in atTop, ((2 : ℝ) ^ k) ^ (-(1 / x)) ≤ min (c * Lsub / 8) (min (2 * C) (C * len)) :=
    hlim_inv.eventually (Iic_mem_nhds (by positivity))
  have h4 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / (2 : ℝ) ^ k ≤ c * Lsub / 16 :=
    hlim_inv_q.eventually (Iic_mem_nhds (by positivity))
  have h5 : ∀ᶠ k : ℕ in atTop, 8 / (c * Lsub) ≤ (2 : ℝ) ^ k :=
    hlim_pow.eventually_ge_atTop (8 / (c * Lsub))
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
  let q : ℝ := (2 : ℝ) ^ k
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_ge1 : 1 ≤ q := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let rlen : ℝ := q ^ (-(1 / x))
  have hsmall_r : 2 * rlen ≤ c * Lsub / 4 := by
    have : rlen ≤ c * Lsub / 8 := hk3.trans (min_le_left _ _)
    linarith
  have hsmall_q : 4 / q ≤ c * Lsub / 4 := by
    have h4eq : 4 / q = 4 * (1 / q) := by ring
    have hle : 1 / q ≤ c * Lsub / 16 := hk4
    linarith
  have hgap_r : rlen ≤ 2 / q := by
    have hle1 : q ^ (-(1 / x)) ≤ q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
    rw [Real.rpow_neg_one] at hle1
    have hq_inv : q⁻¹ = 1 / q := (one_div q).symm
    have h12 : 1 / q ≤ 2 / q := div_le_div_of_nonneg_right (by norm_num) hq_pos.le
    linarith
  let M : ℕ := ⌊c * Lsub * q / 4⌋₊
  have hM_ge2 : 2 ≤ c * Lsub * q / 4 := by
    have hq_ge : 8 / (c * Lsub) ≤ q := hk5
    have hpos : 0 < c * Lsub := by positivity
    have hmul := (div_le_iff₀ hpos).mp hq_ge
    linarith
  have hM_le : (M : ℝ) ≤ c * Lsub * q / 4 := Nat.floor_le (by linarith)
  have hM_gt : c * Lsub * q / 4 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM_ge_half : c * Lsub * q / 8 ≤ (M : ℝ) := by linarith
  have hM_pos : 0 < M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast (lt_trans zero_lt_one this)
  have hL1_le_one : rlen / (2 * C) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hk3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL1_le_half : rlen / (2 * C) ≤ len / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have : rlen ≤ C * len := hk3.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hL1_le_G1 : rlen / (2 * C) ≤ 1 / (C * q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : rlen * q ≤ 2 := (le_div_iff₀ hq_pos).mp hgap_r
    nlinarith
  have hG1_le_half : 1 / (C * q) ≤ len / 2 := by
    have h4q : 4 / q ≤ c * len / 4 := by
      linarith [mul_le_mul_of_nonneg_left hLsub_le hc.le]
    have h1q : 1 / (C * q) ≤ c * len / (16 * C) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hqmul : 16 ≤ c * len * q := by
        have := (div_le_iff₀ hq_pos).mp h4q
        linarith
      nlinarith
    have hfrac : c * len / (16 * C) ≤ len / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact h1q.trans hfrac
  exact ⟨k, M, hk1, hk2, hsmall_r, hsmall_q, hgap_r, hM_pos, hM_le, hM_ge_half,
    hL1_le_one, hL1_le_half, hL1_le_G1, hG1_le_half⟩

private lemma next_stage_weight_bound {x β1 cardS cS CS Lsub e1 q : ℝ} {M : ℕ}
    (hβ1 : 0 < β1) (hcardS : 0 < cardS) (hcS : 0 < cS) (hCS : 0 < CS) (hLsub : 0 < Lsub)
    (hq : 0 < q) (hM_pos : 0 < M) (hM_ge : cS * Lsub * q / 8 ≤ (M : ℝ))
    (hk2 : (2 / min 1 β1) * (1 / cardS) * (8 / (cS * Lsub)) * (2 * CS) ^ e1 ≤ q ^ (1 - e1 / x)) :
    (2 / min 1 β1) * (1 / (cardS * (M : ℝ))) ≤ (q ^ (-(1 / x)) / (2 * CS)) ^ e1 := by
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hinv_M : 1 / (M : ℝ) ≤ 8 / (cS * Lsub * q) := by
    rw [div_le_div_iff₀ hM_pos_r (by positivity)]
    linarith
  have hL1_pow : (q ^ (-(1 / x)) / (2 * CS)) ^ e1 = q ^ (-(e1 / x)) / (2 * CS) ^ e1 := by
    rw [Real.div_rpow (Real.rpow_nonneg hq.le _) (by positivity), ← Real.rpow_mul hq.le]
    congr 2
    ring
  rw [hL1_pow]
  have hC2e : 0 < (2 * CS) ^ e1 := Real.rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hC2e]
  have hmin_pos : 0 < min 1 β1 := lt_min one_pos hβ1
  have hstep1 : (2 / min 1 β1) * (1 / cardS) * (1 / (M : ℝ)) * (2 * CS) ^ e1 ≤
      (2 / min 1 β1) * (1 / cardS) * (8 / (cS * Lsub * q)) * (2 * CS) ^ e1 := by
    apply mul_le_mul_of_nonneg_right _ hC2e.le
    apply mul_le_mul_of_nonneg_left hinv_M (by positivity)
  have hstep2 : (2 / min 1 β1) * (1 / cardS) * (8 / (cS * Lsub * q)) * (2 * CS) ^ e1 =
      ((2 / min 1 β1) * (1 / cardS) * (8 / (cS * Lsub)) * (2 * CS) ^ e1) / q := by ring
  have hstep3 : q ^ (1 - e1 / x) / q = q ^ (-(e1 / x)) := by
    rw [Real.rpow_sub hq, Real.rpow_one, div_div, mul_comm (q ^ (e1 / x)) q, ← div_div,
      div_self hq.ne', one_div, ← Real.rpow_neg hq.le]
  calc
    (2 / min 1 β1) * (1 / (cardS * (M : ℝ))) * (2 * CS) ^ e1
        = (2 / min 1 β1) * (1 / cardS) * (1 / (M : ℝ)) * (2 * CS) ^ e1 := by ring
    _ ≤ (2 / min 1 β1) * (1 / cardS) * (8 / (cS * Lsub * q)) * (2 * CS) ^ e1 := hstep1
    _ = ((2 / min 1 β1) * (1 / cardS) * (8 / (cS * Lsub)) * (2 * CS) ^ e1) / q := hstep2
    _ ≤ q ^ (1 - e1 / x) / q := div_le_div_of_nonneg_right hk2 hq.le
    _ = q ^ (-(e1 / x)) := hstep3

private lemma exists_next_stage {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (f : ℕ → Polynomial ℝ)
    (hf : ∀ m, 1 ≤ (f m).natDegree) {m : ℕ} (S : Stage x f m) :
    ∃ T : Stage x f (m + 1),
      0 < T.M_prev ∧
      T.len ≤ S.len / 2 ∧
      T.pts.card = S.pts.card * T.M_prev ∧
      (∀ b ∈ T.pts, ∃ a ∈ S.pts, a ≤ b ∧ b + T.len ≤ a + S.len) ∧
      (∀ a ∈ S.pts, (T.pts.filter (fun b => a ≤ b ∧ b + T.len ≤ a + S.len)).card = T.M_prev) ∧
      T.gap * (T.M_prev : ℝ) ≥
        (S.c / (8 * S.C * (2 * (((f (m + 1)).derivative.roots.toFinset.card : ℝ)) + 2))) * S.len := by
  classical
  let Z1 := (f (m + 1)).derivative.roots.toFinset
  let N1 : ℝ := 2 * (Z1.card : ℝ) + 2
  have hN1_pos : 0 < N1 := by dsimp only [N1]; positivity
  let Lsub : ℝ := S.len / N1
  have hLsub_pos : 0 < Lsub := div_pos S.h_len hN1_pos
  have hLsub_le : Lsub ≤ S.len :=
    div_le_self S.h_len.le (by dsimp only [N1]; linarith [Nat.cast_nonneg (α := ℝ) Z1.card])
  have hc_le_C : S.c ≤ S.C := by
    obtain ⟨a0, ha0⟩ := S.h_ne
    have hd := S.h_deriv a0 ha0 a0 ⟨le_rfl, by linarith [S.h_len]⟩
    linarith
  have hpick (a : ℝ) : ∃ a' : ℝ, a ≤ a' ∧ a' + Lsub ≤ a + S.len ∧
      Disjoint (Icc a' (a' + Lsub)) (Z1 : Set ℝ) :=
    exists_disjoint_subinterval Z1 S.h_len
  choose subLeft hsub_lo hsub_hi hsub_disj using hpick
  let subPts : Finset ℝ := S.pts.image subLeft
  have hsub_ne : subPts.Nonempty := S.h_ne.image subLeft
  have hsub_disj_all : ∀ a' ∈ subPts, Disjoint (Icc a' (a' + Lsub)) (Z1 : Set ℝ) := by
    intro a' ha'
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha'
    exact hsub_disj a
  obtain ⟨c1, C1, hc1_pos, hC1_pos, hderiv1⟩ :=
    exists_deriv_bounds_on_finset (f (m + 1)) (hf (m + 1)) subPts hsub_ne hLsub_pos hsub_disj_all
  let N2 : ℝ := 2 * (((f (m + 2)).derivative.roots.toFinset.card : ℝ)) + 2
  have hN2_pos : 0 < N2 := by dsimp only [N2]; positivity
  let β1 : ℝ := c1 / (8 * C1 * N2)
  have hβ1_pos : 0 < β1 := by dsimp only [β1]; positivity
  let e1 : ℝ := stageExp x (m + 1)
  let K_const : ℝ := (2 / min 1 β1) * (1 / (S.pts.card : ℝ)) * (8 / (S.c * Lsub)) * (2 * S.C) ^ e1
  obtain ⟨k, M, hk1, hk2, hsmall_r, hsmall_q, hgap_r, hM_pos, hM_le, hM_ge_half,
      hL1_le_one, hL1_le_half, hL1_le_G1, hG1_le_half⟩ :=
    choose_next_scale hx hx1 m S.h_c_pos S.h_C_pos S.h_len hLsub_pos hLsub_le hc_le_C (K_const := K_const)
  let q : ℝ := (2 : ℝ) ^ k
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  let rlen : ℝ := q ^ (-(1 / x))
  have hrlen_pos : 0 < rlen := Real.rpow_pos_of_pos hq_pos _
  let L1 : ℝ := rlen / (2 * S.C)
  let G1 : ℝ := 1 / (S.C * q)
  have hL1_pos : 0 < L1 := by dsimp only [L1]; have := S.h_C_pos; positivity
  have hG1_pos : 0 < G1 := by dsimp only [G1]; have := S.h_C_pos; positivity
  have hchild (a : ℝ) (ha : a ∈ S.pts) :
      ∃ B : Finset ℝ,
        B.card = M ∧
        (∀ b ∈ B, subLeft a ≤ b ∧ b + L1 ≤ subLeft a + Lsub) ∧
        (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → L1 + G1 ≤ |b₁ - b₂|) ∧
        (∀ b ∈ B, ∀ y ∈ Icc b (b + L1), ∃ z : ℤ, |(f m).eval y - (z : ℝ) / q| ≤ rlen) := by
    have hderiv_sub : ∀ y ∈ Icc (subLeft a) (subLeft a + Lsub),
        S.c ≤ |(f m).derivative.eval y| ∧ |(f m).derivative.eval y| ≤ S.C := by
      intro y hy
      exact S.h_deriv a ha y ⟨le_trans (hsub_lo a) hy.1, le_trans hy.2 (hsub_hi a)⟩
    exact exists_children_in_interval hLsub_pos S.h_c_pos S.h_C_pos hq_pos hrlen_pos
      hderiv_sub hsmall_r hsmall_q hgap_r M hM_le
  choose child hchild_card hchild_in hchild_sep hchild_approx using hchild
  let childOf (a : ℝ) : Finset ℝ := if h : a ∈ S.pts then child a h else ∅
  have hchildOf_in (a : ℝ) (ha : a ∈ S.pts) (b : ℝ) (hb : b ∈ childOf a) :
      a ≤ b ∧ b + L1 ≤ a + S.len := by
    simp only [childOf, ha, dif_pos] at hb
    have h := hchild_in a ha b hb
    exact ⟨le_trans (hsub_lo a) h.1, le_trans h.2 (hsub_hi a)⟩
  have hdisj_children : (S.pts : Set ℝ).PairwiseDisjoint childOf := by
    intro a₁ ha₁ a₂ ha₂ hne
    change Disjoint (childOf a₁) (childOf a₂)
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    have h1 := hchildOf_in a₁ ha₁ b hb₁
    have h2 := hchildOf_in a₂ ha₂ b hb₂
    have hsep := S.h_sep a₁ ha₁ a₂ ha₂ hne
    have hdiff : |a₁ - a₂| ≤ S.len := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith [S.h_gap]
  let pts1 : Finset ℝ := S.pts.biUnion childOf
  have hpts1_card : pts1.card = S.pts.card * M := by
    dsimp only [pts1]
    rw [Finset.card_biUnion hdisj_children]
    have hsum : ∀ a ∈ S.pts, (childOf a).card = M := by
      intro a ha
      simp only [childOf, ha, dif_pos]
      exact hchild_card a ha
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
  have hpts1_ne : pts1.Nonempty := by
    rw [← Finset.card_pos, hpts1_card]
    exact Nat.mul_pos S.h_ne.card_pos hM_pos
  have hpts1_parent (b : ℝ) (hb : b ∈ pts1) : ∃ a ∈ S.pts, b ∈ childOf a :=
    Finset.mem_biUnion.mp hb
  have hpts1_sep : ∀ b₁ ∈ pts1, ∀ b₂ ∈ pts1, b₁ ≠ b₂ → L1 + G1 ≤ |b₁ - b₂| := by
    intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨a₁, ha₁, hbc₁⟩ := hpts1_parent b₁ hb₁
    obtain ⟨a₂, ha₂, hbc₂⟩ := hpts1_parent b₂ hb₂
    by_cases haeq : a₁ = a₂
    · subst haeq
      simp only [childOf, ha₁, dif_pos] at hbc₁ hbc₂
      exact hchild_sep a₁ ha₁ b₁ hbc₁ b₂ hbc₂ hne
    · have h1 := hchildOf_in a₁ ha₁ b₁ hbc₁
      have h2 := hchildOf_in a₂ ha₂ b₂ hbc₂
      have hsep := S.h_sep a₁ ha₁ a₂ ha₂ haeq
      have hL1G1 : L1 + G1 ≤ S.gap := by linarith [hL1_le_half, hG1_le_half, S.h_len_le_gap]
      rcases le_or_gt a₁ a₂ with hle | hgt
      · have ha12 : S.len + S.gap ≤ a₂ - a₁ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hsep; exact hsep
        have hb12 : S.gap ≤ b₂ - b₁ := by linarith [h1.2, h2.1, hL1_pos]
        have : b₂ - b₁ ≤ |b₁ - b₂| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · have ha21 : S.len + S.gap ≤ a₁ - a₂ := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at hsep; exact hsep
        have hb21 : S.gap ≤ b₁ - b₂ := by linarith [h2.2, h1.1, hL1_pos]
        have : b₁ - b₂ ≤ |b₁ - b₂| := le_abs_self _
        linarith
  have hpts1_deriv : ∀ b ∈ pts1, ∀ y ∈ Icc b (b + L1),
      c1 ≤ |(f (m + 1)).derivative.eval y| ∧ |(f (m + 1)).derivative.eval y| ≤ C1 := by
    intro b hb y hy
    obtain ⟨a, ha, hbc⟩ := hpts1_parent b hb
    simp only [childOf, ha, dif_pos] at hbc
    have hin := hchild_in a ha b hbc
    have hmem : subLeft a ∈ subPts := Finset.mem_image_of_mem subLeft ha
    exact hderiv1 (subLeft a) hmem y ⟨le_trans hin.1 hy.1, le_trans hy.2 hin.2⟩
  have hpts1_approx : ∀ b ∈ pts1, ∀ y ∈ Icc b (b + L1),
      ∃ z : ℤ, |(f m).eval y - (z : ℝ) / q| ≤ rlen := by
    intro b hb y hy
    obtain ⟨a, ha, hbc⟩ := hpts1_parent b hb
    simp only [childOf, ha, dif_pos] at hbc
    exact hchild_approx a ha b hbc y hy
  have hpts1_weight : (2 / min 1 β1) * (1 / (pts1.card : ℝ)) ≤ L1 ^ e1 := by
    rw [hpts1_card, Nat.cast_mul]
    exact next_stage_weight_bound hβ1_pos (Nat.cast_pos.mpr S.h_ne.card_pos) S.h_c_pos S.h_C_pos
      hLsub_pos hq_pos hM_pos hM_ge_half hk2
  have hfilter (a : ℝ) (ha : a ∈ S.pts) :
      (pts1.filter (fun b => a ≤ b ∧ b + L1 ≤ a + S.len)) = childOf a := by
    ext b
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hb, hlo, hhi⟩
      obtain ⟨a', ha', hba'⟩ := hpts1_parent b hb
      by_cases heq : a' = a
      · rwa [← heq]
      · exfalso
        have h' := hchildOf_in a' ha' b hba'
        have hsep := S.h_sep a ha a' ha' (Ne.symm heq)
        have hdiff : |a - a'| ≤ S.len := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        linarith [S.h_gap]
    · intro hb
      exact ⟨Finset.mem_biUnion.mpr ⟨a, ha, hb⟩, hchildOf_in a ha b hb⟩
  have hGM : G1 * (M : ℝ) ≥ (S.c / (8 * S.C * N1)) * S.len := by
    dsimp only [G1]
    have hC := S.h_C_pos
    calc
      1 / (S.C * q) * (M : ℝ) ≥ 1 / (S.C * q) * (S.c * Lsub * q / 8) := by
        gcongr
      _ = (S.c / (8 * S.C * N1)) * S.len := by
        dsimp only [Lsub]
        field_simp [hC.ne', hq_pos.ne', hN1_pos.ne']
  let T : Stage x f (m + 1) :=
    { pts := pts1
      len := L1
      gap := G1
      c := c1
      C := C1
      k := k
      M_prev := M
      h_ne := hpts1_ne
      h_len := hL1_pos
      h_len_le := hL1_le_one
      h_gap := hG1_pos
      h_len_le_gap := hL1_le_G1
      h_sep := hpts1_sep
      h_c_pos := hc1_pos
      h_C_pos := hC1_pos
      h_deriv := hpts1_deriv
      h_k_ge := hk1
      h_approx := fun _ => hpts1_approx
      h_weight := fun _ => hpts1_weight }
  refine ⟨T, hM_pos, hL1_le_half, hpts1_card, ?_, ?_, hGM⟩
  · intro b hb
    obtain ⟨a, ha, hbc⟩ := hpts1_parent b hb
    exact ⟨a, ha, hchildOf_in a ha b hbc⟩
  · intro a ha
    change (pts1.filter (fun b => a ≤ b ∧ b + L1 ≤ a + S.len)).card = M
    rw [hfilter a ha]
    simp only [childOf, ha, dif_pos]
    exact hchild_card a ha

private lemma rpow_add_le_add_rpow {s a b : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ s ≤ a ^ s + b ^ s := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hs0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hs0.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb1 : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have ha_ge : a / (a + b) ≤ (a / (a + b)) ^ s := by
    have := Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab) ha1 hs1
    simpa only [Real.rpow_one] using this
  have hb_ge : b / (a + b) ≤ (b / (a + b)) ^ s := by
    have := Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab) hb1 hs1
    simpa only [Real.rpow_one] using this
  have hsum : 1 ≤ (a / (a + b)) ^ s + (b / (a + b)) ^ s := by
    have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab.le s)
  rw [one_mul, add_mul, Real.div_rpow ha_pos.le hab.le, Real.div_rpow hb_pos.le hab.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab s).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab s).ne'] at hmul
  exact hmul

private noncomputable def hitPts (S : Finset ℝ) (L : ℝ) (V : Set ℝ) : Finset ℝ := by
  classical
  exact S.filter (fun a => (Icc a (a + L) ∩ V).Nonempty)

private lemma mem_hitPts {S : Finset ℝ} {L : ℝ} {V : Set ℝ} {a : ℝ} :
    a ∈ hitPts S L V ↔ a ∈ S ∧ (Icc a (a + L) ∩ V).Nonempty := by
  classical
  dsimp only [hitPts]
  exact Finset.mem_filter

private lemma hitPts_subset (S : Finset ℝ) (L : ℝ) (V : Set ℝ) :
    hitPts S L V ⊆ S := by
  intro a ha
  exact (mem_hitPts.mp ha).1

private lemma separated_card_meet_bound {S : Finset ℝ} {L G : ℝ} (hL : 0 < L) (hG : 0 < G)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → L + G ≤ |a - b|)
    {V : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (hV : ∀ u ∈ V, ∀ v ∈ V, |u - v| ≤ δ) :
    (((hitPts S L V).card : ℝ) ≤ 1 + δ / G) ∧
    (δ < G → (hitPts S L V).card ≤ 1) := by
  classical
  let hit := hitPts S L V
  change ((hit.card : ℝ) ≤ 1 + δ / G) ∧ (δ < G → hit.card ≤ 1)
  have hpair : ∀ a ∈ hit, ∀ b ∈ hit, a < b → b - (a + L) ≤ δ := by
    intro a ha b hb hab
    obtain ⟨u, ⟨_, hua2⟩, huV⟩ := (mem_hitPts.mp ha).2
    obtain ⟨v, ⟨hvb1, _⟩, hvV⟩ := (mem_hitPts.mp hb).2
    have hdist := hV u huV v hvV
    have hvu : v - u ≤ δ := (abs_sub_le_iff.mp hdist).2
    linarith
  have hcard1 : δ < G → hit.card ≤ 1 := by
    intro hlt
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hgt
    rcases lt_or_gt_of_ne hne with hab | hba
    · have h1 := hpair a ha b hb hab
      have h2 := hsep a (mem_hitPts.mp ha).1 b (mem_hitPts.mp hb).1 hne
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hab)] at h2
      linarith
    · have h1 := hpair b hb a ha hba
      have h2 := hsep a (mem_hitPts.mp ha).1 b (mem_hitPts.mp hb).1 hne
      rw [abs_of_pos (sub_pos.mpr hba)] at h2
      linarith
  refine ⟨?_, hcard1⟩
  by_cases h0 : hit.card ≤ 1
  · have h1 : (hit.card : ℝ) ≤ 1 := by exact_mod_cast h0
    have : 0 < δ / G := div_pos hδ hG
    linarith
  · push Not at h0
    let sorted := hit.sort (· ≤ ·)
    have hlen : sorted.length = hit.card := Finset.length_sort _
    have hst : sorted.Pairwise (· < ·) :=
      ((Finset.pairwise_sort hit (· ≤ ·)).and (Finset.sort_nodup hit (· ≤ ·))).imp
        (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)
    have hstep (i : ℕ) (hi : i + 1 < sorted.length) :
        sorted[i]'(by omega) + (L + G) ≤ sorted[i + 1]'hi := by
      have hlt : sorted[i]'(by omega) < sorted[i + 1]'hi :=
        List.pairwise_iff_getElem.mp hst i (i + 1) (by omega) hi (by omega)
      have hm1 : sorted[i]'(by omega) ∈ hit :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hm2 : sorted[i + 1]'hi ∈ hit :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hsep' := hsep (sorted[i]'(by omega)) (mem_hitPts.mp hm1).1
        (sorted[i + 1]'hi) (mem_hitPts.mp hm2).1 hlt.ne
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hsep'
      linarith
    have htel : ∀ k : ℕ, (hk : k < sorted.length) →
        sorted[0]'(by omega) + (k : ℝ) * (L + G) ≤ sorted[k]'hk := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstep k hk
        push_cast
        linarith
    have hlast := htel (sorted.length - 1) (by omega)
    have h0_mem : sorted[0]'(by omega) ∈ hit :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hlast_mem : sorted[sorted.length - 1]'(by omega) ∈ hit :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hlt0 : sorted[0]'(by omega) < sorted[sorted.length - 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hst 0 (sorted.length - 1) (by omega) (by omega) (by omega)
    have hspan := hpair _ h0_mem _ hlast_mem hlt0
    have hkm1 : ((sorted.length - 1 : ℕ) : ℝ) = (hit.card : ℝ) - 1 := by
      rw [hlen, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hkm1] at hlast
    have hge1 : (1 : ℝ) ≤ (hit.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (hit.card : ℝ) := by exact_mod_cast h0
      linarith
    have hLmul : L ≤ ((hit.card : ℝ) - 1) * L := by nlinarith
    have hGmul : ((hit.card : ℝ) - 1) * G ≤ δ := by linarith
    have hdiv : (hit.card : ℝ) - 1 ≤ δ / G := (le_div_iff₀ hG).mpr hGmul
    linarith

private structure StageSeq (x : ℝ) (f : ℕ → Polynomial ℝ) where
  st : ∀ m : ℕ, Stage x f m
  h_M_pos : ∀ m, 0 < (st (m + 1)).M_prev
  h_len_half : ∀ m, (st (m + 1)).len ≤ (st m).len / 2
  h_card_mul : ∀ m, (st (m + 1)).pts.card = (st m).pts.card * (st (m + 1)).M_prev
  h_parent : ∀ m, ∀ b ∈ (st (m + 1)).pts, ∃ a ∈ (st m).pts, a ≤ b ∧ b + (st (m + 1)).len ≤ a + (st m).len
  h_children_card : ∀ m, ∀ a ∈ (st m).pts,
    ((st (m + 1)).pts.filter (fun b => a ≤ b ∧ b + (st (m + 1)).len ≤ a + (st m).len)).card =
      (st (m + 1)).M_prev
  h_GM : ∀ m, (st (m + 1)).gap * ((st (m + 1)).M_prev : ℝ) ≥
    ((st m).c / (8 * (st m).C * (2 * (((f (m + 1)).derivative.roots.toFinset.card : ℝ)) + 2))) *
      (st m).len

private noncomputable def buildStageSeq {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (f : ℕ → Polynomial ℝ) (hf_deg : ∀ m, 1 ≤ (f m).natDegree) : StageSeq x f := by
  classical
  let nextPack (m : ℕ) (S : Stage x f m) :
      { T : Stage x f (m + 1) //
        0 < T.M_prev ∧
        T.len ≤ S.len / 2 ∧
        T.pts.card = S.pts.card * T.M_prev ∧
        (∀ b ∈ T.pts, ∃ a ∈ S.pts, a ≤ b ∧ b + T.len ≤ a + S.len) ∧
        (∀ a ∈ S.pts, (T.pts.filter (fun b => a ≤ b ∧ b + T.len ≤ a + S.len)).card = T.M_prev) ∧
        T.gap * (T.M_prev : ℝ) ≥
          (S.c / (8 * S.C * (2 * (((f (m + 1)).derivative.roots.toFinset.card : ℝ)) + 2))) * S.len } :=
    ⟨Classical.choose (exists_next_stage hx hx1 f hf_deg S),
     Classical.choose_spec (exists_next_stage hx hx1 f hf_deg S)⟩
  let st : ∀ m : ℕ, Stage x f m :=
    Nat.rec (stageZero hx f hf_deg) (fun m S => (nextPack m S).1)
  exact
    { st := st
      h_M_pos := fun m => (nextPack m (st m)).2.1
      h_len_half := fun m => (nextPack m (st m)).2.2.1
      h_card_mul := fun m => (nextPack m (st m)).2.2.2.1
      h_parent := fun m => (nextPack m (st m)).2.2.2.2.1
      h_children_card := fun m => (nextPack m (st m)).2.2.2.2.2.1
      h_GM := fun m => (nextPack m (st m)).2.2.2.2.2.2 }

private def stageKlevel {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f) (m : ℕ) : Set ℝ :=
  ⋃ a ∈ (seq.st m).pts, Icc a (a + (seq.st m).len)

private def stageK {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f) : Set ℝ :=
  ⋂ m : ℕ, stageKlevel seq m

private lemma stageSeq_K_anti {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f) :
    Antitone (stageKlevel seq) := by
  apply antitone_nat_of_succ_le
  intro m y hy
  obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hy
  obtain ⟨a, ha, hlo, hhi⟩ := seq.h_parent m b hb
  exact mem_biUnion ha ⟨le_trans hlo hyb.1, le_trans hyb.2 hhi⟩

private lemma stageSeq_len_anti {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f) :
    Antitone (fun m => (seq.st m).len) := by
  apply antitone_nat_of_succ_le
  intro m
  linarith [seq.h_len_half m, (seq.st m).h_len]

private lemma stageSeq_len_le_pow {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f) (m : ℕ) :
    (seq.st m).len ≤ (1 / 2 : ℝ) ^ m * (seq.st 0).len := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := seq.h_len_half m
    rw [pow_succ']
    linarith

private lemma stageSeq_K_sub {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f)
    {R : Subring ℝ} (hR_sub : (R : Set ℝ) ⊆ D x)
    (hf_inf : ∀ p : Polynomial ℝ, (∀ i, p.coeff i ∈ R) → 1 ≤ p.natDegree → ∀ M : ℕ, ∃ m ≥ M, f m = p) :
    stageK seq ⊆ {y : ℝ | (Subring.closure (insert y (R : Set ℝ)) : Set ℝ) ⊆ D x} := by
  intro y hy z hz
  obtain ⟨p, hpR, rfl⟩ := mem_closure_insert_eq_eval hz
  by_cases hdeg : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C]
    exact hR_sub (hpR 0)
  · have hp1 : 1 ≤ p.natDegree := by omega
    intro M
    obtain ⟨m, hmM, hfm⟩ := hf_inf p hpR hp1 M
    have hy_m : y ∈ stageKlevel seq (m + 1) := mem_iInter.mp hy (m + 1)
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hy_m
    obtain ⟨z0, hz0⟩ := (seq.st (m + 1)).h_approx (Nat.succ_pos m) a ha y hya
    refine ⟨(seq.st (m + 1)).k, le_trans (by omega : M ≤ m + 1) (seq.st (m + 1)).h_k_ge, z0, ?_⟩
    simpa only [Nat.add_sub_cancel, hfm] using hz0

private lemma stageSeq_desc_count {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f)
    {m M : ℕ} (hmM : m ≤ M) :
    (∀ b ∈ (seq.st M).pts, ∃ a ∈ (seq.st m).pts, a ≤ b ∧ b + (seq.st M).len ≤ a + (seq.st m).len) ∧
    (∀ a ∈ (seq.st m).pts,
      ((seq.st M).pts.filter (fun b => a ≤ b ∧ b + (seq.st M).len ≤ a + (seq.st m).len)).card *
        (seq.st m).pts.card = (seq.st M).pts.card) := by
  classical
  induction M, hmM using Nat.le_induction with
  | base =>
    refine ⟨fun b hb => ⟨b, hb, le_rfl, le_rfl⟩, fun a ha => ?_⟩
    have hfilt : (seq.st m).pts.filter (fun b => a ≤ b ∧ b + (seq.st m).len ≤ a + (seq.st m).len) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, h2⟩; linarith
      · rintro rfl; exact ⟨ha, le_rfl, le_rfl⟩
    rw [hfilt, Finset.card_singleton, one_mul]
  | succ k hmk ih =>
    obtain ⟨ih_par, ih_cnt⟩ := ih
    have hpar : ∀ b ∈ (seq.st (k + 1)).pts, ∃ a ∈ (seq.st m).pts,
        a ≤ b ∧ b + (seq.st (k + 1)).len ≤ a + (seq.st m).len := by
      intro b hb
      obtain ⟨c, hc, hcb1, hcb2⟩ := seq.h_parent k b hb
      obtain ⟨a, ha, hac1, hac2⟩ := ih_par c hc
      exact ⟨a, ha, le_trans hac1 hcb1, le_trans hcb2 hac2⟩
    refine ⟨hpar, fun a ha => ?_⟩
    let S_k := (seq.st k).pts.filter (fun c => a ≤ c ∧ c + (seq.st k).len ≤ a + (seq.st m).len)
    let childK (c : ℝ) := (seq.st (k + 1)).pts.filter (fun b => c ≤ b ∧ b + (seq.st (k + 1)).len ≤ c + (seq.st k).len)
    have hbiU : (seq.st (k + 1)).pts.filter (fun b => a ≤ b ∧ b + (seq.st (k + 1)).len ≤ a + (seq.st m).len) =
        S_k.biUnion childK := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_biUnion, S_k, childK]
      constructor
      · rintro ⟨hb, hab1, hab2⟩
        obtain ⟨c, hc, hcb1, hcb2⟩ := seq.h_parent k b hb
        obtain ⟨a', ha', ha'c1, ha'c2⟩ := ih_par c hc
        have haeq : a' = a := by
          by_contra hne
          have hsep := (seq.st m).h_sep a ha a' ha' (Ne.symm hne)
          have h1 : a' ≤ b := le_trans ha'c1 hcb1
          have h2 : b + (seq.st (k + 1)).len ≤ a' + (seq.st m).len := le_trans hcb2 ha'c2
          have hdiff : |a - a'| ≤ (seq.st m).len :=
            abs_sub_le_iff.mpr ⟨by linarith [(seq.st (k + 1)).h_len], by linarith [(seq.st (k + 1)).h_len]⟩
          linarith [(seq.st m).h_gap]
        subst haeq
        exact ⟨c, ⟨hc, ha'c1, ha'c2⟩, hb, hcb1, hcb2⟩
      · rintro ⟨c, ⟨_, hac1, hac2⟩, hb, hcb1, hcb2⟩
        exact ⟨hb, le_trans hac1 hcb1, le_trans hcb2 hac2⟩
    have hdisjK : (S_k : Set ℝ).PairwiseDisjoint childK := by
      intro c₁ hc₁ c₂ hc₂ hne
      change Disjoint (childK c₁) (childK c₂)
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      have h1 := (Finset.mem_filter.mp hb₁).2
      have h2 := (Finset.mem_filter.mp hb₂).2
      have hsep := (seq.st k).h_sep c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hne
      have hdiff : |c₁ - c₂| ≤ (seq.st k).len :=
        abs_sub_le_iff.mpr ⟨by linarith [(seq.st (k + 1)).h_len], by linarith [(seq.st (k + 1)).h_len]⟩
      linarith [(seq.st k).h_gap]
    rw [hbiU, Finset.card_biUnion hdisjK]
    have hch : ∀ c ∈ S_k, (childK c).card = (seq.st (k + 1)).M_prev := fun c hc =>
      seq.h_children_card k c (Finset.mem_filter.mp hc).1
    rw [Finset.sum_congr rfl hch, Finset.sum_const, smul_eq_mul, seq.h_card_mul k]
    have hih := ih_cnt a ha
    dsimp only [S_k] at hih ⊢
    calc
      S_k.card * (seq.st (k + 1)).M_prev * (seq.st m).pts.card
          = (S_k.card * (seq.st m).pts.card) * (seq.st (k + 1)).M_prev := by ring
      _ = (seq.st k).pts.card * (seq.st (k + 1)).M_prev := by rw [hih]

private lemma stageSeq_mass_mono {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f)
    {m M : ℕ} (hmM : m ≤ M) (V : Set ℝ) :
    (((hitPts (seq.st M).pts (seq.st M).len V).card : ℝ) / ((seq.st M).pts.card : ℝ)) ≤
    (((hitPts (seq.st m).pts (seq.st m).len V).card : ℝ) / ((seq.st m).pts.card : ℝ)) := by
  classical
  let hitM := hitPts (seq.st M).pts (seq.st M).len V
  let hitm := hitPts (seq.st m).pts (seq.st m).len V
  let desc (a : ℝ) := (seq.st M).pts.filter (fun b => a ≤ b ∧ b + (seq.st M).len ≤ a + (seq.st m).len)
  have hsub : hitM ⊆ hitm.biUnion desc := by
    intro b hb
    obtain ⟨hbM, y, hyb, hyV⟩ := mem_hitPts.mp hb
    obtain ⟨a, ha, hlo, hhi⟩ := (stageSeq_desc_count seq hmM).1 b hbM
    exact Finset.mem_biUnion.mpr ⟨a, mem_hitPts.mpr ⟨ha, y, ⟨le_trans hlo hyb.1, le_trans hyb.2 hhi⟩, hyV⟩,
      Finset.mem_filter.mpr ⟨hbM, hlo, hhi⟩⟩
  have hcard_le : hitM.card * (seq.st m).pts.card ≤ hitm.card * (seq.st M).pts.card := by
    calc
      hitM.card * (seq.st m).pts.card
          ≤ (hitm.biUnion desc).card * (seq.st m).pts.card :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ a ∈ hitm, (desc a).card) * (seq.st m).pts.card :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ a ∈ hitm, ((desc a).card * (seq.st m).pts.card) := Finset.sum_mul ..
      _ = ∑ _a ∈ hitm, (seq.st M).pts.card :=
            Finset.sum_congr rfl (fun a ha => (stageSeq_desc_count seq hmM).2 a (mem_hitPts.mp ha).1)
      _ = hitm.card * (seq.st M).pts.card := by rw [Finset.sum_const, smul_eq_mul]
  have hM_pos : (0 : ℝ) < ((seq.st M).pts.card : ℝ) := Nat.cast_pos.mpr (seq.st M).h_ne.card_pos
  have hm_pos : (0 : ℝ) < ((seq.st m).pts.card : ℝ) := Nat.cast_pos.mpr (seq.st m).h_ne.card_pos
  rw [div_le_div_iff₀ hM_pos hm_pos]
  exact_mod_cast hcard_le

private lemma stageSeq_mass_bound {x : ℝ} {f : ℕ → Polynomial ℝ} (seq : StageSeq x f)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m0 : ℕ} (hm0_pos : 1 ≤ m0)
    (hm0_exp : ∀ m ≥ m0, s ≤ stageExp x m)
    {M : ℕ} (_hMm0 : m0 ≤ M) {V : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (hLMδ : (seq.st M).len ≤ δ)
    (hVdiam : ∀ u ∈ V, ∀ v ∈ V, |u - v| ≤ δ) :
    (((hitPts (seq.st M).pts (seq.st M).len V).card : ℝ) / ((seq.st M).pts.card : ℝ)) ≤
      max 1 ((seq.st m0).len ^ (-s)) * δ ^ s := by
  classical
  let C0 : ℝ := max 1 ((seq.st m0).len ^ (-s))
  change _ ≤ C0 * δ ^ s
  have hC0_ge1 : 1 ≤ C0 := le_max_left _ _
  have hC0_pos : 0 < C0 := lt_of_lt_of_le one_pos hC0_ge1
  by_cases hbig : (seq.st m0).len ≤ δ
  · have h1 : (((hitPts (seq.st M).pts (seq.st M).len V).card : ℝ) /
        ((seq.st M).pts.card : ℝ)) ≤ 1 := by
      have hpos : (0 : ℝ) < ((seq.st M).pts.card : ℝ) := Nat.cast_pos.mpr (seq.st M).h_ne.card_pos
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_le_card (hitPts_subset _ _ _)
    have h2 : 1 ≤ C0 * δ ^ s := by
      have hpow : (seq.st m0).len ^ s ≤ δ ^ s :=
        Real.rpow_le_rpow (seq.st m0).h_len.le hbig hs0.le
      have hinv : (seq.st m0).len ^ (-s) * (seq.st m0).len ^ s = 1 := by
        rw [← Real.rpow_add (seq.st m0).h_len, neg_add_cancel, Real.rpow_zero]
      have hleC : (seq.st m0).len ^ (-s) ≤ C0 := le_max_right _ _
      have hmul : (seq.st m0).len ^ (-s) * (seq.st m0).len ^ s ≤ C0 * δ ^ s :=
        mul_le_mul hleC hpow (Real.rpow_nonneg (seq.st m0).h_len.le _) hC0_pos.le
      linarith
    exact h1.trans h2
  · push Not at hbig
    have hex_m : ∃ m : ℕ, m0 ≤ m ∧ m < M ∧ (seq.st (m + 1)).len ≤ δ ∧ δ < (seq.st m).len := by
      let P (j : ℕ) : Prop := (seq.st j).len ≤ δ
      let m1 := Nat.find (⟨M, hLMδ⟩ : ∃ j, P j)
      have hm1_P : (seq.st m1).len ≤ δ := Nat.find_spec (⟨M, hLMδ⟩ : ∃ j, P j)
      have hm1_le : m1 ≤ M := Nat.find_min' _ hLMδ
      have hm1_gt : m0 < m1 := by
        by_contra hle
        push Not at hle
        have hanti := stageSeq_len_anti seq hle
        linarith
      refine ⟨m1 - 1, by omega, by omega, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel (by omega : 1 ≤ m1)]
      · exact lt_of_not_ge (Nat.find_min _ (by omega : m1 - 1 < m1))
    obtain ⟨m, hmm0, hmM, hLm1_le, hδ_lt_Lm⟩ := hex_m
    have hm_pos : 0 < m := lt_of_lt_of_le hm0_pos hmm0
    have hmass_m1 := stageSeq_mass_mono seq hmM V
    by_cases hG : δ < (seq.st (m + 1)).gap
    · have hhit1 : (hitPts (seq.st (m + 1)).pts (seq.st (m + 1)).len V).card ≤ 1 :=
        (separated_card_meet_bound (seq.st (m + 1)).h_len (seq.st (m + 1)).h_gap
          (seq.st (m + 1)).h_sep hδ hVdiam).2 hG
      have h1 : (((hitPts (seq.st (m + 1)).pts (seq.st (m + 1)).len V).card : ℝ) /
          ((seq.st (m + 1)).pts.card : ℝ)) ≤ 1 / ((seq.st (m + 1)).pts.card : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hhit1) (Nat.cast_nonneg _)
      have hw := (seq.st (m + 1)).h_weight (Nat.succ_pos m)
      let βm1 := (seq.st (m + 1)).c /
        (8 * (seq.st (m + 1)).C * (2 * (((f (m + 2)).derivative.roots.toFinset.card : ℝ)) + 2))
      have hmin_pos : 0 < min 1 βm1 := by
        have := (seq.st (m + 1)).h_c_pos; have := (seq.st (m + 1)).h_C_pos
        exact lt_min one_pos (by dsimp only [βm1]; positivity)
      have h2ge1 : 1 ≤ 2 / min 1 βm1 := by
        rw [le_div_iff₀ hmin_pos]
        linarith [min_le_left 1 βm1]
      have hw_le : 1 / ((seq.st (m + 1)).pts.card : ℝ) ≤ (seq.st (m + 1)).len ^ (stageExp x (m + 1)) := by
        have hpos : 0 ≤ 1 / ((seq.st (m + 1)).pts.card : ℝ) := by positivity
        calc
          1 / ((seq.st (m + 1)).pts.card : ℝ)
              ≤ (2 / min 1 βm1) * (1 / ((seq.st (m + 1)).pts.card : ℝ)) := by nlinarith
          _ ≤ (seq.st (m + 1)).len ^ (stageExp x (m + 1)) := hw
      have hpow_le : (seq.st (m + 1)).len ^ (stageExp x (m + 1)) ≤ (seq.st (m + 1)).len ^ s :=
        Real.rpow_le_rpow_of_exponent_ge (seq.st (m + 1)).h_len (seq.st (m + 1)).h_len_le
          (hm0_exp (m + 1) (by omega))
      have hpow_δ : (seq.st (m + 1)).len ^ s ≤ δ ^ s :=
        Real.rpow_le_rpow (seq.st (m + 1)).h_len.le hLm1_le hs0.le
      have hδ_C0 : δ ^ s ≤ C0 * δ ^ s := by nlinarith [Real.rpow_nonneg hδ.le s]
      exact hmass_m1.trans (h1.trans (hw_le.trans (hpow_le.trans (hpow_δ.trans hδ_C0))))
    · push Not at hG
      have hhit_bd : ((hitPts (seq.st (m + 1)).pts (seq.st (m + 1)).len V).card : ℝ) ≤
          2 * δ / (seq.st (m + 1)).gap := by
        have h1 := (separated_card_meet_bound (seq.st (m + 1)).h_len (seq.st (m + 1)).h_gap
          (seq.st (m + 1)).h_sep hδ hVdiam).1
        have h1le : 1 ≤ δ / (seq.st (m + 1)).gap := (one_le_div (seq.st (m + 1)).h_gap).mpr hG
        have h2eq : 2 * δ / (seq.st (m + 1)).gap = 2 * (δ / (seq.st (m + 1)).gap) := by ring
        linarith
      have hcard_eq : ((seq.st (m + 1)).pts.card : ℝ) = ((seq.st m).pts.card : ℝ) * ((seq.st (m + 1)).M_prev : ℝ) := by
        exact_mod_cast seq.h_card_mul m
      have hGM := seq.h_GM m
      let βm := (seq.st m).c / (8 * (seq.st m).C * (2 * (((f (m + 1)).derivative.roots.toFinset.card : ℝ)) + 2))
      have hβm_pos : 0 < βm := by
        dsimp only [βm]
        have := (seq.st m).h_c_pos; have := (seq.st m).h_C_pos; positivity
      have hβm_ge : min 1 βm ≤ βm := min_le_right _ _
      have hmin_pos : 0 < min 1 βm := lt_min one_pos hβm_pos
      have hw := (seq.st m).h_weight hm_pos
      have hfrac_le : ((hitPts (seq.st (m + 1)).pts (seq.st (m + 1)).len V).card : ℝ) /
          ((seq.st (m + 1)).pts.card : ℝ) ≤
          (2 / βm) * (δ / (seq.st m).len) * (1 / ((seq.st m).pts.card : ℝ)) := by
        rw [hcard_eq]
        have hpos_m : (0 : ℝ) < ((seq.st m).pts.card : ℝ) := Nat.cast_pos.mpr (seq.st m).h_ne.card_pos
        have hpos_M : (0 : ℝ) < ((seq.st (m + 1)).M_prev : ℝ) := Nat.cast_pos.mpr (seq.h_M_pos m)
        have hpos_G : 0 < (seq.st (m + 1)).gap := (seq.st (m + 1)).h_gap
        calc
          ((hitPts (seq.st (m + 1)).pts (seq.st (m + 1)).len V).card : ℝ) /
              (((seq.st m).pts.card : ℝ) * ((seq.st (m + 1)).M_prev : ℝ))
              ≤ (2 * δ / (seq.st (m + 1)).gap) /
                (((seq.st m).pts.card : ℝ) * ((seq.st (m + 1)).M_prev : ℝ)) :=
                div_le_div_of_nonneg_right hhit_bd (by positivity)
          _ = (2 * δ / ((seq.st (m + 1)).gap * ((seq.st (m + 1)).M_prev : ℝ))) *
                (1 / ((seq.st m).pts.card : ℝ)) := by ring
          _ ≤ (2 * δ / (βm * (seq.st m).len)) * (1 / ((seq.st m).pts.card : ℝ)) := by
                gcongr
                exact mul_pos hβm_pos (seq.st m).h_len
          _ = (2 / βm) * (δ / (seq.st m).len) * (1 / ((seq.st m).pts.card : ℝ)) := by ring
      have hratio_pow : δ / (seq.st m).len ≤ (δ / (seq.st m).len) ^ s := by
        have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hδ (seq.st m).h_len)
          ((div_le_one (seq.st m).h_len).mpr hδ_lt_Lm.le) hs1.le
        simpa only [Real.rpow_one] using h
      have h2div : 2 / βm ≤ 2 / min 1 βm :=
        div_le_div_of_nonneg_left (by norm_num) hmin_pos hβm_ge
      have hw_s : (2 / min 1 βm) * (1 / ((seq.st m).pts.card : ℝ)) ≤ (seq.st m).len ^ s :=
        hw.trans (Real.rpow_le_rpow_of_exponent_ge (seq.st m).h_len (seq.st m).h_len_le (hm0_exp m hmm0))
      have hfin : (2 / βm) * (δ / (seq.st m).len) * (1 / ((seq.st m).pts.card : ℝ)) ≤ δ ^ s := by
        calc
          (2 / βm) * (δ / (seq.st m).len) * (1 / ((seq.st m).pts.card : ℝ))
              ≤ (2 / min 1 βm) * (δ / (seq.st m).len) ^ s * (1 / ((seq.st m).pts.card : ℝ)) := by
                have h1 : (2 / βm) * (δ / (seq.st m).len) ≤ (2 / min 1 βm) * (δ / (seq.st m).len) ^ s :=
                  mul_le_mul h2div hratio_pow (div_nonneg hδ.le (seq.st m).h_len.le) (by positivity)
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((2 / min 1 βm) * (1 / ((seq.st m).pts.card : ℝ))) * (δ ^ s / (seq.st m).len ^ s) := by
                rw [Real.div_rpow hδ.le (seq.st m).h_len.le]; ring
          _ ≤ (seq.st m).len ^ s * (δ ^ s / (seq.st m).len ^ s) :=
                mul_le_mul_of_nonneg_right hw_s (div_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (seq.st m).h_len.le _))
          _ = δ ^ s := mul_div_cancel₀ _ (Real.rpow_pos_of_pos (seq.st m).h_len s).ne'
      have hδ_C0 : δ ^ s ≤ C0 * δ ^ s := by nlinarith [Real.rpow_nonneg hδ.le s]
      exact hmass_m1.trans (hfrac_le.trans (hfin.trans hδ_C0))

private lemma stageSeq_hausdorff_ne_zero {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {f : ℕ → Polynomial ℝ} (seq : StageSeq x f) {s : ℝ} (hs0 : 0 < s) (hsx : s < x) :
    μH[s] (stageK seq) ≠ 0 := by
  classical
  have hs1 : s < 1 := lt_trans hsx hx1
  obtain ⟨m0, hm0_pos, hm0_exp⟩ : ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m ≥ m0, s ≤ stageExp x m := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / (x - s)) (2 / x))
    refine ⟨max 1 N, le_max_left _ _, fun m hm => ?_⟩
    dsimp only [stageExp]
    have hN1 : 1 / (x - s) < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right 1 N).trans hm
      linarith [lt_of_le_of_lt (le_max_left _ _) hN]
    have hinv : 1 / ((m : ℝ) + 1) ≤ x - s := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ (sub_pos.mpr hsx)).mp hN1
      linarith
    have hmin : min (x / 2) (1 / ((m : ℝ) + 1)) ≤ 1 / ((m : ℝ) + 1) := min_le_right _ _
    linarith
  let C0 : ℝ := max 1 ((seq.st m0).len ^ (-s))
  have hC0_pos : 0 < C0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK_comp (m : ℕ) : IsCompact (stageKlevel seq m) :=
    (seq.st m).pts.isCompact_biUnion (fun _ _ => isCompact_Icc)
  have hK_isCompact : IsCompact (stageK seq) :=
    IsCompact.of_isClosed_subset (hK_comp 0)
      (isClosed_iInter (fun m => (hK_comp m).isClosed)) (iInter_subset _ 0)
  have hK_anti : Antitone (stageKlevel seq) := stageSeq_K_anti seq
  have hpos_mu : ENNReal.ofReal (1 / (C0 * (2 : ℝ) ^ s)) ≤ μH[s] (stageK seq) := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one ?_
    refine le_iInf fun t => le_iInf fun hcov => le_iInf fun hdiam => ?_
    by_contra hlt
    push Not at hlt
    have hfin : (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) < ⊤ :=
      lt_trans hlt ENNReal.ofReal_lt_top
    let Sval := (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s).toReal
    have hSval_lt : Sval < 1 / (C0 * (2 : ℝ) ^ s) := by
      have h1 : ENNReal.ofReal Sval < ENNReal.ofReal (1 / (C0 * (2 : ℝ) ^ s)) := by
        rwa [ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
    let ε : ℝ := (1 / (C0 * (2 : ℝ) ^ s) - Sval) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    let η (n : ℕ) : ℝ := (ε / (2 : ℝ) ^ (n + 2)) ^ (1 / s)
    have hη_pos (n : ℕ) : 0 < η n := Real.rpow_pos_of_pos (by positivity) _
    have hη_pow (n : ℕ) : (η n) ^ s = ε / (2 : ℝ) ^ (n + 2) := by
      dsimp only [η]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
    let d_n (n : ℕ) : ℝ := (Metric.ediam (t n)).toReal
    have hd_lt_top (n : ℕ) : Metric.ediam (t n) ≠ ⊤ := ne_of_lt ((hdiam n).trans_lt ENNReal.one_lt_top)
    have hd_eq (n : ℕ) : ENNReal.ofReal (d_n n) = Metric.ediam (t n) :=
      ENNReal.ofReal_toReal (hd_lt_top n)
    have hd_nn (n : ℕ) : 0 ≤ d_n n := ENNReal.toReal_nonneg
    let V (n : ℕ) : Set ℝ :=
      if h : (t n).Nonempty then
        let y0 := Classical.choose h
        Ioo (y0 - (d_n n + η n)) (y0 + (d_n n + η n))
      else ∅
    have hV_open (n : ℕ) : IsOpen (V n) := by
      dsimp only [V]
      split_ifs
      · exact isOpen_Ioo
      · exact isOpen_empty
    have ht_sub_V (n : ℕ) : t n ⊆ V n := by
      intro z hz
      have hne : (t n).Nonempty := ⟨z, hz⟩
      dsimp only [V]
      rw [dif_pos hne]
      let y0 := Classical.choose hne
      have hy0 : y0 ∈ t n := Classical.choose_spec hne
      have hdist : dist z y0 ≤ d_n n := by
        have h1 : edist z y0 ≤ Metric.ediam (t n) := Metric.edist_le_ediam_of_mem hz hy0
        rw [edist_dist, ← hd_eq n] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (hd_nn n)).mp h1
      rw [Real.dist_eq] at hdist
      have habs := abs_sub_le_iff.mp hdist
      have hηp := hη_pos n
      exact ⟨by linarith, by linarith⟩
    have hV_diam (n : ℕ) : ∀ u ∈ V n, ∀ v ∈ V n, |u - v| ≤ 2 * (d_n n + η n) := by
      intro u hu v hv
      dsimp only [V] at hu hv
      split_ifs at hu hv with hne
      · exact abs_sub_le_iff.mpr ⟨by linarith [hu.2, hv.1], by linarith [hv.2, hu.1]⟩
      · exact (Set.notMem_empty u hu).elim
    have hK_cov_V : stageK seq ⊆ ⋃ n : ℕ, V n := hcov.trans (iUnion_mono ht_sub_V)
    obtain ⟨F, hF_cov⟩ := hK_isCompact.elim_finite_subcover V hV_open hK_cov_V
    have hex_M0 : ∃ M0 : ℕ, stageKlevel seq M0 ⊆ ⋃ n ∈ F, V n := by
      by_contra hno
      push Not at hno
      let Uopen := ⋃ n ∈ F, V n
      have hUopen : IsOpen Uopen := isOpen_biUnion (fun n _ => hV_open n)
      let Cseq (m : ℕ) : Set ℝ := stageKlevel seq m \ Uopen
      have hC_comp (m : ℕ) : IsCompact (Cseq m) := (hK_comp m).diff hUopen
      have hC_ne (m : ℕ) : (Cseq m).Nonempty := by
        obtain ⟨y, hy1, hy2⟩ := Set.not_subset.mp (hno m)
        exact ⟨y, hy1, hy2⟩
      have hC_anti : Antitone Cseq := fun i j hij => Set.sdiff_subset_sdiff_left (hK_anti hij)
      obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        Cseq (fun i => hC_anti (Nat.le_succ i)) hC_ne (hC_comp 0) (fun m => (hC_comp m).isClosed)
      have hyK : y ∈ stageK seq := mem_iInter.mpr (fun m => (mem_iInter.mp hy m).1)
      have hyU : y ∈ Uopen := hF_cov hyK
      exact (mem_iInter.mp hy 0).2 hyU
    obtain ⟨M0, hM0_cov⟩ := hex_M0
    have hF_pos : ∃ δmin : ℝ, 0 < δmin ∧ ∀ n ∈ F, δmin ≤ 2 * (d_n n + η n) := by
      by_cases hFe : F.Nonempty
      · obtain ⟨n0, hn0, hmin⟩ := F.exists_min_image (fun n => 2 * (d_n n + η n)) hFe
        exact ⟨2 * (d_n n0 + η n0), by linarith [hd_nn n0, hη_pos n0], fun n hn => hmin n hn⟩
      · exact ⟨1, one_pos, fun n hn => (hFe ⟨n, hn⟩).elim⟩
    obtain ⟨δmin, hδmin_pos, hδmin_le⟩ := hF_pos
    have hlen_t0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m * (seq.st 0).len) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.mul_const (seq.st 0).len
    obtain ⟨M, hMm0, hMM0, hLM_le⟩ : ∃ M : ℕ, m0 ≤ M ∧ M0 ≤ M ∧ (seq.st M).len ≤ δmin := by
      have ha := (eventually_ge_atTop (max m0 M0)).and
        (hlen_t0.eventually (Iic_mem_nhds hδmin_pos))
      obtain ⟨M, hM1, hM2⟩ := ha.exists
      exact ⟨M, (le_max_left _ _).trans hM1, (le_max_right _ _).trans hM1,
        (stageSeq_len_le_pow seq M).trans hM2⟩
    have hall_hit : (seq.st M).pts ⊆ F.biUnion (fun n =>
        hitPts (seq.st M).pts (seq.st M).len (V n)) := by
      intro b hb
      have hblen : b ≤ b + (seq.st M).len := by linarith [(seq.st M).h_len]
      have hbK : b ∈ stageKlevel seq M0 := hK_anti hMM0 (mem_biUnion hb ⟨le_rfl, hblen⟩)
      obtain ⟨n, hnF, hbn⟩ := mem_iUnion₂.mp (hM0_cov hbK)
      exact Finset.mem_biUnion.mpr ⟨n, hnF, mem_hitPts.mpr ⟨hb, b, ⟨le_rfl, hblen⟩, hbn⟩⟩
    have hcard_sum : ((seq.st M).pts.card : ℝ) ≤
        ∑ n ∈ F, ((hitPts (seq.st M).pts (seq.st M).len (V n)).card : ℝ) := by
      have hnat : (seq.st M).pts.card ≤
          ∑ n ∈ F, (hitPts (seq.st M).pts (seq.st M).len (V n)).card :=
        (Finset.card_le_card hall_hit).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hM_card_pos : (0 : ℝ) < ((seq.st M).pts.card : ℝ) := Nat.cast_pos.mpr (seq.st M).h_ne.card_pos
    have hone_le : (1 : ℝ) ≤ ∑ n ∈ F, C0 * (2 * (d_n n + η n)) ^ s := by
      calc
        (1 : ℝ) = ((seq.st M).pts.card : ℝ) / ((seq.st M).pts.card : ℝ) := (div_self hM_card_pos.ne').symm
        _ ≤ (∑ n ∈ F, ((hitPts (seq.st M).pts (seq.st M).len (V n)).card : ℝ)) /
            ((seq.st M).pts.card : ℝ) := div_le_div_of_nonneg_right hcard_sum hM_card_pos.le
        _ = ∑ n ∈ F, ((hitPts (seq.st M).pts (seq.st M).len (V n)).card : ℝ) /
            ((seq.st M).pts.card : ℝ) := Finset.sum_div ..
        _ ≤ ∑ n ∈ F, C0 * (2 * (d_n n + η n)) ^ s := by
              refine Finset.sum_le_sum (fun n hn => ?_)
              exact stageSeq_mass_bound seq hs0 hs1 hm0_pos hm0_exp hMm0
                (by linarith [hd_nn n, hη_pos n]) (hLM_le.trans (hδmin_le n hn)) (hV_diam n)
    have hsum_F_d : ∑ n ∈ F, (d_n n) ^ s ≤ Sval := by
      have hterm_le (n : ℕ) : ENNReal.ofReal ((d_n n) ^ s) ≤
          ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := by
        by_cases hne : (t n).Nonempty
        · rw [iSup_pos hne, ← hd_eq n, ENNReal.ofReal_rpow_of_nonneg (hd_nn n) hs0.le]
        · have hempty : t n = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          have hd0 : d_n n = 0 := by dsimp only [d_n]; rw [hempty, Metric.ediam_empty]; simp
          rw [hd0, Real.zero_rpow hs0.ne', ENNReal.ofReal_zero]
          exact bot_le
      have h1 : ENNReal.ofReal (∑ n ∈ F, (d_n n) ^ s) ≤
          ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.rpow_nonneg (hd_nn n) s)]
        calc
          ∑ n ∈ F, ENNReal.ofReal ((d_n n) ^ s)
              ≤ ∑ n ∈ F, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s :=
                Finset.sum_le_sum (fun n _ => hterm_le n)
          _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s :=
                ENNReal.sum_le_tsum F
      have h2 := ENNReal.toReal_mono hfin.ne h1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (hd_nn n) s))] at h2
    have hsum_F_η : ∑ n ∈ F, (η n) ^ s ≤ ε := by
      simp_rw [hη_pow]
      have hgeom : Summable (fun n : ℕ => ε / (2 : ℝ) ^ (n + 2)) := by
        have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (ε / 4)
        exact h.summable.congr (fun n => by rw [pow_add, one_div_pow]; ring)
      have hle_tsum : ∑ n ∈ F, ε / (2 : ℝ) ^ (n + 2) ≤ ∑' n : ℕ, ε / (2 : ℝ) ^ (n + 2) :=
        hgeom.sum_le_tsum F (fun n _ => by positivity)
      have htsum_eq : ∑' n : ℕ, ε / (2 : ℝ) ^ (n + 2) = ε / 2 := by
        have h : (fun n : ℕ => ε / (2 : ℝ) ^ (n + 2)) = fun n => (ε / 4) * ((1 / 2 : ℝ) ^ n) := by
          ext n; rw [pow_add, one_div_pow]; ring
        rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      linarith
    have hbound_tot : (1 : ℝ) ≤ C0 * (2 : ℝ) ^ s * (Sval + ε) := by
      calc
        (1 : ℝ) ≤ ∑ n ∈ F, C0 * (2 * (d_n n + η n)) ^ s := hone_le
        _ ≤ ∑ n ∈ F, C0 * (2 : ℝ) ^ s * ((d_n n) ^ s + (η n) ^ s) := by
              refine Finset.sum_le_sum (fun n _ => ?_)
              rw [Real.mul_rpow (by norm_num) (by linarith [hd_nn n, hη_pos n]), mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow hs0 hs1.le (hd_nn n) (hη_pos n).le)
                  (Real.rpow_nonneg (by norm_num) s)) hC0_pos.le
        _ = C0 * (2 : ℝ) ^ s * (∑ n ∈ F, (d_n n) ^ s + ∑ n ∈ F, (η n) ^ s) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ C0 * (2 : ℝ) ^ s * (Sval + ε) := by
              gcongr
    have hpos_C2 : 0 < C0 * (2 : ℝ) ^ s := by positivity
    have hge_div : 1 / (C0 * (2 : ℝ) ^ s) ≤ Sval + ε := (div_le_iff₀ hpos_C2).mpr (by linarith)
    dsimp only [ε] at hge_div
    linarith
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hpos_mu)

private lemma fiber_dimH_ge {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {R : Subring ℝ} (hR_count : (R : Set ℝ).Countable) (hR_sub : (R : Set ℝ) ⊆ D x) :
    ENNReal.ofReal x ≤ dimH {y : ℝ | (Subring.closure (insert y (R : Set ℝ)) : Set ℝ) ⊆ D x} := by
  obtain ⟨f, hf_deg, hf_inf⟩ := exists_poly_seq hR_count
  let seq := buildStageSeq hx hx1 f hf_deg
  have hK_sub : stageK seq ⊆ {y : ℝ | (Subring.closure (insert y (R : Set ℝ)) : Set ℝ) ⊆ D x} :=
    stageSeq_K_sub seq hR_sub hf_inf
  have hge : ∀ s : ℝ, 0 < s → s < x → ENNReal.ofReal s ≤ dimH (stageK seq) := by
    intro s hs0 hsx
    rw [ENNReal.ofReal_eq_coe_nnreal hs0.le]
    apply le_dimH_of_hausdorffMeasure_ne_zero
    exact stageSeq_hausdorff_ne_zero hx hx1 seq hs0 hsx
  refine le_trans ?_ (dimH_mono hK_sub)
  by_contra hlt
  push Not at hlt
  cases hdim : dimH (stageK seq) with
  | top => rw [hdim] at hlt; exact not_lt_of_ge le_top hlt
  | coe r =>
    rw [hdim] at hlt
    have hrx : (r : ℝ) < x := by
      rw [ENNReal.ofReal_eq_coe_nnreal hx.le, ENNReal.coe_lt_coe] at hlt
      exact hlt
    let s := ((r : ℝ) + x) / 2
    have hs0 : 0 < s := by dsimp only [s]; linarith [r.2]
    have hsx : s < x := by dsimp only [s]; linarith
    have hsr := hge s hs0 hsx
    rw [hdim, ENNReal.ofReal_eq_coe_nnreal hs0.le, ENNReal.coe_le_coe] at hsr
    have : s ≤ (r : ℝ) := hsr
    dsimp only [s] at this
    linarith

end Erdos1154H1

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1.H1 := by
  intro x hx hx1
  exact ⟨Erdos1154H1.D x, Erdos1154H1.dimH_D_le hx, Erdos1154H1.bot_subset_D hx,
    fun R hRc hRsub => Erdos1154H1.fiber_dimH_ge hx hx1 hRc hRsub⟩

