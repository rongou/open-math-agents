import OMAStatements.S_mo_237483

open OMA.S_mo_237483

namespace OMA.P_mo_237483

open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped MeasureTheory ENNReal NNReal Topology Classical

-- Shift map and word sets

def shift (k : ℤ) (x : ℤ → Fin 2) : ℤ → Fin 2 := fun n => x (n + k)

lemma shift_mem_iff {X : Set (ℤ → Fin 2)}
    (hshift : ∀ x : ℤ → Fin 2, x ∈ X ↔ (fun n : ℤ => x (n + 1)) ∈ X)
    (k : ℤ) (x : ℤ → Fin 2) : x ∈ X ↔ shift k x ∈ X := by
  induction k using Int.induction_on generalizing x with
  | zero =>
    have h0 : shift (0 : ℤ) x = x := by funext m; simp [shift]
    rw [h0]
  | succ n ih =>
    have h1 : x ∈ X ↔ shift (n : ℤ) x ∈ X := ih x
    have h2 : shift (n : ℤ) x ∈ X ↔ (fun m : ℤ => shift (n : ℤ) x (m + 1)) ∈ X :=
      hshift (shift (n : ℤ) x)
    have h3 : (fun m : ℤ => shift (n : ℤ) x (m + 1)) = shift ((n : ℤ) + 1) x := by
      funext m
      simp only [shift]
      congr 1
      omega
    rw [h1, h2, h3]
  | pred n ih =>
    have h1 : shift (-(n : ℤ) - 1) x ∈ X ↔
        (fun m : ℤ => shift (-(n : ℤ) - 1) x (m + 1)) ∈ X :=
      hshift (shift (-(n : ℤ) - 1) x)
    have h2 : (fun m : ℤ => shift (-(n : ℤ) - 1) x (m + 1)) = shift (-(n : ℤ)) x := by
      funext m
      simp only [shift]
      congr 1
      omega
    rw [h2] at h1
    exact (ih x).trans h1.symm

def words (X : Set (ℤ → Fin 2)) (n : ℕ) : Set (Fin n → Fin 2) :=
  (fun (x : ℤ → Fin 2) (i : Fin n) => x (i : ℤ)) '' X

lemma wordCount_eq_toFinset_card (X : Set (ℤ → Fin 2)) (n : ℕ) :
    wordCount X n = (words X n).toFinset.card := by
  rw [wordCount, words, ← Set.ncard_coe_finset]
  congr 1
  exact (Set.coe_toFinset _).symm

lemma wordCount_pos {X : Set (ℤ → Fin 2)} (hne : X.Nonempty) (n : ℕ) :
    0 < wordCount X n := by
  rw [wordCount_eq_toFinset_card, Finset.card_pos]
  rcases hne with ⟨x, hx⟩
  exact ⟨fun i : Fin n => x (i : ℤ), Set.mem_toFinset.mpr ⟨x, hx, rfl⟩⟩

lemma wordCount_le_two_pow (X : Set (ℤ → Fin 2)) (n : ℕ) :
    wordCount X n ≤ 2 ^ n := by
  rw [wordCount_eq_toFinset_card]
  calc (words X n).toFinset.card
      ≤ Fintype.card (Fin n → Fin 2) := Finset.card_le_univ _
    _ = 2 ^ n := by simp

lemma entropy_nonneg {X : Set (ℤ → Fin 2)} (hne : X.Nonempty) {h : ℝ}
    (hh : Tendsto (fun n : ℕ => Real.log (wordCount X n) / n) atTop (𝓝 h)) :
    0 ≤ h := by
  apply ge_of_tendsto' hh
  intro n
  apply div_nonneg
  · apply Real.log_nonneg
    exact_mod_cast Nat.succ_le_of_lt (wordCount_pos hne n)
  · exact Nat.cast_nonneg n

-- Series properties for bakerPi

lemma inv_two_pow_summable (n : ℕ) :
    Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + n + 1)) := by
  have h0 : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + n + 1)) =
      (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (n + 1) * ((2 : ℝ)⁻¹) ^ k) := by
    funext k
    rw [← pow_add]
    congr 1
    omega
  rw [heq]
  exact h0.mul_left _

lemma tsum_inv_two_pow_tail (n : ℕ) :
    (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + n + 1)) = ((2 : ℝ)⁻¹) ^ n := by
  have heq : (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + n + 1)) =
      (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (n + 1) * ((2 : ℝ)⁻¹) ^ k) := by
    funext k
    rw [← pow_add]
    congr 1
    omega
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num, pow_succ]
  ring

lemma digit_term_nonneg (b : Fin 2) (k : ℕ) :
    0 ≤ ((b : ℕ) : ℝ) / 2 ^ (k + 1) := by
  positivity

lemma digit_term_le (b : Fin 2) (k : ℕ) :
    ((b : ℕ) : ℝ) / 2 ^ (k + 1) ≤ ((2 : ℝ)⁻¹) ^ (k + 1) := by
  have hb : ((b : ℕ) : ℝ) ≤ 1 := by
    have : (b : ℕ) ≤ 1 := Nat.le_of_lt_succ b.2
    exact_mod_cast this
  rw [inv_pow, div_eq_mul_inv]
  calc ((b : ℕ) : ℝ) * (2 ^ (k + 1))⁻¹ ≤ 1 * (2 ^ (k + 1))⁻¹ := by gcongr
    _ = (2 ^ (k + 1))⁻¹ := one_mul _

lemma digit_summable (f : ℕ → Fin 2) :
    Summable (fun k : ℕ => ((f k : ℕ) : ℝ) / 2 ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => digit_term_nonneg (f k) k)
    (fun k => digit_term_le (f k) k) ?_
  simpa using inv_two_pow_summable 0

lemma digit_tail_nonneg (f : ℕ → Fin 2) (n : ℕ) :
    0 ≤ ∑' k : ℕ, ((f (k + n) : ℕ) : ℝ) / 2 ^ (k + n + 1) :=
  tsum_nonneg (fun k => digit_term_nonneg (f (k + n)) (k + n))

lemma digit_tail_le (f : ℕ → Fin 2) (n : ℕ) :
    (∑' k : ℕ, ((f (k + n) : ℕ) : ℝ) / 2 ^ (k + n + 1)) ≤ ((2 : ℝ)⁻¹) ^ n := by
  have h1 : Summable (fun k : ℕ => ((f (k + n) : ℕ) : ℝ) / 2 ^ (k + n + 1)) :=
    (summable_nat_add_iff n).mpr (digit_summable f)
  calc (∑' k : ℕ, ((f (k + n) : ℕ) : ℝ) / 2 ^ (k + n + 1))
      ≤ ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + n + 1) :=
        h1.tsum_le_tsum (fun k => digit_term_le (f (k + n)) (k + n)) (inv_two_pow_summable n)
    _ = ((2 : ℝ)⁻¹) ^ n := tsum_inv_two_pow_tail n

lemma digit_tsum_split (f : ℕ → Fin 2) (n : ℕ) :
    (∑' k : ℕ, ((f k : ℕ) : ℝ) / 2 ^ (k + 1)) =
      (∑ k ∈ Finset.range n, ((f k : ℕ) : ℝ) / 2 ^ (k + 1)) +
      (∑' k : ℕ, ((f (k + n) : ℕ) : ℝ) / 2 ^ (k + n + 1)) :=
  ((digit_summable f).sum_add_tsum_nat_add n).symm

lemma bakerPi_continuous : Continuous bakerPi := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_tsum (fun n => ?_) (inv_two_pow_summable 0) (fun n x => ?_)
    · exact (continuous_of_discreteTopology (f := fun b : Fin 2 => ((b : ℕ) : ℝ) / 2 ^ (n + 1))).comp
        (continuous_apply ((n : ℤ) + 1))
    · rw [Real.norm_eq_abs, abs_of_nonneg (digit_term_nonneg _ _)]
      simpa using digit_term_le (x ((n : ℤ) + 1)) n
  · refine continuous_tsum (fun n => ?_) (inv_two_pow_summable 0) (fun n x => ?_)
    · exact (continuous_of_discreteTopology (f := fun b : Fin 2 => ((b : ℕ) : ℝ) / 2 ^ (n + 1))).comp
        (continuous_apply (-(n : ℤ)))
    · rw [Real.norm_eq_abs, abs_of_nonneg (digit_term_nonneg _ _)]
      simpa using digit_term_le (x (-(n : ℤ))) n

lemma bakerPi_dist_le_of_eq {n : ℕ} {x y : ℤ → Fin 2}
    (hxy : ∀ i : Fin (2 * n), x ((i : ℤ) - (n : ℤ) + 1) = y ((i : ℤ) - (n : ℤ) + 1)) :
    dist (bakerPi x) (bakerPi y) ≤ ((2 : ℝ)⁻¹) ^ n := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [Real.dist_eq]
    dsimp only [bakerPi]
    rw [digit_tsum_split (fun k => x ((k : ℤ) + 1)) n,
      digit_tsum_split (fun k => y ((k : ℤ) + 1)) n]
    have hsum : ∑ k ∈ Finset.range n, ((x ((k : ℤ) + 1) : ℕ) : ℝ) / 2 ^ (k + 1) =
        ∑ k ∈ Finset.range n, ((y ((k : ℤ) + 1) : ℕ) : ℝ) / 2 ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have h := hxy ⟨k + n, by omega⟩
      have hidx : ((⟨k + n, by omega⟩ : Fin (2 * n)) : ℤ) - (n : ℤ) + 1 = (k : ℤ) + 1 := by
        simp
      rw [hidx] at h
      rw [h]
    rw [hsum, add_sub_add_left_eq_sub]
    have hx0 := digit_tail_nonneg (fun k => x ((k : ℤ) + 1)) n
    have hx1 := digit_tail_le (fun k => x ((k : ℤ) + 1)) n
    have hy0 := digit_tail_nonneg (fun k => y ((k : ℤ) + 1)) n
    have hy1 := digit_tail_le (fun k => y ((k : ℤ) + 1)) n
    rw [abs_le]
    constructor <;> linarith
  · rw [Real.dist_eq]
    dsimp only [bakerPi]
    rw [digit_tsum_split (fun k => x (-(k : ℤ))) n,
      digit_tsum_split (fun k => y (-(k : ℤ))) n]
    have hsum : ∑ k ∈ Finset.range n, ((x (-(k : ℤ)) : ℕ) : ℝ) / 2 ^ (k + 1) =
        ∑ k ∈ Finset.range n, ((y (-(k : ℤ)) : ℕ) : ℝ) / 2 ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have h := hxy ⟨n - 1 - k, by omega⟩
      have hidx : ((⟨n - 1 - k, by omega⟩ : Fin (2 * n)) : ℤ) - (n : ℤ) + 1 = -(k : ℤ) := by
        simp; omega
      rw [hidx] at h
      rw [h]
    rw [hsum, add_sub_add_left_eq_sub]
    have hx0 := digit_tail_nonneg (fun k => x (-(k : ℤ))) n
    have hx1 := digit_tail_le (fun k => x (-(k : ℤ))) n
    have hy0 := digit_tail_nonneg (fun k => y (-(k : ℤ))) n
    have hy1 := digit_tail_le (fun k => y (-(k : ℤ))) n
    rw [abs_le]
    constructor <;> linarith

-- Upper bound on dimH

lemma dimH_le_upper {X : Set (ℤ → Fin 2)} (hne : X.Nonempty)
    (hshift : ∀ x : ℤ → Fin 2, x ∈ X ↔ (fun n : ℤ => x (n + 1)) ∈ X)
    {h : ℝ} (hh : Tendsto (fun n : ℕ => Real.log (wordCount X n) / n) atTop (𝓝 h)) :
    dimH (bakerPi '' X) ≤ ENNReal.ofReal (2 * h / Real.log 2) := by
  have hh0 : 0 ≤ h := entropy_nonneg hne hh
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hlt
  push Not at hlt
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hlt with ⟨dnn, hd1, hd2⟩
  set d : ℝ := (dnn : ℝ)
  have hd_gt : 2 * h / Real.log 2 < d := by
    by_contra hle
    push Not at hle
    exact hd1.not_ge (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hle)
  have hd_pos : 0 < d := lt_of_le_of_lt (by positivity) hd_gt
  have hle_dnn : dimH (bakerPi '' X) ≤ (dnn : ℝ≥0∞) := by
    refine dimH_le_of_hausdorffMeasure_ne_top (d := dnn) ?_
    have hzero : μH[(dnn : ℝ)] (bakerPi '' X) = 0 := by
      rw [← nonpos_iff_eq_zero]
      let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n)
      let ι : ℕ → Type := fun n => (words X (2 * n)).toFinset
      let t : ∀ n : ℕ, ι n → Set (ℝ × ℝ) := fun n w =>
        bakerPi '' {x ∈ X | ∀ i : Fin (2 * n), x ((i : ℤ) - (n : ℤ) + 1) = w.1 i}
      have hr : Tendsto r atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [r] using ENNReal.tendsto_ofReal h0
      have ht : ∀ᶠ n in atTop, ∀ i : ι n, Metric.ediam (t n i) ≤ r n := by
        refine Eventually.of_forall fun n w => ?_
        refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ => ?_
        rcases hy₁ with ⟨x₁, ⟨_, hx₁⟩, rfl⟩
        rcases hy₂ with ⟨x₂, ⟨_, hx₂⟩, rfl⟩
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal (bakerPi_dist_le_of_eq fun i => ?_)
        rw [hx₁ i, hx₂ i]
      have hst : ∀ᶠ n in atTop, bakerPi '' X ⊆ ⋃ i : ι n, t n i := by
        refine Eventually.of_forall fun n y hy => ?_
        rcases hy with ⟨x, hx, rfl⟩
        have hx' : shift (-(n : ℤ) + 1) x ∈ X := (shift_mem_iff hshift (-(n : ℤ) + 1) x).mp hx
        have hw : (fun i : Fin (2 * n) => x ((i : ℤ) - (n : ℤ) + 1)) ∈ (words X (2 * n)).toFinset := by
          rw [Set.mem_toFinset]
          refine ⟨shift (-(n : ℤ) + 1) x, hx', ?_⟩
          funext i
          simp only [shift]
          congr 1
          omega
        exact Set.mem_iUnion.mpr ⟨⟨_, hw⟩, x, ⟨hx, fun _ => rfl⟩, rfl⟩
      have hlim := hausdorffMeasure_le_liminf_sum (dnn : ℝ) (bakerPi '' X) r hr t ht hst
      refine hlim.trans ?_
      have hbound : ∀ n : ℕ, ∑ i : ι n, (Metric.ediam (t n i)) ^ (dnn : ℝ) ≤
          ENNReal.ofReal ((wordCount X (2 * n) : ℝ) * (((2 : ℝ)⁻¹) ^ n) ^ d) := by
        intro n
        have h1 : ∀ i : ι n, (Metric.ediam (t n i)) ^ (dnn : ℝ) ≤ (r n) ^ (dnn : ℝ) := by
          intro i
          have hi : Metric.ediam (t n i) ≤ r n := by
            refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ => ?_
            rcases hy₁ with ⟨x₁, ⟨_, hx₁⟩, rfl⟩
            rcases hy₂ with ⟨x₂, ⟨_, hx₂⟩, rfl⟩
            rw [edist_dist]
            refine ENNReal.ofReal_le_ofReal (bakerPi_dist_le_of_eq fun j => ?_)
            rw [hx₁ j, hx₂ j]
          exact ENNReal.rpow_le_rpow hi hd_pos.le
        calc ∑ i : ι n, (Metric.ediam (t n i)) ^ (dnn : ℝ)
            ≤ ∑ _ : ι n, (r n) ^ (dnn : ℝ) := Finset.sum_le_sum fun i _ => h1 i
          _ = (Fintype.card (ι n) : ℝ≥0∞) * (r n) ^ (dnn : ℝ) := by simp
          _ = ENNReal.ofReal ((wordCount X (2 * n) : ℝ) * (((2 : ℝ)⁻¹) ^ n) ^ d) := by
              rw [Fintype.card_coe, ← wordCount_eq_toFinset_card,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos.le]
      have hreal_tendsto :
          Tendsto (fun n : ℕ => (wordCount X (2 * n) : ℝ) * (((2 : ℝ)⁻¹) ^ n) ^ d) atTop (𝓝 0) := by
        have h2n_nat : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
        have hsub : Tendsto (fun n : ℕ => Real.log (wordCount X (2 * n)) / (2 * n : ℕ)) atTop (𝓝 h) :=
          hh.comp h2n_nat
        have hgap : h < d * Real.log 2 / 2 := by
          have : 2 * h / Real.log 2 * Real.log 2 = 2 * h := div_mul_cancel₀ _ hlog2.ne'
          nlinarith
        have hdiff : Tendsto
            (fun n : ℕ => Real.log (wordCount X (2 * n)) / (2 * n : ℕ) - d * Real.log 2 / 2)
            atTop (𝓝 (h - d * Real.log 2 / 2)) := hsub.sub tendsto_const_nhds
        have hneg : h - d * Real.log 2 / 2 < 0 := sub_neg.mpr hgap
        have hexp_tendsto : Tendsto
            (fun n : ℕ => (2 * n : ℝ) *
              (Real.log (wordCount X (2 * n)) / (2 * n : ℕ) - d * Real.log 2 / 2))
            atTop atBot := by
          have h2n : Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop :=
            Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
          exact Tendsto.atTop_mul_neg hneg h2n hdiff
        have h0 : Tendsto (fun n : ℕ => Real.exp ((2 * n : ℝ) *
            (Real.log (wordCount X (2 * n)) / (2 * n : ℕ) - d * Real.log 2 / 2)))
            atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hexp_tendsto
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hwc : (0 : ℝ) < wordCount X (2 * n) := by exact_mod_cast wordCount_pos hne (2 * n)
        have hn0 : (2 * n : ℝ) ≠ 0 := by positivity
        have hcast : ((2 * n : ℕ) : ℝ) = (2 * n : ℝ) := by push_cast; ring
        rw [hcast, mul_sub, mul_comm (2 * n : ℝ) (_ / _), div_mul_cancel₀ _ hn0,
          Real.exp_sub, Real.exp_log hwc, div_eq_mul_inv]
        congr 1
        rw [← Real.exp_neg, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n)]
        congr 1
        rw [Real.log_pow, Real.log_inv]
        ring
      have henn_tendsto : Tendsto
          (fun n : ℕ => ENNReal.ofReal ((wordCount X (2 * n) : ℝ) * (((2 : ℝ)⁻¹) ^ n) ^ d))
          atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal hreal_tendsto
      calc liminf (fun n => ∑ i : ι n, (Metric.ediam (t n i)) ^ (dnn : ℝ)) atTop
          ≤ liminf (fun n => ENNReal.ofReal ((wordCount X (2 * n) : ℝ) * (((2 : ℝ)⁻¹) ^ n) ^ d))
              atTop := liminf_le_liminf (Eventually.of_forall hbound)
        _ = 0 := henn_tendsto.liminf_eq
    rw [hzero]
    exact ENNReal.zero_ne_top
  exact hd2.not_ge hle_dnn

-- Binary coding and ball-to-cylinders conversion

def binCode (n : ℕ) (f : Fin n → Fin 2) : ℕ :=
  ∑ j : Fin n, (f j : ℕ) * 2 ^ (n - 1 - j.1)

lemma binCode_injective (n : ℕ) : Function.Injective (binCode n) := by
  induction n with
  | zero =>
    intro f g _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro f g hfg
    have hsplit : ∀ h : Fin (n + 1) → Fin 2,
        binCode (n + 1) h = 2 * binCode n (fun j => h j.castSucc) + (h (Fin.last n) : ℕ) := by
      intro h
      unfold binCode
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : n - 1 - j.1 + 1 = n - j.1 := by omega
      simp only [Fin.val_castSucc, Nat.add_sub_cancel]
      rw [← hj, pow_succ]
      ring
    rw [hsplit f, hsplit g] at hfg
    have hlast : (f (Fin.last n) : ℕ) = (g (Fin.last n) : ℕ) := by
      have hf2 : (f (Fin.last n) : ℕ) < 2 := (f (Fin.last n)).2
      have hg2 : (g (Fin.last n) : ℕ) < 2 := (g (Fin.last n)).2
      omega
    have hpre : binCode n (fun j => f j.castSucc) = binCode n (fun j => g j.castSucc) := by
      omega
    have hinit := ih hpre
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact Fin.ext hlast
    · intro j
      exact congr_fun hinit j

lemma binCode_div_two_pow (n : ℕ) (f : Fin n → Fin 2) :
    ((binCode n f : ℕ) : ℝ) / 2 ^ n =
      ∑ j : Fin n, ((f j : ℕ) : ℝ) / 2 ^ (j.1 + 1) := by
  unfold binCode
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.1 + 1 + (n - 1 - j.1) = n := by omega
  have hpow : (2 : ℝ) ^ n = 2 ^ (j.1 + 1) * 2 ^ (n - 1 - j.1) := by
    rw [← pow_add, hj]
  rw [hpow, mul_div_mul_right _ _ (by positivity)]

lemma ball_preimage_words_card_le (y : ℝ × ℝ) (n : ℕ) (r : ℝ)
    (hr : 4 * r ≤ ((2 : ℝ)⁻¹) ^ n) :
    ({w : Fin (2 * n) → Fin 2 | ∃ x : ℤ → Fin 2,
        bakerPi x ∈ Metric.ball y (2 * r) ∧
        ∀ i : Fin (2 * n), x ((i : ℤ) - (n : ℤ) + 1) = w i}.toFinset).card ≤ 9 := by
  set a₀ : ℤ := ⌊y.1 * 2 ^ n⌋
  set b₀ : ℤ := ⌊y.2 * 2 ^ n⌋
  set target : Finset (ℤ × ℤ) :=
    (Finset.Icc (a₀ - 1) (a₀ + 1)) ×ˢ (Finset.Icc (b₀ - 1) (b₀ + 1))
  let Φ : (Fin (2 * n) → Fin 2) → ℤ × ℤ := fun w =>
    ((binCode n (fun j => w ⟨j.1 + n, by omega⟩) : ℤ),
     (binCode n (fun j => w ⟨n - 1 - j.1, by omega⟩) : ℤ))
  have hΦ_inj : Function.Injective Φ := by
    intro w₁ w₂ h12
    have ha : binCode n (fun j => w₁ ⟨j.1 + n, by omega⟩) =
        binCode n (fun j => w₂ ⟨j.1 + n, by omega⟩) := by
      have := congr_arg Prod.fst h12
      dsimp only [Φ] at this
      exact_mod_cast this
    have hb : binCode n (fun j => w₁ ⟨n - 1 - j.1, by omega⟩) =
        binCode n (fun j => w₂ ⟨n - 1 - j.1, by omega⟩) := by
      have := congr_arg Prod.snd h12
      dsimp only [Φ] at this
      exact_mod_cast this
    have ha' := binCode_injective n ha
    have hb' := binCode_injective n hb
    funext i
    by_cases hi : i.1 < n
    · have h := congr_fun hb' ⟨n - 1 - i.1, by omega⟩
      convert h using 2 <;> exact Fin.ext (by simp; omega)
    · have h := congr_fun ha' ⟨i.1 - n, by omega⟩
      convert h using 2 <;> exact Fin.ext (by simp; omega)
  have hmaps : ∀ w ∈ ({w : Fin (2 * n) → Fin 2 | ∃ x : ℤ → Fin 2,
      bakerPi x ∈ Metric.ball y (2 * r) ∧
      ∀ i : Fin (2 * n), x ((i : ℤ) - (n : ℤ) + 1) = w i}).toFinset,
      Φ w ∈ target := by
    intro w hw
    rw [Set.mem_toFinset] at hw
    rcases hw with ⟨x, hxball, hxw⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hxball
    have h2n_pos : (0 : ℝ) < 2 ^ n := by positivity
    have h2r_le : 2 * r ≤ ((2 : ℝ)⁻¹) ^ n / 2 := by linarith
    have hcoord : ∀ (f : ℕ → Fin 2) (u : ℝ) (g : Fin n → Fin 2),
        (∀ j : Fin n, f j.1 = g j) →
        |(∑' k : ℕ, ((f k : ℕ) : ℝ) / 2 ^ (k + 1)) - u| < 2 * r →
        ⌊u * 2 ^ n⌋ - 1 ≤ (binCode n g : ℤ) ∧ (binCode n g : ℤ) ≤ ⌊u * 2 ^ n⌋ + 1 := by
      intro f u g hfg hdist
      have hsplit := digit_tsum_split f n
      have htail0 := digit_tail_nonneg f n
      have htail1 := digit_tail_le f n
      have hpref : ∑ k ∈ Finset.range n, ((f k : ℕ) : ℝ) / 2 ^ (k + 1) =
          ((binCode n g : ℕ) : ℝ) / 2 ^ n := by
        rw [binCode_div_two_pow, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfg j]
      rw [hpref] at hsplit
      rw [abs_lt] at hdist
      have hlow_real : u - (3 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ n < ((binCode n g : ℕ) : ℝ) / 2 ^ n := by
        linarith
      have hhigh_real : ((binCode n g : ℕ) : ℝ) / 2 ^ n < u + (1 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ n := by
        linarith
      have hinv : ((2 : ℝ)⁻¹) ^ n * 2 ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      have h1 : u * 2 ^ n - 3 / 2 < ((binCode n g : ℕ) : ℝ) := by
        have := mul_lt_mul_of_pos_right hlow_real h2n_pos
        rw [div_mul_cancel₀ _ h2n_pos.ne'] at this
        have hcalc : (u - 3 / 2 * ((2 : ℝ)⁻¹) ^ n) * 2 ^ n = u * 2 ^ n - 3 / 2 := by
          calc (u - 3 / 2 * ((2 : ℝ)⁻¹) ^ n) * 2 ^ n
              = u * 2 ^ n - 3 / 2 * (((2 : ℝ)⁻¹) ^ n * 2 ^ n) := by ring
            _ = u * 2 ^ n - 3 / 2 := by rw [hinv]; ring
        linarith
      have h2 : ((binCode n g : ℕ) : ℝ) < u * 2 ^ n + 1 / 2 := by
        have := mul_lt_mul_of_pos_right hhigh_real h2n_pos
        rw [div_mul_cancel₀ _ h2n_pos.ne'] at this
        have hcalc : (u + 1 / 2 * ((2 : ℝ)⁻¹) ^ n) * 2 ^ n = u * 2 ^ n + 1 / 2 := by
          calc (u + 1 / 2 * ((2 : ℝ)⁻¹) ^ n) * 2 ^ n
              = u * 2 ^ n + 1 / 2 * (((2 : ℝ)⁻¹) ^ n * 2 ^ n) := by ring
            _ = u * 2 ^ n + 1 / 2 := by rw [hinv]; ring
        linarith
      have hfl1 : (⌊u * 2 ^ n⌋ : ℝ) ≤ u * 2 ^ n := Int.floor_le _
      have hfl2 : u * 2 ^ n < (⌊u * 2 ^ n⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hi1 : (⌊u * 2 ^ n⌋ - 2 : ℤ) < (binCode n g : ℤ) := by
        have : ((⌊u * 2 ^ n⌋ - 2 : ℤ) : ℝ) < ((binCode n g : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      have hi2 : (binCode n g : ℤ) < (⌊u * 2 ^ n⌋ + 2 : ℤ) := by
        have : ((binCode n g : ℤ) : ℝ) < ((⌊u * 2 ^ n⌋ + 2 : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      omega
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · refine hcoord (fun k => x ((k : ℤ) + 1)) y.1 (fun j => w ⟨j.1 + n, by omega⟩) ?_ ?_
      · intro j
        have h := hxw ⟨j.1 + n, by omega⟩
        have hidx : ((⟨j.1 + n, by omega⟩ : Fin (2 * n)) : ℤ) - (n : ℤ) + 1 = (j.1 : ℤ) + 1 := by
          simp
        rw [hidx] at h
        exact h
      · simpa [Real.dist_eq, bakerPi] using hxball.1
    · refine hcoord (fun k => x (-(k : ℤ))) y.2 (fun j => w ⟨n - 1 - j.1, by omega⟩) ?_ ?_
      · intro j
        have h := hxw ⟨n - 1 - j.1, by omega⟩
        have hidx : ((⟨n - 1 - j.1, by omega⟩ : Fin (2 * n)) : ℤ) - (n : ℤ) + 1 = -(j.1 : ℤ) := by
          simp; omega
        rw [hidx] at h
        exact h
      · simpa [Real.dist_eq, bakerPi] using hxball.2
  have hcard : ({w : Fin (2 * n) → Fin 2 | ∃ x : ℤ → Fin 2,
      bakerPi x ∈ Metric.ball y (2 * r) ∧
      ∀ i : Fin (2 * n), x ((i : ℤ) - (n : ℤ) + 1) = w i}.toFinset).card ≤ target.card :=
    Finset.card_le_card_of_injOn Φ hmaps (fun a _ b _ h => hΦ_inj h)
  refine hcard.trans ?_
  have hIcc : ∀ z : ℤ, (Finset.Icc (z - 1) (z + 1)).card = 3 := by
    intro z
    rw [Int.card_Icc]
    omega
  simp [target, Finset.card_product, hIcc]

-- Extracting a finite cylinder cover from zero Hausdorff measure

lemma exists_cylinder_cover {X : Set (ℤ → Fin 2)} (hclosed : IsClosed X)
    {s : ℝ} (hs : 0 < s) (hzero : μH[s] (bakerPi '' X) = 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀) :
    ∃ (k : ℕ) (rad : Fin k → ℕ) (word : ∀ i : Fin k, Fin (2 * rad i) → Fin 2),
      (∀ i, M₀ ≤ rad i) ∧
      (∀ x ∈ X, ∃ i : Fin k, ∀ j : Fin (2 * rad i), x ((j : ℤ) - (rad i : ℤ) + 1) = word i j) ∧
      (∑ i : Fin k, (((2 : ℝ)⁻¹) ^ rad i) ^ s) ≤ 1 := by
  set δ : ℝ := ((2 : ℝ)⁻¹) ^ (M₀ + 2)
  have hδ_pos : 0 < δ := by positivity
  set η : ℝ := 1 / (18 * (8 : ℝ) ^ s)
  have hη_pos : 0 < η := by positivity
  have hinf_zero :
      (⨅ (t : ℕ → Set (ℝ × ℝ)) (_ : bakerPi '' X ⊆ ⋃ m, t m)
        (_ : ∀ m, Metric.ediam (t m) ≤ ENNReal.ofReal δ),
        ∑' m, ⨆ _ : (t m).Nonempty, (Metric.ediam (t m)) ^ s) < ENNReal.ofReal η := by
    have hle : (⨅ (t : ℕ → Set (ℝ × ℝ)) (_ : bakerPi '' X ⊆ ⋃ m, t m)
        (_ : ∀ m, Metric.ediam (t m) ≤ ENNReal.ofReal δ),
        ∑' m, ⨆ _ : (t m).Nonempty, (Metric.ediam (t m)) ^ s) ≤ μH[s] (bakerPi '' X) := by
      rw [hausdorffMeasure_apply]
      exact le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos) le_rfl
    rw [hzero] at hle
    exact lt_of_le_of_lt hle (ENNReal.ofReal_pos.mpr hη_pos)
  simp only [iInf_lt_iff] at hinf_zero
  rcases hinf_zero with ⟨t, hcov, hdiam, hsum_lt⟩
  let eps : ℕ → ℝ := fun m => min δ ((η / 2 ^ (m + 2)) ^ s⁻¹)
  have heps_pos : ∀ m, 0 < eps m := by
    intro m
    exact lt_min hδ_pos (Real.rpow_pos_of_pos (by positivity) _)
  have heps_le : ∀ m, eps m ≤ δ := fun m => min_le_left _ _
  have heps_pow : ∀ m, (eps m) ^ s ≤ η / 2 ^ (m + 2) := by
    intro m
    calc (eps m) ^ s
        ≤ ((η / 2 ^ (m + 2)) ^ s⁻¹) ^ s :=
          Real.rpow_le_rpow (heps_pos m).le (min_le_right _ _) hs.le
      _ = η / 2 ^ (m + 2) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs.ne', Real.rpow_one]
  let radm : ℕ → ℝ := fun m => max (Metric.ediam (t m)).toReal (eps m)
  have hradm_pos : ∀ m, 0 < radm m := fun m => lt_of_lt_of_le (heps_pos m) (le_max_right _ _)
  have hradm_le : ∀ m, radm m ≤ δ := fun m =>
    max_le ((ENNReal.toReal_le_of_le_ofReal hδ_pos.le (hdiam m))) (heps_le m)
  let center : ℕ → ℝ × ℝ := fun m =>
    if hne : (t m).Nonempty then hne.some else (0, 0)
  have hsub_ball : ∀ m, t m ⊆ Metric.ball (center m) (2 * radm m) := by
    intro m z hz
    have hne : (t m).Nonempty := ⟨z, hz⟩
    have hc : center m ∈ t m := by simp [center, hne, hne.some_mem]
    rw [Metric.mem_ball]
    have hfin : Metric.ediam (t m) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam m)
    have hdz : dist z (center m) ≤ (Metric.ediam (t m)).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin, ← edist_dist]
      exact Metric.edist_le_ediam_of_mem hz hc
    linarith [le_max_left (Metric.ediam (t m)).toReal (eps m), hradm_pos m]
  have hcompact : IsCompact (bakerPi '' X) :=
    hclosed.isCompact.image bakerPi_continuous
  have hopen_cov : bakerPi '' X ⊆ ⋃ m : ℕ, Metric.ball (center m) (2 * radm m) :=
    hcov.trans (Set.iUnion_mono hsub_ball)
  rcases hcompact.elim_finite_subcover (fun m => Metric.ball (center m) (2 * radm m))
      (fun _ => Metric.isOpen_ball) hopen_cov with ⟨F, hFcov⟩
  -- For each m ∈ F, choose n_m ≥ M₀ with 2⁻¹^(n_m+1) < 4 * radm m ≤ 2⁻¹^n_m
  have hexists_n : ∀ m : ℕ, ∃ n : ℕ, M₀ ≤ n ∧
      ((2 : ℝ)⁻¹) ^ (n + 1) < 4 * radm m ∧ 4 * radm m ≤ ((2 : ℝ)⁻¹) ^ n := by
    intro m
    have h4pos : 0 < 4 * radm m := by linarith [hradm_pos m]
    have h4le : 4 * radm m ≤ ((2 : ℝ)⁻¹) ^ M₀ := by
      have h1 := hradm_le m
      have h2 : 4 * δ = ((2 : ℝ)⁻¹) ^ M₀ := by
        dsimp [δ]
        rw [pow_add, pow_two]
        ring
      linarith
    have hex : ∃ n : ℕ, ((2 : ℝ)⁻¹) ^ n < 4 * radm m := by
      have htend : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact (htend.eventually (gt_mem_nhds h4pos)).exists
    let n1 := Nat.find hex
    have hn1_lt : ((2 : ℝ)⁻¹) ^ n1 < 4 * radm m := Nat.find_spec hex
    have hn1_gt : M₀ < n1 := by
      by_contra hle
      push Not at hle
      have hpow : ((2 : ℝ)⁻¹) ^ M₀ ≤ ((2 : ℝ)⁻¹) ^ n1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      linarith
    refine ⟨n1 - 1, by omega, ?_, ?_⟩
    · have : n1 - 1 + 1 = n1 := by omega
      rw [this]
      exact hn1_lt
    · have hnot : ¬(((2 : ℝ)⁻¹) ^ (n1 - 1) < 4 * radm m) :=
        Nat.find_min hex (by omega)
      linarith
  choose nm hnm_ge hnm_lt hnm_le using hexists_n
  -- Sum bound on F
  have hsum_F : ∑ m ∈ F, (radm m) ^ s < 2 * η := by
    have hterm : ∀ m ∈ F, (radm m) ^ s ≤
        (if (t m).Nonempty then (Metric.ediam (t m)).toReal ^ s else 0) + η / 2 ^ (m + 2) := by
      intro m _
      by_cases hne : (t m).Nonempty
      · simp only [hne, ite_true]
        dsimp [radm]
        rcases le_total (Metric.ediam (t m)).toReal (eps m) with hle | hle
        · rw [max_eq_right hle]
          have : 0 ≤ (Metric.ediam (t m)).toReal ^ s :=
            Real.rpow_nonneg ENNReal.toReal_nonneg _
          linarith [heps_pow m]
        · rw [max_eq_left hle]
          linarith [show (0 : ℝ) < η / 2 ^ (m + 2) by positivity]
      · simp only [hne, ite_false, zero_add]
        have hemp : t m = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        have hdm : (Metric.ediam (t m)).toReal = 0 := by
          rw [hemp]
          simp [Metric.ediam_empty]
        dsimp [radm]
        rw [hdm, max_eq_right (heps_pos m).le]
        exact heps_pow m
    have hsum1 : ∑ m ∈ F, (if (t m).Nonempty then (Metric.ediam (t m)).toReal ^ s else 0) < η := by
      have hle_enn : ENNReal.ofReal
          (∑ m ∈ F, (if (t m).Nonempty then (Metric.ediam (t m)).toReal ^ s else 0)) ≤
          ∑' m, ⨆ _ : (t m).Nonempty, (Metric.ediam (t m)) ^ s := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => by split_ifs <;> positivity)]
        refine (Finset.sum_le_sum fun m _ => ?_).trans (ENNReal.sum_le_tsum F)
        by_cases hne : (t m).Nonempty
        · simp only [hne, ite_true, ciSup_pos]
          have hfin : Metric.ediam (t m) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam m)
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.le,
            ENNReal.ofReal_toReal hfin]
        · simp [hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hη_pos).mp (lt_of_le_of_lt hle_enn hsum_lt)
    have hsum2 : ∑ m ∈ F, η / 2 ^ (m + 2) ≤ η := by
      have hgs : Summable (fun m : ℕ => η / 2 ^ (m + 2)) := by
        have : (fun m : ℕ => η / 2 ^ (m + 2)) = fun m => (η / 4) * ((2 : ℝ)⁻¹) ^ m := by
          funext m; rw [inv_pow, pow_add, pow_two]; ring
        rw [this]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hts : (∑' m : ℕ, η / 2 ^ (m + 2)) = η / 2 := by
        have : (fun m : ℕ => η / 2 ^ (m + 2)) = fun m => (η / 4) * ((2 : ℝ)⁻¹) ^ m := by
          funext m; rw [inv_pow, pow_add, pow_two]; ring
        rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
          show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num]
        ring
      calc ∑ m ∈ F, η / 2 ^ (m + 2)
          ≤ ∑' m : ℕ, η / 2 ^ (m + 2) := hgs.sum_le_tsum F (fun m _ => by positivity)
        _ = η / 2 := hts
        _ ≤ η := by linarith
    calc ∑ m ∈ F, (radm m) ^ s
        ≤ ∑ m ∈ F, ((if (t m).Nonempty then (Metric.ediam (t m)).toReal ^ s else 0) +
            η / 2 ^ (m + 2)) := Finset.sum_le_sum hterm
      _ = (∑ m ∈ F, (if (t m).Nonempty then (Metric.ediam (t m)).toReal ^ s else 0)) +
            ∑ m ∈ F, η / 2 ^ (m + 2) := Finset.sum_add_distrib
      _ < η + η := by linarith
      _ = 2 * η := by ring
  -- Build the finite cylinder list as a Sigma finset over m ∈ F
  let Wm : ∀ m : ℕ, Finset (Fin (2 * nm m) → Fin 2) := fun m =>
    {w : Fin (2 * nm m) → Fin 2 | ∃ x : ℤ → Fin 2,
      bakerPi x ∈ Metric.ball (center m) (2 * radm m) ∧
      ∀ i : Fin (2 * nm m), x ((i : ℤ) - (nm m : ℤ) + 1) = w i}.toFinset
  let pairs : Finset (Σ m : ℕ, Fin (2 * nm m) → Fin 2) := F.sigma Wm
  let e := pairs.equivFin
  refine ⟨pairs.card, fun i => nm (e.symm i).1.1, fun i => (e.symm i).1.2, ?_, ?_, ?_⟩
  · intro i
    exact hnm_ge _
  · intro x hx
    have hmem : bakerPi x ∈ ⋃ m ∈ F, Metric.ball (center m) (2 * radm m) :=
      hFcov ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨m, hmF, hxball⟩
    let w : Fin (2 * nm m) → Fin 2 := fun j => x ((j : ℤ) - (nm m : ℤ) + 1)
    have hw : w ∈ Wm m := by
      simp only [Wm, Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨x, hxball, fun _ => rfl⟩
    have hp : (⟨m, w⟩ : Σ m : ℕ, Fin (2 * nm m) → Fin 2) ∈ pairs :=
      Finset.mem_sigma.mpr ⟨hmF, hw⟩
    refine ⟨e ⟨⟨m, w⟩, hp⟩, ?_⟩
    dsimp only
    have he : e.symm (e ⟨⟨m, w⟩, hp⟩) = ⟨⟨m, w⟩, hp⟩ := e.symm_apply_apply _
    generalize e.symm (e ⟨⟨m, w⟩, hp⟩) = z at he ⊢
    subst he
    intro j
    rfl
  · have hrew : ∑ i : Fin pairs.card, (((2 : ℝ)⁻¹) ^ nm (e.symm i).1.1) ^ s =
        ∑ p ∈ pairs, (((2 : ℝ)⁻¹) ^ nm p.1) ^ s := by
      rw [← Finset.sum_attach pairs (fun p => (((2 : ℝ)⁻¹) ^ nm p.1) ^ s)]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [hrew, Finset.sum_sigma]
    have hterm2 : ∀ m ∈ F, ∑ _ ∈ Wm m, (((2 : ℝ)⁻¹) ^ nm m) ^ s ≤
        9 * (8 : ℝ) ^ s * (radm m) ^ s := by
      intro m _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Wm m).card : ℝ) ≤ 9 := by
        have hnat : (Wm m).card ≤ 9 :=
          ball_preimage_words_card_le (center m) (nm m) (radm m) (hnm_le m)
        exact_mod_cast hnat
      have hpow : (((2 : ℝ)⁻¹) ^ nm m) ^ s ≤ (8 : ℝ) ^ s * (radm m) ^ s := by
        have hlt : ((2 : ℝ)⁻¹) ^ nm m < 8 * radm m := by
          have := hnm_lt m
          rw [pow_succ] at this
          linarith
        calc (((2 : ℝ)⁻¹) ^ nm m) ^ s
            ≤ (8 * radm m) ^ s := Real.rpow_le_rpow (by positivity) hlt.le hs.le
          _ = (8 : ℝ) ^ s * (radm m) ^ s := Real.mul_rpow (by norm_num) (hradm_pos m).le
      calc ((Wm m).card : ℝ) * (((2 : ℝ)⁻¹) ^ nm m) ^ s
          ≤ 9 * ((8 : ℝ) ^ s * (radm m) ^ s) := by
            exact mul_le_mul hcard hpow (by positivity) (by norm_num)
        _ = 9 * (8 : ℝ) ^ s * (radm m) ^ s := by ring
    calc ∑ m ∈ F, ∑ _ ∈ Wm m, (((2 : ℝ)⁻¹) ^ nm m) ^ s
        ≤ ∑ m ∈ F, (9 * (8 : ℝ) ^ s * (radm m) ^ s) := Finset.sum_le_sum hterm2
      _ = 9 * (8 : ℝ) ^ s * ∑ m ∈ F, (radm m) ^ s := by rw [Finset.mul_sum]
      _ ≤ 9 * (8 : ℝ) ^ s * (2 * η) := by
          exact mul_le_mul_of_nonneg_left hsum_F.le (by positivity)
      _ = 1 := by
          have h8pos : (8 : ℝ) ^ s ≠ 0 := by positivity
          dsimp [η]
          field_simp
          ring

-- Greedy interval covering and disjoint half selection

noncomputable def greedyIntervals (L : ℕ) (a b : Fin L → ℤ)
    (hab : ∀ m : Fin L, a m ≤ (m : ℤ) ∧ (m : ℤ) ≤ b m) (p : ℕ) : List (Fin L) :=
  if hp : p < L then
    let S : Finset (Fin L) := Finset.univ.filter (fun m => a m ≤ (p : ℤ) ∧ (p : ℤ) ≤ b m)
    have hS : S.Nonempty := ⟨⟨p, hp⟩, by simp [S, hab ⟨p, hp⟩]⟩
    let m := Classical.choose (Finset.exists_max_image S b hS)
    have hm : m ∈ S ∧ ∀ y ∈ S, b y ≤ b m :=
      Classical.choose_spec (Finset.exists_max_image S b hS)
    have hpm : (p : ℤ) ≤ b (Classical.choose (Finset.exists_max_image S b hS)) :=
      (Finset.mem_filter.mp hm.1).2.2
    m :: greedyIntervals L a b hab (b m + 1).toNat
  else []
termination_by L - p
decreasing_by
  omega

lemma greedyIntervals_covers (L : ℕ) (a b : Fin L → ℤ)
    (hab : ∀ m : Fin L, a m ≤ (m : ℤ) ∧ (m : ℤ) ≤ b m) (p : ℕ) :
    ∀ q : ℕ, p ≤ q → q < L →
      ∃ m ∈ greedyIntervals L a b hab p, a m ≤ (q : ℤ) ∧ (q : ℤ) ≤ b m := by
  intro q hpq hqL
  rw [greedyIntervals]
  have hp : p < L := lt_of_le_of_lt hpq hqL
  rw [dif_pos hp]
  set S : Finset (Fin L) := Finset.univ.filter (fun m => a m ≤ (p : ℤ) ∧ (p : ℤ) ≤ b m)
  have hS : S.Nonempty := ⟨⟨p, hp⟩, by simp [S, hab ⟨p, hp⟩]⟩
  set m := Classical.choose (Finset.exists_max_image S b hS)
  have hm : m ∈ S ∧ ∀ y ∈ S, b y ≤ b m :=
    Classical.choose_spec (Finset.exists_max_image S b hS)
  have hmS : a m ≤ (p : ℤ) ∧ (p : ℤ) ≤ b m := (Finset.mem_filter.mp hm.1).2
  have hpm : (p : ℤ) ≤ b (Classical.choose (Finset.exists_max_image S b hS)) := hmS.2
  by_cases hqb : (q : ℤ) ≤ b m
  · exact ⟨m, List.mem_cons_self, le_trans hmS.1 (by omega), hqb⟩
  · have hnext : (b m + 1).toNat ≤ q := by omega
    rcases greedyIntervals_covers L a b hab (b m + 1).toNat q hnext hqL with ⟨m', hm', h1, h2⟩
    exact ⟨m', List.mem_cons_of_mem m hm', h1, h2⟩
termination_by L - p
decreasing_by
  omega

lemma greedyIntervals_b_ge (L : ℕ) (a b : Fin L → ℤ)
    (hab : ∀ m : Fin L, a m ≤ (m : ℤ) ∧ (m : ℤ) ≤ b m) (p : ℕ) :
    ∀ m ∈ greedyIntervals L a b hab p, (p : ℤ) ≤ b m := by
  intro m hm
  rw [greedyIntervals] at hm
  split_ifs at hm with hp
  · set S : Finset (Fin L) := Finset.univ.filter (fun x => a x ≤ (p : ℤ) ∧ (p : ℤ) ≤ b x)
    have hS : S.Nonempty := ⟨⟨p, hp⟩, by simp [S, hab ⟨p, hp⟩]⟩
    set m0 := Classical.choose (Finset.exists_max_image S b hS)
    have hm0 : m0 ∈ S ∧ ∀ y ∈ S, b y ≤ b m0 :=
      Classical.choose_spec (Finset.exists_max_image S b hS)
    have hm0S : a m0 ≤ (p : ℤ) ∧ (p : ℤ) ≤ b m0 := (Finset.mem_filter.mp hm0.1).2
    have hpm : (p : ℤ) ≤ b (Classical.choose (Finset.exists_max_image S b hS)) := hm0S.2
    rcases List.mem_cons.mp hm with rfl | htail
    · exact hm0S.2
    · have hih := greedyIntervals_b_ge L a b hab (b m0 + 1).toNat m htail
      omega
  · simp at hm
termination_by L - p
decreasing_by
  omega

lemma greedyIntervals_sep (L : ℕ) (a b : Fin L → ℤ)
    (hab : ∀ m : Fin L, a m ≤ (m : ℤ) ∧ (m : ℤ) ≤ b m) (p : ℕ) :
    ∀ (j k : ℕ) (hj : j < (greedyIntervals L a b hab p).length)
      (hk : k < (greedyIntervals L a b hab p).length),
      j + 2 ≤ k →
      b ((greedyIntervals L a b hab p)[j]) < a ((greedyIntervals L a b hab p)[k]) := by
  intro j k hj hk hjk
  set seq := greedyIntervals L a b hab p
  have hdef : seq = greedyIntervals L a b hab p := rfl
  rw [greedyIntervals] at hdef
  by_cases hp : p < L
  · rw [dif_pos hp] at hdef
    set S : Finset (Fin L) := Finset.univ.filter (fun x => a x ≤ (p : ℤ) ∧ (p : ℤ) ≤ b x)
    have hS : S.Nonempty := ⟨⟨p, hp⟩, by simp [S, hab ⟨p, hp⟩]⟩
    set m0 := Classical.choose (Finset.exists_max_image S b hS)
    have hm0 : m0 ∈ S ∧ ∀ y ∈ S, b y ≤ b m0 :=
      Classical.choose_spec (Finset.exists_max_image S b hS)
    have hm0S : a m0 ≤ (p : ℤ) ∧ (p : ℤ) ≤ b m0 := (Finset.mem_filter.mp hm0.1).2
    have hpm : (p : ℤ) ≤ b (Classical.choose (Finset.exists_max_image S b hS)) := hm0S.2
    set p1 : ℕ := (b m0 + 1).toNat
    have hp1_eq : (p1 : ℤ) = b m0 + 1 := by dsimp [p1]; omega
    set seq1 := greedyIntervals L a b hab p1
    have hseq : seq = m0 :: seq1 := hdef
    cases j with
    | zero =>
      cases k with
      | zero => omega
      | succ k1 =>
        cases k1 with
        | zero => omega
        | succ k2 =>
          have hk1 : k2 + 1 < seq1.length := by rw [hseq, List.length_cons] at hk; omega
          have hseq1_ne : seq1 ≠ [] := by intro h; simp [h] at hk1
          have hp1 : p1 < L := by
            by_contra hge
            have : seq1 = [] := by
              dsimp [seq1]; rw [greedyIntervals, dif_neg hge]
            exact hseq1_ne this
          have hdef1 : seq1 = greedyIntervals L a b hab p1 := rfl
          rw [greedyIntervals, dif_pos hp1] at hdef1
          set S1 : Finset (Fin L) := Finset.univ.filter (fun x => a x ≤ (p1 : ℤ) ∧ (p1 : ℤ) ≤ b x)
          have hS1 : S1.Nonempty := ⟨⟨p1, hp1⟩, by simp [S1, hab ⟨p1, hp1⟩]⟩
          set m1 := Classical.choose (Finset.exists_max_image S1 b hS1)
          have hm1 : m1 ∈ S1 ∧ ∀ y ∈ S1, b y ≤ b m1 :=
            Classical.choose_spec (Finset.exists_max_image S1 b hS1)
          have hm1S : a m1 ≤ (p1 : ℤ) ∧ (p1 : ℤ) ≤ b m1 := (Finset.mem_filter.mp hm1.1).2
          set p2 : ℕ := (b m1 + 1).toNat
          have hp2_eq : (p2 : ℤ) = b m1 + 1 := by dsimp [p2]; omega
          set seq2 := greedyIntervals L a b hab p2
          have hseq1 : seq1 = m1 :: seq2 := hdef1
          have hk2 : k2 < seq2.length := by rw [hseq1, List.length_cons] at hk1; omega
          have hget0 : seq[0] = m0 := by simp [hseq]
          have hgetk : seq[k2 + 2] = seq2[k2] := by simp [hseq, hseq1]
          rw [hget0, hgetk]
          have hmem2 : seq2[k2] ∈ seq2 := List.getElem_mem hk2
          have hb_ge : (p2 : ℤ) ≤ b (seq2[k2]) :=
            greedyIntervals_b_ge L a b hab p2 _ hmem2
          have hnotS1 : seq2[k2] ∉ S1 := by
            intro hmemS1
            have hle := hm1.2 _ hmemS1
            omega
          have hnotcond : ¬(a (seq2[k2]) ≤ (p1 : ℤ) ∧ (p1 : ℤ) ≤ b (seq2[k2])) := by
            intro hc
            exact hnotS1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          omega
    | succ j' =>
      cases k with
      | zero => omega
      | succ k' =>
        have hj' : j' < seq1.length := by rw [hseq, List.length_cons] at hj; omega
        have hk' : k' < seq1.length := by rw [hseq, List.length_cons] at hk; omega
        have hgetj : seq[j' + 1] = seq1[j'] := by simp [hseq]
        have hgetk : seq[k' + 1] = seq1[k'] := by simp [hseq]
        rw [hgetj, hgetk]
        exact greedyIntervals_sep L a b hab p1 j' k' hj' hk' (by omega)
  · rw [dif_neg hp] at hdef
    simp [hdef] at hj
termination_by L - p
decreasing_by
  omega

lemma exists_disjoint_half (L : ℕ) (a b : Fin L → ℤ)
    (hab : ∀ m : Fin L, a m ≤ (m : ℤ) ∧ (m : ℤ) ≤ b m) :
    ∃ (r : ℕ) (idx : Fin r → Fin L),
      (∀ q₁ q₂ : Fin r, q₁ < q₂ → b (idx q₁) < a (idx q₂)) ∧
      L ≤ 2 * ((Finset.univ : Finset (Fin L)).filter
        (fun p : Fin L => ∃ q : Fin r, a (idx q) ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ b (idx q))).card := by
  set seq := greedyIntervals L a b hab 0
  let evenIdx : List (Fin L) :=
    (List.range ((seq.length + 1) / 2)).attach.map
      (fun x => seq[2 * x.1]'(by have := List.mem_range.mp x.2; omega))
  let oddIdx : List (Fin L) :=
    (List.range (seq.length / 2)).attach.map
      (fun x => seq[2 * x.1 + 1]'(by have := List.mem_range.mp x.2; omega))
  let covEven : Finset (Fin L) :=
    Finset.univ.filter (fun p : Fin L => ∃ m ∈ evenIdx, a m ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ b m)
  let covOdd : Finset (Fin L) :=
    Finset.univ.filter (fun p : Fin L => ∃ m ∈ oddIdx, a m ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ b m)
  have hunion : Finset.univ ⊆ covEven ∪ covOdd := by
    intro p _
    rcases greedyIntervals_covers L a b hab 0 p.1 (Nat.zero_le _) p.2 with ⟨m, hm, h1, h2⟩
    have hm' : m ∈ seq := hm
    rcases List.mem_iff_getElem.mp hm' with ⟨j, hj, rfl⟩
    rw [Finset.mem_union]
    rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · left
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, seq[t + t], ?_, h1, h2⟩
      rw [List.mem_map]
      refine ⟨⟨t, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, ?_⟩
      congr 1; dsimp only; omega
    · right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, seq[2 * t + 1], ?_, h1, h2⟩
      rw [List.mem_map]
      exact ⟨⟨t, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, rfl⟩
  have hsum_ge : L ≤ covEven.card + covOdd.card := by
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ ≤ (covEven ∪ covOdd).card := Finset.card_le_card hunion
      _ ≤ covEven.card + covOdd.card := Finset.card_union_le _ _
  by_cases hge : covOdd.card ≤ covEven.card
  · refine ⟨(seq.length + 1) / 2,
      fun q => seq[2 * q.1]'(by omega), ?_, ?_⟩
    · intro q₁ q₂ hlt
      exact greedyIntervals_sep L a b hab 0 (2 * q₁.1) (2 * q₂.1)
        (show 2 * q₁.1 < seq.length by omega) (show 2 * q₂.1 < seq.length by omega) (by omega)
    · have hfilt : covEven = Finset.univ.filter
          (fun p : Fin L => ∃ q : Fin ((seq.length + 1) / 2),
            a (seq[2 * q.1]'(by omega)) ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ b (seq[2 * q.1]'(by omega))) := by
        ext p
        simp only [covEven, evenIdx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
          List.mem_attach, true_and, Subtype.exists, List.mem_range]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, h1, h2⟩
          exact ⟨⟨t, ht⟩, h1, h2⟩
        · rintro ⟨q, h1, h2⟩
          exact ⟨_, ⟨q.1, q.2, rfl⟩, h1, h2⟩
      rw [← hfilt]
      omega
  · refine ⟨seq.length / 2,
      fun q => seq[2 * q.1 + 1]'(by omega), ?_, ?_⟩
    · intro q₁ q₂ hlt
      exact greedyIntervals_sep L a b hab 0 (2 * q₁.1 + 1) (2 * q₂.1 + 1)
        (show 2 * q₁.1 + 1 < seq.length by omega) (show 2 * q₂.1 + 1 < seq.length by omega)
        (by omega)
    · have hfilt : covOdd = Finset.univ.filter
          (fun p : Fin L => ∃ q : Fin (seq.length / 2),
            a (seq[2 * q.1 + 1]'(by omega)) ≤ (p.1 : ℤ) ∧
            (p.1 : ℤ) ≤ b (seq[2 * q.1 + 1]'(by omega))) := by
        ext p
        simp only [covOdd, oddIdx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
          List.mem_attach, true_and, Subtype.exists, List.mem_range]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, h1, h2⟩
          exact ⟨⟨t, ht⟩, h1, h2⟩
        · rintro ⟨q, h1, h2⟩
          exact ⟨_, ⟨q.1, q.2, rfl⟩, h1, h2⟩
      rw [← hfilt]
      omega

-- Fiber counting over fixed disjoint intervals

lemma fiber_card_le {X : Set (ℤ → Fin 2)}
    (hshift : ∀ x : ℤ → Fin 2, x ∈ X ↔ (fun n : ℤ => x (n + 1)) ∈ X)
    {L r : ℕ} (a b : Fin r → ℤ) (hab : ∀ q : Fin r, a q ≤ b q)
    (hsep : ∀ q₁ q₂ : Fin r, q₁ < q₂ → b q₁ < a q₂)
    (fixed : ℤ → Fin 2)
    (F : Finset (Fin L → Fin 2))
    (hF_words : ∀ u ∈ F, u ∈ words X L)
    (hF_agree : ∀ u ∈ F, ∀ p : Fin L,
      (∃ q : Fin r, a q ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ b q) → u p = fixed (p.1 : ℤ))
    {C μ : ℝ} (hC : ∀ g : ℕ, (wordCount X g : ℝ) ≤ C * Real.exp (μ * g)) :
    (F.card : ℝ) ≤ C ^ (r + 1) * Real.exp (μ *
      (((Finset.univ : Finset (Fin L)).filter
        (fun p : Fin L => ∀ q : Fin r, ¬(a q ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ b q))).card : ℝ)) := by
  let lo : Fin (r + 1) → ℕ := fun q =>
    if hq : q.1 = 0 then 0 else min L (b ⟨q.1 - 1, by omega⟩ + 1).toNat
  let hi : Fin (r + 1) → ℕ := fun q =>
    if hq : q.1 = r then L else min L (a ⟨q.1, by omega⟩).toNat
  let len : Fin (r + 1) → ℕ := fun q => hi q - lo q
  let U : Finset (Fin L) := Finset.univ.filter
    (fun p : Fin L => ∀ q : Fin r, ¬(a q ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ b q))
  have hb_mono : ∀ q₁ q₂ : Fin r, q₁ < q₂ → b q₁ < b q₂ := fun q₁ q₂ h =>
    lt_of_lt_of_le (hsep q₁ q₂ h) (hab q₂)
  have ha_mono : ∀ q₁ q₂ : Fin r, q₁ < q₂ → a q₁ < a q₂ := fun q₁ q₂ h =>
    lt_of_le_of_lt (hab q₁) (hsep q₁ q₂ h)
  have hhi_le_L : ∀ q : Fin (r + 1), hi q ≤ L := by
    intro q; dsimp [hi]; split_ifs <;> simp
  have hlo_le_hi : ∀ q : Fin (r + 1), lo q ≤ hi q := by
    intro q
    dsimp [lo, hi]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact min_le_left _ _
    · have hsep' : b ⟨q.1 - 1, by omega⟩ < a ⟨q.1, by omega⟩ :=
        hsep ⟨q.1 - 1, by omega⟩ ⟨q.1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      have hle : (b ⟨q.1 - 1, by omega⟩ + 1).toNat ≤ (a ⟨q.1, by omega⟩).toNat := by omega
      exact min_le_min_left L hle
  have hhi_le_lo : ∀ q₁ q₂ : Fin (r + 1), q₁ < q₂ → hi q₁ ≤ lo q₂ := by
    intro q₁ q₂ hlt
    dsimp [lo, hi]
    have hq1 : q₁.1 ≠ r := by omega
    have hq2 : q₂.1 ≠ 0 := by omega
    rw [dif_neg hq1, dif_neg hq2]
    have hle_ab : a ⟨q₁.1, by omega⟩ ≤ b ⟨q₂.1 - 1, by omega⟩ + 1 := by
      by_cases heq : q₁.1 = q₂.1 - 1
      · have h1 : (⟨q₁.1, by omega⟩ : Fin r) = ⟨q₂.1 - 1, by omega⟩ := Fin.ext heq
        rw [h1]
        linarith [hab ⟨q₂.1 - 1, by omega⟩]
      · have hlt' : (⟨q₁.1, by omega⟩ : Fin r) < ⟨q₂.1 - 1, by omega⟩ := by
          simp [Fin.lt_def]; omega
        linarith [ha_mono _ _ hlt', hab ⟨q₂.1 - 1, by omega⟩]
    have hnat : (a ⟨q₁.1, by omega⟩).toNat ≤ (b ⟨q₂.1 - 1, by omega⟩ + 1).toNat := by omega
    exact min_le_min_left L hnat
  -- Bijection between U and disjoint union of [lo q, hi q)
  let G : Fin (r + 1) → Finset (Fin L) := fun q =>
    Finset.univ.filter (fun p => lo q ≤ p.1 ∧ p.1 < hi q)
  have hG_card : ∀ q : Fin (r + 1), (G q).card = len q := by
    intro q
    have hbij : (G q).card = (Finset.Ico (lo q) (hi q)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_Ico.mpr hp
      · intro p₁ _ p₂ _ h
        exact Fin.ext h
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
        refine ⟨⟨m, lt_of_lt_of_le h2 (hhi_le_L q)⟩, ?_, rfl⟩
        simp [G, h1, h2]
    rw [hbij, Nat.card_Ico]
  have hG_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (r + 1))) G := by
    intro q₁ _ q₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hhi_le_lo q₁ q₂ hlt; omega
    · have := hhi_le_lo q₂ q₁ hgt; omega
  have hG_union : Finset.univ.biUnion G = U := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, G, U, Finset.mem_filter]
    constructor
    · rintro ⟨q, hlo, hhi⟩ j
      by_cases hj : j.1 < q.1
      · have hq0 : q.1 ≠ 0 := by omega
        dsimp [lo] at hlo
        rw [dif_neg hq0] at hlo
        have h1 : p.1 ≥ (b ⟨q.1 - 1, by omega⟩ + 1).toNat := by omega
        have hbj : b j ≤ b ⟨q.1 - 1, by omega⟩ := by
          by_cases heq : j.1 = q.1 - 1
          · exact le_of_eq (congr_arg b (Fin.ext heq))
          · exact (hb_mono j ⟨q.1 - 1, by omega⟩ (by simp [Fin.lt_def]; omega)).le
        omega
      · have hqr : q.1 ≠ r := by omega
        dsimp [hi] at hhi
        rw [dif_neg hqr] at hhi
        have h1 : p.1 < (a ⟨q.1, by omega⟩).toNat := by omega
        have haj : a ⟨q.1, by omega⟩ ≤ a j := by
          by_cases heq : q.1 = j.1
          · exact le_of_eq (congr_arg a (Fin.ext heq))
          · exact (ha_mono ⟨q.1, by omega⟩ j (by simp [Fin.lt_def]; omega)).le
        omega
    · intro hpU
      let cnt := (Finset.univ.filter (fun j : Fin r => b j < (p : ℤ))).card
      have hcnt_le : cnt ≤ r := by
        calc cnt ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
          _ = r := by simp
      refine ⟨⟨cnt, by omega⟩, ?_, ?_⟩
      · dsimp [lo]
        split_ifs with h0
        · exact Nat.zero_le _
        · have hlt_p : b ⟨cnt - 1, by omega⟩ < (p : ℤ) := by
            by_contra hge
            push Not at hge
            have hsub : Finset.univ.filter (fun j : Fin r => b j < (p : ℤ)) ⊆
                Finset.univ.filter (fun j : Fin r => j.1 < cnt - 1) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              by_contra hjge
              push Not at hjge
              have hbj : b ⟨cnt - 1, by omega⟩ ≤ b j := by
                by_cases heq : cnt - 1 = j.1
                · exact le_of_eq (congr_arg b (Fin.ext heq))
                · exact (hb_mono ⟨cnt - 1, by omega⟩ j (by simp [Fin.lt_def]; omega)).le
              omega
            have hcard1 : (Finset.univ.filter (fun j : Fin r => j.1 < cnt - 1)).card ≤ cnt - 1 := by
              calc (Finset.univ.filter (fun j : Fin r => j.1 < cnt - 1)).card
                  ≤ (Finset.range (cnt - 1)).card := by
                    refine Finset.card_le_card_of_injOn (fun j => j.1) ?_ ?_
                    · intro j hj
                      rw [Finset.mem_coe, Finset.mem_filter] at hj
                      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj.2)
                    · intro j₁ _ j₂ _ h; exact Fin.ext h
                _ = cnt - 1 := Finset.card_range _
            have hcard2 := (Finset.card_le_card hsub).trans hcard1
            omega
          exact le_trans (min_le_right _ _) (by omega)
      · dsimp [hi]
        split_ifs with hr'
        · exact p.2
        · have hge_p : (p : ℤ) ≤ b ⟨cnt, by omega⟩ := by
            by_contra hlt
            push Not at hlt
            have hsub : Finset.univ.filter (fun j : Fin r => j.1 ≤ cnt) ⊆
                Finset.univ.filter (fun j : Fin r => b j < (p : ℤ)) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              by_cases heq : j.1 = cnt
              · have hjeq : j = ⟨cnt, by omega⟩ := Fin.ext heq
                rw [hjeq]; exact hlt
              · exact lt_trans (hb_mono j ⟨cnt, by omega⟩ (by simp [Fin.lt_def]; omega)) hlt
            have hcard1 : cnt + 1 ≤ (Finset.univ.filter (fun j : Fin r => j.1 ≤ cnt)).card := by
              calc cnt + 1 = (Finset.range (cnt + 1)).card := (Finset.card_range _).symm
                _ ≤ (Finset.univ.filter (fun j : Fin r => j.1 ≤ cnt)).card := by
                    refine Finset.card_le_card_of_injOn
                      (fun m => if hm : m < r then ⟨m, hm⟩ else ⟨0, by omega⟩) ?_ ?_
                    · intro m hm
                      have hm' : m < cnt + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hm)
                      have hmr : m < r := by omega
                      dsimp only
                      rw [dif_pos hmr, Finset.mem_coe, Finset.mem_filter]
                      exact ⟨Finset.mem_univ _, Nat.le_of_lt_succ hm'⟩
                    · intro m₁ hm₁ m₂ hm₂ h
                      have hm₁' : m₁ < r := by
                        have := Finset.mem_range.mp (Finset.mem_coe.mp hm₁); omega
                      have hm₂' : m₂ < r := by
                        have := Finset.mem_range.mp (Finset.mem_coe.mp hm₂); omega
                      dsimp only at h
                      rw [dif_pos hm₁', dif_pos hm₂'] at h
                      exact congr_arg Fin.val h
            have hcard2 := hcard1.trans (Finset.card_le_card hsub)
            omega
          have hlt_a : (p : ℤ) < a ⟨cnt, by omega⟩ := by
            have := hpU ⟨cnt, by omega⟩
            omega
          exact lt_min p.2 (by omega)
  have hsum_len : ∑ q : Fin (r + 1), len q = U.card := by
    rw [← hG_union, Finset.card_biUnion hG_disj]
    exact Finset.sum_congr rfl fun q _ => (hG_card q).symm
  -- Inject F into Π q, (words X (len q)).toFinset
  let target : Finset (∀ q : Fin (r + 1), Fin (len q) → Fin 2) :=
    Fintype.piFinset (fun q => (words X (len q)).toFinset)
  let enc : (Fin L → Fin 2) → (∀ q : Fin (r + 1), Fin (len q) → Fin 2) :=
    fun u q i => u ⟨lo q + i.1, by
      have := hhi_le_L q; have := hlo_le_hi q; have hi2 := i.2; dsimp only [len] at hi2; omega⟩
  have henc_maps : ∀ u ∈ F, enc u ∈ target := by
    intro u hu
    rw [Fintype.mem_piFinset]
    intro q
    rw [Set.mem_toFinset]
    rcases hF_words u hu with ⟨x, hx, rfl⟩
    refine ⟨shift (lo q : ℤ) x, (shift_mem_iff hshift (lo q : ℤ) x).mp hx, ?_⟩
    funext i
    simp only [enc, shift]
    congr 1
    push_cast
    ring
  have henc_inj : Set.InjOn enc F := by
    intro u₁ hu₁ u₂ hu₂ heq
    funext p
    by_cases hp : ∃ q : Fin r, a q ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) ≤ b q
    · rw [hF_agree u₁ hu₁ p hp, hF_agree u₂ hu₂ p hp]
    · simp only [not_exists] at hp
      have hpU : p ∈ U := by
        dsimp only [U]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hp⟩
      rw [← hG_union, Finset.mem_biUnion] at hpU
      rcases hpU with ⟨q, _, hpG⟩
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hpG
      have h := congr_fun (congr_fun heq q) ⟨p.1 - lo q, by dsimp [len]; omega⟩
      dsimp only [enc] at h
      convert h using 2 <;> exact Fin.ext (by simp; omega)
  have hF_le : F.card ≤ ∏ q : Fin (r + 1), wordCount X (len q) := by
    calc F.card ≤ target.card := Finset.card_le_card_of_injOn enc henc_maps henc_inj
      _ = ∏ q : Fin (r + 1), (words X (len q)).toFinset.card := Fintype.card_piFinset _
      _ = ∏ q : Fin (r + 1), wordCount X (len q) := by
          refine Finset.prod_congr rfl fun q _ => (wordCount_eq_toFinset_card X (len q)).symm
  calc (F.card : ℝ)
      ≤ ((∏ q : Fin (r + 1), wordCount X (len q) : ℕ) : ℝ) := by exact_mod_cast hF_le
    _ = ∏ q : Fin (r + 1), (wordCount X (len q) : ℝ) := by push_cast; rfl
    _ ≤ ∏ q : Fin (r + 1), (C * Real.exp (μ * (len q : ℝ))) := by
        refine Finset.prod_le_prod (fun q _ => Nat.cast_nonneg _) (fun q _ => hC (len q))
    _ = C ^ (r + 1) * Real.exp (μ * (U.card : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, ← Finset.mul_sum]
        congr 2
        rw [← hsum_len]
        push_cast
        rfl

-- Binomial tail bound

lemma sum_choose_mul_pow_le {n R : ℕ} {C p : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ r ∈ Finset.range (R + 1), (n.choose r : ℝ) * C ^ r) ≤
      p⁻¹ ^ R * Real.exp (C * p * n) := by
  have h1 : ∀ r ∈ Finset.range (R + 1),
      (n.choose r : ℝ) * C ^ r ≤ p⁻¹ ^ R * ((n.choose r : ℝ) * (C * p) ^ r) := by
    intro r hr
    have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow : p ^ R ≤ p ^ r := pow_le_pow_of_le_one hp0.le hp1 hrR
    have hge1 : 1 ≤ p⁻¹ ^ R * p ^ r := by
      rw [inv_pow, inv_mul_eq_div, one_le_div (pow_pos hp0 R)]
      exact hpow
    calc (n.choose r : ℝ) * C ^ r
        = ((n.choose r : ℝ) * C ^ r) * 1 := (mul_one _).symm
      _ ≤ ((n.choose r : ℝ) * C ^ r) * (p⁻¹ ^ R * p ^ r) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
      _ = p⁻¹ ^ R * ((n.choose r : ℝ) * (C * p) ^ r) := by rw [mul_pow]; ring
  have h2 : ∑ r ∈ Finset.range (R + 1), (n.choose r : ℝ) * (C * p) ^ r ≤ (C * p + 1) ^ n := by
    have hsum : ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (C * p) ^ r = (C * p + 1) ^ n := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [mul_comm]
    rw [← hsum]
    by_cases hRn : R ≤ n
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hRn 1)) (fun _ _ _ => by positivity)
    · have hge : n + 1 ≤ R + 1 := by omega
      have hzero : ∀ r ∈ Finset.range (R + 1), r ∉ Finset.range (n + 1) →
          (n.choose r : ℝ) * (C * p) ^ r = 0 := by
        intro r _ hnot
        have hgt : n < r := by simp only [Finset.mem_range, not_lt] at hnot; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
      rw [Finset.sum_subset (Finset.range_mono hge) hzero]
  calc ∑ r ∈ Finset.range (R + 1), (n.choose r : ℝ) * C ^ r
      ≤ ∑ r ∈ Finset.range (R + 1), p⁻¹ ^ R * ((n.choose r : ℝ) * (C * p) ^ r) :=
        Finset.sum_le_sum h1
    _ = p⁻¹ ^ R * ∑ r ∈ Finset.range (R + 1), (n.choose r : ℝ) * (C * p) ^ r := by
        rw [Finset.mul_sum]
    _ ≤ p⁻¹ ^ R * (C * p + 1) ^ n := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ p⁻¹ ^ R * (Real.exp (C * p)) ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (C * p)) n
    _ = p⁻¹ ^ R * Real.exp (C * p * n) := by
        rw [← Real.exp_nat_mul]
        ring_nf

-- Lower bound on dimH

lemma le_dimH_lower {X : Set (ℤ → Fin 2)} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hshift : ∀ x : ℤ → Fin 2, x ∈ X ↔ (fun n : ℤ => x (n + 1)) ∈ X)
    {h : ℝ} (hh : Tendsto (fun n : ℕ => Real.log (wordCount X n) / n) atTop (𝓝 h)) :
    ENNReal.ofReal (2 * h / Real.log 2) ≤ dimH (bakerPi '' X) := by
  have hh0 : 0 ≤ h := entropy_nonneg hne hh
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hh0 with rfl | hh_pos
  · simp
  -- Show every s ∈ (0, 2h / log 2) satisfies s ≤ dimH
  suffices hforall : ∀ s : ℝ, 0 < s → s < 2 * h / Real.log 2 →
      ENNReal.ofReal s ≤ dimH (bakerPi '' X) by
    by_contra hlt
    push Not at hlt
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hlt with ⟨snn, hs1, hs2⟩
    have hsnn_lt : (snn : ℝ) < 2 * h / Real.log 2 := by
      by_contra hle
      push Not at hle
      exact hs2.not_ge (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hle)
    set s : ℝ := ((snn : ℝ) + 2 * h / Real.log 2) / 2
    have hs0 : 0 < s := by
      dsimp [s]
      have : (0 : ℝ) ≤ (snn : ℝ) := snn.2
      have : 0 < 2 * h / Real.log 2 := by positivity
      linarith
    have hslt : s < 2 * h / Real.log 2 := by dsimp [s]; linarith
    have h1 := hforall s hs0 hslt
    have h2 : (snn : ℝ≥0∞) ≤ ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by dsimp [s]; linarith)
    exact hs1.not_ge (h2.trans h1)
  intro s hs_pos hs_lt
  set snn : ℝ≥0 := ⟨s, hs_pos.le⟩
  rw [show ENNReal.ofReal s = (snn : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := snn)]
  refine le_dimH_of_hausdorffMeasure_ne_zero fun hzero => ?_
  -- Parameters
  set αlog : ℝ := s * Real.log 2 / 2
  set γ : ℝ := h - αlog
  have hγ_pos : 0 < γ := by
    dsimp [γ, αlog]
    have : s * Real.log 2 < 2 * h := (lt_div_iff₀ hlog2).mp hs_lt
    linarith
  set ε : ℝ := γ / 4
  have hε_pos : 0 < ε := by positivity
  -- Global upper bound on wordCount X g
  have hwc_ev : ∀ᶠ g : ℕ in atTop, Real.log (wordCount X g) / g ≤ h + ε :=
    hh.eventually (ge_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp hwc_ev with ⟨G₀, hG₀⟩
  set C : ℝ := max 1 ((2 : ℝ) ^ G₀)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hwc_le : ∀ g : ℕ, (wordCount X g : ℝ) ≤ C * Real.exp ((h + ε) * g) := by
    intro g
    by_cases hg : G₀ ≤ g
    · by_cases hg0 : g = 0
      · subst hg0
        have h1 : wordCount X 0 ≤ 1 := by simpa using wordCount_le_two_pow X 0
        have h2 : (wordCount X 0 : ℝ) ≤ 1 := by exact_mod_cast h1
        simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        linarith
      · have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg0)
        have h1 := hG₀ g hg
        have h2 : Real.log (wordCount X g) ≤ (h + ε) * g := (div_le_iff₀ hg_pos).mp h1
        have hwc_pos : (0 : ℝ) < wordCount X g := by exact_mod_cast wordCount_pos hne g
        calc (wordCount X g : ℝ) = Real.exp (Real.log (wordCount X g)) :=
              (Real.exp_log hwc_pos).symm
          _ ≤ Real.exp ((h + ε) * g) := Real.exp_le_exp.mpr h2
          _ ≤ C * Real.exp ((h + ε) * g) := le_mul_of_one_le_left (Real.exp_pos _).le hC1
    · have hg_lt : g < G₀ := by omega
      have h1 : (wordCount X g : ℝ) ≤ (2 : ℝ) ^ g := by exact_mod_cast wordCount_le_two_pow X g
      have h2 : (2 : ℝ) ^ g ≤ (2 : ℝ) ^ G₀ :=
        pow_le_pow_right₀ (by norm_num) hg_lt.le
      have h3 : (2 : ℝ) ^ G₀ ≤ C := le_max_right _ _
      have h4 : 1 ≤ Real.exp ((h + ε) * g) := Real.one_le_exp (by positivity)
      calc (wordCount X g : ℝ) ≤ C := by linarith
        _ ≤ C * Real.exp ((h + ε) * g) := le_mul_of_one_le_right hC_pos.le h4
  -- Choose B and M₀
  set B : ℝ := max 1 (16 / γ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hB_inv : 1 / B ≤ γ / 16 := by
    rw [div_le_div_iff₀ hB_pos (by norm_num)]
    have : 16 / γ ≤ B := le_max_right _ _
    have := (div_le_iff₀ hγ_pos).mp this
    linarith
  set p : ℝ := (C * B)⁻¹
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hexM : ∃ M₀ : ℕ, 1 ≤ M₀ ∧ Real.log (C * B) / (2 * (M₀ : ℝ)) ≤ γ / 16 := by
    rcases exists_nat_gt (Real.log (C * B) / (γ / 8)) with ⟨M, hM⟩
    refine ⟨max 1 M, le_max_left _ _, ?_⟩
    have hMpos : (0 : ℝ) < max 1 M := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (max 1 M : ℕ))]
    have hle1 : Real.log (C * B) / (γ / 8) < (max 1 M : ℕ) := by
      calc Real.log (C * B) / (γ / 8) < M := hM
        _ ≤ (max 1 M : ℕ) := by exact_mod_cast le_max_right 1 M
    have hle2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < γ / 8)).mp hle1
    linarith
  rcases hexM with ⟨M₀, hM₀, hM₀_bound⟩
  -- Extract cylinder cover from zero Hausdorff measure
  rcases exists_cylinder_cover hclosed hs_pos hzero M₀ hM₀ with
    ⟨k, rad, word, hrad_ge, hcov_cyl, hsum_cyl⟩
  set N : ℕ := Finset.univ.sup rad
  have hrad_le_N : ∀ i : Fin k, rad i ≤ N := fun i => Finset.le_sup (Finset.mem_univ i)
  -- Main counting bound for every L ≥ 1
  set h' : ℝ := h - γ / 4
  set A : ℝ := C * Real.exp ((h + ε) * (3 * N) + (γ / 8) * (2 * N))
  have hA_pos : 0 < A := by positivity
  have hcount : ∀ L : ℕ, 1 ≤ L → (wordCount X L : ℝ) ≤ A * Real.exp (h' * L) := by
    intro L hL
    set R : ℕ := (L + 2 * N) / (2 * M₀)
    set box : Finset ℤ := Finset.Icc (-(N : ℤ) + 1) (L - 1)
    have hbox_card : box.card ≤ L + 2 * N := by
      dsimp [box]
      rw [Int.card_Icc]
      omega
    -- For each r ≤ R, S ∈ box.powersetCard r, cyl : Fin r → Fin k
    let mkA : ∀ {r : ℕ} (S : Finset ℤ) (_ : S.card = r), Fin r → ℤ :=
      fun S hS => S.orderEmbOfFin hS
    let mkB : ∀ {r : ℕ} (S : Finset ℤ) (_ : S.card = r), (Fin r → Fin k) → Fin r → ℤ :=
      fun S hS cyl q => (S.orderEmbOfFin hS q) + 2 * (rad (cyl q) : ℤ) - 1
    let isGood : ∀ {r : ℕ}, {S : Finset ℤ // S ∈ box.powersetCard r} → (Fin r → Fin k) → Prop :=
      fun S cyl =>
        have hS : S.1.card = _ := (Finset.mem_powersetCard.mp S.2).2
        (∀ q₁ q₂, q₁ < q₂ → mkB S.1 hS cyl q₁ < mkA S.1 hS q₂) ∧
        L ≤ 2 * ((Finset.univ : Finset (Fin L)).filter
          (fun m : Fin L => ∃ q, mkA S.1 hS q ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ mkB S.1 hS cyl q)).card
    let fiber : ∀ {r : ℕ}, {S : Finset ℤ // S ∈ box.powersetCard r} → (Fin r → Fin k) →
        Finset (Fin L → Fin 2) :=
      fun S cyl =>
        have hS : S.1.card = _ := (Finset.mem_powersetCard.mp S.2).2
        (words X L).toFinset.filter (fun u =>
          ∀ q, ∀ j : Fin (2 * rad (cyl q)),
            ∀ m : Fin L, mkA S.1 hS q + (j : ℤ) = (m : ℤ) → u m = word (cyl q) j)
    -- Every word in (words X L).toFinset belongs to some good fiber with r ≤ R
    have hcover_words : ∀ u ∈ (words X L).toFinset,
        ∃ r ∈ Finset.range (R + 1),
        ∃ S : {S : Finset ℤ // S ∈ box.powersetCard r},
        ∃ cyl : Fin r → Fin k,
          isGood S cyl ∧ u ∈ fiber S cyl := by
      intro u hu
      rw [Set.mem_toFinset] at hu
      rcases hu with ⟨x, hx, rfl⟩
      have hcyl_m : ∀ m : Fin L, ∃ i : Fin k,
          ∀ j : Fin (2 * rad i), x ((m : ℤ) + (j : ℤ) - (rad i : ℤ) + 1) = word i j := by
        intro m
        have hxm : shift (m : ℤ) x ∈ X := (shift_mem_iff hshift (m : ℤ) x).mp hx
        rcases hcov_cyl _ hxm with ⟨i, hi⟩
        refine ⟨i, fun j => ?_⟩
        have h1 := hi j
        simp only [shift] at h1
        convert h1 using 2
        omega
      choose im him using hcyl_m
      let a_m : Fin L → ℤ := fun m => (m : ℤ) - (rad (im m) : ℤ) + 1
      let b_m : Fin L → ℤ := fun m => (m : ℤ) + (rad (im m) : ℤ)
      have hab_m : ∀ m : Fin L, a_m m ≤ (m : ℤ) ∧ (m : ℤ) ≤ b_m m := by
        intro m
        have hrad1 : 1 ≤ rad (im m) := le_trans hM₀ (hrad_ge (im m))
        dsimp [a_m, b_m]
        omega
      rcases exists_disjoint_half L a_m b_m hab_m with ⟨r, idx, hsep_idx, hhalf_idx⟩
      -- Strictly increasing positions a_m (idx q)
      have ha_strict : StrictMono (fun q : Fin r => a_m (idx q)) := by
        intro q₁ q₂ hlt
        have h1 : a_m (idx q₁) ≤ b_m (idx q₁) :=
          le_trans (hab_m (idx q₁)).1 (hab_m (idx q₁)).2
        exact lt_of_le_of_lt h1 (hsep_idx q₁ q₂ hlt)
      set S0 : Finset ℤ := Finset.univ.image (fun q : Fin r => a_m (idx q))
      have hS0_card : S0.card = r := by
        rw [Finset.card_image_of_injective _ ha_strict.injective, Finset.card_univ, Fintype.card_fin]
      have hS0_sub : S0 ⊆ box := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨q, _, rfl⟩
        rw [Finset.mem_Icc]
        have hrad1 : 1 ≤ rad (im (idx q)) := le_trans hM₀ (hrad_ge (im (idx q)))
        have hradN : rad (im (idx q)) ≤ N := hrad_le_N (im (idx q))
        have hmL : (idx q).1 < L := (idx q).2
        dsimp [a_m]
        omega
      have hS0_mem : S0 ∈ box.powersetCard r := Finset.mem_powersetCard.mpr ⟨hS0_sub, hS0_card⟩
      have hemb_eq : ∀ q : Fin r, S0.orderEmbOfFin hS0_card q = a_m (idx q) := by
        have h1 : (fun q : Fin r => a_m (idx q)) = S0.orderEmbOfFin hS0_card :=
          Finset.orderEmbOfFin_unique hS0_card
            (fun q => Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩) ha_strict
        intro q
        exact (congr_fun h1 q).symm
      -- Show r ≤ R via total length ≤ L + 2 * N
      let cyl : Fin r → Fin k := fun q => im (idx q)
      have hB_eq : ∀ q : Fin r, mkB S0 hS0_card cyl q = b_m (idx q) := by
        intro q
        dsimp [mkB, cyl]
        rw [hemb_eq q]
        dsimp [a_m, b_m]
        omega
      have htotal_le : ∑ q : Fin r, 2 * rad (cyl q) ≤ L + 2 * N := by
        let J : Fin r → Finset ℤ := fun q => Finset.Icc (a_m (idx q)) (b_m (idx q))
        have hJ_card : ∀ q : Fin r, (J q).card = 2 * rad (cyl q) := by
          intro q
          dsimp [J, a_m, b_m, cyl]
          rw [Int.card_Icc]
          omega
        have hJ_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) J := by
          intro q₁ _ q₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [J, Finset.mem_Icc] at hz1 hz2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hsep_idx q₁ q₂ hlt; omega
          · have := hsep_idx q₂ q₁ hgt; omega
        have hJ_sub : Finset.univ.biUnion J ⊆ Finset.Icc (-(N : ℤ) + 1) (L - 1 + N) := by
          intro z hz
          rcases Finset.mem_biUnion.mp hz with ⟨q, _, hzq⟩
          simp only [J, Finset.mem_Icc] at hzq ⊢
          have hradN : rad (im (idx q)) ≤ N := hrad_le_N (im (idx q))
          have hmL : (idx q).1 < L := (idx q).2
          dsimp [a_m, b_m] at hzq
          omega
        calc ∑ q : Fin r, 2 * rad (cyl q)
            = ∑ q : Fin r, (J q).card := Finset.sum_congr rfl fun q _ => (hJ_card q).symm
          _ = (Finset.univ.biUnion J).card := (Finset.card_biUnion hJ_disj).symm
          _ ≤ (Finset.Icc (-(N : ℤ) + 1) ((L : ℤ) - 1 + N)).card := Finset.card_le_card hJ_sub
          _ ≤ L + 2 * N := by rw [Int.card_Icc]; omega
      have hr_le_R : r ≤ R := by
        have h2M : 2 * M₀ * r ≤ ∑ q : Fin r, 2 * rad (cyl q) := by
          calc 2 * M₀ * r = ∑ _ : Fin r, 2 * M₀ := by simp [mul_comm]
            _ ≤ ∑ q : Fin r, 2 * rad (cyl q) :=
                Finset.sum_le_sum fun q _ => by have := hrad_ge (cyl q); omega
        exact Nat.le_div_iff_mul_le (by omega : 0 < 2 * M₀) |>.mpr (by linarith)
      refine ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le_R), ⟨S0, hS0_mem⟩, cyl, ?_, ?_⟩
      · constructor
        · intro q₁ q₂ hlt
          rw [hB_eq q₁]
          dsimp [mkA]
          rw [hemb_eq q₂]
          exact hsep_idx q₁ q₂ hlt
        · convert hhalf_idx using 3
          ext m
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hm, q, h1, h2⟩
            refine ⟨hm, q, ?_, ?_⟩
            · dsimp [mkA] at h1; rw [hemb_eq q] at h1; exact h1
            · rw [hB_eq q] at h2; exact h2
          · rintro ⟨hm, q, h1, h2⟩
            refine ⟨hm, q, ?_, ?_⟩
            · dsimp [mkA]; rw [hemb_eq q]; exact h1
            · rw [hB_eq q]; exact h2
      · rw [Finset.mem_filter]
        refine ⟨Set.mem_toFinset.mpr ⟨x, hx, rfl⟩, fun q j m hm => ?_⟩
        dsimp [mkA] at hm
        rw [hemb_eq q] at hm
        have h1 := him (idx q) j
        have hidx_eq : (m : ℤ) = ((idx q : ℤ) + (j : ℤ) - (rad (im (idx q)) : ℤ) + 1) := by
          dsimp [a_m] at hm
          omega
        dsimp only
        rw [hidx_eq]
        exact h1
    -- Bound each good fiber
    have hfiber_bound : ∀ r : ℕ, ∀ S : {S : Finset ℤ // S ∈ box.powersetCard r},
        ∀ cyl : Fin r → Fin k, isGood S cyl →
        ((fiber S cyl).card : ℝ) ≤
          C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) *
          Real.exp ((h + ε / 2 - γ / 2) * L) *
          ∏ q : Fin r, (((2 : ℝ)⁻¹) ^ rad (cyl q)) ^ s := by
      intro r S cyl hgood
      have hS : S.1.card = r := (Finset.mem_powersetCard.mp S.2).2
      have hS_sub : S.1 ⊆ box := (Finset.mem_powersetCard.mp S.2).1
      let a := mkA S.1 hS
      let b := mkB S.1 hS cyl
      have hab : ∀ q : Fin r, a q ≤ b q := by
        intro q
        have hrad1 : 1 ≤ rad (cyl q) := le_trans hM₀ (hrad_ge (cyl q))
        dsimp [a, b, mkA, mkB]
        omega
      have hsep : ∀ q₁ q₂ : Fin r, q₁ < q₂ → b q₁ < a q₂ := hgood.1
      let fixed : ℤ → Fin 2 := fun z =>
        if hz : ∃ q : Fin r, a q ≤ z ∧ z ≤ b q then
          word (cyl (Classical.choose hz))
            ⟨(z - a (Classical.choose hz)).toNat, by
              have hq := Classical.choose_spec hz
              dsimp only [a, b, mkA, mkB] at hq ⊢
              omega⟩
        else 0
      have hagree : ∀ u ∈ fiber S cyl, ∀ m : Fin L,
          (∃ q : Fin r, a q ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ b q) → u m = fixed (m.1 : ℤ) := by
        intro u hu m hm
        have hu' := (Finset.mem_filter.mp hu).2
        dsimp only [fixed]
        rw [dif_pos hm]
        have hq := Classical.choose_spec hm
        have hlen : ((m.1 : ℤ) - a (Classical.choose hm)).toNat <
            2 * rad (cyl (Classical.choose hm)) := by
          dsimp only [a, b, mkA, mkB] at hq ⊢
          omega
        exact hu' (Classical.choose hm)
          ⟨((m.1 : ℤ) - a (Classical.choose hm)).toNat, hlen⟩ m
          (by dsimp only [a, mkA] at hq ⊢; omega)
      have hwords_sub : ∀ u ∈ fiber S cyl, u ∈ words X L := fun u hu =>
        Set.mem_toFinset.mp (Finset.mem_filter.mp hu).1
      have hfc := fiber_card_le hshift a b hab hsep fixed (fiber S cyl) hwords_sub hagree hwc_le
      let covSet : Finset (Fin L) := (Finset.univ : Finset (Fin L)).filter
        (fun m : Fin L => ∃ q : Fin r, a q ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ b q)
      let uncSet : Finset (Fin L) := (Finset.univ : Finset (Fin L)).filter
        (fun m : Fin L => ∀ q : Fin r, ¬(a q ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ b q))
      have hcov_unc : covSet.card + uncSet.card = L := by
        have hcompl : uncSet = Finset.univ.filter
            (fun m : Fin L => ¬(∃ q : Fin r, a q ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ b q)) := by
          ext m; simp [uncSet]
        rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ,
          Fintype.card_fin]
      set T : ℕ := ∑ q : Fin r, 2 * rad (cyl q)
      let J : Fin r → Finset ℤ := fun q => Finset.Icc (a q) (b q)
      have hJ_card : ∀ q : Fin r, (J q).card = 2 * rad (cyl q) := by
        intro q; dsimp [J, a, b, mkA, mkB]; rw [Int.card_Icc]; omega
      have hJ_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) J := by
        intro q₁ _ q₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [J, Finset.mem_Icc] at hz1 hz2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hsep q₁ q₂ hlt; omega
        · have := hsep q₂ q₁ hgt; omega
      have hT_eq : T = (Finset.univ.biUnion J).card := by
        rw [Finset.card_biUnion hJ_disj]
        exact Finset.sum_congr rfl fun q _ => (hJ_card q).symm
      have hcov_le_T : covSet.card ≤ T := by
        rw [hT_eq]
        refine Finset.card_le_card_of_injOn (fun m : Fin L => (m.1 : ℤ)) ?_ ?_
        · intro m hm
          rcases (Finset.mem_filter.mp hm).2 with ⟨q, h1, h2⟩
          exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
        · intro m₁ _ m₂ _ h; exact Fin.ext (Int.ofNat.inj h)
      have hT_le_cov : T ≤ covSet.card + 3 * N := by
        let bigU := Finset.univ.biUnion J
        let inL := bigU.filter (fun z : ℤ => 0 ≤ z ∧ z < L)
        let outL := bigU.filter (fun z : ℤ => ¬(0 ≤ z ∧ z < L))
        have hpart : inL.card + outL.card = bigU.card :=
          Finset.card_filter_add_card_filter_not _
        have hinL : inL.card ≤ covSet.card := by
          refine Finset.card_le_card_of_injOn
            (fun z => if hz : 0 ≤ z ∧ z < L then ⟨z.toNat, by omega⟩ else ⟨0, by omega⟩) ?_ ?_
          · intro z hz
            have hz1 := Finset.mem_filter.mp hz
            rcases Finset.mem_biUnion.mp hz1.1 with ⟨q, _, hzq⟩
            rcases hz1.2 with ⟨hz0, hzL⟩
            dsimp only
            rw [dif_pos ⟨hz0, hzL⟩, Finset.mem_coe]
            dsimp only [covSet]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, q, ?_, ?_⟩
            · have := (Finset.mem_Icc.mp hzq).1; dsimp only; omega
            · have := (Finset.mem_Icc.mp hzq).2; dsimp only; omega
          · intro z₁ hz₁ z₂ hz₂ h
            have h1 := (Finset.mem_filter.mp hz₁).2
            have h2 := (Finset.mem_filter.mp hz₂).2
            simp only [h1, h2] at h
            have hval := congr_arg Fin.val h
            dsimp at hval
            omega
        have houtL : outL.card ≤ 3 * N := by
          have hout_sub : outL ⊆ Finset.Icc (-(N : ℤ) + 1) (-1) ∪
              Finset.Icc (L : ℤ) (L - 1 + 2 * N) := by
            intro z hz
            simp only [outL, bigU, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
              true_and] at hz
            rcases hz with ⟨⟨q, hzq⟩, hout⟩
            have hzq' := Finset.mem_Icc.mp hzq
            have ha_mem : a q ∈ box := hS_sub (Finset.orderEmbOfFin_mem S.1 hS q)
            have ha_box := Finset.mem_Icc.mp ha_mem
            have hradN : rad (cyl q) ≤ N := hrad_le_N (cyl q)
            have hb_le : b q ≤ L - 1 + 2 * N := by
              dsimp [a, b, mkA, mkB] at ha_box ⊢
              omega
            rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
            by_cases hz0 : z < 0
            · left; omega
            · right; omega
          calc outL.card
              ≤ (Finset.Icc (-(N : ℤ) + 1) (-1) ∪
                  Finset.Icc (L : ℤ) (L - 1 + 2 * N)).card := Finset.card_le_card hout_sub
            _ ≤ (Finset.Icc (-(N : ℤ) + 1) (-1)).card +
                  (Finset.Icc (L : ℤ) (L - 1 + 2 * N)).card := Finset.card_union_le _ _
            _ ≤ 3 * N := by rw [Int.card_Icc, Int.card_Icc]; omega
        have hT_big : T = bigU.card := hT_eq
        omega
      have hT_half : (L : ℝ) / 2 ≤ (T : ℝ) := by
        have h1 : L ≤ 2 * T := le_trans hgood.2 (Nat.mul_le_mul_left 2 hcov_le_T)
        have h2 : (L : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast h1
        linarith
      have hunc_le : (uncSet.card : ℝ) ≤ (L : ℝ) - (T : ℝ) + 3 * (N : ℝ) := by
        have h1 : uncSet.card + T ≤ L + 3 * N := by omega
        have h2 : (uncSet.card : ℝ) + (T : ℝ) ≤ (L : ℝ) + 3 * (N : ℝ) := by exact_mod_cast h1
        linarith
      have hprod_eq : ∏ q : Fin r, (((2 : ℝ)⁻¹) ^ rad (cyl q)) ^ s =
          Real.exp (-(αlog * (T : ℝ))) := by
        have h1 : ∀ q : Fin r, (((2 : ℝ)⁻¹) ^ rad (cyl q)) ^ s =
            Real.exp (-(αlog * (2 * (rad (cyl q) : ℝ)))) := by
          intro q
          rw [Real.rpow_def_of_pos (by positivity)]
          congr 1
          rw [Real.log_pow, Real.log_inv]
          dsimp [αlog]
          ring
        simp_rw [h1]
        rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
        congr 2
        dsimp [T]
        push_cast
        rfl
      refine hfc.trans ?_
      rw [hprod_eq, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hhe_pos : 0 ≤ h + ε := by linarith
      have h1 : (h + ε) * (uncSet.card : ℝ) ≤ (h + ε) * ((L : ℝ) - (T : ℝ) + 3 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hunc_le hhe_pos
      have h2 : (γ + ε) * ((L : ℝ) / 2) ≤ (γ + ε) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hT_half (by linarith)
      have hα : αlog = h - γ := by dsimp [γ]; ring
      linarith
    -- Sum fiber bounds over r ≤ R, S, cyl
    have hcard_le : ((words X L).toFinset.card : ℝ) ≤
        ∑ r ∈ Finset.range (R + 1),
        ∑ S ∈ (box.powersetCard r).attach,
        ∑ cyl : Fin r → Fin k,
          (if isGood S cyl then ((fiber S cyl).card : ℝ) else 0) := by
      have hsub : (words X L).toFinset ⊆
          (Finset.range (R + 1)).biUnion (fun r =>
            (box.powersetCard r).attach.biUnion (fun S =>
              (Finset.univ : Finset (Fin r → Fin k)).biUnion (fun cyl =>
                if isGood S cyl then fiber S cyl else ∅))) := by
        intro u hu
        rcases hcover_words u hu with ⟨r, hr, S, cyl, hgood, huf⟩
        refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_attach _ _, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨cyl, Finset.mem_univ _, ?_⟩
        simp [hgood, huf]
      have hnat : (words X L).toFinset.card ≤
          ∑ r ∈ Finset.range (R + 1),
          ∑ S ∈ (box.powersetCard r).attach,
          ∑ cyl : Fin r → Fin k,
            (if isGood S cyl then fiber S cyl else ∅).card := by
        calc (words X L).toFinset.card
            ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ r ∈ Finset.range (R + 1),
              ((box.powersetCard r).attach.biUnion (fun S =>
                (Finset.univ : Finset (Fin r → Fin k)).biUnion (fun cyl =>
                  if isGood S cyl then fiber S cyl else ∅))).card := Finset.card_biUnion_le
          _ ≤ ∑ r ∈ Finset.range (R + 1),
              ∑ S ∈ (box.powersetCard r).attach,
              ((Finset.univ : Finset (Fin r → Fin k)).biUnion (fun cyl =>
                if isGood S cyl then fiber S cyl else ∅)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ ≤ ∑ r ∈ Finset.range (R + 1),
              ∑ S ∈ (box.powersetCard r).attach,
              ∑ cyl : Fin r → Fin k,
                (if isGood S cyl then fiber S cyl else ∅).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      have hcast : ((words X L).toFinset.card : ℝ) ≤
          ∑ r ∈ Finset.range (R + 1),
          ∑ S ∈ (box.powersetCard r).attach,
          ∑ cyl : Fin r → Fin k,
            ((if isGood S cyl then fiber S cyl else ∅).card : ℝ) := by
        exact_mod_cast hnat
      refine hcast.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun S _ =>
        Finset.sum_congr rfl fun cyl _ => ?_
      split_ifs <;> simp
    rw [wordCount_eq_toFinset_card]
    refine hcard_le.trans ?_
    have hstep1 : ∀ r ∈ Finset.range (R + 1),
        (∑ S ∈ (box.powersetCard r).attach,
         ∑ cyl : Fin r → Fin k, (if isGood S cyl then ((fiber S cyl).card : ℝ) else 0)) ≤
        (((L + 2 * N).choose r : ℝ) * C ^ r) *
          (C * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) := by
      intro r _
      have hinner : ∀ S ∈ (box.powersetCard r).attach,
          (∑ cyl : Fin r → Fin k, (if isGood S cyl then ((fiber S cyl).card : ℝ) else 0)) ≤
          C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L) := by
        intro S _
        have h1 : ∀ cyl : Fin r → Fin k,
            (if isGood S cyl then ((fiber S cyl).card : ℝ) else 0) ≤
            (C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) *
              ∏ q : Fin r, (((2 : ℝ)⁻¹) ^ rad (cyl q)) ^ s := by
          intro cyl
          split_ifs with hg
          · exact hfiber_bound r S cyl hg
          · positivity
        calc ∑ cyl : Fin r → Fin k, (if isGood S cyl then ((fiber S cyl).card : ℝ) else 0)
            ≤ ∑ cyl : Fin r → Fin k,
                (C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) *
                  ∏ q : Fin r, (((2 : ℝ)⁻¹) ^ rad (cyl q)) ^ s :=
                Finset.sum_le_sum fun cyl _ => h1 cyl
          _ = (C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) *
                ∑ cyl : Fin r → Fin k, ∏ q : Fin r, (((2 : ℝ)⁻¹) ^ rad (cyl q)) ^ s := by
                rw [← Finset.mul_sum]
          _ = (C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) *
                (∑ i : Fin k, (((2 : ℝ)⁻¹) ^ rad i) ^ s) ^ r := by
                congr 1
                exact (Fintype.sum_pow (f := fun i : Fin k => (((2 : ℝ)⁻¹) ^ rad i) ^ s) r).symm
          _ ≤ (C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) *
                1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact pow_le_one₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_cyl
          _ = C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L) :=
                mul_one _
      calc ∑ S ∈ (box.powersetCard r).attach,
            ∑ cyl : Fin r → Fin k, (if isGood S cyl then ((fiber S cyl).card : ℝ) else 0)
          ≤ ∑ _ ∈ (box.powersetCard r).attach,
              (C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) :=
              Finset.sum_le_sum hinner
        _ = ((box.powersetCard r).card : ℝ) *
              (C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) := by
              rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        _ ≤ ((L + 2 * N).choose r : ℝ) *
              (C ^ (r + 1) * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Finset.card_powersetCard]
              exact_mod_cast Nat.choose_le_choose r hbox_card
        _ = (((L + 2 * N).choose r : ℝ) * C ^ r) *
              (C * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) := by
              rw [pow_succ]; ring
    have hstep2 : (∑ r ∈ Finset.range (R + 1), ((L + 2 * N).choose r : ℝ) * C ^ r) ≤
        Real.exp ((γ / 8) * (L + 2 * N : ℝ)) := by
      have hbin := sum_choose_mul_pow_le (n := L + 2 * N) (R := R) hC_pos.le hp0 hp1
      refine hbin.trans ?_
      have hpinv : p⁻¹ = C * B := inv_inv _
      rw [hpinv]
      have hCB_pos : 0 < C * B := by positivity
      have hCB_ge1 : 1 ≤ C * B := by nlinarith
      have hR_le : (R : ℝ) ≤ (L + 2 * N : ℝ) / (2 * (M₀ : ℝ)) := by
        have h1 : R * (2 * M₀) ≤ L + 2 * N := Nat.div_mul_le_self (L + 2 * N) (2 * M₀)
        have h2 : (R : ℝ) * (2 * (M₀ : ℝ)) ≤ (L + 2 * N : ℝ) := by exact_mod_cast h1
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M₀ : ℝ))).mpr h2
      have hpow_exp : (C * B) ^ R = Real.exp ((R : ℝ) * Real.log (C * B)) := by
        rw [Real.exp_nat_mul, Real.exp_log hCB_pos]
      rw [hpow_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hterm1 : (R : ℝ) * Real.log (C * B) ≤ (γ / 16) * (L + 2 * N : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (C * B) := Real.log_nonneg hCB_ge1
        calc (R : ℝ) * Real.log (C * B)
            ≤ ((L + 2 * N : ℝ) / (2 * (M₀ : ℝ))) * Real.log (C * B) :=
              mul_le_mul_of_nonneg_right hR_le hlog_nn
          _ = (Real.log (C * B) / (2 * (M₀ : ℝ))) * (L + 2 * N : ℝ) := by ring
          _ ≤ (γ / 16) * (L + 2 * N : ℝ) :=
              mul_le_mul_of_nonneg_right hM₀_bound (by positivity)
      have hterm2 : C * p * ((L + 2 * N : ℕ) : ℝ) ≤ (γ / 16) * (L + 2 * N : ℝ) := by
        have hCp : C * p = 1 / B := by
          dsimp [p]
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul, one_div]
        rw [hCp]
        have hcast : ((L + 2 * N : ℕ) : ℝ) = (L + 2 * N : ℝ) := by push_cast; ring
        rw [hcast]
        exact mul_le_mul_of_nonneg_right hB_inv (by positivity)
      linarith
    calc ∑ r ∈ Finset.range (R + 1),
          ∑ S ∈ (box.powersetCard r).attach,
          ∑ cyl : Fin r → Fin k, (if isGood S cyl then ((fiber S cyl).card : ℝ) else 0)
        ≤ ∑ r ∈ Finset.range (R + 1),
            (((L + 2 * N).choose r : ℝ) * C ^ r) *
              (C * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) :=
            Finset.sum_le_sum hstep1
      _ = (∑ r ∈ Finset.range (R + 1), ((L + 2 * N).choose r : ℝ) * C ^ r) *
            (C * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) := by
            rw [← Finset.sum_mul]
      _ ≤ Real.exp ((γ / 8) * (L + 2 * N : ℝ)) *
            (C * Real.exp ((h + ε) * (3 * N)) * Real.exp ((h + ε / 2 - γ / 2) * L)) :=
            mul_le_mul_of_nonneg_right hstep2 (by positivity)
      _ = A * Real.exp (h' * L) := by
            dsimp [A, h', ε]
            have : Real.exp ((γ / 8) * ((L : ℝ) + 2 * (N : ℝ))) *
                (C * Real.exp ((h + γ / 4) * (3 * (N : ℝ))) *
                  Real.exp ((h + γ / 4 / 2 - γ / 2) * (L : ℝ))) =
                C * (Real.exp ((γ / 8) * ((L : ℝ) + 2 * (N : ℝ))) *
                  Real.exp ((h + γ / 4) * (3 * (N : ℝ))) *
                  Real.exp ((h + γ / 4 / 2 - γ / 2) * (L : ℝ))) := by ring
            rw [this, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
            congr 2
            ring
  -- Derive contradiction from hcount
  have hle_lim : h ≤ h' := by
    have hupper_tendsto : Tendsto (fun L : ℕ => Real.log A / L + h') atTop (𝓝 h') := by
      have h0 : Tendsto (fun L : ℕ => Real.log A / (L : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h0.add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hh hupper_tendsto ?_
    filter_upwards [eventually_ge_atTop 1] with L hL1
    have hwc_pos : (0 : ℝ) < wordCount X L := by exact_mod_cast wordCount_pos hne L
    have h1 : Real.log (wordCount X L) ≤ Real.log A + h' * L := by
      calc Real.log (wordCount X L)
          ≤ Real.log (A * Real.exp (h' * L)) := Real.log_le_log hwc_pos (hcount L hL1)
        _ = Real.log A + h' * L := by
            rw [Real.log_mul hA_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
    rw [div_le_iff₀ hLpos]
    have : (Real.log A / L + h') * L = Real.log A + h' * L := by
      rw [add_mul, div_mul_cancel₀ _ hLpos.ne']
    linarith
  dsimp [h'] at hle_lim
  linarith

end OMA.P_mo_237483

theorem OMA.solution : type_of% @OMA.S_mo_237483.main := by
  intro X hne hclosed hshift h hh
  exact le_antisymm
    (OMA.P_mo_237483.dimH_le_upper hne hshift hh)
    (OMA.P_mo_237483.le_dimH_lower hne hclosed hshift hh)
