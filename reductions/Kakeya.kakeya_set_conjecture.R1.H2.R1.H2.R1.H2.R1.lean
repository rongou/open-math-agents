import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1

/-!
# Davies's 2D Kakeya Theorem (`n = 2`) and Dimension Split (`n = 3` vs `n ≥ 4`)

Reduces `OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1.H2` by unconditionally proving the
two-dimensional case `n = 2` (Davies 1971) via Córdoba's `L²` tube-overlap argument in `ℝ²`,
completely eliminating `n = 2` from the open core:

1. **Multi-scale pigeonholing via outer measure**: parameterize directions by slopes `m ∈ [0, 1]`
   with unit vectors `v(m) = (1 + m²)^(-1/2) (1, m)`. Given any dyadic cover of `F` with total
   `s`-weight `< ε`, decompose the cover by dyadic scales `δ = 2⁻ʳ` (`|J_r| ≤ ε 2ʳˢ`). Using
   countable subadditivity of 1D Lebesgue outer measure and the telescoping series
   `∑ 1 / (2(r+1)(r+2)) = 1/2 < 1`, extract a single scale `r` and `Q ⊆ Fin (2ʳ)` of size
   `|Q| ≥ 2ʳ / (4(r+1)(r+2))` of same-parity dyadic slope bins (`|m_{q₁} - m_{q₂}| ≥ ½ |q₁ - q₂| δ`),
   each having `≥ 1 / (2(r+1)(r+2))` fraction of its unit segment covered by scale-`r` balls.
2. **Pairwise tube-overlap bound (`L²`)**: thicken each covered segment portion transversely by
   `[-δ, δ]` in `ℝ²` to measurable subsets `E_q ⊆ T_q ∩ W_r`, where `W_r` is a union of
   `|J_r|` squares of side `4 δ` (`vol(W_r) ≤ 16 |J_r| δ²`). Each `E_q` has area
   `≥ δ / ((r+1)(r+2))`, while linear change of variables (`|det Φ| ≥ |m_{q₂} - m_{q₁}| / 2`)
   bounds pairwise overlaps by `vol(T_{q₁} ∩ T_{q₂}) ≤ 16 δ / |q₁ - q₂|`, summing via the
   harmonic bound `∑_{d=1}^{2ʳ} 1/d ≤ r + 1` to `≤ 34 (r + 1) δ |Q|`.
3. **Cauchy–Schwarz contradiction**: comparing `(∑ vol(E_q))² ≤ (∑ vol(E_{q₁} ∩ E_{q₂})) · vol(W_r)`
   yields `2^{(2-s)r} / ((r+1)⁴ (r+2)³) ≤ 2176 ε`, contradicting the uniform positive lower bound
   on `2^{(2-s)r} / ((r+1)⁴ (r+2)³)` for `s < 2` when `ε` is chosen sufficiently small.

The remaining `n ≥ 3` open core is split cleanly into `n = 3` (`H1`) and `n ≥ 4` (`H2`).
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1

noncomputable section

open MeasureTheory AffineMap Metric Set
open scoped ENNReal

/- Elementary analytic and combinatorial lemmas -/

private lemma tsum_inv_succ_mul_succ :
    ∑' r : ℕ, ENNReal.ofReal (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) ≤ ENNReal.ofReal (1 / 2) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hnonneg : ∀ r : ℕ, 0 ≤ (1 : ℝ) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) := fun r => by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => hnonneg r)]
  apply ENNReal.ofReal_le_ofReal
  have htel : ∀ r : ℕ, (1 : ℝ) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) =
      (1 / (2 * ((r : ℝ) + 1))) - (1 / (2 * ((r : ℝ) + 2))) := by
    intro r
    have h1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((r : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  have hsum : ∑ r ∈ Finset.range N, (1 : ℝ) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) =
      1 / 2 - 1 / (2 * ((N : ℝ) + 1)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, htel k]
      push_cast
      ring
  rw [hsum]
  have hpos : 0 ≤ (1 : ℝ) / (2 * ((N : ℝ) + 1)) := by positivity
  linarith

private lemma exists_scale_large_measure (S : ℕ → Set ℝ)
    (hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ r : ℕ, S r) :
    ∃ r : ℕ, ENNReal.ofReal (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) ≤ volume (S r) := by
  by_contra hall
  push Not at hall
  have h1 : (1 : ℝ≥0∞) ≤ ∑' r : ℕ, volume (S r) := by
    calc
      (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
      _ ≤ volume (⋃ r : ℕ, S r) := measure_mono hcov
      _ ≤ ∑' r : ℕ, volume (S r) := measure_iUnion_le S
  have h2 : ∑' r : ℕ, volume (S r) ≤
      ∑' r : ℕ, ENNReal.ofReal (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) :=
    ENNReal.tsum_le_tsum fun r => (hall r).le
  have h3 : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_one]
    exact le_trans h1 (le_trans h2 tsum_inv_succ_mul_succ)
  have h4 : (1 : ℝ) ≤ 1 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h3
  linarith

private lemma harmonic_pow_two_le (r : ℕ) :
    ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (d : ℝ) ≤ (r : ℝ) + 1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ) ≤ 1 := by
      have hle : ∀ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)),
          (1 : ℝ) / (d : ℝ) ≤ (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (by omega : 2 ^ k ≤ d)
      have hcard : (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Icc, pow_succ]
        omega
      calc
        ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ)
            ≤ ∑ _d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
          Finset.sum_le_sum hle
        _ = (2 ^ k : ℕ) * ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = 1 := by
          have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
    push_cast
    linarith

private lemma exists_pos_lower_exp_over_poly {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c ≤ (2 : ℝ) ^ (α * (r : ℝ)) / (((r : ℝ) + 1) ^ 4 * ((r : ℝ) + 2) ^ 3) := by
  set a : ℝ := (2 : ℝ) ^ α - 1
  have ha : 0 < a := by
    have : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    linarith
  have hbase : ∀ r : ℕ, (2 : ℝ) ^ (α * (r : ℝ)) = (1 + a) ^ r := by
    intro r
    rw [show 1 + a = (2 : ℝ) ^ α by simp [a], ← Real.rpow_natCast ((2 : ℝ) ^ α) r,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  set K : ℝ := (a / 16) ^ 8
  have hK : 0 < K := by positivity
  set R0 : ℕ := max 8 (Nat.ceil (128 / K) + 1)
  have htail : ∀ r : ℕ, R0 ≤ r →
      1 ≤ (2 : ℝ) ^ (α * (r : ℝ)) / (((r : ℝ) + 1) ^ 4 * ((r : ℝ) + 2) ^ 3) := by
    intro r hr
    have hr8 : 8 ≤ r := le_trans (le_max_left _ _) hr
    have hrK : 128 / K ≤ (r : ℝ) := by
      have h1 : Nat.ceil (128 / K) ≤ r := by
        have := le_trans (le_max_right 8 (Nat.ceil (128 / K) + 1)) hr
        omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hpow_ge : K * (r : ℝ) ^ 8 ≤ (1 + a) ^ r := by
      set q : ℕ := r / 8
      have h8q : 8 * q ≤ r := Nat.mul_div_le r 8
      have h1a : 1 ≤ 1 + a := by linarith
      have hstep1 : ((1 + a) ^ q) ^ 8 ≤ (1 + a) ^ r := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ h1a (by omega)
      have hbern : 1 + (q : ℝ) * a ≤ (1 + a) ^ q := by
        have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a) q
        linarith
      have hq_ge : (r : ℝ) / 16 ≤ (q : ℝ) := by
        have hq1 : r < 8 * (q + 1) := Nat.lt_mul_div_succ r (by norm_num)
        have hqpos : 1 ≤ q := Nat.div_pos hr8 (by norm_num)
        have : r ≤ 16 * q := by omega
        have : (r : ℝ) ≤ 16 * (q : ℝ) := by exact_mod_cast this
        linarith
      have hqa : (a / 16) * (r : ℝ) ≤ (1 + a) ^ q := by
        have : (a / 16) * (r : ℝ) ≤ (q : ℝ) * a := by nlinarith
        linarith
      calc
        K * (r : ℝ) ^ 8 = ((a / 16) * (r : ℝ)) ^ 8 := by simp [K, mul_pow]
        _ ≤ ((1 + a) ^ q) ^ 8 := pow_le_pow_left₀ (by positivity) hqa 8
        _ ≤ (1 + a) ^ r := hstep1
    have hden_le : ((r : ℝ) + 1) ^ 4 * ((r : ℝ) + 2) ^ 3 ≤ 128 * (r : ℝ) ^ 7 := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have h1 : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by linarith
      have h2 : (r : ℝ) + 2 ≤ 2 * (r : ℝ) := by linarith
      calc
        ((r : ℝ) + 1) ^ 4 * ((r : ℝ) + 2) ^ 3
            ≤ (2 * (r : ℝ)) ^ 4 * (2 * (r : ℝ)) ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1 4)
            (pow_le_pow_left₀ (by positivity) h2 3) (by positivity) (by positivity)
        _ = 128 * (r : ℝ) ^ 7 := by ring
    rw [hbase r, one_le_div (by positivity)]
    have hKr : 128 ≤ K * (r : ℝ) := by
      have := (div_le_iff₀ hK).mp hrK
      linarith
    calc
      ((r : ℝ) + 1) ^ 4 * ((r : ℝ) + 2) ^ 3 ≤ 128 * (r : ℝ) ^ 7 := hden_le
      _ ≤ (K * (r : ℝ)) * (r : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_right hKr (by positivity)
      _ = K * (r : ℝ) ^ 8 := by ring
      _ ≤ (1 + a) ^ r := hpow_ge
  let f : ℕ → ℝ := fun r => (2 : ℝ) ^ (α * (r : ℝ)) / (((r : ℝ) + 1) ^ 4 * ((r : ℝ) + 2) ^ 3)
  have hf_pos : ∀ r : ℕ, 0 < f r := fun r => by positivity
  let S : Finset ℝ := (Finset.range R0).image f ∪ {1}
  have hSne : S.Nonempty := ⟨1, by simp [S]⟩
  refine ⟨S.min' hSne, ?_, fun r => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hy
    rcases hy with ⟨r, _, rfl⟩ | rfl
    · exact hf_pos r
    · norm_num
  · by_cases hr : r < R0
    · exact Finset.min'_le S (f r)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩))
    · have h1 : 1 ≤ f r := htail r (by omega)
      exact le_trans (Finset.min'_le S 1 (Finset.mem_union_right _ (Finset.mem_singleton_self 1))) h1

/- 2D linear geometry, measure, and finite-sum Cauchy–Schwarz in `ℝ × ℝ` -/

private def lin2 (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' t p := by ext <;> simp <;> ring

private lemma det_lin2 (a b c d : ℝ) : LinearMap.det (lin2 a b c d) = a * d - b * c := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun t p => by ext i; fin_cases i <;> rfl }
  let B : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp [B, e, lin2, LinearMap.toMatrix_apply]

private lemma volume_prod_Icc (a b c d : ℝ) (hab : a ≤ b) :
    (volume : Measure (ℝ × ℝ)) (Set.Icc a b ×ˢ Set.Icc c d) =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma cauchy_schwarz_finset_indicator {ι : Type*} (Q : Finset ι)
    (E : ι → Set (ℝ × ℝ)) (W : Set (ℝ × ℝ))
    (hEm : ∀ q ∈ Q, MeasurableSet (E q)) (hWm : MeasurableSet W)
    (hsub : ∀ q ∈ Q, E q ⊆ W) (hWfin : (volume : Measure (ℝ × ℝ)) W ≠ ⊤) :
    (∑ q ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q)).toReal) ^ 2 ≤
      (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q₁ ∩ E q₂)).toReal) *
        ((volume : Measure (ℝ × ℝ)) W).toReal := by
  set μ : Measure (ℝ × ℝ) := volume
  set A : ℝ := ∑ q ∈ Q, (μ (E q)).toReal
  set B : ℝ := ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (μ (E q₁ ∩ E q₂)).toReal
  set V : ℝ := (μ W).toReal
  have hEfin : ∀ q ∈ Q, μ (E q) ≠ ⊤ := fun q hq =>
    ne_top_of_le_ne_top hWfin (measure_mono (hsub q hq))
  have hEint : ∀ q ∈ Q, Integrable ((E q).indicator (fun _ : ℝ × ℝ => (1 : ℝ))) μ := fun q hq =>
    (integrable_indicator_iff (hEm q hq)).mpr (integrableOn_const (hEfin q hq))
  have hWint : Integrable (W.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) μ :=
    (integrable_indicator_iff hWm).mpr (integrableOn_const hWfin)
  have hEEint : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      Integrable (fun p : ℝ × ℝ => (E q₁).indicator (fun _ => (1 : ℝ)) p *
        (E q₂).indicator (fun _ => (1 : ℝ)) p) μ := by
    intro q₁ hq₁ q₂ hq₂
    have heq : (fun p : ℝ × ℝ => (E q₁).indicator (fun _ => (1 : ℝ)) p *
        (E q₂).indicator (fun _ => (1 : ℝ)) p) =
        (E q₁ ∩ E q₂).indicator (fun _ => (1 : ℝ)) := by
      ext p
      by_cases h1 : p ∈ E q₁ <;> by_cases h2 : p ∈ E q₂ <;> simp [h1, h2]
    rw [heq]
    have hfin12 : μ (E q₁ ∩ E q₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (hEfin q₁ hq₁) (measure_mono Set.inter_subset_left)
    exact (integrable_indicator_iff ((hEm q₁ hq₁).inter (hEm q₂ hq₂))).mpr
      (integrableOn_const hfin12)
  have hquad : ∀ t : ℝ, 0 ≤ B - 2 * t * A + t ^ 2 * V := by
    intro t
    let f : ℝ × ℝ → ℝ := fun p => ∑ q ∈ Q, (E q).indicator (fun _ => (1 : ℝ)) p
    let g : ℝ × ℝ → ℝ := fun p => W.indicator (fun _ => (1 : ℝ)) p
    have hf2_eq : (fun p => f p * f p) =
        fun p => ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          (E q₁).indicator (fun _ => (1 : ℝ)) p * (E q₂).indicator (fun _ => (1 : ℝ)) p := by
      ext p
      simp only [f, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hf2_int : Integrable (fun p => f p * f p) μ := by
      rw [hf2_eq]
      exact integrable_finsetSum Q fun q₁ hq₁ => integrable_finsetSum Q fun q₂ hq₂ =>
        hEEint q₁ hq₁ q₂ hq₂
    have hf2_val : (∫ p, f p * f p ∂μ) = B := by
      rw [hf2_eq, integral_finsetSum Q (fun q₁ hq₁ =>
        integrable_finsetSum Q fun q₂ hq₂ => hEEint q₁ hq₁ q₂ hq₂)]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [integral_finsetSum Q (fun q₂ hq₂ => hEEint q₁ hq₁ q₂ hq₂)]
      refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
      have heq : (fun p : ℝ × ℝ => (E q₁).indicator (fun _ => (1 : ℝ)) p *
          (E q₂).indicator (fun _ => (1 : ℝ)) p) =
          (E q₁ ∩ E q₂).indicator (fun _ => (1 : ℝ)) := by
        ext p
        by_cases h1 : p ∈ E q₁ <;> by_cases h2 : p ∈ E q₂ <;> simp [h1, h2]
      rw [heq, integral_indicator ((hEm q₁ hq₁).inter (hEm q₂ hq₂)), setIntegral_const,
        smul_eq_mul, mul_one, Measure.real]
    have hfg_pt : ∀ p, f p * g p = f p := by
      intro p
      simp only [f, g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hp : p ∈ E q
      · simp [hp, hsub q hq hp]
      · simp [hp]
    have hf_int : Integrable f μ := integrable_finsetSum Q hEint
    have hf_val : (∫ p, f p ∂μ) = A := by
      rw [integral_finsetSum Q hEint]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [integral_indicator (hEm q hq), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hg2_pt : ∀ p, g p * g p = g p := by
      intro p
      by_cases hp : p ∈ W <;> simp [g, hp]
    have hg_val : (∫ p, g p ∂μ) = V := by
      rw [integral_indicator hWm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hexp : (fun p => (f p - t * g p) ^ 2) =
        fun p => (f p * f p - (2 * t) * f p) + (t ^ 2) * g p := by
      ext p
      have h1 := hfg_pt p
      have h2 := hg2_pt p
      calc
        (f p - t * g p) ^ 2 = f p * f p - (2 * t) * (f p * g p) + t ^ 2 * (g p * g p) := by ring
        _ = (f p * f p - (2 * t) * f p) + t ^ 2 * g p := by rw [h1, h2]
    have h0 : 0 ≤ ∫ p, (f p - t * g p) ^ 2 ∂μ := integral_nonneg fun p => sq_nonneg _
    rw [hexp] at h0
    have hint1 : Integrable (fun p => f p * f p - (2 * t) * f p) μ :=
      hf2_int.sub (hf_int.const_mul (2 * t))
    have hint2 : Integrable (fun p => (t ^ 2) * g p) μ := hWint.const_mul (t ^ 2)
    rw [integral_add hint1 hint2, integral_sub hf2_int (hf_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, hf2_val, hf_val, hg_val] at h0
    linarith
  by_cases hV : V = 0
  · have hA0 : A = 0 := by
      have hW0 : μ W = 0 := (ENNReal.toReal_eq_zero_iff (μ W)).mp hV |>.resolve_right hWfin
      have hzero : ∀ q ∈ Q, (μ (E q)).toReal = 0 := by
        intro q hq
        have hle : μ (E q) ≤ 0 := hW0 ▸ measure_mono (hsub q hq)
        have hEq0 : μ (E q) = 0 := le_antisymm hle bot_le
        simp [hEq0]
      exact Finset.sum_eq_zero hzero
    rw [hA0, hV]
    norm_num
  · have hVpos : 0 < V := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV)
    have ht := hquad (A / V)
    have hmul : 0 ≤ V * (B - 2 * (A / V) * A + (A / V) ^ 2 * V) :=
      mul_nonneg hVpos.le ht
    have hsimp : V * (B - 2 * (A / V) * A + (A / V) ^ 2 * V) = B * V - A ^ 2 := by
      field_simp
      ring
    linarith

/- Slope tube-overlap geometry and harmonic summation helpers -/

private def normFac (m : ℝ) : ℝ := (Real.sqrt (1 + m ^ 2))⁻¹

private lemma normFac_pos (m : ℝ) : 0 < normFac m :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private lemma normFac_unit_sq (m : ℝ) : normFac m ^ 2 + (m * normFac m) ^ 2 = 1 := by
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [normFac]
  field_simp
  linarith

private def rotLin (m : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  lin2 (normFac m) (-m * normFac m) (m * normFac m) (normFac m)

private lemma det_rotLin (m : ℝ) : LinearMap.det (rotLin m) = 1 := by
  rw [rotLin, det_lin2]
  have := normFac_unit_sq m
  nlinarith

private def tubeSet (b : ℝ × ℝ) (m δ : ℝ) : Set (ℝ × ℝ) :=
  (fun w : ℝ × ℝ => b + rotLin m w) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-δ) δ)

private lemma volume_tubeSet (b : ℝ × ℝ) (m δ : ℝ) :
    (volume : Measure (ℝ × ℝ)) (tubeSet b m δ) = ENNReal.ofReal (2 * δ) := by
  have htrans : tubeSet b m δ = (fun p : ℝ × ℝ => -b + p) ⁻¹'
      (rotLin m '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-δ) δ)) := by
    ext p
    simp only [tubeSet, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by simp⟩
    · rintro ⟨w, hw, hpw⟩; exact ⟨w, hw, by rw [hpw]; simp⟩
  rw [htrans, measure_preimage_add, Measure.addHaar_image_linearMap, det_rotLin m]
  simp only [abs_one, ENNReal.ofReal_one, one_mul]
  rw [volume_prod_Icc 0 1 (-δ) δ (by norm_num)]
  congr 1; ring

private lemma volume_tubeSet_inter_le (b₁ b₂ : ℝ × ℝ) (m₁ m₂ δ d : ℝ)
    (hδ : 0 < δ) (hd : 0 < d)
    (hm1 : 0 ≤ m₁ ∧ m₁ ≤ 1) (hm2 : 0 ≤ m₂ ∧ m₂ ≤ 1)
    (hsep : (d / 2) * δ ≤ |m₂ - m₁|) :
    (volume : Measure (ℝ × ℝ)) (tubeSet b₁ m₁ δ ∩ tubeSet b₂ m₂ δ) ≤
      ENNReal.ofReal (16 * δ / d) := by
  set n₁ : ℝ := normFac m₁
  set n₂ : ℝ := normFac m₂
  let Φ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := lin2 (-m₁ * n₁) n₁ (-m₂ * n₂) n₂
  have hdet : LinearMap.det Φ = (m₂ - m₁) * (n₁ * n₂) := by
    rw [det_lin2]; ring
  have hn1n2 : (1 : ℝ) / 2 ≤ n₁ * n₂ := by
    have hs1 : Real.sqrt (1 + m₁ ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith)
    have hs2 : Real.sqrt (1 + m₂ ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith)
    have hprod : Real.sqrt (1 + m₁ ^ 2) * Real.sqrt (1 + m₂ ^ 2) ≤ 2 := by
      calc
        Real.sqrt (1 + m₁ ^ 2) * Real.sqrt (1 + m₂ ^ 2)
            ≤ Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt (1 + m₁ ^ 2) * Real.sqrt (1 + m₂ ^ 2) := by positivity
    simp only [n₁, n₂, normFac]
    rw [← mul_inv, ← one_div]
    exact one_div_le_one_div_of_le hpos hprod
  have hdet_lb : (d / 4) * δ ≤ |LinearMap.det Φ| := by
    rw [hdet, abs_mul, abs_of_pos (mul_pos (normFac_pos m₁) (normFac_pos m₂))]
    calc
      (d / 4) * δ = ((d / 2) * δ) * (1 / 2) := by ring
      _ ≤ |m₂ - m₁| * (n₁ * n₂) :=
        mul_le_mul hsep hn1n2 (by norm_num) (abs_nonneg _)
  have hdet_ne : LinearMap.det Φ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet_lb
    have : (0 : ℝ) < (d / 4) * δ := by positivity
    linarith
  set c₁ : ℝ := -m₁ * n₁ * b₁.1 + n₁ * b₁.2
  set c₂ : ℝ := -m₂ * n₂ * b₂.1 + n₂ * b₂.2
  have hsub : tubeSet b₁ m₁ δ ∩ tubeSet b₂ m₂ δ ⊆
      Φ ⁻¹' (Set.Icc (c₁ - δ) (c₁ + δ) ×ˢ Set.Icc (c₂ - δ) (c₂ + δ)) := by
    intro p ⟨hp1, hp2⟩
    rcases hp1 with ⟨⟨t₁, u₁⟩, ⟨_, hu₁⟩, hp1_eq⟩
    rcases hp2 with ⟨⟨t₂, u₂⟩, ⟨_, hu₂⟩, hp2_eq⟩
    have hunit1 := normFac_unit_sq m₁
    have hunit2 := normFac_unit_sq m₂
    have hΦ1 : (Φ p).1 = c₁ + u₁ := by
      rw [← hp1_eq]
      simp only [Φ, rotLin, lin2, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, c₁, n₁]
      linear_combination u₁ * hunit1
    have hΦ2 : (Φ p).2 = c₂ + u₂ := by
      rw [← hp2_eq]
      simp only [Φ, rotLin, lin2, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, c₂, n₂]
      linear_combination u₂ * hunit2
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, hΦ1, hΦ2]
    exact ⟨⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩, ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩⟩
  calc
    (volume : Measure (ℝ × ℝ)) (tubeSet b₁ m₁ δ ∩ tubeSet b₂ m₂ δ)
        ≤ (volume : Measure (ℝ × ℝ))
            (Φ ⁻¹' (Set.Icc (c₁ - δ) (c₁ + δ) ×ˢ Set.Icc (c₂ - δ) (c₂ + δ))) :=
      measure_mono hsub
    _ = ENNReal.ofReal |(LinearMap.det Φ)⁻¹| *
          (volume : Measure (ℝ × ℝ)) (Set.Icc (c₁ - δ) (c₁ + δ) ×ˢ Set.Icc (c₂ - δ) (c₂ + δ)) :=
      Measure.addHaar_preimage_linearMap volume hdet_ne _
    _ = ENNReal.ofReal (4 * δ ^ 2 / |LinearMap.det Φ|) := by
      rw [volume_prod_Icc _ _ _ _ (by linarith), ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
      congr 1; ring
    _ ≤ ENNReal.ofReal (16 * δ / d) := by
      apply ENNReal.ofReal_le_ofReal
      have h1 : 4 * δ ^ 2 / |LinearMap.det Φ| ≤ 4 * δ ^ 2 / ((d / 4) * δ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdet_lb
      have h2 : 4 * δ ^ 2 / ((d / 4) * δ) = 16 * δ / d := by
        field_simp; ring
      linarith

private lemma sum_overlap_row_le (r : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (Q : Finset (Fin (2 ^ r))) (q₁ : Fin (2 ^ r)) (hq₁ : q₁ ∈ Q) :
    (∑ q₂ ∈ Q,
      if q₂ = q₁ then 2 * δ else 16 * δ / (Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) : ℝ)) ≤
      34 * ((r : ℝ) + 1) * δ := by
  let Qlt : Finset (Fin (2 ^ r)) := Q.filter fun q₂ => q₂.val < q₁.val
  let Qgt : Finset (Fin (2 ^ r)) := Q.filter fun q₂ => q₁.val < q₂.val
  have hsplit : ∑ q₂ ∈ Q,
      (if q₂ = q₁ then 2 * δ else 16 * δ / (Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) : ℝ)) =
      2 * δ +
        (∑ q₂ ∈ Qlt, 16 * δ / ((q₁.val - q₂.val : ℕ) : ℝ)) +
        (∑ q₂ ∈ Qgt, 16 * δ / ((q₂.val - q₁.val : ℕ) : ℝ)) := by
    have hQerase : Q = insert q₁ (Q.erase q₁) := (Finset.insert_erase hq₁).symm
    conv_lhs => rw [hQerase]
    rw [Finset.sum_insert (Finset.notMem_erase q₁ Q), if_pos rfl]
    have hdisj : Disjoint Qlt Qgt := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Qlt, Qgt, Finset.mem_filter] at h1 h2
      omega
    have hunion : Q.erase q₁ = Qlt ∪ Qgt := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_union, Qlt, Qgt, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hq⟩
        have hne' : q.val ≠ q₁.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with h | h
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨hq, h⟩
      · rintro (⟨hq, h⟩ | ⟨hq, h⟩) <;> exact ⟨fun heq => by subst heq; omega, hq⟩
    rw [hunion, Finset.sum_union hdisj, add_assoc]
    congr 1
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
      simp only [Qlt, Finset.mem_filter] at hq₂
      have hne : q₂ ≠ q₁ := fun h => by subst h; omega
      rw [if_neg hne]
      congr 2; exact_mod_cast (by omega : Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) = q₁.val - q₂.val)
    · refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
      simp only [Qgt, Finset.mem_filter] at hq₂
      have hne : q₂ ≠ q₁ := fun h => by subst h; omega
      rw [if_neg hne]
      congr 2; exact_mod_cast (by omega : Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) = q₂.val - q₁.val)
  have hlt_le : ∑ q₂ ∈ Qlt, 16 * δ / ((q₁.val - q₂.val : ℕ) : ℝ) ≤
      16 * δ * ((r : ℝ) + 1) := by
    have hinj : Set.InjOn (fun q₂ : Fin (2 ^ r) => q₁.val - q₂.val) (Qlt : Set (Fin (2 ^ r))) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Qlt, Finset.mem_filter] at ha hb
      dsimp only at hab
      exact Fin.ext (by omega)
    have himg : Qlt.image (fun q₂ : Fin (2 ^ r) => q₁.val - q₂.val) ⊆ Finset.Icc (1 : ℕ) (2 ^ r) := by
      intro d hd
      simp only [Finset.mem_image, Qlt, Finset.mem_filter] at hd
      rcases hd with ⟨q₂, ⟨_, hlt⟩, rfl⟩
      simp only [Finset.mem_Icc]
      have := q₁.isLt
      omega
    calc
      ∑ q₂ ∈ Qlt, 16 * δ / ((q₁.val - q₂.val : ℕ) : ℝ)
          = ∑ d ∈ Qlt.image (fun q₂ : Fin (2 ^ r) => q₁.val - q₂.val), 16 * δ / (d : ℝ) :=
        (Finset.sum_image (f := fun d : ℕ => 16 * δ / (d : ℝ)) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), 16 * δ / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      _ = 16 * δ * ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 16 * δ * ((r : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_pow_two_le r) (by positivity)
  have hgt_le : ∑ q₂ ∈ Qgt, 16 * δ / ((q₂.val - q₁.val : ℕ) : ℝ) ≤
      16 * δ * ((r : ℝ) + 1) := by
    have hinj : Set.InjOn (fun q₂ : Fin (2 ^ r) => q₂.val - q₁.val) (Qgt : Set (Fin (2 ^ r))) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Qgt, Finset.mem_filter] at ha hb
      dsimp only at hab
      exact Fin.ext (by omega)
    have himg : Qgt.image (fun q₂ : Fin (2 ^ r) => q₂.val - q₁.val) ⊆ Finset.Icc (1 : ℕ) (2 ^ r) := by
      intro d hd
      simp only [Finset.mem_image, Qgt, Finset.mem_filter] at hd
      rcases hd with ⟨q₂, ⟨_, hgt⟩, rfl⟩
      simp only [Finset.mem_Icc]
      have := q₂.isLt
      omega
    calc
      ∑ q₂ ∈ Qgt, 16 * δ / ((q₂.val - q₁.val : ℕ) : ℝ)
          = ∑ d ∈ Qgt.image (fun q₂ : Fin (2 ^ r) => q₂.val - q₁.val), 16 * δ / (d : ℝ) :=
        (Finset.sum_image (f := fun d : ℕ => 16 * δ / (d : ℝ)) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), 16 * δ / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      _ = 16 * δ * ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 16 * δ * ((r : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_pow_two_le r) (by positivity)
  rw [hsplit]
  nlinarith

private lemma extract_separated_bins (r : ℕ) (Ar : Set ℝ)
    (hAr_sub01 : Ar ⊆ Set.Icc (0 : ℝ) 1)
    (hAr_vol : ENNReal.ofReal (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) ≤ volume Ar) :
    ∃ (Q : Finset (Fin (2 ^ r))) (ms : Fin (2 ^ r) → ℝ),
      ((2 ^ r : ℕ) : ℝ) / (4 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ (Q.card : ℝ) ∧
      (∀ q ∈ Q, ms q ∈ Ar) ∧
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
        2 ≤ Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) ∧
        ((Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) : ℝ) / 2) * ((1 / 2 : ℝ) ^ r) ≤
          |ms q₂ - ms q₁|) := by
  classical
  set δ : ℝ := (1 / 2 : ℝ) ^ r
  have hδ_pos : 0 < δ := by positivity
  have h2r_δ : ((2 ^ r : ℕ) : ℝ) * δ = 1 := by
    simp only [δ, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  let Kbin : Fin (2 ^ r) → Set ℝ := fun q =>
    Set.Icc ((q.val : ℝ) * δ) (((q.val : ℝ) + 1) * δ)
  let Qall : Finset (Fin (2 ^ r)) :=
    Finset.univ.filter fun q => (Ar ∩ Kbin q).Nonempty
  have hAr_sub : Ar ⊆ ⋃ q ∈ Qall, Kbin q := by
    intro m hm
    have hm01 : 0 ≤ m ∧ m ≤ 1 := hAr_sub01 hm
    set idx : ℕ := min (2 ^ r - 1) ⌊m * ((2 ^ r : ℕ) : ℝ)⌋₊
    have hidx_lt : idx < 2 ^ r := by
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      exact lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hpos zero_lt_one)
    let q : Fin (2 ^ r) := ⟨idx, hidx_lt⟩
    have hm_in : m ∈ Kbin q := by
      simp only [Kbin, Set.mem_Icc, q]
      constructor
      · have hle : (idx : ℝ) ≤ m * ((2 ^ r : ℕ) : ℝ) :=
          le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _))
            (Nat.floor_le (mul_nonneg hm01.1 (Nat.cast_nonneg _)))
        have := mul_le_mul_of_nonneg_right hle hδ_pos.le
        rw [mul_assoc, h2r_δ, mul_one] at this
        exact this
      · by_cases hlt_fl : ⌊m * ((2 ^ r : ℕ) : ℝ)⌋₊ ≤ 2 ^ r - 1
        · have hidx_eq : idx = ⌊m * ((2 ^ r : ℕ) : ℝ)⌋₊ := min_eq_right hlt_fl
          rw [hidx_eq]
          have hlt' : m * ((2 ^ r : ℕ) : ℝ) < (⌊m * ((2 ^ r : ℕ) : ℝ)⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have := mul_le_mul_of_nonneg_right hlt'.le hδ_pos.le
          rw [mul_assoc, h2r_δ, mul_one] at this
          exact this
        · have hidx_eq : idx = 2 ^ r - 1 := min_eq_left (by omega)
          rw [hidx_eq]
          have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          have hcast : ((2 ^ r - 1 : ℕ) : ℝ) + 1 = ((2 ^ r : ℕ) : ℝ) := by
            rw [Nat.cast_sub hpos]; simp
          rw [hcast, h2r_δ]
          exact hm01.2
    have hq_mem : q ∈ Qall := Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨m, hm, hm_in⟩⟩
    exact Set.mem_biUnion hq_mem hm_in
  have hQall_card : ((2 ^ r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ (Qall.card : ℝ) := by
    have hvol : ENNReal.ofReal (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) ≤
        ENNReal.ofReal ((Qall.card : ℝ) * δ) := by
      calc
        ENNReal.ofReal (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) ≤ volume Ar := hAr_vol
        _ ≤ volume (⋃ q ∈ Qall, Kbin q) := measure_mono hAr_sub
        _ ≤ ∑ q ∈ Qall, volume (Kbin q) := measure_biUnion_finset_le Qall Kbin
        _ = ∑ _q ∈ Qall, ENNReal.ofReal δ := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Real.volume_Icc]
          congr 1; ring
        _ = ENNReal.ofReal ((Qall.card : ℝ) * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hreal : 1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ (Qall.card : ℝ) * δ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)).mp hvol
    have hmul := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg (2 ^ r))
    have hlhs : ((2 ^ r : ℕ) : ℝ) * (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) =
        ((2 ^ r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) := by ring
    have hrhs : ((2 ^ r : ℕ) : ℝ) * ((Qall.card : ℝ) * δ) = (Qall.card : ℝ) := by
      calc
        ((2 ^ r : ℕ) : ℝ) * ((Qall.card : ℝ) * δ)
            = (Qall.card : ℝ) * (((2 ^ r : ℕ) : ℝ) * δ) := by ring
        _ = (Qall.card : ℝ) := by rw [h2r_δ, mul_one]
    linarith
  let Qeven : Finset (Fin (2 ^ r)) := Qall.filter fun q => q.val % 2 = 0
  let Qodd : Finset (Fin (2 ^ r)) := Qall.filter fun q => q.val % 2 ≠ 0
  have hQsplit : Qall.card = Qeven.card + Qodd.card := by
    have hunion : Qeven ∪ Qodd = Qall := by
      ext q; simp only [Qeven, Qodd, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Qeven Qodd := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Qeven, Qodd, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let Q : Finset (Fin (2 ^ r)) := if Qodd.card ≤ Qeven.card then Qeven else Qodd
  have hQ_sub : Q ⊆ Qall := by
    dsimp only [Q]
    split_ifs <;> exact Finset.filter_subset _ _
  have hQ_card : ((2 ^ r : ℕ) : ℝ) / (4 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ (Q.card : ℝ) := by
    have hhalf : (Qall.card : ℝ) ≤ 2 * (Q.card : ℝ) := by
      dsimp only [Q]
      split_ifs with h
      · have : Qall.card ≤ 2 * Qeven.card := by omega
        exact_mod_cast this
      · have : Qall.card ≤ 2 * Qodd.card := by omega
        exact_mod_cast this
    have hdiv : ((2 ^ r : ℕ) : ℝ) / (4 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) =
        (((2 ^ r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) / 2 := by field_simp; ring
    linarith
  have hQ_ne : ∀ q : Fin (2 ^ r), q ∈ Q → (Ar ∩ Kbin q).Nonempty := fun q hq =>
    (Finset.mem_filter.mp (hQ_sub hq)).2
  let ms : Fin (2 ^ r) → ℝ := fun q =>
    if h : q ∈ Q then Classical.choose (hQ_ne q h) else 0
  refine ⟨Q, ms, hQ_card, ?_, ?_⟩
  · intro q hq
    simp only [ms, dif_pos hq]
    exact (Classical.choose_spec (hQ_ne q hq)).1
  · intro q₁ hq₁ q₂ hq₂ hne
    have h2 : 2 ≤ Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) := by
      have hv : q₁.val ≠ q₂.val := fun h => hne (Fin.ext h)
      dsimp only [Q] at hq₁ hq₂
      split_ifs at hq₁ hq₂
      · simp only [Qeven, Finset.mem_filter] at hq₁ hq₂; omega
      · simp only [Qodd, Finset.mem_filter] at hq₁ hq₂; omega
    refine ⟨h2, ?_⟩
    have hk1 : ms q₁ ∈ Kbin q₁ := by
      simp only [ms, dif_pos hq₁]
      exact (Classical.choose_spec (hQ_ne q₁ hq₁)).2
    have hk2 : ms q₂ ∈ Kbin q₂ := by
      simp only [ms, dif_pos hq₂]
      exact (Classical.choose_spec (hQ_ne q₂ hq₂)).2
    simp only [Kbin, Set.mem_Icc] at hk1 hk2
    set d : ℕ := Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ))
    have hd_sub : ((d : ℝ) - 1) * δ ≤ |ms q₂ - ms q₁| := by
      rcases lt_or_gt_of_ne (fun h : q₁.val = q₂.val => hne (Fin.ext h)) with hlt | hgt
      · have hd_eq : (d : ℝ) = (q₂.val : ℝ) - (q₁.val : ℝ) := by
          have : d = q₂.val - q₁.val := by omega
          rw [this, Nat.cast_sub hlt.le]
        rw [hd_eq]
        have hpos : ((q₂.val : ℝ) - (q₁.val : ℝ) - 1) * δ ≤ ms q₂ - ms q₁ := by nlinarith
        exact le_trans hpos (le_abs_self _)
      · have hd_eq : (d : ℝ) = (q₁.val : ℝ) - (q₂.val : ℝ) := by
          have : d = q₁.val - q₂.val := by omega
          rw [this, Nat.cast_sub hgt.le]
        rw [hd_eq]
        have hpos : ((q₁.val : ℝ) - (q₂.val : ℝ) - 1) * δ ≤ ms q₁ - ms q₂ := by nlinarith
        exact le_trans hpos (by rw [abs_sub_comm]; exact le_abs_self _)
    have hd2 : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hd2 hδ_pos.le) hd_sub

private lemma point_in_square_of_ball_thick (b x0 : EuclideanSpace ℝ (Fin 2)) (m t u δ : ℝ)
    (hδ : 0 < δ) (hu : u ∈ Set.Icc (-δ) δ)
    (hball : b + t • WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then normFac m else m * normFac m) ∈
      Metric.ball x0 δ) :
    ((b 0, b 1) + rotLin m (t, u)) ∈
      Set.Icc (x0 0 - 2 * δ) (x0 0 + 2 * δ) ×ˢ Set.Icc (x0 1 - 2 * δ) (x0 1 + 2 * δ) := by
  simp only [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hball
  have hnn : 0 ≤ (b 0 + t * normFac m - x0 0) ^ 2 + (b 1 + t * (m * normFac m) - x0 1) ^ 2 := by
    positivity
  have hsq_lt : (b 0 + t * normFac m - x0 0) ^ 2 + (b 1 + t * (m * normFac m) - x0 1) ^ 2 < δ ^ 2 := by
    have hball' : Real.sqrt ((b 0 + t * normFac m - x0 0) ^ 2 +
        (b 1 + t * (m * normFac m) - x0 1) ^ 2) < δ := by
      simpa using hball
    calc
      _ = Real.sqrt ((b 0 + t * normFac m - x0 0) ^ 2 +
            (b 1 + t * (m * normFac m) - x0 1) ^ 2) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < δ ^ 2 := by nlinarith [Real.sqrt_nonneg ((b 0 + t * normFac m - x0 0) ^ 2 +
            (b 1 + t * (m * normFac m) - x0 1) ^ 2)]
  have hd0 : |b 0 + t * normFac m - x0 0| ≤ δ := by
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (b 1 + t * (m * normFac m) - x0 1)]) hδ.le
  have hd1 : |b 1 + t * (m * normFac m) - x0 1| ≤ δ := by
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (b 0 + t * normFac m - x0 0)]) hδ.le
  have hunit := normFac_unit_sq m
  have hnf_le : normFac m ≤ 1 := by
    have : normFac m ^ 2 ≤ 1 := by nlinarith [sq_nonneg (m * normFac m)]
    nlinarith [normFac_pos m]
  have hmnf_le : |m * normFac m| ≤ 1 := by
    have : (m * normFac m) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (normFac m)]
    exact abs_le_of_sq_le_sq (by simpa using this) zero_le_one
  have hu_abs : |u| ≤ δ := abs_le.mpr hu
  have h1 : |u * (m * normFac m)| ≤ δ := by
    rw [abs_mul]
    calc |u| * |m * normFac m| ≤ δ * 1 := mul_le_mul hu_abs hmnf_le (abs_nonneg _) hδ.le
      _ = δ := mul_one δ
  have h2 : |u * normFac m| ≤ δ := by
    rw [abs_mul, abs_of_pos (normFac_pos m)]
    calc |u| * normFac m ≤ δ * 1 := mul_le_mul hu_abs hnf_le (normFac_pos m).le hδ.le
      _ = δ := mul_one δ
  simp only [rotLin, lin2, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, Set.mem_prod, Set.mem_Icc]
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hd0' := abs_le.mp hd0
  have hd1' := abs_le.mp hd1
  constructor <;> constructor <;> nlinarith

private lemma measurableSet_and_volume_goodTube (b : ℝ × ℝ) (m δ : ℝ) (I : Set ℝ)
    (hIm : MeasurableSet I) :
    MeasurableSet ((fun w : ℝ × ℝ => b + rotLin m w) '' (I ×ˢ Set.Icc (-δ) δ)) ∧
    (volume : Measure (ℝ × ℝ)) ((fun w : ℝ × ℝ => b + rotLin m w) '' (I ×ˢ Set.Icc (-δ) δ)) =
      volume I * ENNReal.ofReal (2 * δ) := by
  let Rinv := lin2 (normFac m) (m * normFac m) (-m * normFac m) (normFac m)
  have hunit := normFac_unit_sq m
  have hleft : ∀ w, Rinv (rotLin m w) = w := fun w => by
    ext
    · simp only [Rinv, rotLin, lin2, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination w.1 * hunit
    · simp only [Rinv, rotLin, lin2, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination w.2 * hunit
  have hright : ∀ w, rotLin m (Rinv w) = w := fun w => by
    ext
    · simp only [Rinv, rotLin, lin2, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination w.1 * hunit
    · simp only [Rinv, rotLin, lin2, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination w.2 * hunit
  constructor
  · have hpre : (fun w : ℝ × ℝ => b + rotLin m w) '' (I ×ˢ Set.Icc (-δ) δ) =
        (fun p : ℝ × ℝ => Rinv (p - b)) ⁻¹' (I ×ˢ Set.Icc (-δ) δ) := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [add_sub_cancel_left, hleft] using hw
      · intro hp; exact ⟨Rinv (p - b), hp, by rw [hright, add_sub_cancel]⟩
    rw [hpre]
    have hcont : Continuous (fun p : ℝ × ℝ => Rinv (p - b)) :=
      Rinv.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
    exact (hIm.prod measurableSet_Icc).preimage hcont.measurable
  · have htrans : (fun w : ℝ × ℝ => b + rotLin m w) '' (I ×ˢ Set.Icc (-δ) δ) =
        (fun p : ℝ × ℝ => -b + p) ⁻¹' (rotLin m '' (I ×ˢ Set.Icc (-δ) δ)) := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by simp⟩
      · rintro ⟨w, hw, hpw⟩; exact ⟨w, hw, by rw [hpw]; simp⟩
    rw [htrans, measure_preimage_add, Measure.addHaar_image_linearMap, det_rotLin m]
    simp only [abs_one, ENNReal.ofReal_one, one_mul, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc]
    congr 2; ring

/- Davies's 1971 2D Kakeya Theorem (`n = 2`) -/

private lemma davies_2d_dyadic :
    ∀ (F : Set (EuclideanSpace ℝ (Fin 2))), Kakeya.IsKakeya F →
      ∀ s : ℝ, 1 < s → s < 2 → ∃ ε : ℝ, 0 < ε ∧
        ∀ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ → ℕ),
          F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
          ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s := by
  classical
  intro F hF s hs1 hs2
  have hα : 0 < 2 - s := by linarith
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_lower_exp_over_poly hα
  set ε : ℝ := min (1 / 2) (c / 2200)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨ε, hε_pos, fun x k hcov => ?_⟩
  by_contra hlt
  push Not at hlt
  have hJr_fin : ∀ r : ℕ, ({j : ℕ | k j = r}).Finite := by
    intro r
    by_contra hinf
    have hinf_set : Set.Infinite {j : ℕ | k j = r} := hinf
    set d : ℝ := ((1 / 2 : ℝ) ^ r) ^ s
    have hd_pos : 0 < d := Real.rpow_pos_of_pos (by positivity) s
    obtain ⟨N, hN⟩ := exists_nat_gt (ε / d)
    obtain ⟨T, hTsub, hTcard⟩ := hinf_set.exists_subset_card_eq N
    have hsum_le : ∑ j ∈ T, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s ≤
        ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s := ENNReal.sum_le_tsum T
    have hsum_eq : ∑ j ∈ T, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s =
        ENNReal.ofReal ((N : ℝ) * d) := by
      have hterm : ∀ j ∈ T, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s = ENNReal.ofReal d := by
        intro j hj
        have hkj : k j = r := hTsub hj
        rw [hkj, ← ENNReal.ofReal_rpow_of_pos (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hTcard, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    have hNd : (N : ℝ) * d < ε :=
      (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp (lt_of_le_of_lt (hsum_eq ▸ hsum_le) hlt)
    have : ε < (N : ℝ) * d := (div_lt_iff₀ hd_pos).mp hN
    linarith
  let J : ℕ → Finset ℕ := fun r => (hJr_fin r).toFinset
  have hJ_mem : ∀ r j, j ∈ J r ↔ k j = r := fun r j => by simp [J]
  have hJ_card : ∀ r : ℕ, ((J r).card : ℝ) * ((1 / 2 : ℝ) ^ r) ^ s ≤ ε := by
    intro r
    have hsum_le : ∑ j ∈ J r, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s ≤ ENNReal.ofReal ε :=
      le_trans (ENNReal.sum_le_tsum (J r)) hlt.le
    have hterm : ∀ j ∈ J r,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s = ENNReal.ofReal (((1 / 2 : ℝ) ^ r) ^ s) := by
      intro j hj
      rw [(hJ_mem r j).mp hj, ← ENNReal.ofReal_rpow_of_pos (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_le
    exact (ENNReal.ofReal_le_ofReal_iff hε_pos.le).mp hsum_le
  let dirVec : ℝ → EuclideanSpace ℝ (Fin 2) := fun m =>
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then normFac m else m * normFac m)
  have hdir_norm : ∀ m : ℝ, ‖dirVec m‖ = 1 := by
    intro m
    have hsq : ‖dirVec m‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, dirVec, Real.norm_eq_abs, sq_abs]
      exact normFac_unit_sq m
    nlinarith [norm_nonneg (dirVec m)]
  let basePt : ℝ → EuclideanSpace ℝ (Fin 2) := fun m =>
    Classical.choose (hF (dirVec m) (hdir_norm m))
  have hbase_sub : ∀ m : ℝ, affineSegment ℝ (basePt m) (basePt m + dirVec m) ⊆ F :=
    fun m => Classical.choose_spec (hF (dirVec m) (hdir_norm m))
  let U : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun r =>
    ⋃ j ∈ J r, Metric.ball (x j) ((1 / 2 : ℝ) ^ r)
  let Iseg : ℕ → ℝ → Set ℝ := fun r m =>
    Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | basePt m + t • dirVec m ∈ U r}
  have hIseg_meas : ∀ r m, MeasurableSet (Iseg r m) := by
    intro r m
    have hUopen : IsOpen (U r) := isOpen_biUnion fun j _ => Metric.isOpen_ball
    have hcont : Continuous (fun t : ℝ => basePt m + t • dirVec m) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact measurableSet_Icc.inter (hUopen.preimage hcont).measurableSet
  have hIseg_cov : ∀ m : ℝ, Set.Icc (0 : ℝ) 1 ⊆ ⋃ r : ℕ, Iseg r m := by
    intro m t ht
    have hmemF : basePt m + t • dirVec m ∈ F := by
      apply hbase_sub m
      refine ⟨t, ht, ?_⟩
      simp [AffineMap.lineMap_apply, vadd_eq_add, add_comm]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hmemF)
    exact Set.mem_iUnion.mpr ⟨k j, ht, Set.mem_biUnion ((hJ_mem (k j) j).mpr rfl) hj⟩
  let A : ℕ → Set ℝ := fun r =>
    {m ∈ Set.Icc (0 : ℝ) 1 |
      ENNReal.ofReal (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) ≤ volume (Iseg r m)}
  have hA_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ r : ℕ, A r := by
    intro m hm
    obtain ⟨r, hr⟩ := exists_scale_large_measure (fun r => Iseg r m) (hIseg_cov m)
    exact Set.mem_iUnion.mpr ⟨r, hm, hr⟩
  obtain ⟨r, hrA⟩ := exists_scale_large_measure A hA_cov
  obtain ⟨Q, ms, hQ_card, hms_A, hms_sep⟩ :=
    extract_separated_bins r (A r) (fun _ hm => hm.1) hrA
  set δ : ℝ := (1 / 2 : ℝ) ^ r
  have hδ_pos : 0 < δ := by positivity
  have h2r_δ : ((2 ^ r : ℕ) : ℝ) * δ = 1 := by
    simp only [δ, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hQ_card
  let base2 : Fin (2 ^ r) → ℝ × ℝ := fun q => (basePt (ms q) 0, basePt (ms q) 1)
  let E : Fin (2 ^ r) → Set (ℝ × ℝ) := fun q =>
    (fun w : ℝ × ℝ => base2 q + rotLin (ms q) w) '' (Iseg r (ms q) ×ˢ Set.Icc (-δ) δ)
  let W : Set (ℝ × ℝ) :=
    ⋃ j ∈ J r, Set.Icc (x j 0 - 2 * δ) (x j 0 + 2 * δ) ×ˢ
      Set.Icc (x j 1 - 2 * δ) (x j 1 + 2 * δ)
  have hW_meas : MeasurableSet W :=
    Finset.measurableSet_biUnion (J r) fun j _ => measurableSet_Icc.prod measurableSet_Icc
  have hW_vol : (volume : Measure (ℝ × ℝ)) W ≤ ENNReal.ofReal (16 * ((J r).card : ℝ) * δ ^ 2) := by
    calc
      (volume : Measure (ℝ × ℝ)) W
          ≤ ∑ j ∈ J r, (volume : Measure (ℝ × ℝ))
              (Set.Icc (x j 0 - 2 * δ) (x j 0 + 2 * δ) ×ˢ
                Set.Icc (x j 1 - 2 * δ) (x j 1 + 2 * δ)) :=
        measure_biUnion_finset_le (J r) _
      _ = ∑ _j ∈ J r, ENNReal.ofReal (16 * δ ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [volume_prod_Icc _ _ _ _ (by linarith)]
        congr 1; ring
      _ = ENNReal.ofReal (16 * ((J r).card : ℝ) * δ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring
  have hW_fin : (volume : Measure (ℝ × ℝ)) W ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_vol
  have hE_sub_T : ∀ q : Fin (2 ^ r), E q ⊆ tubeSet (base2 q) (ms q) δ := fun q =>
    Set.image_mono (Set.prod_mono Set.inter_subset_left Subset.rfl)
  have hE_sub_W : ∀ q ∈ Q, E q ⊆ W := by
    intro q _ p hp
    rcases hp with ⟨⟨t, u⟩, ⟨⟨_, htU⟩, hu⟩, rfl⟩
    simp only [U, Set.mem_iUnion] at htU
    rcases htU with ⟨j, hj, hball⟩
    exact Set.mem_biUnion hj (point_in_square_of_ball_thick (basePt (ms q)) (x j) (ms q) t u δ
      hδ_pos hu (by simpa [δ] using hball))
  have hE_meas : ∀ q ∈ Q, MeasurableSet (E q) := fun q _ =>
    (measurableSet_and_volume_goodTube (base2 q) (ms q) δ (Iseg r (ms q)) (hIseg_meas r (ms q))).1
  have hE_vol : ∀ q ∈ Q,
      ENNReal.ofReal (δ / (((r : ℝ) + 1) * ((r : ℝ) + 2))) ≤ (volume : Measure (ℝ × ℝ)) (E q) := by
    intro q hq
    rw [(measurableSet_and_volume_goodTube (base2 q) (ms q) δ (Iseg r (ms q)) (hIseg_meas r (ms q))).2]
    calc
      ENNReal.ofReal (δ / (((r : ℝ) + 1) * ((r : ℝ) + 2)))
          = ENNReal.ofReal (1 / (2 * ((r : ℝ) + 1) * ((r : ℝ) + 2))) * ENNReal.ofReal (2 * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      _ ≤ volume (Iseg r (ms q)) * ENNReal.ofReal (2 * δ) :=
        mul_le_mul_of_nonneg_right (hms_A q hq).2 bot_le
  have hB_le : (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q₁ ∩ E q₂)).toReal) ≤
      34 * ((r : ℝ) + 1) * δ * (Q.card : ℝ) := by
    have hrow : ∀ q₁ ∈ Q,
        (∑ q₂ ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q₁ ∩ E q₂)).toReal) ≤
          34 * ((r : ℝ) + 1) * δ := by
      intro q₁ hq₁
      refine le_trans (Finset.sum_le_sum fun q₂ hq₂ => ?_) (sum_overlap_row_le r δ hδ_pos Q q₁ hq₁)
      have hsubT : E q₁ ∩ E q₂ ⊆ tubeSet (base2 q₁) (ms q₁) δ ∩ tubeSet (base2 q₂) (ms q₂) δ :=
        Set.inter_subset_inter (hE_sub_T q₁) (hE_sub_T q₂)
      split_ifs with heq
      · rw [heq]
        have hle : (volume : Measure (ℝ × ℝ)) (E q₁ ∩ E q₁) ≤ ENNReal.ofReal (2 * δ) := by
          rw [Set.inter_self]
          exact le_trans (measure_mono (hE_sub_T q₁)) (volume_tubeSet (base2 q₁) (ms q₁) δ).le
        exact le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)
          (by rw [ENNReal.toReal_ofReal (by positivity)])
      · obtain ⟨h2, hsep⟩ := hms_sep q₁ hq₁ q₂ hq₂ (Ne.symm heq)
        have hd_pos : (0 : ℝ) < (Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) : ℝ) := by
          exact_mod_cast (by omega : 0 < Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)))
        have hle := le_trans (measure_mono hsubT)
          (volume_tubeSet_inter_le (base2 q₁) (base2 q₂) (ms q₁) (ms q₂) δ
            (Int.natAbs ((q₁.val : ℤ) - (q₂.val : ℤ)) : ℝ) hδ_pos hd_pos
            (hms_A q₁ hq₁).1 (hms_A q₂ hq₂).1 (by simpa [δ] using hsep))
        exact le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)
          (by rw [ENNReal.toReal_ofReal (by positivity)])
    calc
      (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q₁ ∩ E q₂)).toReal)
          ≤ ∑ _q₁ ∈ Q, 34 * ((r : ℝ) + 1) * δ := Finset.sum_le_sum hrow
      _ = 34 * ((r : ℝ) + 1) * δ * (Q.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hA_lb : (Q.card : ℝ) * (δ / (((r : ℝ) + 1) * ((r : ℝ) + 2))) ≤
      ∑ q ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q)).toReal := by
    calc
      (Q.card : ℝ) * (δ / (((r : ℝ) + 1) * ((r : ℝ) + 2)))
          = ∑ _q ∈ Q, δ / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q)).toReal := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hfinE : (volume : Measure (ℝ × ℝ)) (E q) ≠ ⊤ :=
          ne_top_of_le_ne_top hW_fin (measure_mono (hE_sub_W q hq))
        have h1 := ENNReal.toReal_mono hfinE (hE_vol q hq)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hW_toReal : ((volume : Measure (ℝ × ℝ)) W).toReal ≤ 16 * ((J r).card : ℝ) * δ ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_vol
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hCS := cauchy_schwarz_finset_indicator Q E W hE_meas hW_meas hE_sub_W hW_fin
  have hcomb : ((Q.card : ℝ) * (δ / (((r : ℝ) + 1) * ((r : ℝ) + 2)))) ^ 2 ≤
      (34 * ((r : ℝ) + 1) * δ * (Q.card : ℝ)) * (16 * ((J r).card : ℝ) * δ ^ 2) := by
    calc
      ((Q.card : ℝ) * (δ / (((r : ℝ) + 1) * ((r : ℝ) + 2)))) ^ 2
          ≤ (∑ q ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q)).toReal) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA_lb 2
      _ ≤ (∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ((volume : Measure (ℝ × ℝ)) (E q₁ ∩ E q₂)).toReal) *
            ((volume : Measure (ℝ × ℝ)) W).toReal := hCS
      _ ≤ (34 * ((r : ℝ) + 1) * δ * (Q.card : ℝ)) * (16 * ((J r).card : ℝ) * δ ^ 2) :=
        mul_le_mul hB_le hW_toReal ENNReal.toReal_nonneg (by positivity)
  have hcancel : (Q.card : ℝ) * δ / ((((r : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2) ≤
      544 * ((r : ℝ) + 1) * ((J r).card : ℝ) * δ ^ 2 := by
    have hQδ_pos : 0 < (Q.card : ℝ) * δ := mul_pos hQ_pos hδ_pos
    have hmul : ((Q.card : ℝ) * δ) * ((Q.card : ℝ) * δ / ((((r : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2)) ≤
        ((Q.card : ℝ) * δ) * (544 * ((r : ℝ) + 1) * ((J r).card : ℝ) * δ ^ 2) := by
      have hL : ((Q.card : ℝ) * δ) * ((Q.card : ℝ) * δ / ((((r : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2)) =
          ((Q.card : ℝ) * (δ / (((r : ℝ) + 1) * ((r : ℝ) + 2)))) ^ 2 := by field_simp
      have hR : ((Q.card : ℝ) * δ) * (544 * ((r : ℝ) + 1) * ((J r).card : ℝ) * δ ^ 2) =
          (34 * ((r : ℝ) + 1) * δ * (Q.card : ℝ)) * (16 * ((J r).card : ℝ) * δ ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hQδ_pos
  have hQδ_lb : 1 / (4 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ (Q.card : ℝ) * δ := by
    have h1 := mul_le_mul_of_nonneg_right hQ_card hδ_pos.le
    have hL : ((2 ^ r : ℕ) : ℝ) / (4 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) * δ =
        1 / (4 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
      rw [div_mul_eq_mul_div, h2r_δ]
    linarith
  have hJ_δ2 : ((J r).card : ℝ) * δ ^ 2 ≤ ε * (2 : ℝ) ^ (-((2 - s) * (r : ℝ))) := by
    have hcard := hJ_card r
    have hδ_rpow : δ ^ s = (2 : ℝ) ^ (-(s * (r : ℝ))) := by
      simp only [δ, one_div, inv_pow]
      rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
        ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hδ2_eq : δ ^ 2 = δ ^ s * (2 : ℝ) ^ (-((2 - s) * (r : ℝ))) := by
      rw [hδ_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have h2r : δ ^ 2 = (2 : ℝ) ^ (-(2 * (r : ℝ))) := by
        simp only [δ, one_div, inv_pow]
        rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (r * 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      rw [h2r]
      congr 1; ring
    rw [hδ2_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa [δ] using hcard) (by positivity)
  have hfinal1 : 1 / (4 * (((r : ℝ) + 1) ^ 3 * ((r : ℝ) + 2) ^ 3)) ≤
      544 * ((r : ℝ) + 1) * (ε * (2 : ℝ) ^ (-((2 - s) * (r : ℝ)))) := by
    have hL : 1 / (4 * (((r : ℝ) + 1) ^ 3 * ((r : ℝ) + 2) ^ 3)) ≤
        (Q.card : ℝ) * δ / ((((r : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2) := by
      have h1 := div_le_div_of_nonneg_right hQδ_lb (by positivity : 0 ≤ (((r : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2)
      have h2 : 1 / (4 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) / ((((r : ℝ) + 1) * ((r : ℝ) + 2)) ^ 2) =
          1 / (4 * (((r : ℝ) + 1) ^ 3 * ((r : ℝ) + 2) ^ 3)) := by field_simp
      linarith
    have hR : 544 * ((r : ℝ) + 1) * ((J r).card : ℝ) * δ ^ 2 ≤
        544 * ((r : ℝ) + 1) * (ε * (2 : ℝ) ^ (-((2 - s) * (r : ℝ)))) := by
      rw [mul_assoc (544 * ((r : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left hJ_δ2 (by positivity)
    exact le_trans hL (le_trans hcancel hR)
  have hfinal2 : (2 : ℝ) ^ ((2 - s) * (r : ℝ)) / (((r : ℝ) + 1) ^ 4 * ((r : ℝ) + 2) ^ 3) ≤
      2176 * ε := by
    have hpos_exp : 0 < (2 : ℝ) ^ ((2 - s) * (r : ℝ)) := by positivity
    have hpos_r1 : 0 < (r : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hfinal1 hpos_exp.le
    have hprod_exp : (2 : ℝ) ^ (-((2 - s) * (r : ℝ))) * (2 : ℝ) ^ ((2 - s) * (r : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    have hR : 544 * ((r : ℝ) + 1) * (ε * (2 : ℝ) ^ (-((2 - s) * (r : ℝ)))) *
        (2 : ℝ) ^ ((2 - s) * (r : ℝ)) = 544 * ((r : ℝ) + 1) * ε := by
      calc
        544 * ((r : ℝ) + 1) * (ε * (2 : ℝ) ^ (-((2 - s) * (r : ℝ)))) *
            (2 : ℝ) ^ ((2 - s) * (r : ℝ))
            = 544 * ((r : ℝ) + 1) * ε *
                ((2 : ℝ) ^ (-((2 - s) * (r : ℝ))) * (2 : ℝ) ^ ((2 - s) * (r : ℝ))) := by ring
        _ = 544 * ((r : ℝ) + 1) * ε := by rw [hprod_exp, mul_one]
    rw [hR] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul hpos_r1.le
    have hL2 : 1 / (4 * (((r : ℝ) + 1) ^ 3 * ((r : ℝ) + 2) ^ 3)) *
        (2 : ℝ) ^ ((2 - s) * (r : ℝ)) / ((r : ℝ) + 1) =
        ((2 : ℝ) ^ ((2 - s) * (r : ℝ)) / (((r : ℝ) + 1) ^ 4 * ((r : ℝ) + 2) ^ 3)) / 4 := by
      field_simp
    have hR2 : 544 * ((r : ℝ) + 1) * ε / ((r : ℝ) + 1) = 544 * ε := by
      field_simp
    rw [hL2, hR2] at hdiv
    linarith
  have hc_r := hc_le r
  have hε_le : ε ≤ c / 2200 := min_le_right _ _
  linarith

/-- Three-dimensional Kakeya covering core (`n = 3`, dyadic ball covers, `1 < s < 3`). -/
def H1 : Prop :=
  ∀ (F : Set (EuclideanSpace ℝ (Fin 3))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 1 < s → s < 3 → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin 3)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s

/-- Higher-dimensional Kakeya covering core (`n ≥ 4`, dyadic ball covers, `1 < s < n`). -/
def H2 : Prop :=
  ∀ {n : ℕ}, 4 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 1 < s → s < n → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn F hF s hs hsn
  by_cases hn2 : n = 2
  · subst hn2
    exact davies_2d_dyadic F hF s hs (by simpa using hsn)
  · by_cases hn3 : n = 3
    · subst hn3
      exact h1 F hF s hs (by simpa using hsn)
    · exact h2 (by omega) F hF s hs hsn

end

end OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1
