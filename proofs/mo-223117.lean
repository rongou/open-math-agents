import OMAStatements.S_mo_223117
-- Credit: @dynamicwebpaige
import Mathlib

open OMA.S_mo_223117 MeasureTheory Set Real
open scoped BigOperators ENNReal

namespace OMA_mo_223117

private noncomputable def mean {n : ℕ} (g : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, g j) / (n : ℝ)

private noncomputable def centered {n : ℕ} (g : Fin n → ℝ) (j : Fin n) : ℝ :=
  g j - mean g

private noncomputable def logAvgExp {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  Real.log ((∑ j : Fin n, Real.exp (z j)) / (n : ℝ))

private noncomputable def Fp {n : ℕ} (p : ℝ) (z : Fin n → ℝ) : ℝ :=
  ((1 + p) / 2) * logAvgExp z + ((1 - p) / 2) * logAvgExp (fun j => -z j)

private noncomputable def gaussIntegrand (n : ℕ) (m p : ℝ) (g : Fin n → ℝ) : ℝ :=
  Real.exp (-((n : ℝ) / 2) * (mean g) ^ 2 -
    m * Fp p (fun j => Real.sqrt ((n : ℝ) / m) * centered g j))

/-! ### Basic algebraic helpers for mean and centered -/

private lemma sum_centered {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∑ j : Fin n, centered g j = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [centered, mean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hn']

private lemma mean_add_const {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) (c : ℝ) :
    mean (fun j => g j + c) = mean g + c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [mean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn']

private lemma centered_add_const {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) (c : ℝ) (j : Fin n) :
    centered (fun i => g i + c) j = centered g j := by
  simp only [centered, mean_add_const hn]
  ring

private lemma centered_smul {n : ℕ} (c : ℝ) (g : Fin n → ℝ) (j : Fin n) :
    centered (c • g) j = c * centered g j := by
  simp only [centered, mean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc, mul_sub]

private lemma sum_sq_eq_mean_sq_add_centered_sq {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∑ j : Fin n, (g j) ^ 2 = (n : ℝ) * (mean g) ^ 2 + ∑ j : Fin n, (centered g j) ^ 2 := by
  have h1 : ∀ j : Fin n, (g j) ^ 2 = (mean g) ^ 2 + 2 * mean g * centered g j + (centered g j) ^ 2 := by
    intro j
    simp only [centered]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centered hn, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_centered_sq_le {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∑ j : Fin n, (centered g j) ^ 2 ≤ ∑ j : Fin n, (g j) ^ 2 := by
  have heq := sum_sq_eq_mean_sq_add_centered_sq hn g
  have h0 : 0 ≤ (n : ℝ) * (mean g) ^ 2 := by positivity
  linarith

/-! ### Elementary 1D calculus bounds needed for global integrability -/

private lemma cosh_ge_one_add_sq_div_two (s : ℝ) : 1 + s ^ 2 / 2 ≤ Real.cosh s := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ Real.cosh t by
    rcases le_total 0 s with hs | hs
    · exact h s hs
    · simpa [Real.cosh_neg] using h (-s) (by linarith)
  intro t ht
  have hd1 : ∀ x : ℝ, HasDerivAt (fun u => Real.cosh u - 1 - u ^ 2 / 2) (Real.sinh x - x) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => Real.cosh u - 1) (Real.sinh x) x :=
      (Real.hasDerivAt_cosh x).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      have heq : (2 : ℕ) * x ^ (2 - 1) / 2 = x := by push_cast; ring
      simpa only [heq] using this
    exact h1.sub h2
  have hd2 : ∀ x : ℝ, HasDerivAt (fun u => Real.sinh u - u) (Real.cosh x - 1) x := by
    intro x
    exact (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hmono2 : MonotoneOn (fun u => Real.sinh u - u) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd2 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd2 x).deriv]
      linarith [Real.one_le_cosh x]
  have hmono1 : MonotoneOn (fun u => Real.cosh u - 1 - u ^ 2 / 2) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd1 x).deriv]
      have hx0 : (0 : ℝ) ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have := hmono2 (self_mem_Ici) hx0 hx0
      simpa using this
  have := hmono1 (self_mem_Ici) ht ht
  simp only [Real.cosh_zero] at this
  linarith

private lemma exp_ge_one_add_sq_div_three {t : ℝ} (ht : |t| ≤ 1 / 4) :
    1 + t + t ^ 2 / 3 ≤ Real.exp t := by
  have ht1 : -1 / 4 ≤ t := by linarith [(abs_le.mp ht).1]
  have hdiff : ∀ x : ℝ, HasDerivAt (fun s => Real.exp s - 1 - s - s ^ 2 / 3)
      (Real.exp x - 1 - 2 * x / 3) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => Real.exp s - 1 - s) (Real.exp x - 1) x :=
      ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 3) (2 * x / 3) x := by
      have := (hasDerivAt_pow 2 x).div_const 3
      have heq : (2 : ℕ) * x ^ (2 - 1) / 3 = 2 * x / 3 := by push_cast; ring
      simpa only [heq] using this
    exact h1.sub h2
  have hdiff2 : ∀ x : ℝ, HasDerivAt (fun s => Real.exp s - 1 - 2 * s / 3)
      (Real.exp x - 2 / 3) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => Real.exp s - 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ => 2 * s / 3) (2 / 3) x := by
      have := ((hasDerivAt_id x).const_mul (2 : ℝ)).div_const 3
      simpa using this
    exact h1.sub h2
  have hmono_d : MonotoneOn (fun s => Real.exp s - 1 - 2 * s / 3) (Ici (-1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hdiff2 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hdiff2 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hdiff2 x).deriv]
      have hx' : -1 / 4 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      linarith
  have h0_mem : (0 : ℝ) ∈ Ici (-1 / 4 : ℝ) := by norm_num
  rcases le_total 0 t with h0t | ht0
  · have hmono : MonotoneOn (fun s => Real.exp s - 1 - s - s ^ 2 / 3) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun x _ => (hdiff x).continuousAt.continuousWithinAt
      · exact fun x _ => (hdiff x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hdiff x).deriv]
        have hx0 : (0 : ℝ) ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        have := hmono_d h0_mem (by show (-1 / 4 : ℝ) ≤ x; linarith) hx0
        simp only [Real.exp_zero] at this
        linarith
    have := hmono (self_mem_Ici) h0t h0t
    simp only [Real.exp_zero] at this
    linarith
  · have hanti : AntitoneOn (fun s => Real.exp s - 1 - s - s ^ 2 / 3) (Icc (-1 / 4) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x _ => (hdiff x).continuousAt.continuousWithinAt
      · exact fun x _ => (hdiff x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hdiff x).deriv]
        have hx' : -1 / 4 ≤ x ∧ x ≤ 0 := by
          have := interior_Icc (a := (-1 / 4 : ℝ)) (b := 0) ▸ hx
          exact ⟨le_of_lt this.1, le_of_lt this.2⟩
        have := hmono_d hx'.1 h0_mem hx'.2
        simp only [Real.exp_zero] at this
        linarith
    have := hanti ⟨ht1, ht0⟩ ⟨by norm_num, le_refl 0⟩ ht0
    simp only [Real.exp_zero] at this
    linarith

private lemma logAvgExp_nonneg {n : ℕ} (hn : 0 < n) {z : Fin n → ℝ} (hz : ∑ j, z j = 0) :
    0 ≤ logAvgExp z := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply Real.log_nonneg
  rw [le_div_iff₀ hn', one_mul]
  calc (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
    _ = ∑ j : Fin n, (z j + 1) := by simp [Finset.sum_add_distrib, hz]
    _ ≤ ∑ j : Fin n, Real.exp (z j) := Finset.sum_le_sum fun j _ => Real.add_one_le_exp (z j)

private lemma logAvgExp_ge_quad_small {n : ℕ} (hn : 0 < n) {z : Fin n → ℝ}
    (hz : ∑ j, z j = 0) (hsmall : ∀ j, |z j| ≤ 1 / 4) :
    (1 / 4) * ((∑ j, (z j) ^ 2) / (n : ℝ)) ≤ logAvgExp z := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set S2 := (∑ j : Fin n, (z j) ^ 2) / (n : ℝ)
  have hS2_nonneg : 0 ≤ S2 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn'.le
  have hS2_le : S2 ≤ 1 / 16 := by
    rw [div_le_iff₀ hn']
    calc ∑ j : Fin n, (z j) ^ 2 ≤ ∑ _j : Fin n, (1 / 16 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := hsmall j
          have h2 : |z j| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (z j)]
          rw [sq_abs] at h2
          linarith
      _ = (1 / 16 : ℝ) * (n : ℝ) := by simp [mul_comm]
  have havg : 1 + S2 / 3 ≤ (∑ j, Real.exp (z j)) / (n : ℝ) := by
    rw [le_div_iff₀ hn']
    have hsum : ∑ j : Fin n, (1 + z j + (z j) ^ 2 / 3) ≤ ∑ j : Fin n, Real.exp (z j) :=
      Finset.sum_le_sum fun j _ => exp_ge_one_add_sq_div_three (hsmall j)
    have hcalc : ∑ j : Fin n, (1 + z j + (z j) ^ 2 / 3) = (1 + S2 / 3) * (n : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hz, add_zero, ← Finset.sum_div, S2]
      field_simp [hn'.ne']
    linarith
  have hpos : 0 < 1 + S2 / 3 := by linarith
  have hstep : (1 / 4 : ℝ) * S2 ≤ 1 - (1 + S2 / 3)⁻¹ := by
    have h1 : (1 - (1 / 4 : ℝ) * S2) * (1 + S2 / 3) ≥ 1 := by nlinarith
    have h2 : (1 + S2 / 3)⁻¹ ≤ 1 - (1 / 4 : ℝ) * S2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      linarith
    linarith
  calc (1 / 4 : ℝ) * S2 ≤ 1 - (1 + S2 / 3)⁻¹ := hstep
    _ ≤ Real.log (1 + S2 / 3) := Real.one_sub_inv_le_log_of_pos hpos
    _ ≤ logAvgExp z := Real.log_le_log hpos havg

private lemma logAvgExp_scale_ge {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    s * logAvgExp z ≤ logAvgExp (fun j => s * z j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ => x ^ s) := convexOn_rpow hs
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), Real.exp (z j) ∈ Ici (0 : ℝ) :=
    fun j _ => (Real.exp_pos _).le
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr hn'.le
  have hw1 : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn'.ne']
  have hjensen := hconv.map_sum_le hw0 hw1 hmem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hlhs_pos : 0 < (n : ℝ)⁻¹ * ∑ j : Fin n, Real.exp (z j) :=
    mul_pos (inv_pos.mpr hn') (Finset.sum_pos (fun j _ => Real.exp_pos _)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
  have hrhs : (n : ℝ)⁻¹ * ∑ j : Fin n, (Real.exp (z j)) ^ s =
      (∑ j : Fin n, Real.exp (s * z j)) / (n : ℝ) := by
    rw [div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_mul, mul_comm]
  rw [hrhs] at hjensen
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hlhs_pos s) hjensen
  rw [Real.log_rpow hlhs_pos, ← div_eq_inv_mul] at hlog
  exact hlog

private lemma logAvgExp_ge_linear_large {n : ℕ} (hn : 0 < n) {z : Fin n → ℝ}
    (hz : ∑ j, z j = 0) {j₀ : Fin n} (hbig : 1 / 4 ≤ |z j₀|) :
    (1 / (64 * (n : ℝ))) * |z j₀| ≤ logAvgExp z := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set R : ℝ := Finset.univ.sup' hne (fun j => |z j|)
  have hle_R : ∀ j : Fin n, |z j| ≤ R := fun j =>
    Finset.le_sup' (f := fun j => |z j|) (Finset.mem_univ j)
  have hR_ge : 1 / 4 ≤ R := le_trans hbig (hle_R j₀)
  have hR_pos : 0 < R := by linarith
  have hs_ge : 1 ≤ 4 * R := by linarith
  let zhat : Fin n → ℝ := fun j => (1 / (4 * R)) * z j
  have hzhat_sum : ∑ j, zhat j = 0 := by
    simp only [zhat, ← Finset.mul_sum, hz, mul_zero]
  have hzhat_small : ∀ j, |zhat j| ≤ 1 / 4 := by
    intro j
    simp only [zhat, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * R))]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * R)]
    have := hle_R j
    linarith
  have hzhat_sq : (1 / 16 : ℝ) ≤ ∑ j : Fin n, (zhat j) ^ 2 := by
    obtain ⟨jm, _, hjm⟩ := Finset.exists_mem_eq_sup' hne (fun j => |z j|)
    have h1 : (zhat jm) ^ 2 ≤ ∑ j : Fin n, (zhat j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (zhat j)) (Finset.mem_univ jm)
    have h2 : |zhat jm| = 1 / 4 := by
      simp only [zhat, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * R))]
      have hjm' : |z jm| = R := hjm.symm
      rw [hjm']
      field_simp [hR_pos.ne']
    have h3 : (zhat jm) ^ 2 = 1 / 16 := by
      rw [← sq_abs, h2]; norm_num
    linarith
  have hsmall_lb : (1 / (64 * (n : ℝ))) ≤ logAvgExp zhat := by
    have h := logAvgExp_ge_quad_small hn hzhat_sum hzhat_small
    have h2 : (1 / (64 * (n : ℝ))) ≤ (1 / 4) * ((∑ j, (zhat j) ^ 2) / (n : ℝ)) := by
      rw [show (1 : ℝ) / (64 * (n : ℝ)) = (1 / 4) * ((1 / 16) / (n : ℝ)) by ring]
      gcongr
    linarith
  have hscale := logAvgExp_scale_ge hn zhat hs_ge
  have hz_eq : (fun j => (4 * R) * zhat j) = z := by
    ext j
    simp only [zhat]
    field_simp [hR_pos.ne']
  rw [hz_eq] at hscale
  calc (1 / (64 * (n : ℝ))) * |z j₀| ≤ (1 / (64 * (n : ℝ))) * R := by
        gcongr; exact hle_R j₀
    _ ≤ (4 * R) * (1 / (64 * (n : ℝ))) := by
        have : 0 ≤ (1 / (64 * (n : ℝ))) * R := by positivity
        linarith
    _ ≤ (4 * R) * logAvgExp zhat := by gcongr
    _ ≤ logAvgExp z := hscale

private lemma Fp_nonneg {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : |p| ≤ 1)
    {z : Fin n → ℝ} (hz : ∑ j, z j = 0) :
    0 ≤ Fp p z := by
  have hp1 : 0 ≤ (1 + p) / 2 := by linarith [(abs_le.mp hp).1]
  have hp2 : 0 ≤ (1 - p) / 2 := by linarith [(abs_le.mp hp).2]
  have hzneg : ∑ j : Fin n, -z j = 0 := by simp [Finset.sum_neg_distrib, hz]
  exact add_nonneg (mul_nonneg hp1 (logAvgExp_nonneg hn hz))
    (mul_nonneg hp2 (logAvgExp_nonneg hn hzneg))

private lemma Fp_ge_linear_large {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : |p| ≤ 1)
    {z : Fin n → ℝ} (hz : ∑ j, z j = 0) {j₀ : Fin n} (hbig : 1 / 4 ≤ |z j₀|) :
    (1 / (64 * (n : ℝ))) * |z j₀| ≤ Fp p z := by
  have hp1 : 0 ≤ (1 + p) / 2 := by linarith [(abs_le.mp hp).1]
  have hp2 : 0 ≤ (1 - p) / 2 := by linarith [(abs_le.mp hp).2]
  have hzneg : ∑ j : Fin n, -z j = 0 := by simp [Finset.sum_neg_distrib, hz]
  have h1 := logAvgExp_ge_linear_large hn hz hbig
  have h2 := logAvgExp_ge_linear_large hn hzneg (j₀ := j₀) (by simpa using hbig)
  simp only [abs_neg] at h2
  have hcomb : ((1 + p) / 2) * ((1 / (64 * (n : ℝ))) * |z j₀|) +
      ((1 - p) / 2) * ((1 / (64 * (n : ℝ))) * |z j₀|) ≤ Fp p z :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hp1) (mul_le_mul_of_nonneg_left h2 hp2)
  linarith

private lemma Fp_ge_linear_global {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : |p| ≤ 1)
    {z : Fin n → ℝ} (hz : ∑ j, z j = 0) (j₀ : Fin n) :
    (1 / (64 * (n : ℝ))) * |z j₀| - 1 / (256 * (n : ℝ)) ≤ Fp p z := by
  by_cases h : 1 / 4 ≤ |z j₀|
  · have := Fp_ge_linear_large hn hp hz h
    have : (0 : ℝ) ≤ 1 / (256 * (n : ℝ)) := by positivity
    linarith
  · push Not at h
    have h0 := Fp_nonneg hn hp hz
    have h1 : (1 / (64 * (n : ℝ))) * |z j₀| ≤ 1 / (256 * (n : ℝ)) := by
      have hmul : (1 / (64 * (n : ℝ))) * |z j₀| ≤ (1 / (64 * (n : ℝ))) * (1 / 4) := by gcongr
      have heq : (1 : ℝ) / (64 * (n : ℝ)) * (1 / 4) = 1 / (256 * (n : ℝ)) := by ring
      linarith
    linarith

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hIio : IntegrableOn (fun x : ℝ => Real.exp (c * x)) (Iio 0) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0)
      (f := fun x => Real.exp (-c * x))).mpr hpos
    rw [hpre] at h1
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Iio
    simp
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (c * x)) (Iic 0) := by
    rw [← Iio_union_right (a := (0 : ℝ))]
    refine hIio.union ?_
    exact integrableOn_singleton (hx := by simp)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine hneg.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  · refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

private lemma continuous_logAvgExp {n : ℕ} (hn : 0 < n) :
    Continuous (logAvgExp (n := n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Continuous.log ?_ ?_
  · exact (continuous_finsetSum _ fun j _ => Real.continuous_exp.comp (continuous_apply j)).div_const _
  · intro z
    exact (div_pos (Finset.sum_pos (fun j _ => Real.exp_pos _)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)) hn').ne'

private lemma continuous_gaussIntegrand {n : ℕ} (hn : 0 < n) (m p : ℝ) :
    Continuous (gaussIntegrand n m p) := by
  unfold gaussIntegrand Fp
  have hmean : Continuous (mean (n := n)) :=
    (continuous_finsetSum _ fun j _ => continuous_apply j).div_const _
  have hcent : Continuous (fun g : Fin n → ℝ => fun j : Fin n => Real.sqrt ((n : ℝ) / m) * centered g j) :=
    continuous_pi fun j => continuous_const.mul ((continuous_apply j).sub hmean)
  have hnegcent : Continuous (fun g : Fin n → ℝ => fun j : Fin n => -(Real.sqrt ((n : ℝ) / m) * centered g j)) :=
    continuous_pi fun j => (continuous_const.mul ((continuous_apply j).sub hmean)).neg
  have h1 : Continuous (fun g : Fin n → ℝ => -((n : ℝ) / 2) * (mean g) ^ 2) :=
    continuous_const.mul (hmean.pow 2)
  have h2 : Continuous (fun g : Fin n → ℝ =>
      m * (((1 + p) / 2) * logAvgExp (fun j => Real.sqrt ((n : ℝ) / m) * centered g j) +
        ((1 - p) / 2) * logAvgExp (fun j => -(Real.sqrt ((n : ℝ) / m) * centered g j)))) :=
    continuous_const.mul ((continuous_const.mul ((continuous_logAvgExp hn).comp hcent)).add
      (continuous_const.mul ((continuous_logAvgExp hn).comp hnegcent)))
  exact Real.continuous_exp.comp (h1.sub h2)

private lemma integrable_gaussIntegrand {n : ℕ} (hn : 0 < n) {m p : ℝ} (hm : 1 ≤ m) (hp : |p| ≤ 1) :
    Integrable (gaussIntegrand n m p) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : 0 < m := by linarith
  set α : ℝ := 1 / (64 * (n : ℝ) * Real.sqrt (n : ℝ))
  have hα : 0 < α := by positivity
  have hdom : ∀ g : Fin n → ℝ,
      gaussIntegrand n m p g ≤
        Real.exp (m / (256 * (n : ℝ)) + α ^ 2 / (2 * (n : ℝ))) *
          ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|) := by
    intro g
    rw [← Real.exp_sum, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set z : Fin n → ℝ := fun j => Real.sqrt ((n : ℝ) / m) * centered g j
    have hz : ∑ j : Fin n, z j = 0 := by
      simp only [z, ← Finset.mul_sum, sum_centered hn, mul_zero]
    have hFp_all : ∀ j : Fin n, α * |centered g j| - m / (256 * (n : ℝ)) ≤ m * Fp p z := by
      intro j
      have h1 := Fp_ge_linear_global hn hp hz j
      have h2 := mul_le_mul_of_nonneg_left h1 hm'.le
      have hcoeff : α ≤ m * (1 / (64 * (n : ℝ))) * Real.sqrt ((n : ℝ) / m) := by
        rw [Real.sqrt_div hn'.le]
        have hsm : 1 ≤ Real.sqrt m := by
          rw [Real.le_sqrt (by norm_num) hm'.le]; linarith
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
        have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
        have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hn'.le]; linarith
        have h2n : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [div_le_iff₀ hsqrt_pos]; nlinarith
        have h3 : (1 / (64 * (n : ℝ))) * (1 / Real.sqrt (n : ℝ)) ≤
            (1 / (64 * (n : ℝ))) * (Real.sqrt m * Real.sqrt (n : ℝ)) := by
          gcongr; nlinarith
        have hlhs : α = (1 / (64 * (n : ℝ))) * (1 / Real.sqrt (n : ℝ)) := by
          simp only [α]; ring
        have hrhs : m * (1 / (64 * (n : ℝ))) * (Real.sqrt (n : ℝ) / Real.sqrt m) =
            (1 / (64 * (n : ℝ))) * (Real.sqrt m * Real.sqrt (n : ℝ)) := by
          have hdiv : m / Real.sqrt m = Real.sqrt m := by
            rw [div_eq_iff hsqrtm_pos.ne', Real.mul_self_sqrt hm'.le]
          calc m * (1 / (64 * (n : ℝ))) * (Real.sqrt (n : ℝ) / Real.sqrt m)
              = (1 / (64 * (n : ℝ))) * ((m / Real.sqrt m) * Real.sqrt (n : ℝ)) := by ring
            _ = (1 / (64 * (n : ℝ))) * (Real.sqrt m * Real.sqrt (n : ℝ)) := by rw [hdiv]
        linarith
      have hz_abs : |z j| = Real.sqrt ((n : ℝ) / m) * |centered g j| := by
        simp only [z, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hz_abs] at h2
      have h3 : α * |centered g j| ≤
          (m * (1 / (64 * (n : ℝ))) * Real.sqrt ((n : ℝ) / m)) * |centered g j| :=
        mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      have h4 : m * (1 / (64 * (n : ℝ)) * (Real.sqrt ((n : ℝ) / m) * |centered g j|) -
          1 / (256 * (n : ℝ))) =
          m * (1 / (64 * (n : ℝ))) * Real.sqrt ((n : ℝ) / m) * |centered g j| -
          m / (256 * (n : ℝ)) := by ring
      linarith
    have hmean_sq : α * |mean g| - α ^ 2 / (2 * (n : ℝ)) ≤ ((n : ℝ) / 2) * (mean g) ^ 2 := by
      have hsq : 0 ≤ ((n : ℝ) * |mean g| - α) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have heq : ((n : ℝ) * |mean g| - α) ^ 2 / (2 * (n : ℝ)) =
          ((n : ℝ) / 2) * (mean g) ^ 2 - α * |mean g| + α ^ 2 / (2 * (n : ℝ)) := by
        rw [sub_sq, mul_pow, sq_abs]
        field_simp [hn'.ne']
      linarith
    have hsum_le : ∑ j : Fin n, (α / (n : ℝ)) * |g j| ≤
        ((n : ℝ) / 2) * (mean g) ^ 2 + m * Fp p z + m / (256 * (n : ℝ)) + α ^ 2 / (2 * (n : ℝ)) := by
      have hstep : ∀ j : Fin n, α * |g j| ≤
          ((n : ℝ) / 2) * (mean g) ^ 2 + m * Fp p z + m / (256 * (n : ℝ)) + α ^ 2 / (2 * (n : ℝ)) := by
        intro j
        have htri : |g j| ≤ |mean g| + |centered g j| := by
          have : g j = mean g + centered g j := by simp [centered]
          rw [this]; exact abs_add_le _ _
        have hmul := mul_le_mul_of_nonneg_left htri hα.le
        have hfj := hFp_all j
        linarith
      set B := ((n : ℝ) / 2) * (mean g) ^ 2 + m * Fp p z + m / (256 * (n : ℝ)) + α ^ 2 / (2 * (n : ℝ))
      calc ∑ j : Fin n, (α / (n : ℝ)) * |g j|
          = (∑ j : Fin n, α * |g j|) / (n : ℝ) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (∑ _j : Fin n, B) / (n : ℝ) := by
            gcongr with j _
            exact hstep j
        _ = B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hn'.ne']
    simp only [Finset.sum_neg_distrib, neg_mul] at *
    linarith
  have hprod_int : Integrable (fun g : Fin n → ℝ =>
      Real.exp (m / (256 * (n : ℝ)) + α ^ 2 / (2 * (n : ℝ))) *
        ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|)) := by
    apply Integrable.const_mul
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_abs (by positivity))
  refine Integrable.mono' hprod_int (continuous_gaussIntegrand hn m p).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun g => by
    have hpos : 0 ≤ gaussIntegrand n m p g := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hpos]
    exact hdom g

/-! ### Part 1: Exact Factorization from moment to Gaussian integral -/

private lemma integrable_K_integrand (v : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun s : ℝ => Real.exp (v * s - t * Real.cosh s)) := by
  have hdom : ∀ s : ℝ, Real.exp (v * s - t * Real.cosh s) ≤
      Real.exp (v ^ 2 / t) * Real.exp (-(t / 4) * s ^ 2) := by
    intro s
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hc := cosh_ge_one_add_sq_div_two s
    have hsq : 0 ≤ (t / 4) * (s - 2 * v / t) ^ 2 := by positivity
    have halg : (t / 4) * (s - 2 * v / t) ^ 2 = (t / 4) * s ^ 2 - v * s + v ^ 2 / t := by
      field_simp [ht.ne']; ring
    nlinarith
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (by positivity : 0 < t / 4)).const_mul (Real.exp (v ^ 2 / t))) ?_ ?_
  · exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_cosh))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hdom s

private lemma ofReal_K_eq_lintegral (v : ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (K v t) =
      ENNReal.ofReal (1 / 2) * ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (v * s - t * Real.cosh s)) := by
  unfold K
  rw [div_eq_inv_mul, ← one_div, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  exact ofReal_integral_eq_lintegral_ofReal (integrable_K_integrand v ht)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)

private lemma lintegral_pi_prod_eq_pow {n : ℕ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s : Fin n → ℝ, ∏ i : Fin n, f (s i) = (∫⁻ x : ℝ, f x) ^ n := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul, pow_zero]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
    rw [Measure.pi_univ]
    simp
  | succ k ih =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hsimp : (fun p : ℝ × (Fin k → ℝ) =>
        ∏ i : Fin (k + 1), f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm p i)) =
        fun p => f p.1 * ∏ j : Fin k, f (p.2 j) := by
      ext ⟨u, v⟩
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    rw [hsimp, Measure.volume_eq_prod,
      lintegral_prod_mul (f := f) (g := fun v : Fin k → ℝ => ∏ j : Fin k, f (v j))
        hf.aemeasurable (Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)).aemeasurable,
      ih, pow_succ']

private lemma lintegral_gamma_scale {m A : ℝ} (hm : 0 < m) (hA : 0 < A) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (m - 1) * Real.exp (-A * t)) =
      ENNReal.ofReal (A ^ (-m) * Real.Gamma m) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (m - 1) * Real.exp (-A * t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m - 1) (b := A)
      (by linarith) zero_lt_one hA
    simpa [Real.rpow_one] using this
  have hnonneg : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ t ^ (m - 1) * Real.exp (-A * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := m - 1) (b := A)
    zero_lt_one (by linarith) hA
  simpa [Real.rpow_one] using hval

private lemma lintegral_beta_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((a - b) * u) * (Real.exp u + Real.exp (-u)) ^ (-(a + b))) =
      ENNReal.ofReal ((1 / 2) * Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  let φ : ℝ → ℝ := fun u => (1 + Real.exp (-2 * u))⁻¹
  let φ' : ℝ → ℝ := fun u => 2 * Real.exp (-2 * u) / (1 + Real.exp (-2 * u)) ^ 2
  have hφ_pos : ∀ u : ℝ, 0 < φ u := fun u => inv_pos.mpr (by positivity)
  have hφ_lt : ∀ u : ℝ, φ u < 1 := fun u => by
    rw [inv_lt_one_iff₀]; right; linarith [Real.exp_pos (-2 * u)]
  have hφ_eq : ∀ u : ℝ, φ u = Real.exp u / (Real.exp u + Real.exp (-u)) := by
    intro u
    have h1 : 1 + Real.exp (-2 * u) = Real.exp (-u) * (Real.exp u + Real.exp (-u)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add,
        show -u + u = 0 by ring, show -u + -u = -2 * u by ring, Real.exp_zero]
    have hden : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
    rw [show φ u = (1 + Real.exp (-2 * u))⁻¹ from rfl, h1, mul_inv, ← Real.exp_neg, neg_neg]
    ring
  have h1_sub_φ : ∀ u : ℝ, 1 - φ u = Real.exp (-u) / (Real.exp u + Real.exp (-u)) := by
    intro u
    rw [hφ_eq]
    have hden : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := by
    intro u
    have hden : 1 + Real.exp (-2 * u) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x => -2 * x) (-2) u := by
      simpa using (hasDerivAt_id u).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun x => 1 + Real.exp (-2 * x)) (Real.exp (-2 * u) * (-2)) u := by
      simpa using (h1.exp).const_add 1
    have h3 := h2.inv hden
    have heq : -(Real.exp (-2 * u) * -2) / (1 + Real.exp (-2 * u)) ^ 2 = φ' u := by
      simp only [φ']; ring
    rw [heq] at h3
    exact h3
  have hφ'_eq : ∀ u : ℝ, φ' u = 2 * φ u * (1 - φ u) := by
    intro u
    have hden : 1 + Real.exp (-2 * u) ≠ 0 := by positivity
    simp only [φ', φ]
    field_simp [hden]
    ring
  have hφ_inj : InjOn φ univ := by
    intro u₁ _ u₂ _ h
    simp only [φ, inv_inj, add_right_inj, Real.exp_eq_exp] at h
    linarith
  have hφ_image : φ '' univ = Ioo (0 : ℝ) 1 := by
    ext w
    simp only [mem_image, mem_univ, true_and, mem_Ioo]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨hφ_pos u, hφ_lt u⟩
    · rintro ⟨hw0, hw1⟩
      have hpos : 0 < w⁻¹ - 1 := by
        rw [sub_pos, one_lt_inv₀ hw0]; exact hw1
      refine ⟨-(1 / 2) * Real.log (w⁻¹ - 1), ?_⟩
      simp only [φ]
      rw [show -2 * (-(1 / 2) * Real.log (w⁻¹ - 1)) = Real.log (w⁻¹ - 1) by ring,
        Real.exp_log hpos, add_sub_cancel, inv_inv]
  let g : ℝ → ℝ := fun w => w ^ (a - 1) * (1 - w) ^ (b - 1)
  have hg_beta_int : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    have hconv := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
      (by simpa using ha) (by simpa using hb)
    have hIoc : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1))
        (Ioc 0 1) := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hconv
    have hIoo := hIoc.mono_set Ioo_subset_Ioc_self
    have hre : IntegrableOn (fun x : ℝ => ((x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re)
        (Ioo 0 1) := Complex.reCLM.integrable_comp hIoo
    refine hre.congr_fun (fun w hw => ?_) measurableSet_Ioo
    have hw0 : 0 ≤ w := hw.1.le
    have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2.le
    have hc1 : (w : ℂ) ^ ((a : ℂ) - 1) = ((w ^ (a - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hw0]
    have hc2 : (1 - (w : ℂ)) ^ ((b : ℂ) - 1) = (((1 - w) ^ (b - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow hw1]
    simp only [g, hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcomp_eq : ∀ u : ℝ, |φ' u| • g (φ u) =
      2 * (Real.exp ((a - b) * u) * (Real.exp u + Real.exp (-u)) ^ (-(a + b))) := by
    intro u
    have hφ'_pos : 0 < φ' u := by
      rw [hφ'_eq]; exact mul_pos (mul_pos zero_lt_two (hφ_pos u)) (sub_pos.mpr (hφ_lt u))
    rw [smul_eq_mul, abs_of_pos hφ'_pos, hφ'_eq]
    have hden_pos : 0 < Real.exp u + Real.exp (-u) := by positivity
    simp only [g]
    have hpow1 : φ u * (φ u) ^ (a - 1) = (φ u) ^ a := by
      rw [← Real.rpow_one_add' (hφ_pos u).le (by linarith)]
      congr 1; ring
    have hpow2 : (1 - φ u) * (1 - φ u) ^ (b - 1) = (1 - φ u) ^ b := by
      rw [← Real.rpow_one_add' (sub_pos.mpr (hφ_lt u)).le (by linarith)]
      congr 1; ring
    calc 2 * φ u * (1 - φ u) * ((φ u) ^ (a - 1) * (1 - φ u) ^ (b - 1))
        = 2 * ((φ u * (φ u) ^ (a - 1)) * ((1 - φ u) * (1 - φ u) ^ (b - 1))) := by ring
      _ = 2 * ((φ u) ^ a * (1 - φ u) ^ b) := by rw [hpow1, hpow2]
      _ = 2 * ((Real.exp u / (Real.exp u + Real.exp (-u))) ^ a *
            (Real.exp (-u) / (Real.exp u + Real.exp (-u))) ^ b) := by rw [h1_sub_φ, hφ_eq]
      _ = 2 * ((Real.exp u) ^ a / (Real.exp u + Real.exp (-u)) ^ a *
            ((Real.exp (-u)) ^ b / (Real.exp u + Real.exp (-u)) ^ b)) := by
            rw [Real.div_rpow (Real.exp_pos _).le hden_pos.le,
              Real.div_rpow (Real.exp_pos _).le hden_pos.le]
      _ = 2 * (Real.exp ((a - b) * u) * (Real.exp u + Real.exp (-u)) ^ (-(a + b))) := by
            rw [← Real.exp_mul, ← Real.exp_mul]
            have hdiv : (Real.exp u + Real.exp (-u)) ^ (-(a + b)) =
                ((Real.exp u + Real.exp (-u)) ^ a * (Real.exp u + Real.exp (-u)) ^ b)⁻¹ := by
              rw [Real.rpow_neg hden_pos.le, Real.rpow_add hden_pos]
            rw [hdiv, show (a - b) * u = u * a + -u * b by ring, Real.exp_add]
            ring
  have hcomp_int : Integrable (fun u : ℝ =>
      Real.exp ((a - b) * u) * (Real.exp u + Real.exp (-u)) ^ (-(a + b))) := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun u _ => (hφ_deriv u).hasDerivWithinAt) hφ_inj g).mp (hφ_image.symm ▸ hg_beta_int)
    rw [integrableOn_univ] at h1
    have h2 : Integrable (fun u : ℝ =>
        2 * (Real.exp ((a - b) * u) * (Real.exp u + Real.exp (-u)) ^ (-(a + b)))) :=
      h1.congr (Filter.Eventually.of_forall hcomp_eq)
    simpa [inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using h2.const_mul (2 : ℝ)⁻¹
  have hint_eq : ∫ u : ℝ, Real.exp ((a - b) * u) * (Real.exp u + Real.exp (-u)) ^ (-(a + b)) =
      (1 / 2) * Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
    have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun u _ => (hφ_deriv u).hasDerivWithinAt) hφ_inj g
    rw [hφ_image, Measure.restrict_univ] at hcov
    have hrhs : ∫ u : ℝ, |φ' u| • g (φ u) =
        2 * ∫ u : ℝ, Real.exp ((a - b) * u) * (Real.exp u + Real.exp (-u)) ^ (-(a + b)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall hcomp_eq)
    rw [hrhs] at hcov
    have hbeta : ∫ w in Ioo (0 : ℝ) 1, g w = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
      have hgamma_c := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
        (by simpa using ha) (by simpa using hb)
      have hbeta_re : (Complex.betaIntegral a b).re = ∫ w in Ioo (0 : ℝ) 1, g w := by
        rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hc_eq : (fun w : ℝ => (w : ℂ) ^ ((a : ℂ) - 1) * (1 - (w : ℂ)) ^ ((b : ℂ) - 1)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            fun w : ℝ => ((g w : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
          have hw0 : 0 ≤ w := hw.1.le
          have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2.le
          have hc1 : (w : ℂ) ^ ((a : ℂ) - 1) = ((w ^ (a - 1) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hw0]
          have hc2 : (1 - (w : ℂ)) ^ ((b : ℂ) - 1) = (((1 - w) ^ (b - 1) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
              Complex.ofReal_cpow hw1]
          simp only [g, hc1, hc2, ← Complex.ofReal_mul]
        rw [integral_congr_ae hc_eq]
        have hcomp := (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hg_beta_int))
        simpa [Complex.reCLM_apply, Complex.ofRealCLM_apply] using hcomp.symm
      have hre := congrArg Complex.re hgamma_c
      rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hbeta_re] at hre
      have hGpos : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
      rw [eq_div_iff hGpos]
      linarith
    have hring : (1 / 2 : ℝ) * Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) =
        (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) / 2 := by ring
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hcomp_int
    (Filter.Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (by positivity) _)), hint_eq]

private lemma lintegral_comp_smul_fin {d : ℕ} {c : ℝ} (hc : 0 < c)
    (f : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ v : Fin d → ℝ, f (c • v) = ENNReal.ofReal ((c ^ d)⁻¹) * ∫⁻ v : Fin d → ℝ, f v := by
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := (Homeomorph.smul (Units.mk0 c hc.ne')).toMeasurableEquiv
  have h1 : ∫⁻ v : Fin d → ℝ, f (c • v) = ∫⁻ y : Fin d → ℝ, f y ∂Measure.map (fun v : Fin d → ℝ => c • v) volume :=
    (lintegral_map_equiv f e).symm
  rw [h1, Measure.map_addHaar_smul volume hc.ne', Module.finrank_fin_fun, lintegral_smul_measure,
    smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hc d))]

private lemma continuous_finCons (d : ℕ) :
    Continuous (fun q : ℝ × (Fin d → ℝ) => (Fin.cons q.1 q.2 : Fin (d + 1) → ℝ)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact continuous_fst
  | succ j =>
    simp only [Fin.cons_succ]
    exact (continuous_apply j).comp continuous_snd

private lemma measurable_finCons (d : ℕ) :
    Measurable (fun q : ℝ × (Fin d → ℝ) => (Fin.cons q.1 q.2 : Fin (d + 1) → ℝ)) :=
  (continuous_finCons d).measurable

private lemma leading_pos {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < leading n x y := by
  unfold leading
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm : 0 < (n : ℝ) * (x + y) + 1 := by positivity
  have hGa : 0 < Real.Gamma ((n : ℝ) * x + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGb : 0 < Real.Gamma ((n : ℝ) * y + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma moment_eq_leading_mul_gauss {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    moment n x y = leading n x y *
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ g : Fin n → ℝ, gaussIntegrand n ((n : ℝ) * (x + y) + 1)
          ((n : ℝ) * (x - y) / ((n : ℝ) * (x + y) + 1)) g) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ d =>
    set n : ℕ := d + 1
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set m : ℝ := (n : ℝ) * (x + y) + 1
    set a : ℝ := (n : ℝ) * x + 1 / 2
    set b : ℝ := (n : ℝ) * y + 1 / 2
    set p : ℝ := (n : ℝ) * (x - y) / m
    have hm1 : 1 ≤ m := by simp only [m]; nlinarith
    have hm_pos : 0 < m := by linarith
    have ha_pos : 0 < a := by simp only [a]; positivity
    have hb_pos : 0 < b := by simp only [b]; positivity
    have hab : a + b = m := by simp only [a, b, m]; ring
    have hab_sub : a - b = (n : ℝ) * (x - y) := by simp only [a, b]; ring
    have hp_le : |p| ≤ 1 := by
      simp only [p]
      rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos]
      rw [abs_mul, abs_of_pos hn']
      have hxy : |x - y| ≤ x + y := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    have hK_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ K (x - y) t := by
      intro t _
      unfold K
      exact div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (by norm_num)
    have hmom_lint :
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((n : ℝ) * (x + y)) * (K (x - y) t) ^ n) =
        ENNReal.ofReal (leading n x y * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
          ∫⁻ g : Fin n → ℝ, ENNReal.ofReal (gaussIntegrand n m p g) := by
      -- Step 1: Expand K^n as an n-fold lintegral over Fin n → ℝ
      have hstep1 :
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((n : ℝ) * (x + y)) * (K (x - y) t) ^ n) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) *
            ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s : Fin n → ℝ,
              ENNReal.ofReal (t ^ (m - 1) *
                Real.exp ((x - y) * (∑ i : Fin n, s i) - t * (∑ i : Fin n, Real.cosh (s i)))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _),
          ENNReal.ofReal_pow (hK_nonneg t ht), ofReal_K_eq_lintegral (x - y) ht,
          mul_pow, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← lintegral_pi_prod_eq_pow (f := fun s => ENNReal.ofReal (Real.exp ((x - y) * s - t * Real.cosh s)))
            (by fun_prop)]
        rw [show ((1 / 2 : ℝ) ^ n) = (2 : ℝ) ^ (-(n : ℝ)) by
          rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]]
        rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun s => ?_
        have hprod : ∏ i : Fin n, ENNReal.ofReal (Real.exp ((x - y) * s i - t * Real.cosh (s i))) =
            ENNReal.ofReal (Real.exp ((x - y) * (∑ i : Fin n, s i) - t * (∑ i : Fin n, Real.cosh (s i)))) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
          congr 2
          simp [Finset.sum_sub_distrib, Finset.mul_sum]
        rw [hprod, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _),
          show m - 1 = (n : ℝ) * (x + y) by simp [m]]
      -- Step 2: Tonelli swap t and s, then integrate t using Gamma
      have hmeas_ts : Measurable (fun q : ℝ × (Fin n → ℝ) =>
          ENNReal.ofReal (q.1 ^ (m - 1) *
            Real.exp ((x - y) * (∑ i : Fin n, q.2 i) - q.1 * (∑ i : Fin n, Real.cosh (q.2 i))))) := by
        fun_prop
      have hstep2 :
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s : Fin n → ℝ,
            ENNReal.ofReal (t ^ (m - 1) *
              Real.exp ((x - y) * (∑ i : Fin n, s i) - t * (∑ i : Fin n, Real.cosh (s i)))) =
          ENNReal.ofReal ((2 : ℝ) ^ m * Real.Gamma m) *
            ∫⁻ s : Fin n → ℝ, ENNReal.ofReal
              (Real.exp ((x - y) * (∑ i : Fin n, s i)) *
                ((∑ i : Fin n, Real.exp (s i)) + (∑ i : Fin n, Real.exp (-s i))) ^ (-m)) := by
        rw [lintegral_lintegral_swap hmeas_ts.aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        set A : ℝ := ∑ i : Fin n, Real.cosh (s i)
        have hA_pos : 0 < A := Finset.sum_pos (fun i _ => by linarith [Real.one_le_cosh (s i)])
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        have hinner :
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (m - 1) *
              Real.exp ((x - y) * (∑ i : Fin n, s i) - t * A)) =
            ENNReal.ofReal (Real.exp ((x - y) * (∑ i : Fin n, s i))) *
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (m - 1) * Real.exp (-A * t)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [show (x - y) * (∑ i : Fin n, s i) - t * A =
            (x - y) * (∑ i : Fin n, s i) + (-A * t) by ring, Real.exp_add]
          ring
        rw [hinner, lintegral_gamma_scale hm_pos hA_pos,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ m * Real.Gamma m)]
        congr 1
        have hA_eq : A = ((∑ i : Fin n, Real.exp (s i)) + (∑ i : Fin n, Real.exp (-s i))) / 2 := by
          simp only [A, Real.cosh_eq, ← Finset.sum_div, Finset.sum_add_distrib]
        have hsum_pos : 0 < (∑ i : Fin n, Real.exp (s i)) + (∑ i : Fin n, Real.exp (-s i)) :=
          add_pos (Finset.sum_pos (fun i _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
            (Finset.sum_pos (fun i _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
        rw [hA_eq, Real.div_rpow hsum_pos.le zero_le_two,
          Real.rpow_neg zero_le_two, div_inv_eq_mul]
        ring
      -- Step 3: Split s into (u, v), shift v by u, swap, integrate u using Beta
      have hstep3 :
          ∫⁻ s : Fin n → ℝ, ENNReal.ofReal
            (Real.exp ((x - y) * (∑ i : Fin n, s i)) *
              ((∑ i : Fin n, Real.exp (s i)) + (∑ i : Fin n, Real.exp (-s i))) ^ (-m)) =
          ENNReal.ofReal (((1 / 2) * Real.Gamma a * Real.Gamma b / Real.Gamma m) * (n : ℝ) ^ (-m)) *
            ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (Real.exp (-m * Fp p (centered (Fin.cons 0 v)))) := by
        let G : (Fin n → ℝ) → ℝ≥0∞ := fun s =>
          ENNReal.ofReal (Real.exp ((x - y) * (∑ i : Fin n, s i)) *
            ((∑ i : Fin n, Real.exp (s i)) + (∑ i : Fin n, Real.exp (-s i))) ^ (-m))
        change ∫⁻ s : Fin n → ℝ, G s = _
        have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin n => ℝ) 0).symm
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
        have hG_meas : Measurable (fun q : ℝ × (Fin d → ℝ) => G (Fin.cons q.1 q.2)) := by
          have hcons : Measurable (fun q : ℝ × (Fin d → ℝ) => (Fin.cons q.1 q.2 : Fin n → ℝ)) :=
            measurable_finCons d
          have hG : Measurable G := by unfold G; fun_prop
          exact hG.comp hcons
        have hcomp_cons : (fun q : ℝ × (Fin d → ℝ) =>
            G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℝ) 0).symm q)) =
            fun q => G (Fin.cons q.1 q.2) := by
          ext ⟨u, v⟩
          congr 1
          ext i
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hcomp_cons, Measure.volume_eq_prod, lintegral_prod _ hG_meas.aemeasurable]
        have hshift_v : ∀ u : ℝ,
            ∫⁻ s' : Fin d → ℝ, G (Fin.cons u s') =
            ∫⁻ v : Fin d → ℝ, G (fun j => u + (Fin.cons (0 : ℝ) v : Fin n → ℝ) j) := by
          intro u
          rw [← lintegral_add_right_eq_self (fun v : Fin d → ℝ => G (Fin.cons u v)) (fun _ => u)]
          refine lintegral_congr fun v => ?_
          congr 1
          ext j
          refine Fin.cases ?_ (fun i => ?_) j <;> simp [add_comm]
        simp_rw [hshift_v]
        have hmeas_uv : Measurable (fun q : ℝ × (Fin d → ℝ) => G (fun j => q.1 + (Fin.cons (0 : ℝ) q.2 : Fin n → ℝ) j)) := by
          have hmap : Measurable (fun q : ℝ × (Fin d → ℝ) => fun j : Fin n => q.1 + (Fin.cons (0 : ℝ) q.2 : Fin n → ℝ) j) :=
            measurable_pi_lambda _ fun j =>
              measurable_fst.add ((measurable_pi_apply j).comp
                ((measurable_finCons d).comp (measurable_const.prodMk measurable_snd)))
          have hG : Measurable G := by unfold G; fun_prop
          exact hG.comp hmap
        rw [lintegral_lintegral_swap hmeas_uv.aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun v => ?_
        set v0 : Fin n → ℝ := Fin.cons 0 v
        set z : Fin n → ℝ := centered v0
        have hz_sum : ∑ j : Fin n, z j = 0 := sum_centered hn v0
        set P : ℝ := ∑ j : Fin n, Real.exp (z j)
        set Q : ℝ := ∑ j : Fin n, Real.exp (-z j)
        have hP_pos : 0 < P := Finset.sum_pos (fun j _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        have hQ_pos : 0 < Q := Finset.sum_pos (fun j _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        -- Shift u by -mean v0 + (1/2) * log (Q / P)
        set cshift : ℝ := -mean v0 + (1 / 2) * Real.log (Q / P)
        rw [← lintegral_add_right_eq_self (fun u : ℝ => G (fun j => u + v0 j)) cshift]
        have hG_simp : ∀ u : ℝ, G (fun j => (u + cshift) + v0 j) =
            ENNReal.ofReal ((n : ℝ) ^ (-m) * Real.exp (-m * Fp p z)) *
              ENNReal.ofReal (Real.exp ((a - b) * u) * (Real.exp u + Real.exp (-u)) ^ (-(a + b))) := by
          intro u
          simp only [G]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) ^ (-m) * Real.exp (-m * Fp p z))]
          congr 1
          have hcoord : ∀ j : Fin n, (u + cshift) + v0 j = u + (1 / 2) * Real.log (Q / P) + z j := by
            intro j; simp only [cshift, z, centered]; ring
          have hsum_coord : ∑ j : Fin n, ((u + cshift) + v0 j) =
              (n : ℝ) * (u + (1 / 2) * Real.log (Q / P)) := by
            simp_rw [hcoord, Finset.sum_add_distrib, hz_sum, add_zero, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          have hsum_exp : ∑ j : Fin n, Real.exp ((u + cshift) + v0 j) =
              Real.exp u * Real.sqrt (P * Q) := by
            have h1 : ∀ j : Fin n, Real.exp ((u + cshift) + v0 j) =
                Real.exp u * Real.exp ((1 / 2) * Real.log (Q / P)) * Real.exp (z j) := by
              intro j; rw [hcoord j, Real.exp_add, Real.exp_add]
            simp_rw [h1, ← Finset.mul_sum]
            change Real.exp u * Real.exp ((1 / 2) * Real.log (Q / P)) * P = Real.exp u * Real.sqrt (P * Q)
            have hlog : Real.exp ((1 / 2) * Real.log (Q / P)) = Real.sqrt (Q / P) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hQ_pos hP_pos), Real.sqrt_eq_rpow]
            rw [hlog, Real.sqrt_div hQ_pos.le, mul_assoc, div_mul_eq_mul_div,
              Real.sqrt_mul hP_pos.le]
            have hneP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
            field_simp [hneP]
            rw [Real.sq_sqrt hP_pos.le]
          have hsum_neg_exp : ∑ j : Fin n, Real.exp (-((u + cshift) + v0 j)) =
              Real.exp (-u) * Real.sqrt (P * Q) := by
            have h1 : ∀ j : Fin n, Real.exp (-((u + cshift) + v0 j)) =
                Real.exp (-u) * Real.exp (-(1 / 2) * Real.log (Q / P)) * Real.exp (-z j) := by
              intro j; rw [hcoord j]; rw [show -(u + 1 / 2 * Real.log (Q / P) + z j) =
                -u + -(1 / 2) * Real.log (Q / P) + -z j by ring, Real.exp_add, Real.exp_add]
            simp_rw [h1, ← Finset.mul_sum]
            change Real.exp (-u) * Real.exp (-(1 / 2) * Real.log (Q / P)) * Q =
              Real.exp (-u) * Real.sqrt (P * Q)
            have hlog : Real.exp (-(1 / 2) * Real.log (Q / P)) = (Real.sqrt (Q / P))⁻¹ := by
              rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_mul,
                Real.exp_log (div_pos hQ_pos hP_pos), Real.sqrt_eq_rpow]
            rw [hlog, Real.sqrt_div hQ_pos.le, inv_div, Real.sqrt_mul hP_pos.le]
            have hneQ : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
            field_simp [hneQ]
            rw [Real.sq_sqrt hQ_pos.le]
          have hPQ_fac : Real.exp ((a - b) * ((1 / 2) * Real.log (Q / P))) *
              (Real.sqrt (P * Q)) ^ (-m) = P ^ (-a) * Q ^ (-b) := by
            rw [show (a - b) * ((1 / 2) * Real.log (Q / P)) = Real.log (Q / P) * ((a - b) / 2) by ring,
              Real.exp_mul, Real.exp_log (div_pos hQ_pos hP_pos),
              Real.div_rpow hQ_pos.le hP_pos.le, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (mul_pos hP_pos hQ_pos).le, Real.mul_rpow hP_pos.le hQ_pos.le]
            rw [div_eq_mul_inv, ← Real.rpow_neg hP_pos.le]
            calc Q ^ ((a - b) / 2) * P ^ (-((a - b) / 2)) * (P ^ (1 / 2 * -m) * Q ^ (1 / 2 * -m))
                = (P ^ (-((a - b) / 2)) * P ^ (1 / 2 * -m)) * (Q ^ ((a - b) / 2) * Q ^ (1 / 2 * -m)) := by ring
              _ = P ^ (-((a - b) / 2) + 1 / 2 * -m) * Q ^ ((a - b) / 2 + 1 / 2 * -m) := by
                  rw [← Real.rpow_add hP_pos, ← Real.rpow_add hQ_pos]
              _ = P ^ (-a) * Q ^ (-b) := by
                  congr 2 <;> linarith [hab]
          have hFp_eq : (n : ℝ) ^ (-m) * Real.exp (-m * Fp p z) = P ^ (-a) * Q ^ (-b) := by
            have ha_p : m * ((1 + p) / 2) = a := by
              simp only [p]; field_simp [hm_pos.ne']; linarith [hab, hab_sub]
            have hb_p : m * ((1 - p) / 2) = b := by
              simp only [p]; field_simp [hm_pos.ne']; linarith [hab, hab_sub]
            have h1 : -m * Fp p z = (-a) * Real.log (P / (n : ℝ)) + (-b) * Real.log (Q / (n : ℝ)) := by
              calc -m * Fp p z
                  = -(m * ((1 + p) / 2)) * Real.log (P / (n : ℝ)) +
                    -(m * ((1 - p) / 2)) * Real.log (Q / (n : ℝ)) := by
                      simp only [Fp, logAvgExp, P, Q]; ring
                _ = (-a) * Real.log (P / (n : ℝ)) + (-b) * Real.log (Q / (n : ℝ)) := by
                      rw [ha_p, hb_p]
            rw [h1, Real.exp_add, mul_comm (-a), Real.exp_mul, Real.exp_log (div_pos hP_pos hn'),
              mul_comm (-b), Real.exp_mul, Real.exp_log (div_pos hQ_pos hn'),
              Real.div_rpow hP_pos.le hn'.le, Real.div_rpow hQ_pos.le hn'.le]
            rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hn'.le, ← Real.rpow_neg hn'.le]
            have hnn : (n : ℝ) ^ (-m) * ((n : ℝ) ^ (-(-a)) * (n : ℝ) ^ (-(-b))) = 1 := by
              rw [neg_neg, neg_neg, ← Real.rpow_add hn', ← Real.rpow_add hn', hab,
                neg_add_cancel, Real.rpow_zero]
            calc (n : ℝ) ^ (-m) * (P ^ (-a) * (n : ℝ) ^ (-(-a)) * (Q ^ (-b) * (n : ℝ) ^ (-(-b))))
                = ((n : ℝ) ^ (-m) * ((n : ℝ) ^ (-(-a)) * (n : ℝ) ^ (-(-b)))) * (P ^ (-a) * Q ^ (-b)) := by ring
              _ = P ^ (-a) * Q ^ (-b) := by rw [hnn, one_mul]
          rw [hsum_coord, hsum_exp, hsum_neg_exp, ← add_mul,
            Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), hab,
            show (x - y) * ((n : ℝ) * (u + 1 / 2 * Real.log (Q / P))) =
              (a - b) * u + (a - b) * (1 / 2 * Real.log (Q / P)) by linarith [hab_sub],
            Real.exp_add, hFp_eq, ← hPQ_fac]
          ring
        simp_rw [hG_simp]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_beta_exp ha_pos hb_pos, hab,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) ^ (-m) * Real.exp (-m * Fp p z)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((1 / 2) * Real.Gamma a * Real.Gamma b / Real.Gamma m) * (n : ℝ) ^ (-m))]
        congr 1; ring
      -- Step 4: Scale v by √(n / m) and lift to Fin n → ℝ by multiplying with 1D Gaussian in mean
      have hstep4 :
          ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (Real.exp (-m * Fp p (centered (Fin.cons 0 v)))) =
          ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2) * (2 * Real.pi / m) ^ (((n : ℝ) - 1) / 2) *
              (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
            ∫⁻ g : Fin n → ℝ, ENNReal.ofReal (gaussIntegrand n m p g) := by
        set c : ℝ := Real.sqrt ((n : ℝ) / m)
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hn' hm_pos)
        -- Rescale v = c • y
        have hrescale :
            ∫⁻ v : Fin d → ℝ, ENNReal.ofReal (Real.exp (-m * Fp p (centered (Fin.cons 0 v)))) =
            ENNReal.ofReal (c ^ d) *
              ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (Real.exp (-m * Fp p (fun j => c * centered (Fin.cons 0 y) j))) := by
          have h1 := lintegral_comp_smul_fin hc_pos
            (fun v : Fin d → ℝ => ENNReal.ofReal (Real.exp (-m * Fp p (centered (Fin.cons 0 v)))))
          have h2 : ENNReal.ofReal (c ^ d) * ENNReal.ofReal ((c ^ d)⁻¹) = 1 := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hc_pos.le d), mul_inv_cancel₀ (pow_pos hc_pos d).ne',
              ENNReal.ofReal_one]
          have h3 : ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (Real.exp (-m * Fp p (centered (Fin.cons 0 (c • y))))) =
              ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (Real.exp (-m * Fp p (fun j => c * centered (Fin.cons 0 y) j))) := by
            refine lintegral_congr fun y => ?_
            have hcons : Fin.cons (0 : ℝ) (c • y) = c • Fin.cons (0 : ℝ) y := by
              ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
            have hcent : centered (c • (Fin.cons (0 : ℝ) y : Fin n → ℝ)) =
                fun j => c * centered (Fin.cons (0 : ℝ) y) j :=
              funext (centered_smul c (Fin.cons 0 y))
            rw [hcons, hcent]
          rw [← h3, h1, ← mul_assoc, h2, one_mul]
        -- 1D Gaussian integral: ∫⁻ w0, exp (-(n/2) * w0^2) = √(2π / n)
        have hgauss1 :
            ∫⁻ w0 : ℝ, ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * w0 ^ 2)) =
            ENNReal.ofReal (Real.sqrt (2 * Real.pi / (n : ℝ))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by positivity : 0 < (n : ℝ) / 2))
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
          congr 1
          rw [integral_gaussian ((n : ℝ) / 2)]
          congr 1; ring
        have hgauss1_inv :
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi / (n : ℝ)))⁻¹) *
              ∫⁻ w0 : ℝ, ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * w0 ^ 2)) = 1 := by
          rw [hgauss1, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', ENNReal.ofReal_one]
        -- Combine 1D Gaussian with y-integral via shifts
        have hlift :
            (∫⁻ w0 : ℝ, ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * w0 ^ 2))) *
              (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (Real.exp (-m * Fp p (fun j => c * centered (Fin.cons 0 y) j)))) =
            ∫⁻ g : Fin n → ℝ, ENNReal.ofReal (gaussIntegrand n m p g) := by
          rw [mul_comm, ← lintegral_mul_const' _ _ (by rw [hgauss1]; exact ENNReal.ofReal_ne_top)]
          have hstepA : ∀ y : Fin d → ℝ,
              ENNReal.ofReal (Real.exp (-m * Fp p (fun j => c * centered (Fin.cons 0 y) j))) *
                (∫⁻ w0 : ℝ, ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * w0 ^ 2))) =
              ∫⁻ u0 : ℝ, ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * (u0 + mean (Fin.cons (0 : ℝ) y)) ^ 2 -
                m * Fp p (fun j => c * centered (Fin.cons 0 y) j))) := by
            intro y
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_add_right_eq_self (fun w0 : ℝ =>
                ENNReal.ofReal (Real.exp (-m * Fp p (fun j => c * centered (Fin.cons 0 y) j))) *
                ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * w0 ^ 2))) (mean (Fin.cons (0 : ℝ) y))]
            refine lintegral_congr fun u0 => ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
          simp_rw [hstepA]
          have hmeas_yu : Measurable (fun q : (Fin d → ℝ) × ℝ =>
              ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * (q.2 + mean (Fin.cons (0 : ℝ) q.1)) ^ 2 -
                m * Fp p (fun j => c * centered (Fin.cons 0 q.1) j)))) := by
            have hcont_c : Continuous (fun q : (Fin d → ℝ) × ℝ =>
                Real.exp (-((n : ℝ) / 2) * (q.2 + mean (Fin.cons (0 : ℝ) q.1)) ^ 2 -
                  m * Fp p (fun j => c * centered (Fin.cons 0 q.1) j))) := by
              have hcons : Continuous (fun q : (Fin d → ℝ) × ℝ => (Fin.cons (0 : ℝ) q.1 : Fin n → ℝ)) :=
                (continuous_finCons d).comp (continuous_const.prodMk continuous_fst)
              have hmean : Continuous (fun q : (Fin d → ℝ) × ℝ => mean (Fin.cons (0 : ℝ) q.1)) :=
                ((continuous_finsetSum _ fun j _ => continuous_apply j).div_const _).comp hcons
              have hcent : Continuous (fun q : (Fin d → ℝ) × ℝ => fun j : Fin n => c * centered (Fin.cons 0 q.1) j) :=
                continuous_pi fun j => continuous_const.mul (((continuous_apply j).comp hcons).sub hmean)
              have hnegcent : Continuous (fun q : (Fin d → ℝ) × ℝ => fun j : Fin n => -(c * centered (Fin.cons 0 q.1) j)) :=
                continuous_pi fun j => (continuous_const.mul (((continuous_apply j).comp hcons).sub hmean)).neg
              unfold Fp
              exact Real.continuous_exp.comp ((continuous_const.mul ((continuous_snd.add hmean).pow 2)).sub
                (continuous_const.mul ((continuous_const.mul ((continuous_logAvgExp hn).comp hcent)).add
                  (continuous_const.mul ((continuous_logAvgExp hn).comp hnegcent)))))
            exact ENNReal.measurable_ofReal.comp hcont_c.measurable
          rw [lintegral_lintegral_swap hmeas_yu.aemeasurable]
          have hstepB : ∀ u0 : ℝ,
              ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * (u0 + mean (Fin.cons (0 : ℝ) y)) ^ 2 -
                m * Fp p (fun j => c * centered (Fin.cons 0 y) j))) =
              ∫⁻ g' : Fin d → ℝ, ENNReal.ofReal (gaussIntegrand n m p (Fin.cons u0 g')) := by
            intro u0
            rw [← lintegral_add_right_eq_self (fun y : Fin d → ℝ =>
              ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * (u0 + mean (Fin.cons (0 : ℝ) y)) ^ 2 -
                m * Fp p (fun j => c * centered (Fin.cons 0 y) j)))) (fun _ => -u0)]
            refine lintegral_congr fun g' => ?_
            have hcons_eq : (Fin.cons (0 : ℝ) (g' + fun _ => -u0) : Fin n → ℝ) =
                fun j : Fin n => (Fin.cons u0 g' : Fin n → ℝ) j + (-u0) := by
              ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
            have hmean_eq : u0 + mean (Fin.cons (0 : ℝ) (g' + fun _ => -u0)) =
                mean (Fin.cons u0 g') := by
              rw [hcons_eq, mean_add_const hn]; ring
            have hcent_eq : ∀ j : Fin n, centered (Fin.cons (0 : ℝ) (g' + fun _ => -u0)) j =
                centered (Fin.cons u0 g') j := by
              intro j; rw [hcons_eq]; exact centered_add_const hn _ _ j
            simp only [gaussIntegrand, hmean_eq, hcent_eq, c]
            rfl
          simp_rw [hstepB]
          have hmeas_g : Measurable (fun q : ℝ × (Fin d → ℝ) =>
              ENNReal.ofReal (gaussIntegrand n m p (Fin.cons q.1 q.2))) :=
            ENNReal.measurable_ofReal.comp
              ((continuous_gaussIntegrand hn m p).measurable.comp (measurable_finCons d))
          rw [← lintegral_prod _ hmeas_g.aemeasurable, ← Measure.volume_eq_prod]
          have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin n => ℝ) 0).symm
          have hcomp : (fun q : ℝ × (Fin d → ℝ) => ENNReal.ofReal (gaussIntegrand n m p (Fin.cons q.1 q.2))) =
              fun q => ENNReal.ofReal (gaussIntegrand n m p
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℝ) 0).symm q)) := by
            ext ⟨u, v⟩; congr 2; ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [hcomp]
          exact hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
            (fun g => ENNReal.ofReal (gaussIntegrand n m p g))
        rw [hrescale, ← one_mul (∫⁻ y : Fin d → ℝ, _), ← hgauss1_inv, mul_assoc, hlift,
          ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc_pos.le d)]
        congr 2
        -- Check the scalar constant: c^d * (√(2π / n))⁻¹ = n^(n/2) * (2π/m)^((n-1)/2) * (2π)^(-n/2)
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        have hcd : c ^ d = (n : ℝ) ^ ((d : ℝ) / 2) * m ^ (-((d : ℝ) / 2)) := by
          calc c ^ d = ((n : ℝ) / m) ^ ((1 / 2 : ℝ) * (d : ℝ)) := by
                rw [show c = ((n : ℝ) / m) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
                  ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hn' hm_pos).le]
            _ = ((n : ℝ) / m) ^ ((d : ℝ) / 2) := by congr 1; ring
            _ = (n : ℝ) ^ ((d : ℝ) / 2) / m ^ ((d : ℝ) / 2) := Real.div_rpow hn'.le hm_pos.le _
            _ = (n : ℝ) ^ ((d : ℝ) / 2) * m ^ (-((d : ℝ) / 2)) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
        have hinv : (Real.sqrt (2 * Real.pi / (n : ℝ)))⁻¹ =
            (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, Real.div_rpow h2pi_pos.le hn'.le, inv_div,
            div_eq_mul_inv, ← Real.rpow_neg h2pi_pos.le, mul_comm]
          congr 2; ring
        have hd_eq : (n : ℝ) - 1 = (d : ℝ) := by simp [n]
        have hn_eq : (n : ℝ) = (d : ℝ) + 1 := by simp [n]
        rw [hcd, hinv, hd_eq, Real.div_rpow h2pi_pos.le hm_pos.le]
        have hn_comb : (n : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_add hn']; congr 1; linarith
        have hpi_comb : (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) =
            (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_add h2pi_pos]; congr 1; linarith
        have hm_comb : m ^ (-((d : ℝ) / 2)) = (m ^ ((d : ℝ) / 2))⁻¹ := Real.rpow_neg hm_pos.le _
        calc (n : ℝ) ^ ((d : ℝ) / 2) * m ^ (-((d : ℝ) / 2)) *
              ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2))
            = ((n : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) *
              m ^ (-((d : ℝ) / 2)) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by ring
          _ = (n : ℝ) ^ ((n : ℝ) / 2) * (m ^ ((d : ℝ) / 2))⁻¹ *
              ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) := by
              rw [hn_comb, hm_comb, hpi_comb]
          _ = (n : ℝ) ^ ((n : ℝ) / 2) * ((2 * Real.pi) ^ ((d : ℝ) / 2) / m ^ ((d : ℝ) / 2)) *
              (2 * Real.pi) ^ (-(n : ℝ) / 2) := by rw [div_eq_mul_inv]; ring
      -- Chain steps 1..4
      rw [hstep1, hstep2, hstep3, hstep4]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold leading
      have hGm_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
      have h2pow : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ m * (1 / 2) = (2 : ℝ) ^ ((n : ℝ) * (x + y - 1)) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1; simp only [m]; ring
      calc (2 : ℝ) ^ (-(n : ℝ)) * ((2 : ℝ) ^ m * Real.Gamma m) *
            (1 / 2 * Real.Gamma a * Real.Gamma b / Real.Gamma m * (n : ℝ) ^ (-m)) *
            ((n : ℝ) ^ ((n : ℝ) / 2) * (2 * Real.pi / m) ^ (((n : ℝ) - 1) / 2) *
              (2 * Real.pi) ^ (-(n : ℝ) / 2))
          = ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ m * (1 / 2)) *
            (Real.Gamma m / Real.Gamma m) * Real.Gamma a * Real.Gamma b *
            (n : ℝ) ^ (-m) * (n : ℝ) ^ ((n : ℝ) / 2) * (2 * Real.pi / m) ^ (((n : ℝ) - 1) / 2) *
            (2 * Real.pi) ^ (-(n : ℝ) / 2) := by ring
        _ = (2 : ℝ) ^ ((n : ℝ) * (x + y - 1)) * Real.Gamma a * Real.Gamma b *
            (n : ℝ) ^ (-m) * (n : ℝ) ^ ((n : ℝ) / 2) * (2 * Real.pi / m) ^ (((n : ℝ) - 1) / 2) *
            (2 * Real.pi) ^ (-(n : ℝ) / 2) := by rw [h2pow, div_self hGm_ne, mul_one]
    -- Convert lintegral equality to Bochner integral equality
    have hg_int := integrable_gaussIntegrand hn hm1 hp_le
    have hg_nonneg : ∀ᵐ g : Fin n → ℝ, 0 ≤ gaussIntegrand n m p g :=
      Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg (leading_pos hn hx hy).le (by positivity))] at hmom_lint
    have hmom_ae_nonneg : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ t ^ ((n : ℝ) * (x + y)) * (K (x - y) t) ^ n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (pow_nonneg (hK_nonneg t ht) n)
    have hK_aem : AEStronglyMeasurable (fun t : ℝ => K (x - y) t) (volume.restrict (Ioi (0 : ℝ))) := by
      unfold K
      have hmeas : StronglyMeasurable (fun q : ℝ × ℝ => Real.exp ((x - y) * q.2 - q.1 * Real.cosh q.2)) :=
        (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).sub
          (continuous_fst.mul (Real.continuous_cosh.comp continuous_snd)))).stronglyMeasurable
      have h1 : StronglyMeasurable (fun t : ℝ => ∫ s : ℝ, Real.exp ((x - y) * s - t * Real.cosh s)) :=
        hmeas.integral_prod_right'
      have h2 : (fun t : ℝ => (∫ s : ℝ, Real.exp ((x - y) * s - t * Real.cosh s)) / 2) =
          fun t : ℝ => (∫ s : ℝ, Real.exp ((x - y) * s - t * Real.cosh s)) * (2 : ℝ)⁻¹ := by
        ext t; exact div_eq_mul_inv _ _
      rw [h2]
      exact h1.aestronglyMeasurable.mul_const _
    have hmom_aem : AEStronglyMeasurable
        (fun t : ℝ => t ^ ((n : ℝ) * (x + y)) * (K (x - y) t) ^ n) (volume.restrict (Ioi (0 : ℝ))) :=
      (ContinuousOn.aestronglyMeasurable (fun t ht => (continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))).continuousWithinAt)
        measurableSet_Ioi).mul (hK_aem.pow n)
    have hgi_nonneg : 0 ≤ ∫ g : Fin n → ℝ, gaussIntegrand n m p g :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    unfold moment
    rw [integral_eq_lintegral_of_nonneg_ae hmom_ae_nonneg hmom_aem, hmom_lint,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (leading_pos hn hx hy).le (by positivity)) hgi_nonneg)]
    ring

/-! ### Part 2: Exact Gaussian Polynomial Expectations -/

private noncomputable def stdGauss1 (x : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2 / 2))

private noncomputable def stdGauss (n : ℕ) (g : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, stdGauss1 (g j)

private noncomputable def gaussE (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ g : Fin n → ℝ, f g * stdGauss n g

private noncomputable def Psum {n : ℕ} (k : ℕ) (g : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (g j) ^ k

private lemma stdGauss1_pos (x : ℝ) : 0 < stdGauss1 x := by
  unfold stdGauss1; positivity

private lemma stdGauss_pos (n : ℕ) (g : Fin n → ℝ) : 0 < stdGauss n g :=
  Finset.prod_pos fun j _ => stdGauss1_pos (g j)

private lemma integrable_add' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private lemma integrable_sub' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

private lemma integrable_const_mul' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (c : ℝ) (hf : Integrable f μ) :
    Integrable (fun x => c * f x) μ := hf.const_mul c

private lemma stdGauss_eq (n : ℕ) (g : Fin n → ℝ) :
    stdGauss n g = (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-((∑ j : Fin n, (g j) ^ 2) / 2)) := by
  unfold stdGauss stdGauss1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  congr 1
  · congr 1; ring
  · congr 1; rw [Finset.sum_neg_distrib, ← Finset.sum_div]

private lemma abs_pow_mul_exp_neg_le (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ k * Real.exp (-b * x ^ 2) ≤ C * Real.exp (-(b / 2) * x ^ 2) := by
  set C : ℝ := 1 + ((2 / b) ^ k * (k.factorial : ℝ))
  refine ⟨C, by positivity, fun x => ?_⟩
  have h1 : |x| ^ k ≤ 1 + |x| ^ (2 * k) := by
    by_cases hx : |x| ≤ 1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      linarith [pow_nonneg (abs_nonneg x) (2 * k)]
    · push Not at hx
      have : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx.le (by omega)
      linarith
  have h2 : ((b / 2) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((b / 2) * x ^ 2) :=
    Real.pow_div_factorial_le_exp ((b / 2) * x ^ 2) (by positivity) k
  have h3 : |x| ^ (2 * k) ≤ ((2 / b) ^ k * (k.factorial : ℝ)) * Real.exp ((b / 2) * x ^ 2) := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpow : ((b / 2) * x ^ 2) ^ k = (b / 2) ^ k * |x| ^ (2 * k) := by
      rw [mul_pow, ← sq_abs x, ← pow_mul]
    rw [hpow, div_le_iff₀ hfac] at h2
    have hinv : (2 / b) ^ k * (b / 2) ^ k = 1 := by
      rw [← mul_pow]; field_simp [hb.ne']; norm_num
    calc |x| ^ (2 * k) = ((2 / b) ^ k * (b / 2) ^ k) * |x| ^ (2 * k) := by rw [hinv, one_mul]
      _ = (2 / b) ^ k * ((b / 2) ^ k * |x| ^ (2 * k)) := by ring
      _ ≤ (2 / b) ^ k * (Real.exp ((b / 2) * x ^ 2) * (k.factorial : ℝ)) := by gcongr
      _ = ((2 / b) ^ k * (k.factorial : ℝ)) * Real.exp ((b / 2) * x ^ 2) := by ring
  have h4 : |x| ^ k ≤ C * Real.exp ((b / 2) * x ^ 2) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp ((b / 2) * x ^ 2) := Real.one_le_exp (by positivity)
    simp only [C]; nlinarith
  calc |x| ^ k * Real.exp (-b * x ^ 2)
      ≤ (C * Real.exp ((b / 2) * x ^ 2)) * Real.exp (-b * x ^ 2) := by gcongr
    _ = C * Real.exp (-(b / 2) * x ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) := by
  obtain ⟨C, _, hC⟩ := abs_pow_mul_exp_neg_le k hb
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul C) ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      exact hC x

private lemma integrable_pow_mul_stdGauss1 (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * stdGauss1 x) := by
  have heq : (fun x : ℝ => x ^ k * stdGauss1 x) =
      fun x : ℝ => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; unfold stdGauss1; ring_nf
  rw [heq]
  exact (integrable_pow_mul_exp_neg_mul_sq k (by norm_num)).const_mul _

private lemma integral_stdGauss1 : ∫ x : ℝ, stdGauss1 x = 1 := by
  unfold stdGauss1
  rw [integral_const_mul]
  have h1 : (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) = fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; congr 1; ring
  rw [h1, integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
  norm_num

private lemma integral_pow_odd_stdGauss1 (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * stdGauss1 x = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => x ^ (2 * k + 1) * stdGauss1 x)
  have hneg : (fun x : ℝ => (-x) ^ (2 * k + 1) * stdGauss1 (-x)) =
      fun x : ℝ => -(x ^ (2 * k + 1) * stdGauss1 x) := by
    ext x
    unfold stdGauss1
    rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq]
    ring
  rw [hneg, integral_neg] at h
  linarith

private lemma integral_pow_add_two_stdGauss1 (k : ℕ) :
    ∫ x : ℝ, x ^ (k + 2) * stdGauss1 x = ((k : ℝ) + 1) * ∫ x : ℝ, x ^ k * stdGauss1 x := by
  let f : ℝ → ℝ := fun x => x ^ (k + 1) * stdGauss1 x
  let f' : ℝ → ℝ := fun x => ((k : ℝ) + 1) * (x ^ k * stdGauss1 x) - x ^ (k + 2) * stdGauss1 x
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hpow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have hg : HasDerivAt stdGauss1 (-x * stdGauss1 x) x := by
      unfold stdGauss1
      have harg : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
        have hsq : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-((2 : ℕ) * x ^ (2 - 1) / 2)) x :=
          ((hasDerivAt_pow 2 x).div_const 2).neg
        have heq : -((2 : ℕ) * x ^ (2 - 1) / 2) = -x := by push_cast; ring
        rw [heq] at hsq
        exact hsq
      have hexp := harg.exp
      have hmul : HasDerivAt (fun t : ℝ => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(t ^ 2 / 2)))
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.exp (-(x ^ 2 / 2)) * -x)) x :=
        hexp.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2))
      have heq : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.exp (-(x ^ 2 / 2)) * -x) =
          -x * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2 / 2))) := by ring
      rw [heq] at hmul
      exact hmul
    have hprod : HasDerivAt f (((k + 1 : ℕ) : ℝ) * x ^ k * stdGauss1 x + x ^ (k + 1) * (-x * stdGauss1 x)) x :=
      hpow.mul hg
    have heq : ((k + 1 : ℕ) : ℝ) * x ^ k * stdGauss1 x + x ^ (k + 1) * (-x * stdGauss1 x) = f' x := by
      simp only [f', Nat.cast_add, Nat.cast_one]
      ring
    rw [heq] at hprod
    exact hprod
  have hf_int : Integrable f := integrable_pow_mul_stdGauss1 (k + 1)
  have hf'_int : Integrable f' :=
    ((integrable_pow_mul_stdGauss1 k).const_mul ((k : ℝ) + 1)).sub (integrable_pow_mul_stdGauss1 (k + 2))
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int hf_int
  have hsplit : ∫ x : ℝ, f' x = ((k : ℝ) + 1) * (∫ x : ℝ, x ^ k * stdGauss1 x) -
      ∫ x : ℝ, x ^ (k + 2) * stdGauss1 x := by
    simp only [f']
    rw [integral_sub ((integrable_pow_mul_stdGauss1 k).const_mul _) (integrable_pow_mul_stdGauss1 (k + 2)),
      integral_const_mul]
  linarith

private lemma integral_pow2_stdGauss1 : ∫ x : ℝ, x ^ 2 * stdGauss1 x = 1 := by
  simpa [integral_stdGauss1] using integral_pow_add_two_stdGauss1 0

private lemma integral_pow4_stdGauss1 : ∫ x : ℝ, x ^ 4 * stdGauss1 x = 3 := by
  have := integral_pow_add_two_stdGauss1 2
  rw [integral_pow2_stdGauss1] at this
  norm_num at this ⊢
  exact this

private lemma integral_pow6_stdGauss1 : ∫ x : ℝ, x ^ 6 * stdGauss1 x = 15 := by
  have := integral_pow_add_two_stdGauss1 4
  rw [integral_pow4_stdGauss1] at this
  norm_num at this ⊢
  exact this

private lemma integrable_sum_abs_pow_mul_exp_neg_sum_sq (n m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun g : Fin n → ℝ =>
      (∑ j : Fin n, |g j|) ^ m * Real.exp (-b * ∑ j : Fin n, (g j) ^ 2)) := by
  cases n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
    have hfin : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
      refine ⟨?_⟩
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ < ⊤
      rw [Measure.pi_univ]; simp
    exact integrable_const _
  | succ d =>
    set n := d + 1
    obtain ⟨C, hC0, hC⟩ := abs_pow_mul_exp_neg_le m hb
    have hdom : ∀ g : Fin n → ℝ,
        (∑ j : Fin n, |g j|) ^ m * Real.exp (-b * ∑ j : Fin n, (g j) ^ 2) ≤
          ((n : ℝ) ^ m * C) * ∑ i : Fin n, ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2) := by
      intro g
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨0⟩
      obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_sup' hne (fun j => |g j|)
      have hsum_le : ∑ j : Fin n, |g j| ≤ (n : ℝ) * |g im| := by
        calc ∑ j : Fin n, |g j| ≤ ∑ _j : Fin n, |g im| := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← him]; exact Finset.le_sup' (f := fun j => |g j|) (Finset.mem_univ j)
          _ = (n : ℝ) * |g im| := by simp [Finset.sum_const, nsmul_eq_mul]
      have hpow_le : (∑ j : Fin n, |g j|) ^ m ≤ (n : ℝ) ^ m * |g im| ^ m := by
        calc (∑ j : Fin n, |g j|) ^ m ≤ ((n : ℝ) * |g im|) ^ m :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_le m
          _ = (n : ℝ) ^ m * |g im| ^ m := mul_pow _ _ _
      have hexp_split : Real.exp (-b * ∑ j : Fin n, (g j) ^ 2) =
          Real.exp (-b * (g im) ^ 2) * ∏ j ∈ Finset.univ.erase im, Real.exp (-b * (g j) ^ 2) := by
        rw [← Real.exp_sum, ← Real.exp_add, Finset.mul_sum,
          ← Finset.add_sum_erase Finset.univ (fun j : Fin n => -b * (g j) ^ 2) (Finset.mem_univ im)]
      have hrest_le : ∏ j ∈ Finset.univ.erase im, Real.exp (-b * (g j) ^ 2) ≤
          ∏ j ∈ Finset.univ.erase im, Real.exp (-(b / 2) * (g j) ^ 2) := by
        refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_
        apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (g j)]
      have hterm : |g im| ^ m * Real.exp (-b * ∑ j : Fin n, (g j) ^ 2) ≤
          C * ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2) := by
        rw [hexp_split, ← mul_assoc]
        calc (|g im| ^ m * Real.exp (-b * (g im) ^ 2)) * ∏ j ∈ Finset.univ.erase im, Real.exp (-b * (g j) ^ 2)
            ≤ (C * Real.exp (-(b / 2) * (g im) ^ 2)) * ∏ j ∈ Finset.univ.erase im, Real.exp (-(b / 2) * (g j) ^ 2) := by
              exact mul_le_mul (hC (g im)) hrest_le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
                (mul_nonneg hC0 (Real.exp_pos _).le)
          _ = C * ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2) := by
              rw [mul_assoc,
                Finset.mul_prod_erase Finset.univ (fun j : Fin n => Real.exp (-(b / 2) * (g j) ^ 2)) (Finset.mem_univ im)]
      have hsingle : ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2) ≤
          ∑ _i : Fin n, ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2) :=
        Finset.single_le_sum (f := fun _ : Fin n => ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2))
          (fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ im)
      calc (∑ j : Fin n, |g j|) ^ m * Real.exp (-b * ∑ j : Fin n, (g j) ^ 2)
          ≤ ((n : ℝ) ^ m * |g im| ^ m) * Real.exp (-b * ∑ j : Fin n, (g j) ^ 2) := by gcongr
        _ = (n : ℝ) ^ m * (|g im| ^ m * Real.exp (-b * ∑ j : Fin n, (g j) ^ 2)) := by ring
        _ ≤ (n : ℝ) ^ m * (C * ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2)) := by gcongr
        _ = ((n : ℝ) ^ m * C) * ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2) := by ring
        _ ≤ ((n : ℝ) ^ m * C) * ∑ _i : Fin n, ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2) := by gcongr
    have hprod_int : Integrable (fun g : Fin n → ℝ =>
        ((n : ℝ) ^ m * C) * ∑ _i : Fin n, ∏ j : Fin n, Real.exp (-(b / 2) * (g j) ^ 2)) := by
      apply Integrable.const_mul
      exact integrable_finsetSum _ fun _ _ =>
        Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (by positivity : 0 < b / 2))
    refine Integrable.mono' hprod_int ?_ ?_
    · exact (((continuous_finsetSum _ fun j _ => continuous_abs.comp (continuous_apply j)).pow m).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2)))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun g => by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) m)
          (Real.exp_pos _).le)]
        exact hdom g

private lemma integrable_poly_stdGauss {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    {C : ℝ} {m : ℕ} (hbound : ∀ g : Fin n → ℝ, |f g| ≤ C * (1 + (∑ j : Fin n, |g j|) ^ m)) :
    Integrable (fun g : Fin n → ℝ => f g * stdGauss n g) := by
  have h1 := integrable_sum_abs_pow_mul_exp_neg_sum_sq n 0 (b := 1 / 2) (by norm_num)
  have h2 := integrable_sum_abs_pow_mul_exp_neg_sum_sq n m (b := 1 / 2) (by norm_num)
  have hdom_int : Integrable (fun g : Fin n → ℝ =>
      (|C| * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
        ((1 + (∑ j : Fin n, |g j|) ^ m) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2))) := by
    apply Integrable.const_mul
    have heq : (fun g : Fin n → ℝ =>
        (1 + (∑ j : Fin n, |g j|) ^ m) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) =
        fun g => ((∑ j : Fin n, |g j|) ^ 0 * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) +
          ((∑ j : Fin n, |g j|) ^ m * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) := by
      ext g; simp [add_mul]
    rw [heq]
    exact h1.add h2
  refine Integrable.mono' hdom_int ?_ ?_
  · exact (hf.mul (continuous_finsetProd _ fun j _ =>
      continuous_const.mul (Real.continuous_exp.comp (((continuous_apply j).pow 2).div_const 2).neg))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos n g), stdGauss_eq]
      have hexp_eq : Real.exp (-((∑ j : Fin n, (g j) ^ 2) / 2)) =
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2) := by congr 1; ring
      rw [hexp_eq]
      have hC_le : C ≤ |C| := le_abs_self C
      have hpos : 0 ≤ 1 + (∑ j : Fin n, |g j|) ^ m := by
        have : 0 ≤ (∑ j : Fin n, |g j|) ^ m := pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) m
        linarith
      calc |f g| * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2))
          ≤ (C * (1 + (∑ j : Fin n, |g j|) ^ m)) *
              ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) := by
            gcongr; exact hbound g
        _ ≤ (|C| * (1 + (∑ j : Fin n, |g j|) ^ m)) *
              ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) := by
            gcongr
        _ = (|C| * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
              ((1 + (∑ j : Fin n, |g j|) ^ m) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) := by ring

private lemma abs_Psum_le {n k : ℕ} (hk : 1 ≤ k) (g : Fin n → ℝ) :
    |Psum k g| ≤ (∑ j : Fin n, |g j|) ^ k := by
  set S := ∑ j : Fin n, |g j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |∑ j : Fin n, (g j) ^ k| ≤ ∑ j : Fin n, |(g j) ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |g j| ^ k := Finset.sum_congr rfl fun j _ => abs_pow _ _
    _ ≤ ∑ j : Fin n, |g j| * S ^ (k - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : |g j| ≤ S :=
          Finset.single_le_sum (f := fun i : Fin n => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        have hpow : |g j| ^ (k - 1) ≤ S ^ (k - 1) := pow_le_pow_left₀ (abs_nonneg _) hj (k - 1)
        have hsplit : |g j| ^ k = |g j| * |g j| ^ (k - 1) := by
          conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = S ^ k := by
        rw [← Finset.sum_mul]
        change S * S ^ (k - 1) = S ^ k
        conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]

private lemma integrable_succ_term (n e a b c d : ℕ) :
    Integrable (fun g : Fin (n + 1) → ℝ =>
      (g 0) ^ e * (Psum 1 (fun i : Fin n => g i.succ)) ^ a *
      (Psum 2 (fun i : Fin n => g i.succ)) ^ b *
      (Psum 3 (fun i : Fin n => g i.succ)) ^ c *
      (Psum 4 (fun i : Fin n => g i.succ)) ^ d * stdGauss (n + 1) g) := by
  have hcont : Continuous (fun g : Fin (n + 1) → ℝ =>
      (g 0) ^ e * (Psum 1 (fun i : Fin n => g i.succ)) ^ a *
      (Psum 2 (fun i : Fin n => g i.succ)) ^ b *
      (Psum 3 (fun i : Fin n => g i.succ)) ^ c *
      (Psum 4 (fun i : Fin n => g i.succ)) ^ d) := by
    have hP : ∀ k : ℕ, Continuous (fun g : Fin (n + 1) → ℝ => Psum k (fun i : Fin n => g i.succ)) :=
      fun k => continuous_finsetSum _ fun i _ => (continuous_apply i.succ).pow k
    exact (((((continuous_apply 0).pow e).mul ((hP 1).pow a)).mul ((hP 2).pow b)).mul ((hP 3).pow c)).mul ((hP 4).pow d)
  refine integrable_poly_stdGauss hcont (C := 1) (m := e + a + 2 * b + 3 * c + 4 * d) fun g => ?_
  set S := ∑ j : Fin (n + 1), |g j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : |g 0| ≤ S :=
    Finset.single_le_sum (f := fun j : Fin (n + 1) => |g j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (0 : Fin (n + 1)))
  have htail : ∑ i : Fin n, |g i.succ| ≤ S := by
    simp only [S, Fin.sum_univ_succ]
    linarith [abs_nonneg (g 0)]
  have hPk : ∀ k : ℕ, 1 ≤ k → |Psum k (fun i : Fin n => g i.succ)| ≤ S ^ k := fun k hk =>
    le_trans (abs_Psum_le hk _) (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) htail k)
  simp only [abs_mul, abs_pow, one_mul]
  have hprod : |g 0| ^ e * |Psum 1 (fun i : Fin n => g i.succ)| ^ a *
      |Psum 2 (fun i : Fin n => g i.succ)| ^ b * |Psum 3 (fun i : Fin n => g i.succ)| ^ c *
      |Psum 4 (fun i : Fin n => g i.succ)| ^ d ≤
      S ^ e * (S ^ 1) ^ a * (S ^ 2) ^ b * (S ^ 3) ^ c * (S ^ 4) ^ d := by
    gcongr
    · exact hPk 1 (by omega)
    · exact hPk 2 (by omega)
    · exact hPk 3 (by omega)
    · exact hPk 4 (by omega)
  have heq : S ^ e * (S ^ 1) ^ a * (S ^ 2) ^ b * (S ^ 3) ^ c * (S ^ 4) ^ d =
      S ^ (e + a + 2 * b + 3 * c + 4 * d) := by
    simp only [← pow_mul, ← pow_add]; congr 1; ring
  linarith

private lemma integrable_Psum_monomial (n a b c d : ℕ) :
    Integrable (fun g : Fin n → ℝ =>
      (Psum 1 g) ^ a * (Psum 2 g) ^ b * (Psum 3 g) ^ c * (Psum 4 g) ^ d * stdGauss n g) := by
  have hcont : Continuous (fun g : Fin n → ℝ =>
      (Psum 1 g) ^ a * (Psum 2 g) ^ b * (Psum 3 g) ^ c * (Psum 4 g) ^ d) := by
    have hP : ∀ k : ℕ, Continuous (fun g : Fin n → ℝ => Psum k g) :=
      fun k => continuous_finsetSum _ fun i _ => (continuous_apply i).pow k
    exact ((((hP 1).pow a).mul ((hP 2).pow b)).mul ((hP 3).pow c)).mul ((hP 4).pow d)
  refine integrable_poly_stdGauss hcont (C := 1) (m := a + 2 * b + 3 * c + 4 * d) fun g => ?_
  set S := ∑ j : Fin n, |g j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [abs_mul, abs_pow, one_mul]
  have hprod : |Psum 1 g| ^ a * |Psum 2 g| ^ b * |Psum 3 g| ^ c * |Psum 4 g| ^ d ≤
      (S ^ 1) ^ a * (S ^ 2) ^ b * (S ^ 3) ^ c * (S ^ 4) ^ d := by
    gcongr
    · exact abs_Psum_le (by omega) g
    · exact abs_Psum_le (by omega) g
    · exact abs_Psum_le (by omega) g
    · exact abs_Psum_le (by omega) g
  have heq : (S ^ 1) ^ a * (S ^ 2) ^ b * (S ^ 3) ^ c * (S ^ 4) ^ d =
      S ^ (a + 2 * b + 3 * c + 4 * d) := by
    simp only [← pow_mul, ← pow_add]; congr 1; ring
  linarith

private lemma gaussE_one (n : ℕ) : gaussE n (fun _ => 1) = 1 := by
  unfold gaussE stdGauss
  simp only [one_mul, integral_fintype_prod_volume_eq_pow, integral_stdGauss1, one_pow]

private lemma gaussE_odd (n : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : ∀ g, f (-g) = -f g) :
    gaussE n f = 0 := by
  unfold gaussE
  have h := (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).integral_comp
    (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding
    (fun g : Fin n → ℝ => f g * stdGauss n g)
  have hneg : (fun g : Fin n → ℝ => f (-g) * stdGauss n (-g)) =
      fun g => -(f g * stdGauss n g) := by
    ext g
    have hsg : stdGauss n (-g) = stdGauss n g := by
      unfold stdGauss stdGauss1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp
    rw [hf g, hsg]; ring
  rw [hneg, integral_neg] at h
  linarith

private lemma gaussE_succ_mul (n : ℕ) (f : ℝ → ℝ) (h : (Fin n → ℝ) → ℝ) :
    gaussE (n + 1) (fun g => f (g 0) * h (fun i => g i.succ)) =
      (∫ x : ℝ, f x * stdGauss1 x) * gaussE n h := by
  unfold gaussE
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  rw [← hmp.integral_comp']
  have hsimp : (fun q : ℝ × (Fin n → ℝ) =>
      (f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm q 0) *
        h (fun i => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm q i.succ)) *
        stdGauss (n + 1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm q)) =
      fun q => (f q.1 * stdGauss1 q.1) * (h q.2 * stdGauss n q.2) := by
    ext ⟨u, v⟩
    have hsg : stdGauss (n + 1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (u, v)) =
        stdGauss1 u * stdGauss n v := by
      unfold stdGauss
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hsg]
    have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (u, v) 0 = u := by
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hs : (fun i : Fin n => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (u, v) i.succ) = v := by
      ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [h0, hs]; ring
  rw [hsimp, Measure.volume_eq_prod,
    integral_prod_mul (f := fun x : ℝ => f x * stdGauss1 x) (g := fun v : Fin n → ℝ => h v * stdGauss n v)]

private lemma Psum_succ {n : ℕ} (k : ℕ) (g : Fin (n + 1) → ℝ) :
    Psum k g = (g 0) ^ k + Psum k (fun i : Fin n => g i.succ) := by
  unfold Psum; exact Fin.sum_univ_succ _

private lemma gaussE_succ_term (k e a b c d : ℕ) :
    ∫ g : Fin (k + 1) → ℝ,
      (g 0) ^ e * (Psum 1 (fun i : Fin k => g i.succ)) ^ a *
      (Psum 2 (fun i : Fin k => g i.succ)) ^ b *
      (Psum 3 (fun i : Fin k => g i.succ)) ^ c *
      (Psum 4 (fun i : Fin k => g i.succ)) ^ d * stdGauss (k + 1) g =
    (∫ x : ℝ, x ^ e * stdGauss1 x) *
      gaussE k (fun v => (Psum 1 v) ^ a * (Psum 2 v) ^ b * (Psum 3 v) ^ c * (Psum 4 v) ^ d) := by
  have heq : (fun g : Fin (k + 1) → ℝ =>
      (g 0) ^ e * (Psum 1 (fun i : Fin k => g i.succ)) ^ a *
      (Psum 2 (fun i : Fin k => g i.succ)) ^ b *
      (Psum 3 (fun i : Fin k => g i.succ)) ^ c *
      (Psum 4 (fun i : Fin k => g i.succ)) ^ d * stdGauss (k + 1) g) =
      fun g => ((g 0) ^ e * ((Psum 1 (fun i : Fin k => g i.succ)) ^ a *
        (Psum 2 (fun i : Fin k => g i.succ)) ^ b *
        (Psum 3 (fun i : Fin k => g i.succ)) ^ c *
        (Psum 4 (fun i : Fin k => g i.succ)) ^ d)) * stdGauss (k + 1) g := by
    ext g; ring
  rw [heq]
  exact gaussE_succ_mul k (fun x => x ^ e)
    (fun v => (Psum 1 v) ^ a * (Psum 2 v) ^ b * (Psum 3 v) ^ c * (Psum 4 v) ^ d)

private lemma gaussE_P1_sq (n : ℕ) : gaussE n (fun g => (Psum 1 g) ^ 2) = (n : ℝ) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 2 0 0 0 0
    have h2 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 1 1 0 0 0)
    have h3 := integrable_succ_term k 0 2 0 0 0
    have hexp : (fun g : Fin (k + 1) → ℝ => (Psum 1 g) ^ 2 * stdGauss (k + 1) g) =
        fun g => (((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          2 * ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ]; ring
    unfold gaussE
    rw [hexp, integral_add (integrable_add' h1 h2) h3, integral_add h1 h2, integral_const_mul,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
      show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0,
      gaussE_one, ih]
    push_cast; ring

private lemma gaussE_P2 (n : ℕ) : gaussE n (fun g => Psum 2 g) = (n : ℝ) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 2 0 0 0 0
    have h2 := integrable_succ_term k 0 0 1 0 0
    have hexp : (fun g : Fin (k + 1) → ℝ => Psum 2 g * stdGauss (k + 1) g) =
        fun g => ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ]; ring
    unfold gaussE
    rw [hexp, integral_add h1 h2, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
      gaussE_one, ih]
    push_cast; ring

private lemma gaussE_P4 (n : ℕ) : gaussE n (fun g => Psum 4 g) = 3 * (n : ℝ) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 4 0 0 0 0
    have h2 := integrable_succ_term k 0 0 0 0 1
    have hexp : (fun g : Fin (k + 1) → ℝ => Psum 4 g * stdGauss (k + 1) g) =
        fun g => ((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 1 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ]; ring
    unfold gaussE
    rw [hexp, integral_add h1 h2, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow4_stdGauss1,
      gaussE_one, ih]
    push_cast; ring

private lemma gaussE_P1_pow4 (n : ℕ) : gaussE n (fun g => (Psum 1 g) ^ 4) = 3 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 4 0 0 0 0
    have h2 := integrable_const_mul' (4 : ℝ) (integrable_succ_term k 3 1 0 0 0)
    have h3 := integrable_const_mul' (6 : ℝ) (integrable_succ_term k 2 2 0 0 0)
    have h4 := integrable_const_mul' (4 : ℝ) (integrable_succ_term k 1 3 0 0 0)
    have h5 := integrable_succ_term k 0 4 0 0 0
    have hexp : (fun g : Fin (k + 1) → ℝ => (Psum 1 g) ^ 4 * stdGauss (k + 1) g) =
        fun g => (((((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          4 * ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          6 * ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          4 * ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 3 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 4 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ]; ring
    unfold gaussE
    rw [hexp, integral_add (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5,
      integral_add (integrable_add' (integrable_add' h1 h2) h3) h4,
      integral_add (integrable_add' h1 h2) h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
      integral_pow4_stdGauss1,
      show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
      show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0,
      gaussE_one, gaussE_P1_sq, ih]
    push_cast; ring

private lemma gaussE_P2_sq (n : ℕ) : gaussE n (fun g => (Psum 2 g) ^ 2) = (n : ℝ) * ((n : ℝ) + 2) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 4 0 0 0 0
    have h2 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 2 0 1 0 0)
    have h3 := integrable_succ_term k 0 0 2 0 0
    have hexp : (fun g : Fin (k + 1) → ℝ => (Psum 2 g) ^ 2 * stdGauss (k + 1) g) =
        fun g => (((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          2 * ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 2 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ]; ring
    unfold gaussE
    rw [hexp, integral_add (integrable_add' h1 h2) h3, integral_add h1 h2, integral_const_mul,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
      integral_pow4_stdGauss1, gaussE_one, gaussE_P2, ih]
    push_cast; ring

private lemma gaussE_P2_P1_sq (n : ℕ) :
    gaussE n (fun g => Psum 2 g * (Psum 1 g) ^ 2) = (n : ℝ) * ((n : ℝ) + 2) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 4 0 0 0 0
    have h2 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 3 1 0 0 0)
    have h3 := integrable_succ_term k 2 2 0 0 0
    have h4 := integrable_succ_term k 2 0 1 0 0
    have h5 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 1 1 1 0 0)
    have h6 := integrable_succ_term k 0 2 1 0 0
    have hexp : (fun g : Fin (k + 1) → ℝ => Psum 2 g * (Psum 1 g) ^ 2 * stdGauss (k + 1) g) =
        fun g => ((((((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          2 * ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          2 * ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ 2, Psum_succ 1]; ring
    unfold gaussE
    rw [hexp,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6,
      integral_add (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5,
      integral_add (integrable_add' (integrable_add' h1 h2) h3) h4,
      integral_add (integrable_add' h1 h2) h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
      integral_pow4_stdGauss1,
      show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
      show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0,
      gaussE_one, gaussE_P1_sq, gaussE_P2]
    have hcomm : gaussE k (fun v => (Psum 1 v) ^ 2 * Psum 2 v) = (k : ℝ) * ((k : ℝ) + 2) := by
      simpa [mul_comm] using ih
    rw [hcomm]
    push_cast; ring

private lemma gaussE_P3_P1 (n : ℕ) : gaussE n (fun g => Psum 3 g * Psum 1 g) = 3 * (n : ℝ) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 4 0 0 0 0
    have h2 := integrable_succ_term k 3 1 0 0 0
    have h3 := integrable_succ_term k 1 0 0 1 0
    have h4 := integrable_succ_term k 0 1 0 1 0
    have hexp : (fun g : Fin (k + 1) → ℝ => Psum 3 g * Psum 1 g * stdGauss (k + 1) g) =
        fun g => ((((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ 3, Psum_succ 1]; ring
    unfold gaussE
    rw [hexp, integral_add (integrable_add' (integrable_add' h1 h2) h3) h4,
      integral_add (integrable_add' h1 h2) h3, integral_add h1 h2,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow4_stdGauss1,
      show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
      show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0,
      gaussE_one]
    have hcomm : gaussE k (fun v => Psum 1 v * Psum 3 v) = 3 * (k : ℝ) := by
      simpa [mul_comm] using ih
    rw [hcomm]
    push_cast; ring

private lemma gaussE_P1_pow6 (n : ℕ) : gaussE n (fun g => (Psum 1 g) ^ 6) = 15 * (n : ℝ) ^ 3 := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h0 := integrable_succ_term k 6 0 0 0 0
    have h1 := integrable_const_mul' (6 : ℝ) (integrable_succ_term k 5 1 0 0 0)
    have h2 := integrable_const_mul' (15 : ℝ) (integrable_succ_term k 4 2 0 0 0)
    have h3 := integrable_const_mul' (20 : ℝ) (integrable_succ_term k 3 3 0 0 0)
    have h4 := integrable_const_mul' (15 : ℝ) (integrable_succ_term k 2 4 0 0 0)
    have h5 := integrable_const_mul' (6 : ℝ) (integrable_succ_term k 1 5 0 0 0)
    have h6 := integrable_succ_term k 0 6 0 0 0
    have hexp : (fun g : Fin (k + 1) → ℝ => (Psum 1 g) ^ 6 * stdGauss (k + 1) g) =
        fun g => (((((((g 0) ^ 6 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          6 * ((g 0) ^ 5 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          15 * ((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          20 * ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 3 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          15 * ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 4 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          6 * ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 5 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 6 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ]; ring
    unfold gaussE
    rw [hexp,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' h0 h1) h2) h3) h4) h5) h6,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' h0 h1) h2) h3) h4) h5,
      integral_add (integrable_add' (integrable_add' (integrable_add' h0 h1) h2) h3) h4,
      integral_add (integrable_add' (integrable_add' h0 h1) h2) h3,
      integral_add (integrable_add' h0 h1) h2, integral_add h0 h1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
      integral_pow4_stdGauss1, integral_pow6_stdGauss1,
      show ∫ x : ℝ, x ^ 5 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 2,
      show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
      show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0,
      gaussE_one, gaussE_P1_sq, gaussE_P1_pow4, ih]
    push_cast; ring

private lemma gaussE_P2_P1_pow4 (n : ℕ) :
    gaussE n (fun g => Psum 2 g * (Psum 1 g) ^ 4) = 3 * (n : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have ha0 := integrable_succ_term k 6 0 0 0 0
    have ha1 := integrable_const_mul' (4 : ℝ) (integrable_succ_term k 5 1 0 0 0)
    have ha2 := integrable_const_mul' (6 : ℝ) (integrable_succ_term k 4 2 0 0 0)
    have ha3 := integrable_const_mul' (4 : ℝ) (integrable_succ_term k 3 3 0 0 0)
    have ha4 := integrable_succ_term k 2 4 0 0 0
    have hb0 := integrable_succ_term k 4 0 1 0 0
    have hb1 := integrable_const_mul' (4 : ℝ) (integrable_succ_term k 3 1 1 0 0)
    have hb2 := integrable_const_mul' (6 : ℝ) (integrable_succ_term k 2 2 1 0 0)
    have hb3 := integrable_const_mul' (4 : ℝ) (integrable_succ_term k 1 3 1 0 0)
    have hb4 := integrable_succ_term k 0 4 1 0 0
    have hA_eq : (fun g : Fin (k + 1) → ℝ =>
        (g 0) ^ 2 * (g 0 + Psum 1 (fun i => g i.succ)) ^ 4 * stdGauss (k + 1) g) =
        fun g => (((((g 0) ^ 6 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          4 * ((g 0) ^ 5 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          6 * ((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          4 * ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 3 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 4 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one]; ring
    have hB_eq : (fun g : Fin (k + 1) → ℝ =>
        Psum 2 (fun i => g i.succ) * (g 0 + Psum 1 (fun i => g i.succ)) ^ 4 * stdGauss (k + 1) g) =
        fun g => (((((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          4 * ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          6 * ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          4 * ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 3 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 4 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one]; ring
    have hA : Integrable (fun g : Fin (k + 1) → ℝ =>
        (g 0) ^ 2 * (g 0 + Psum 1 (fun i => g i.succ)) ^ 4 * stdGauss (k + 1) g) := by
      rw [hA_eq]; exact integrable_add' (integrable_add' (integrable_add' (integrable_add' ha0 ha1) ha2) ha3) ha4
    have hB : Integrable (fun g : Fin (k + 1) → ℝ =>
        Psum 2 (fun i => g i.succ) * (g 0 + Psum 1 (fun i => g i.succ)) ^ 4 * stdGauss (k + 1) g) := by
      rw [hB_eq]; exact integrable_add' (integrable_add' (integrable_add' (integrable_add' hb0 hb1) hb2) hb3) hb4
    have hsplit : (fun g : Fin (k + 1) → ℝ => Psum 2 g * (Psum 1 g) ^ 4 * stdGauss (k + 1) g) =
        fun g => (g 0) ^ 2 * (g 0 + Psum 1 (fun i => g i.succ)) ^ 4 * stdGauss (k + 1) g +
          Psum 2 (fun i => g i.succ) * (g 0 + Psum 1 (fun i => g i.succ)) ^ 4 * stdGauss (k + 1) g := by
      ext g; rw [Psum_succ 2, Psum_succ 1]; ring
    have hvalA : ∫ g : Fin (k + 1) → ℝ, (g 0) ^ 2 * (g 0 + Psum 1 (fun i => g i.succ)) ^ 4 * stdGauss (k + 1) g =
        15 + 18 * (k : ℝ) + 3 * (k : ℝ) ^ 2 := by
      rw [hA_eq, integral_add (integrable_add' (integrable_add' (integrable_add' ha0 ha1) ha2) ha3) ha4,
        integral_add (integrable_add' (integrable_add' ha0 ha1) ha2) ha3,
        integral_add (integrable_add' ha0 ha1) ha2, integral_add ha0 ha1,
        integral_const_mul, integral_const_mul, integral_const_mul,
        gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
      simp only [pow_zero, pow_one, mul_one, one_mul, integral_pow2_stdGauss1,
        integral_pow4_stdGauss1, integral_pow6_stdGauss1,
        show ∫ x : ℝ, x ^ 5 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 2,
        show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
        gaussE_one, gaussE_P1_sq, gaussE_P1_pow4]
      ring
    have hvalB : ∫ g : Fin (k + 1) → ℝ, Psum 2 (fun i => g i.succ) * (g 0 + Psum 1 (fun i => g i.succ)) ^ 4 * stdGauss (k + 1) g =
        3 * (k : ℝ) + 6 * ((k : ℝ) * ((k : ℝ) + 2)) + (3 * (k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2) := by
      rw [hB_eq, integral_add (integrable_add' (integrable_add' (integrable_add' hb0 hb1) hb2) hb3) hb4,
        integral_add (integrable_add' (integrable_add' hb0 hb1) hb2) hb3,
        integral_add (integrable_add' hb0 hb1) hb2, integral_add hb0 hb1,
        integral_const_mul, integral_const_mul, integral_const_mul,
        gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
      simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
        integral_pow4_stdGauss1,
        show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
        show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0,
        gaussE_P2]
      have hcomm1 : gaussE k (fun v => (Psum 1 v) ^ 2 * Psum 2 v) = (k : ℝ) * ((k : ℝ) + 2) := by
        simpa [mul_comm] using gaussE_P2_P1_sq k
      have hcomm2 : gaussE k (fun v => (Psum 1 v) ^ 4 * Psum 2 v) = 3 * (k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 := by
        simpa [mul_comm] using ih
      rw [hcomm1, hcomm2]
      ring
    unfold gaussE
    rw [hsplit, integral_add hA hB, hvalA, hvalB]
    push_cast; ring

private lemma gaussE_P3_P1_pow3 (n : ℕ) :
    gaussE n (fun g => Psum 3 g * (Psum 1 g) ^ 3) = 9 * (n : ℝ) ^ 2 + 6 * (n : ℝ) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have ha0 := integrable_succ_term k 6 0 0 0 0
    have ha1 := integrable_const_mul' (3 : ℝ) (integrable_succ_term k 5 1 0 0 0)
    have ha2 := integrable_const_mul' (3 : ℝ) (integrable_succ_term k 4 2 0 0 0)
    have ha3 := integrable_succ_term k 3 3 0 0 0
    have hb0 := integrable_succ_term k 3 0 0 1 0
    have hb1 := integrable_const_mul' (3 : ℝ) (integrable_succ_term k 2 1 0 1 0)
    have hb2 := integrable_const_mul' (3 : ℝ) (integrable_succ_term k 1 2 0 1 0)
    have hb3 := integrable_succ_term k 0 3 0 1 0
    have hA_eq : (fun g : Fin (k + 1) → ℝ =>
        (g 0) ^ 3 * (g 0 + Psum 1 (fun i => g i.succ)) ^ 3 * stdGauss (k + 1) g) =
        fun g => ((((g 0) ^ 6 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          3 * ((g 0) ^ 5 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          3 * ((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 3 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one]; ring
    have hB_eq : (fun g : Fin (k + 1) → ℝ =>
        Psum 3 (fun i => g i.succ) * (g 0 + Psum 1 (fun i => g i.succ)) ^ 3 * stdGauss (k + 1) g) =
        fun g => ((((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          3 * ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          3 * ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 3 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one]; ring
    have hA : Integrable (fun g : Fin (k + 1) → ℝ =>
        (g 0) ^ 3 * (g 0 + Psum 1 (fun i => g i.succ)) ^ 3 * stdGauss (k + 1) g) := by
      rw [hA_eq]; exact integrable_add' (integrable_add' (integrable_add' ha0 ha1) ha2) ha3
    have hB : Integrable (fun g : Fin (k + 1) → ℝ =>
        Psum 3 (fun i => g i.succ) * (g 0 + Psum 1 (fun i => g i.succ)) ^ 3 * stdGauss (k + 1) g) := by
      rw [hB_eq]; exact integrable_add' (integrable_add' (integrable_add' hb0 hb1) hb2) hb3
    have hsplit : (fun g : Fin (k + 1) → ℝ => Psum 3 g * (Psum 1 g) ^ 3 * stdGauss (k + 1) g) =
        fun g => (g 0) ^ 3 * (g 0 + Psum 1 (fun i => g i.succ)) ^ 3 * stdGauss (k + 1) g +
          Psum 3 (fun i => g i.succ) * (g 0 + Psum 1 (fun i => g i.succ)) ^ 3 * stdGauss (k + 1) g := by
      ext g; rw [Psum_succ 3, Psum_succ 1]; ring
    have hvalA : ∫ g : Fin (k + 1) → ℝ, (g 0) ^ 3 * (g 0 + Psum 1 (fun i => g i.succ)) ^ 3 * stdGauss (k + 1) g =
        15 + 9 * (k : ℝ) := by
      rw [hA_eq, integral_add (integrable_add' (integrable_add' ha0 ha1) ha2) ha3,
        integral_add (integrable_add' ha0 ha1) ha2, integral_add ha0 ha1,
        integral_const_mul, integral_const_mul,
        gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
      simp only [pow_zero, pow_one, mul_one, integral_pow4_stdGauss1, integral_pow6_stdGauss1,
        show ∫ x : ℝ, x ^ 5 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 2,
        show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
        gaussE_one, gaussE_P1_sq]
      ring
    have hvalB : ∫ g : Fin (k + 1) → ℝ, Psum 3 (fun i => g i.succ) * (g 0 + Psum 1 (fun i => g i.succ)) ^ 3 * stdGauss (k + 1) g =
        9 * (k : ℝ) + (9 * (k : ℝ) ^ 2 + 6 * (k : ℝ)) := by
      rw [hB_eq, integral_add (integrable_add' (integrable_add' hb0 hb1) hb2) hb3,
        integral_add (integrable_add' hb0 hb1) hb2, integral_add hb0 hb1,
        integral_const_mul, integral_const_mul,
        gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
      simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
        show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
        show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0]
      have hcomm1 : gaussE k (fun v => Psum 1 v * Psum 3 v) = 3 * (k : ℝ) := by
        simpa [mul_comm] using gaussE_P3_P1 k
      have hcomm2 : gaussE k (fun v => (Psum 1 v) ^ 3 * Psum 3 v) = 9 * (k : ℝ) ^ 2 + 6 * (k : ℝ) := by
        simpa [mul_comm] using ih
      rw [hcomm1, hcomm2]
      ring
    unfold gaussE
    rw [hsplit, integral_add hA hB, hvalA, hvalB]
    push_cast; ring

private lemma gaussE_P3_sq (n : ℕ) : gaussE n (fun g => (Psum 3 g) ^ 2) = 15 * (n : ℝ) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 6 0 0 0 0
    have h2 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 3 0 0 1 0)
    have h3 := integrable_succ_term k 0 0 0 2 0
    have hexp : (fun g : Fin (k + 1) → ℝ => (Psum 3 g) ^ 2 * stdGauss (k + 1) g) =
        fun g => (((g 0) ^ 6 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          2 * ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 2 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ 3]; ring
    unfold gaussE
    rw [hexp, integral_add (integrable_add' h1 h2) h3, integral_add h1 h2, integral_const_mul,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow6_stdGauss1,
      show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
      gaussE_one, ih]
    push_cast; ring

private lemma gaussE_P3_P2_P1 (n : ℕ) :
    gaussE n (fun g => Psum 3 g * Psum 2 g * Psum 1 g) = 3 * (n : ℝ) ^ 2 + 12 * (n : ℝ) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 6 0 0 0 0
    have h2 := integrable_succ_term k 5 1 0 0 0
    have h3 := integrable_succ_term k 4 0 1 0 0
    have h4 := integrable_succ_term k 3 1 1 0 0
    have h5 := integrable_succ_term k 3 0 0 1 0
    have h6 := integrable_succ_term k 2 1 0 1 0
    have h7 := integrable_succ_term k 1 0 1 1 0
    have h8 := integrable_succ_term k 0 1 1 1 0
    have hexp : (fun g : Fin (k + 1) → ℝ => Psum 3 g * Psum 2 g * Psum 1 g * stdGauss (k + 1) g) =
        fun g => ((((((((g 0) ^ 6 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          ((g 0) ^ 5 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 1 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ 3, Psum_succ 2, Psum_succ 1]; ring
    unfold gaussE
    rw [hexp,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6) h7) h8,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6) h7,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6,
      integral_add (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5,
      integral_add (integrable_add' (integrable_add' h1 h2) h3) h4,
      integral_add (integrable_add' h1 h2) h3, integral_add h1 h2,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
      integral_pow4_stdGauss1, integral_pow6_stdGauss1,
      show ∫ x : ℝ, x ^ 5 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 2,
      show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
      show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0,
      gaussE_one, gaussE_P2]
    have hcomm1 : gaussE k (fun v => Psum 1 v * Psum 3 v) = 3 * (k : ℝ) := by
      simpa [mul_comm] using gaussE_P3_P1 k
    have hcomm2 : gaussE k (fun v => Psum 1 v * Psum 2 v * Psum 3 v) = 3 * (k : ℝ) ^ 2 + 12 * (k : ℝ) := by
      have heq : (fun v : Fin k → ℝ => Psum 1 v * Psum 2 v * Psum 3 v) =
          fun v => Psum 3 v * Psum 2 v * Psum 1 v := by ext v; ring
      rw [heq]; exact ih
    rw [hcomm1, hcomm2]
    push_cast; ring

private lemma gaussE_P2_sq_P1_sq (n : ℕ) :
    gaussE n (fun g => (Psum 2 g) ^ 2 * (Psum 1 g) ^ 2) = (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 + 8 * (n : ℝ) := by
  induction n with
  | zero => simp [gaussE, Psum]
  | succ k ih =>
    have h1 := integrable_succ_term k 6 0 0 0 0
    have h2 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 5 1 0 0 0)
    have h3 := integrable_succ_term k 4 2 0 0 0
    have h4 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 4 0 1 0 0)
    have h5 := integrable_const_mul' (4 : ℝ) (integrable_succ_term k 3 1 1 0 0)
    have h6 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 2 2 1 0 0)
    have h7 := integrable_succ_term k 2 0 2 0 0
    have h8 := integrable_const_mul' (2 : ℝ) (integrable_succ_term k 1 1 2 0 0)
    have h9 := integrable_succ_term k 0 2 2 0 0
    have hexp : (fun g : Fin (k + 1) → ℝ => (Psum 2 g) ^ 2 * (Psum 1 g) ^ 2 * stdGauss (k + 1) g) =
        fun g => (((((((((g 0) ^ 6 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) +
          2 * ((g 0) ^ 5 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 0 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          2 * ((g 0) ^ 4 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          4 * ((g 0) ^ 3 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          2 * ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 1 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 2 * (Psum 1 (fun i => g i.succ)) ^ 0 * (Psum 2 (fun i => g i.succ)) ^ 2 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          2 * ((g 0) ^ 1 * (Psum 1 (fun i => g i.succ)) ^ 1 * (Psum 2 (fun i => g i.succ)) ^ 2 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g)) +
          ((g 0) ^ 0 * (Psum 1 (fun i => g i.succ)) ^ 2 * (Psum 2 (fun i => g i.succ)) ^ 2 *
            (Psum 3 (fun i => g i.succ)) ^ 0 * (Psum 4 (fun i => g i.succ)) ^ 0 * stdGauss (k + 1) g) := by
      ext g; simp only [pow_zero, pow_one, mul_one, one_mul]; rw [Psum_succ 2, Psum_succ 1]; ring
    unfold gaussE
    rw [hexp,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6) h7) h8) h9,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6) h7) h8,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6) h7,
      integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6,
      integral_add (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5,
      integral_add (integrable_add' (integrable_add' h1 h2) h3) h4,
      integral_add (integrable_add' h1 h2) h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term,
      gaussE_succ_term, gaussE_succ_term, gaussE_succ_term, gaussE_succ_term]
    simp only [pow_zero, pow_one, mul_one, one_mul, integral_stdGauss1, integral_pow2_stdGauss1,
      integral_pow4_stdGauss1, integral_pow6_stdGauss1,
      show ∫ x : ℝ, x ^ 5 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 2,
      show ∫ x : ℝ, x ^ 3 * stdGauss1 x = 0 from integral_pow_odd_stdGauss1 1,
      show ∫ x : ℝ, x * stdGauss1 x = 0 by simpa using integral_pow_odd_stdGauss1 0,
      gaussE_one, gaussE_P1_sq, gaussE_P2, gaussE_P2_sq]
    have hcomm1 : gaussE k (fun v => (Psum 1 v) ^ 2 * Psum 2 v) = (k : ℝ) * ((k : ℝ) + 2) := by
      simpa [mul_comm] using gaussE_P2_P1_sq k
    have hcomm2 : gaussE k (fun v => (Psum 1 v) ^ 2 * (Psum 2 v) ^ 2) = (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 8 * (k : ℝ) := by
      simpa [mul_comm] using ih
    rw [hcomm1, hcomm2]
    push_cast; ring

private lemma sum_centered_sq_eq_Psum {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∑ j : Fin n, (centered g j) ^ 2 = Psum 2 g - (1 / (n : ℝ)) * (Psum 1 g) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := sum_sq_eq_mean_sq_add_centered_sq hn g
  simp only [Psum, pow_one, mean] at h ⊢
  field_simp [hn'] at h ⊢
  linarith

private lemma sum_centered_cube_eq_Psum {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∑ j : Fin n, (centered g j) ^ 3 =
      Psum 3 g - (3 / (n : ℝ)) * (Psum 2 g * Psum 1 g) + (2 / (n : ℝ) ^ 2) * (Psum 1 g) ^ 3 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ j : Fin n, (centered g j) ^ 3 =
      (g j) ^ 3 - 3 * mean g * (g j) ^ 2 + 3 * (mean g) ^ 2 * g j - (mean g) ^ 3 := by
    intro j; simp only [centered]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Psum, pow_one, mean]
  field_simp [hn']
  ring

private lemma sum_centered_pow4_eq_Psum {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∑ j : Fin n, (centered g j) ^ 4 =
      Psum 4 g - (4 / (n : ℝ)) * (Psum 3 g * Psum 1 g) +
      (6 / (n : ℝ) ^ 2) * (Psum 2 g * (Psum 1 g) ^ 2) -
      (3 / (n : ℝ) ^ 3) * (Psum 1 g) ^ 4 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ j : Fin n, (centered g j) ^ 4 =
      (g j) ^ 4 - 4 * mean g * (g j) ^ 3 + 6 * (mean g) ^ 2 * (g j) ^ 2 -
      4 * (mean g) ^ 3 * g j + (mean g) ^ 4 := by
    intro j; simp only [centered]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Psum, pow_one, mean]
  field_simp [hn']
  ring

private lemma gaussE_centered_sq_sq {n : ℕ} (hn : 0 < n) :
    gaussE n (fun g => (∑ j : Fin n, (centered g j) ^ 2) ^ 2) = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 := integrable_Psum_monomial n 0 2 0 0
  have h2 := integrable_const_mul' (-(2 / (n : ℝ))) (integrable_Psum_monomial n 2 1 0 0)
  have h3 := integrable_const_mul' (1 / (n : ℝ) ^ 2) (integrable_Psum_monomial n 4 0 0 0)
  have hexp : (fun g : Fin n → ℝ => (∑ j : Fin n, (centered g j) ^ 2) ^ 2 * stdGauss n g) =
      fun g => (((Psum 1 g) ^ 0 * (Psum 2 g) ^ 2 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g) +
        (-(2 / (n : ℝ))) * ((Psum 1 g) ^ 2 * (Psum 2 g) ^ 1 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g)) +
        (1 / (n : ℝ) ^ 2) * ((Psum 1 g) ^ 4 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g) := by
    ext g; rw [sum_centered_sq_eq_Psum hn]; simp only [pow_zero, pow_one, mul_one, one_mul]; ring
  unfold gaussE
  rw [hexp, integral_add (integrable_add' h1 h2) h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul]
  simp only [pow_zero, pow_one, mul_one, one_mul]
  have hm1 : ∫ g : Fin n → ℝ, (Psum 2 g) ^ 2 * stdGauss n g = gaussE n (fun g => (Psum 2 g) ^ 2) := rfl
  have hm2 : ∫ g : Fin n → ℝ, (Psum 1 g) ^ 2 * Psum 2 g * stdGauss n g =
      gaussE n (fun g => Psum 2 g * (Psum 1 g) ^ 2) := by
    unfold gaussE; congr 1; ext g; ring
  have hm3 : ∫ g : Fin n → ℝ, (Psum 1 g) ^ 4 * stdGauss n g = gaussE n (fun g => (Psum 1 g) ^ 4) := rfl
  rw [hm1, hm2, hm3, gaussE_P2_sq, gaussE_P2_P1_sq, gaussE_P1_pow4]
  field_simp [hn']
  ring

private lemma gaussE_centered_pow4 {n : ℕ} (hn : 0 < n) :
    gaussE n (fun g => (n : ℝ) * ∑ j : Fin n, (centered g j) ^ 4) = 3 * ((n : ℝ) - 1) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 := integrable_const_mul' (n : ℝ) (integrable_Psum_monomial n 0 0 0 1)
  have h2 := integrable_const_mul' (-4 : ℝ) (integrable_Psum_monomial n 1 0 1 0)
  have h3 := integrable_const_mul' (6 / (n : ℝ)) (integrable_Psum_monomial n 2 1 0 0)
  have h4 := integrable_const_mul' (-(3 / (n : ℝ) ^ 2)) (integrable_Psum_monomial n 4 0 0 0)
  have hexp : (fun g : Fin n → ℝ => (n : ℝ) * (∑ j : Fin n, (centered g j) ^ 4) * stdGauss n g) =
      fun g => ((((n : ℝ) * ((Psum 1 g) ^ 0 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 1 * stdGauss n g)) +
        (-4 : ℝ) * ((Psum 1 g) ^ 1 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 1 * (Psum 4 g) ^ 0 * stdGauss n g)) +
        (6 / (n : ℝ)) * ((Psum 1 g) ^ 2 * (Psum 2 g) ^ 1 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g)) +
        (-(3 / (n : ℝ) ^ 2)) * ((Psum 1 g) ^ 4 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g) := by
    ext g; rw [sum_centered_pow4_eq_Psum hn]; simp only [pow_zero, pow_one, mul_one, one_mul]
    field_simp [hn']; ring
  unfold gaussE
  rw [hexp, integral_add (integrable_add' (integrable_add' h1 h2) h3) h4,
    integral_add (integrable_add' h1 h2) h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [pow_zero, pow_one, mul_one, one_mul]
  have hm1 : ∫ g : Fin n → ℝ, Psum 4 g * stdGauss n g = gaussE n (fun g => Psum 4 g) := rfl
  have hm2 : ∫ g : Fin n → ℝ, Psum 1 g * Psum 3 g * stdGauss n g =
      gaussE n (fun g => Psum 3 g * Psum 1 g) := by
    unfold gaussE; congr 1; ext g; ring
  have hm3 : ∫ g : Fin n → ℝ, (Psum 1 g) ^ 2 * Psum 2 g * stdGauss n g =
      gaussE n (fun g => Psum 2 g * (Psum 1 g) ^ 2) := by
    unfold gaussE; congr 1; ext g; ring
  have hm4 : ∫ g : Fin n → ℝ, (Psum 1 g) ^ 4 * stdGauss n g = gaussE n (fun g => (Psum 1 g) ^ 4) := rfl
  rw [hm1, hm2, hm3, hm4, gaussE_P4, gaussE_P3_P1, gaussE_P2_P1_sq, gaussE_P1_pow4]
  field_simp [hn']
  ring

private lemma gaussE_centered_cube_sq {n : ℕ} (hn : 0 < n) :
    gaussE n (fun g => (n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2) =
      6 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 := integrable_const_mul' (n : ℝ) (integrable_Psum_monomial n 0 0 2 0)
  have h2 := integrable_const_mul' (-6 : ℝ) (integrable_Psum_monomial n 1 1 1 0)
  have h3 := integrable_const_mul' (4 / (n : ℝ)) (integrable_Psum_monomial n 3 0 1 0)
  have h4 := integrable_const_mul' (9 / (n : ℝ)) (integrable_Psum_monomial n 2 2 0 0)
  have h5 := integrable_const_mul' (-(12 / (n : ℝ) ^ 2)) (integrable_Psum_monomial n 4 1 0 0)
  have h6 := integrable_const_mul' (4 / (n : ℝ) ^ 3) (integrable_Psum_monomial n 6 0 0 0)
  have hexp : (fun g : Fin n → ℝ => (n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2 * stdGauss n g) =
      fun g => ((((((n : ℝ) * ((Psum 1 g) ^ 0 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 2 * (Psum 4 g) ^ 0 * stdGauss n g)) +
        (-6 : ℝ) * ((Psum 1 g) ^ 1 * (Psum 2 g) ^ 1 * (Psum 3 g) ^ 1 * (Psum 4 g) ^ 0 * stdGauss n g)) +
        (4 / (n : ℝ)) * ((Psum 1 g) ^ 3 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 1 * (Psum 4 g) ^ 0 * stdGauss n g)) +
        (9 / (n : ℝ)) * ((Psum 1 g) ^ 2 * (Psum 2 g) ^ 2 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g)) +
        (-(12 / (n : ℝ) ^ 2)) * ((Psum 1 g) ^ 4 * (Psum 2 g) ^ 1 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g)) +
        (4 / (n : ℝ) ^ 3) * ((Psum 1 g) ^ 6 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g) := by
    ext g; rw [sum_centered_cube_eq_Psum hn]; simp only [pow_zero, pow_one, mul_one, one_mul]
    field_simp [hn']; ring
  unfold gaussE
  rw [hexp,
    integral_add (integrable_add' (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5) h6,
    integral_add (integrable_add' (integrable_add' (integrable_add' h1 h2) h3) h4) h5,
    integral_add (integrable_add' (integrable_add' h1 h2) h3) h4,
    integral_add (integrable_add' h1 h2) h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [pow_zero, pow_one, mul_one, one_mul]
  have hm1 : ∫ g : Fin n → ℝ, (Psum 3 g) ^ 2 * stdGauss n g = gaussE n (fun g => (Psum 3 g) ^ 2) := rfl
  have hm2 : ∫ g : Fin n → ℝ, Psum 1 g * Psum 2 g * Psum 3 g * stdGauss n g =
      gaussE n (fun g => Psum 3 g * Psum 2 g * Psum 1 g) := by
    unfold gaussE; congr 1; ext g; ring
  have hm3 : ∫ g : Fin n → ℝ, (Psum 1 g) ^ 3 * Psum 3 g * stdGauss n g =
      gaussE n (fun g => Psum 3 g * (Psum 1 g) ^ 3) := by
    unfold gaussE; congr 1; ext g; ring
  have hm4 : ∫ g : Fin n → ℝ, (Psum 1 g) ^ 2 * (Psum 2 g) ^ 2 * stdGauss n g =
      gaussE n (fun g => (Psum 2 g) ^ 2 * (Psum 1 g) ^ 2) := by
    unfold gaussE; congr 1; ext g; ring
  have hm5 : ∫ g : Fin n → ℝ, (Psum 1 g) ^ 4 * Psum 2 g * stdGauss n g =
      gaussE n (fun g => Psum 2 g * (Psum 1 g) ^ 4) := by
    unfold gaussE; congr 1; ext g; ring
  have hm6 : ∫ g : Fin n → ℝ, (Psum 1 g) ^ 6 * stdGauss n g = gaussE n (fun g => (Psum 1 g) ^ 6) := rfl
  rw [hm1, hm2, hm3, hm4, hm5, hm6, gaussE_P3_sq, gaussE_P3_P2_P1, gaussE_P3_P1_pow3,
    gaussE_P2_sq_P1_sq, gaussE_P2_P1_pow4, gaussE_P1_pow6]
  field_simp [hn']
  ring

private noncomputable def approxPoly (n : ℕ) (m p : ℝ) (g : Fin n → ℝ) : ℝ :=
  1 + (1 / m) * (
    ((∑ j : Fin n, (centered g j) ^ 2) ^ 2) / 8 -
    ((n : ℝ) * ∑ j : Fin n, (centered g j) ^ 4) / 24 +
    (p ^ 2 / 72) * ((n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2))

private lemma abs_approxPoly_le {n : ℕ} (hn : 0 < n) {m p : ℝ} (hm : 1 ≤ m) (hp : |p| ≤ 1)
    (g : Fin n → ℝ) :
    |approxPoly n m p g| ≤
      (1 + (1 / 8 + (n : ℝ) / 24 + (n : ℝ) / 72) * (64 * (n : ℝ) ^ 2)) *
        (1 + (∑ j : Fin n, |g j|) ^ 6) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set S := ∑ j : Fin n, |g j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp2 : p ^ 2 ≤ 1 := by
    have := mul_le_mul hp hp (abs_nonneg p) (by norm_num)
    simpa [sq, sq_abs] using this
  have h1m : |1 / m| ≤ 1 := by
    have hm0 : 0 < m := by linarith
    rw [abs_of_pos (div_pos zero_lt_one hm0), div_le_one hm0]
    exact hm
  have hcent_le : ∀ j : Fin n, |centered g j| ≤ 2 * S := by
    intro j
    have h1 : |g j| ≤ S :=
      Finset.single_le_sum (f := fun i : Fin n => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : |mean g| ≤ S := by
      unfold mean
      rw [abs_div, abs_of_pos hn']
      calc |∑ i : Fin n, g i| / (n : ℝ) ≤ S / (n : ℝ) := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ S / 1 := by gcongr
        _ = S := div_one S
    unfold centered
    linarith [abs_sub (g j) (mean g)]
  have hS_pow : ∀ k : ℕ, k ≤ 6 → S ^ k ≤ 1 + S ^ 6 := by
    intro k hk
    by_cases hS1 : S ≤ 1
    · linarith [pow_le_one₀ hS hS1 (n := k), pow_nonneg hS 6]
    · push Not at hS1
      linarith [pow_le_pow_right₀ hS1.le hk]
  have hsum_k : ∀ k : ℕ, |∑ j : Fin n, (centered g j) ^ k| ≤ (n : ℝ) * (2 * S) ^ k := by
    intro k
    calc |∑ j : Fin n, (centered g j) ^ k| ≤ ∑ j : Fin n, |(centered g j) ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |centered g j| ^ k := Finset.sum_congr rfl fun j _ => abs_pow _ _
      _ ≤ ∑ _j : Fin n, (2 * S) ^ k := Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (abs_nonneg _) (hcent_le j) k
      _ = (n : ℝ) * (2 * S) ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : |((∑ j : Fin n, (centered g j) ^ 2) ^ 2) / 8| ≤
      (1 / 8) * (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow]
    have ha := hsum_k 2
    have hsq : |∑ j : Fin n, (centered g j) ^ 2| ^ 2 ≤ ((n : ℝ) * (2 * S) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hS4 := hS_pow 4 (by omega)
    have hr : ((n : ℝ) * (2 * S) ^ 2) ^ 2 = (16 * (n : ℝ) ^ 2) * S ^ 4 := by ring
    rw [hr] at hsq
    have hnon : 0 ≤ 16 * (n : ℝ) ^ 2 := by positivity
    nlinarith [sq_nonneg (n : ℝ), pow_nonneg hS 6]
  have h4 : |((n : ℝ) * ∑ j : Fin n, (centered g j) ^ 4) / 24| ≤
      ((n : ℝ) / 24) * (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_mul, abs_of_pos hn']
    have ha := hsum_k 4
    have hS4 := hS_pow 4 (by omega)
    have hr : (n : ℝ) * (2 * S) ^ 4 = (16 * (n : ℝ)) * S ^ 4 := by ring
    rw [hr] at ha
    have h16 : (n : ℝ) * (16 * (n : ℝ)) ≤ (n : ℝ) * (64 * (n : ℝ) ^ 2) := by nlinarith
    have ha2 : (n : ℝ) * |∑ j : Fin n, (centered g j) ^ 4| ≤ (n : ℝ) * (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by
      have hmul := mul_le_mul_of_nonneg_left ha hn'.le
      have hle : (n : ℝ) * ((16 * (n : ℝ)) * S ^ 4) ≤ (n : ℝ) * (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by
        nlinarith [pow_nonneg hS 4, pow_nonneg hS 6]
      linarith
    linarith
  have h3 : |(p ^ 2 / 72) * ((n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2)| ≤
      ((n : ℝ) / 72) * (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ p ^ 2 / 72), abs_of_pos hn']
    have ha := hsum_k 3
    have hsq : |∑ j : Fin n, (centered g j) ^ 3| ^ 2 ≤ ((n : ℝ) * (2 * S) ^ 3) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hr : ((n : ℝ) * (2 * S) ^ 3) ^ 2 = (64 * (n : ℝ) ^ 2) * S ^ 6 := by ring
    rw [hr] at hsq
    have hsq2 : |∑ j : Fin n, (centered g j) ^ 3| ^ 2 ≤ (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by
      nlinarith [sq_nonneg (n : ℝ)]
    have hcoeff : (p ^ 2 / 72) * (n : ℝ) ≤ (n : ℝ) / 72 := by nlinarith
    have hnon : 0 ≤ (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by positivity
    calc (p ^ 2 / 72) * ((n : ℝ) * |∑ j : Fin n, (centered g j) ^ 3| ^ 2)
        = ((p ^ 2 / 72) * (n : ℝ)) * |∑ j : Fin n, (centered g j) ^ 3| ^ 2 := by ring
      _ ≤ ((p ^ 2 / 72) * (n : ℝ)) * ((64 * (n : ℝ) ^ 2) * (1 + S ^ 6)) := by gcongr
      _ ≤ ((n : ℝ) / 72) * ((64 * (n : ℝ) ^ 2) * (1 + S ^ 6)) := by gcongr
      _ = ((n : ℝ) / 72) * (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by ring
  set A2 := ((∑ j : Fin n, (centered g j) ^ 2) ^ 2) / 8
  set A4 := ((n : ℝ) * ∑ j : Fin n, (centered g j) ^ 4) / 24
  set A3 := (p ^ 2 / 72) * ((n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2)
  have htri : |approxPoly n m p g| ≤ 1 + |1 / m| * (|A2| + |A4| + |A3|) := by
    change |1 + (1 / m) * (A2 - A4 + A3)| ≤ 1 + |1 / m| * (|A2| + |A4| + |A3|)
    calc |1 + (1 / m) * (A2 - A4 + A3)| ≤ |1| + |(1 / m) * (A2 - A4 + A3)| := abs_add_le _ _
      _ = 1 + |1 / m| * |A2 - A4 + A3| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |1 / m| * (|A2 - A4| + |A3|) := by gcongr; exact abs_add_le _ _
      _ ≤ 1 + |1 / m| * (|A2| + |A4| + |A3|) := by gcongr; exact abs_sub _ _
  have h1S : (1 : ℝ) ≤ 1 + S ^ 6 := by linarith [pow_nonneg hS 6]
  have hsum_A : |A2| + |A4| + |A3| ≤
      (1 / 8 + (n : ℝ) / 24 + (n : ℝ) / 72) * (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by
    linarith [h2, h4, h3]
  have hmul : |1 / m| * (|A2| + |A4| + |A3|) ≤
      (1 / 8 + (n : ℝ) / 24 + (n : ℝ) / 72) * (64 * (n : ℝ) ^ 2) * (1 + S ^ 6) := by
    calc |1 / m| * (|A2| + |A4| + |A3|) ≤ 1 * (|A2| + |A4| + |A3|) := by
          gcongr
      _ = |A2| + |A4| + |A3| := one_mul _
      _ ≤ _ := hsum_A
  linarith

private lemma integrable_approxPoly_stdGauss {n : ℕ} (hn : 0 < n) {m p : ℝ} (hm : 1 ≤ m) (hp : |p| ≤ 1) :
    Integrable (fun g : Fin n → ℝ => approxPoly n m p g * stdGauss n g) := by
  have hcont : Continuous (approxPoly n m p) := by
    unfold approxPoly
    have hmean : Continuous (mean (n := n)) :=
      (continuous_finsetSum _ fun j _ => continuous_apply j).div_const _
    have hcent : ∀ j : Fin n, Continuous (fun g : Fin n → ℝ => centered g j) :=
      fun j => (continuous_apply j).sub hmean
    have hc2 : Continuous (fun g : Fin n → ℝ => ∑ j : Fin n, (centered g j) ^ 2) :=
      continuous_finsetSum _ fun j _ => (hcent j).pow 2
    have hc3 : Continuous (fun g : Fin n → ℝ => ∑ j : Fin n, (centered g j) ^ 3) :=
      continuous_finsetSum _ fun j _ => (hcent j).pow 3
    have hc4 : Continuous (fun g : Fin n → ℝ => ∑ j : Fin n, (centered g j) ^ 4) :=
      continuous_finsetSum _ fun j _ => (hcent j).pow 4
    exact continuous_const.add (continuous_const.mul
      ((((hc2.pow 2).div_const 8).sub ((continuous_const.mul hc4).div_const 24)).add
        (continuous_const.mul (continuous_const.mul (hc3.pow 2)))))
  exact integrable_poly_stdGauss hcont (abs_approxPoly_le hn hm hp)

private lemma gaussE_approxPoly {n : ℕ} (hn : 0 < n) (m p : ℝ) :
    gaussE n (approxPoly n m p) =
      1 + (((n : ℝ) - 1) / 4 + p ^ 2 * ((n : ℝ) - 1) * (((n : ℝ) - 1) - 1) / 12) / m := by
  have h1 : Integrable (fun g : Fin n → ℝ => (1 : ℝ) * stdGauss n g) := by
    simpa using integrable_Psum_monomial n 0 0 0 0
  have h2 : Integrable (fun g : Fin n → ℝ => (∑ j : Fin n, (centered g j) ^ 2) ^ 2 * stdGauss n g) := by
    have heq : (fun g : Fin n → ℝ => (∑ j : Fin n, (centered g j) ^ 2) ^ 2 * stdGauss n g) =
        fun g => (((Psum 1 g) ^ 0 * (Psum 2 g) ^ 2 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g) +
          (-(2 / (n : ℝ))) * ((Psum 1 g) ^ 2 * (Psum 2 g) ^ 1 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g)) +
          (1 / (n : ℝ) ^ 2) * ((Psum 1 g) ^ 4 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g) := by
      ext g; rw [sum_centered_sq_eq_Psum hn]; simp only [pow_zero, pow_one, mul_one, one_mul]; ring
    rw [heq]
    exact integrable_add'
      (integrable_add' (integrable_Psum_monomial n 0 2 0 0)
        (integrable_const_mul' _ (integrable_Psum_monomial n 2 1 0 0)))
      (integrable_const_mul' _ (integrable_Psum_monomial n 4 0 0 0))
  have h4 : Integrable (fun g : Fin n → ℝ => (n : ℝ) * (∑ j : Fin n, (centered g j) ^ 4) * stdGauss n g) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have heq : (fun g : Fin n → ℝ => (n : ℝ) * (∑ j : Fin n, (centered g j) ^ 4) * stdGauss n g) =
        fun g => ((((n : ℝ) * ((Psum 1 g) ^ 0 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 1 * stdGauss n g)) +
          (-4 : ℝ) * ((Psum 1 g) ^ 1 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 1 * (Psum 4 g) ^ 0 * stdGauss n g)) +
          (6 / (n : ℝ)) * ((Psum 1 g) ^ 2 * (Psum 2 g) ^ 1 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g)) +
          (-(3 / (n : ℝ) ^ 2)) * ((Psum 1 g) ^ 4 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g) := by
      ext g; rw [sum_centered_pow4_eq_Psum hn]; simp only [pow_zero, pow_one, mul_one, one_mul]
      field_simp [hn']; ring
    rw [heq]
    exact integrable_add'
      (integrable_add'
        (integrable_add' (integrable_const_mul' _ (integrable_Psum_monomial n 0 0 0 1))
          (integrable_const_mul' _ (integrable_Psum_monomial n 1 0 1 0)))
        (integrable_const_mul' _ (integrable_Psum_monomial n 2 1 0 0)))
      (integrable_const_mul' _ (integrable_Psum_monomial n 4 0 0 0))
  have h3 : Integrable (fun g : Fin n → ℝ => (n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2 * stdGauss n g) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have heq : (fun g : Fin n → ℝ => (n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2 * stdGauss n g) =
        fun g => ((((((n : ℝ) * ((Psum 1 g) ^ 0 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 2 * (Psum 4 g) ^ 0 * stdGauss n g)) +
          (-6 : ℝ) * ((Psum 1 g) ^ 1 * (Psum 2 g) ^ 1 * (Psum 3 g) ^ 1 * (Psum 4 g) ^ 0 * stdGauss n g)) +
          (4 / (n : ℝ)) * ((Psum 1 g) ^ 3 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 1 * (Psum 4 g) ^ 0 * stdGauss n g)) +
          (9 / (n : ℝ)) * ((Psum 1 g) ^ 2 * (Psum 2 g) ^ 2 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g)) +
          (-(12 / (n : ℝ) ^ 2)) * ((Psum 1 g) ^ 4 * (Psum 2 g) ^ 1 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g)) +
          (4 / (n : ℝ) ^ 3) * ((Psum 1 g) ^ 6 * (Psum 2 g) ^ 0 * (Psum 3 g) ^ 0 * (Psum 4 g) ^ 0 * stdGauss n g) := by
      ext g; rw [sum_centered_cube_eq_Psum hn]; simp only [pow_zero, pow_one, mul_one, one_mul]
      field_simp [hn']; ring
    rw [heq]
    exact integrable_add'
      (integrable_add'
        (integrable_add'
          (integrable_add'
            (integrable_add' (integrable_const_mul' _ (integrable_Psum_monomial n 0 0 2 0))
              (integrable_const_mul' _ (integrable_Psum_monomial n 1 1 1 0)))
            (integrable_const_mul' _ (integrable_Psum_monomial n 3 0 1 0)))
          (integrable_const_mul' _ (integrable_Psum_monomial n 2 2 0 0)))
        (integrable_const_mul' _ (integrable_Psum_monomial n 4 1 0 0)))
      (integrable_const_mul' _ (integrable_Psum_monomial n 6 0 0 0))
  have hexp : (fun g : Fin n → ℝ => approxPoly n m p g * stdGauss n g) =
      fun g => ((1 : ℝ) * stdGauss n g) +
        (1 / m) * ((((1 / 8 : ℝ) * ((∑ j : Fin n, (centered g j) ^ 2) ^ 2 * stdGauss n g)) -
          ((1 / 24 : ℝ) * ((n : ℝ) * (∑ j : Fin n, (centered g j) ^ 4) * stdGauss n g))) +
          ((p ^ 2 / 72) * ((n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2 * stdGauss n g))) := by
    ext g; unfold approxPoly; ring
  have h2' := integrable_const_mul' (1 / 8 : ℝ) h2
  have h4' := integrable_const_mul' (1 / 24 : ℝ) h4
  have h3' := integrable_const_mul' (p ^ 2 / 72) h3
  have hinner := integrable_add' (integrable_sub' h2' h4') h3'
  unfold gaussE
  rw [hexp, integral_add h1 (integrable_const_mul' (1 / m) hinner),
    integral_const_mul (1 / m), integral_add (integrable_sub' h2' h4') h3',
    integral_sub h2' h4', integral_const_mul (1 / 8 : ℝ),
    integral_const_mul (1 / 24 : ℝ), integral_const_mul (p ^ 2 / 72)]
  change gaussE n (fun _ => 1) +
      (1 / m) * ((1 / 8) * gaussE n (fun g => (∑ j : Fin n, (centered g j) ^ 2) ^ 2) -
        (1 / 24) * gaussE n (fun g => (n : ℝ) * ∑ j : Fin n, (centered g j) ^ 4) +
        (p ^ 2 / 72) * gaussE n (fun g => (n : ℝ) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2)) = _
  rw [gaussE_one, gaussE_centered_sq_sq hn, gaussE_centered_pow4 hn, gaussE_centered_cube_sq hn]
  ring

/-! ### Part 3: Elementary 1D Taylor Bounds and Outer Tail Bounds -/

private lemma exp_neg_le_two_div_sq {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ≤ 2 / t ^ 2 := by
  have h1 : t ^ 2 / 2 ≤ Real.exp t := by
    have := Real.pow_div_factorial_le_exp t ht.le 2
    simpa [Nat.factorial] using this
  have h2 : t ^ 2 / 2 * Real.exp (-t) ≤ 1 := by
    calc t ^ 2 / 2 * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) := by gcongr
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ (pow_pos ht 2)]
  linarith

private lemma exp_sub_lin_bounds (t : ℝ) :
    0 ≤ Real.exp t - 1 - t ∧ Real.exp t - 1 - t ≤ t ^ 2 / 2 * (1 + Real.exp t) := by
  refine ⟨by linarith [Real.add_one_le_exp t], ?_⟩
  rcases le_total 0 t with ht | ht
  · have hd1 : ∀ s : ℝ, HasDerivAt (fun x => x ^ 2 / 2 * Real.exp t - (Real.exp x - 1 - x))
        (s * Real.exp t - (Real.exp s - 1)) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 * Real.exp t) (s * Real.exp t) s := by
        have hsq := ((hasDerivAt_pow 2 s).div_const 2).mul_const (Real.exp t)
        have heq : (2 : ℕ) * s ^ (2 - 1) / 2 * Real.exp t = s * Real.exp t := by push_cast; ring
        rw [heq] at hsq; exact hsq
      have h2 : HasDerivAt (fun x : ℝ => Real.exp x - 1 - x) (Real.exp s - 1) s :=
        ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
      exact h1.sub h2
    have hd2 : ∀ s : ℝ, HasDerivAt (fun x => x * Real.exp t - (Real.exp x - 1))
        (Real.exp t - Real.exp s) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ => x * Real.exp t) (Real.exp t) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.exp t)
      have h2 : HasDerivAt (fun x : ℝ => Real.exp x - 1) (Real.exp s) s :=
        (Real.hasDerivAt_exp s).sub_const 1
      exact h1.sub h2
    have hmono2 : MonotoneOn (fun x => x * Real.exp t - (Real.exp x - 1)) (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hd2 x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hd2 x).deriv]
        have hx' : x ≤ t := le_of_lt (interior_Icc (a := (0 : ℝ)) (b := t) ▸ hx).2
        linarith [Real.exp_le_exp.mpr hx']
    have hmono1 : MonotoneOn (fun x => x ^ 2 / 2 * Real.exp t - (Real.exp x - 1 - x)) (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hd1 x).deriv]
        have hx' : 0 ≤ x ∧ x ≤ t := by
          have := interior_Icc (a := (0 : ℝ)) (b := t) ▸ hx
          exact ⟨le_of_lt this.1, le_of_lt this.2⟩
        have := hmono2 ⟨le_refl 0, ht⟩ hx' hx'.1
        simp only [zero_mul, Real.exp_zero] at this
        linarith
    have hval := hmono1 ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, Real.exp_zero] at hval
    have hsq0 : 0 ≤ t ^ 2 / 2 := by positivity
    linarith
  · have hd1 : ∀ s : ℝ, HasDerivAt (fun x => x ^ 2 / 2 - (Real.exp x - 1 - x))
        (s - (Real.exp s - 1)) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        have hsq := (hasDerivAt_pow 2 s).div_const 2
        have heq : (2 : ℕ) * s ^ (2 - 1) / 2 = s := by push_cast; ring
        rw [heq] at hsq; exact hsq
      have h2 : HasDerivAt (fun x : ℝ => Real.exp x - 1 - x) (Real.exp s - 1) s :=
        ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
      exact h1.sub h2
    have hanti : AntitoneOn (fun x => x ^ 2 / 2 - (Real.exp x - 1 - x)) (Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _)
      · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hd1 x).deriv]
        linarith [Real.add_one_le_exp x]
    have hval := hanti ht (self_mem_Iic) ht
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero] at hval
    have hpos : 0 ≤ t ^ 2 / 2 * Real.exp t := by positivity
    linarith

private lemma cosh_sub_quad_bounds (t : ℝ) :
    0 ≤ Real.cosh t - 1 - t ^ 2 / 2 ∧ Real.cosh t - 1 - t ^ 2 / 2 ≤ t ^ 4 / 24 * Real.cosh t := by
  refine ⟨by linarith [cosh_ge_one_add_sq_div_two t], ?_⟩
  suffices h : ∀ u : ℝ, 0 ≤ u → Real.cosh u - 1 - u ^ 2 / 2 ≤ u ^ 4 / 24 * Real.cosh u by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · have h1 := h (-t) (by linarith)
      have h4 : (-t) ^ 4 = t ^ 4 := by ring
      have h2 : (-t) ^ 2 = t ^ 2 := neg_sq t
      rw [Real.cosh_neg, h4, h2] at h1
      exact h1
  intro T hT
  let M := Real.cosh T
  have hd3 : ∀ x : ℝ, HasDerivAt (fun s => s * M - Real.sinh s) (M - Real.cosh x) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => s * M) M x := by simpa using (hasDerivAt_id x).mul_const M
    exact h1.sub (Real.hasDerivAt_sinh x)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun s => s ^ 2 / 2 * M - (Real.cosh s - 1))
      (x * M - Real.sinh x) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * M) (x * M) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).mul_const M
      have heq : (2 : ℕ) * x ^ (2 - 1) / 2 * M = x * M := by push_cast; ring
      rw [heq] at this; exact this
    exact h1.sub ((Real.hasDerivAt_cosh x).sub_const 1)
  have hd1 : ∀ x : ℝ, HasDerivAt (fun s => s ^ 3 / 6 * M - (Real.sinh s - s))
      (x ^ 2 / 2 * M - (Real.cosh x - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 6 * M) (x ^ 2 / 2 * M) x := by
      have := ((hasDerivAt_pow 3 x).div_const 6).mul_const M
      have heq : (3 : ℕ) * x ^ (3 - 1) / 6 * M = x ^ 2 / 2 * M := by push_cast; ring
      rw [heq] at this; exact this
    exact h1.sub ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x))
  have hd0 : ∀ x : ℝ, HasDerivAt (fun s => s ^ 4 / 24 * M - (Real.cosh s - 1 - s ^ 2 / 2))
      (x ^ 3 / 6 * M - (Real.sinh x - x)) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => s ^ 4 / 24 * M) (x ^ 3 / 6 * M) x := by
      have := ((hasDerivAt_pow 4 x).div_const 24).mul_const M
      have heq : (4 : ℕ) * x ^ (4 - 1) / 24 * M = x ^ 3 / 6 * M := by push_cast; ring
      rw [heq] at this; exact this
    have h2 : HasDerivAt (fun s : ℝ => Real.cosh s - 1 - s ^ 2 / 2) (Real.sinh x - x) x := by
      have ha := (Real.hasDerivAt_cosh x).sub_const 1
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const 2
        have heq : (2 : ℕ) * x ^ (2 - 1) / 2 = x := by push_cast; ring
        rw [heq] at this; exact this
      exact ha.sub hb
    exact h1.sub h2
  have hcosh_le : ∀ x ∈ Icc (0 : ℝ) T, Real.cosh x ≤ M := by
    intro x hx
    simp only [M, Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp T := Real.exp_le_exp.mpr hx.2
    have h2 : Real.exp (-x) - Real.exp (-T) ≤ Real.exp T - Real.exp x := by
      have hprod : (Real.exp T - Real.exp x) * (1 - Real.exp (-T - x)) ≥ 0 := by
        apply mul_nonneg (by linarith)
        have : Real.exp (-T - x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1, hx.2])
        linarith
      have hexp : (Real.exp T - Real.exp x) * (1 - Real.exp (-T - x)) =
          (Real.exp T - Real.exp x) - (Real.exp (-x) - Real.exp (-T)) := by
        rw [mul_sub, mul_one, sub_mul, ← Real.exp_add, ← Real.exp_add]
        have ha : T + (-T - x) = -x := by ring
        have hb : x + (-T - x) = -T := by ring
        rw [ha, hb]
      linarith
    linarith
  have hm3 : MonotoneOn (fun s => s * M - Real.sinh s) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hd3 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd3 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd3 x).deriv]
      have hx' : x ∈ Icc (0 : ℝ) T := by
        have := interior_Icc (a := (0 : ℝ)) (b := T) ▸ hx
        exact ⟨le_of_lt this.1, le_of_lt this.2⟩
      linarith [hcosh_le x hx']
  have hm2 : MonotoneOn (fun s => s ^ 2 / 2 * M - (Real.cosh s - 1)) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hd2 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd2 x).deriv]
      have hx' : x ∈ Icc (0 : ℝ) T := by
        have := interior_Icc (a := (0 : ℝ)) (b := T) ▸ hx
        exact ⟨le_of_lt this.1, le_of_lt this.2⟩
      have := hm3 ⟨le_refl 0, hT⟩ hx' hx'.1
      simpa using this
  have hm1 : MonotoneOn (fun s => s ^ 3 / 6 * M - (Real.sinh s - s)) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd1 x).deriv]
      have hx' : x ∈ Icc (0 : ℝ) T := by
        have := interior_Icc (a := (0 : ℝ)) (b := T) ▸ hx
        exact ⟨le_of_lt this.1, le_of_lt this.2⟩
      have := hm2 ⟨le_refl 0, hT⟩ hx' hx'.1
      simpa using this
  have hm0 : MonotoneOn (fun s => s ^ 4 / 24 * M - (Real.cosh s - 1 - s ^ 2 / 2)) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hd0 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd0 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd0 x).deriv]
      have hx' : x ∈ Icc (0 : ℝ) T := by
        have := interior_Icc (a := (0 : ℝ)) (b := T) ▸ hx
        exact ⟨le_of_lt this.1, le_of_lt this.2⟩
      have := hm1 ⟨le_refl 0, hT⟩ hx' hx'.1
      simpa using this
  have hval := hm0 ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ hT
  simp only [zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    zero_div, zero_mul, Real.cosh_zero] at hval
  linarith

private lemma exp_le_one_add_sq_small {t : ℝ} (ht : |t| ≤ 1 / 4) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hexp_ub : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h2 : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hd1 : ∀ x : ℝ, HasDerivAt (fun s => 1 + s + s ^ 2 - Real.exp s) (1 + 2 * x - Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
      have := hasDerivAt_pow 2 x
      have heq : (2 : ℕ) * x ^ (2 - 1) = 2 * x := by push_cast; ring
      rw [heq] at this; exact this
    exact (h1.add h2).sub (Real.hasDerivAt_exp x)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun s => 1 + 2 * s - Real.exp s) (2 - Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add (1 : ℝ)
    exact h1.sub (Real.hasDerivAt_exp x)
  have hmono_d : MonotoneOn (fun s => 1 + 2 * s - Real.exp s) (Iic (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact fun x _ => (hd2 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd2 x).deriv]
      have hx' : x ≤ 1 / 4 := le_of_lt (by simpa [interior_Iic] using hx)
      linarith [Real.exp_le_exp.mpr hx']
  have h0_mem : (0 : ℝ) ∈ Iic (1 / 4 : ℝ) := by norm_num
  rcases le_total 0 t with h0t | ht0
  · have hmono : MonotoneOn (fun s => 1 + s + s ^ 2 - Real.exp s) (Icc 0 (1 / 4)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hd1 x).deriv]
        have hx' : 0 ≤ x ∧ x ≤ 1 / 4 := by
          have := interior_Icc (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) ▸ hx
          exact ⟨le_of_lt this.1, le_of_lt this.2⟩
        have := hmono_d h0_mem hx'.2 hx'.1
        simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at this
        linarith
    have hval := hmono ⟨le_refl 0, by norm_num⟩ ⟨h0t, (abs_le.mp ht).2⟩ h0t
    simp only [add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero] at hval
    linarith
  · have hanti : AntitoneOn (fun s => 1 + s + s ^ 2 - Real.exp s) (Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _)
      · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hd1 x).deriv]
        have hx' : x ≤ 0 := le_of_lt (by simpa [interior_Iic] using hx)
        have := hmono_d (by show x ≤ 1 / 4; linarith) h0_mem hx'
        simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at this
        linarith
    have hval := hanti ht0 (self_mem_Iic) ht0
    simp only [add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero] at hval
    linarith

private lemma cosh_taylor_small {t : ℝ} (ht : |t| ≤ 1 / 4) :
    0 ≤ Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24 ∧
    Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24 ≤ t ^ 6 := by
  have ht1 : |t| ≤ 1 := by linarith
  have h1 := Real.exp_bound (x := t) ht1 (n := 6) (by omega)
  have h2 := Real.exp_bound (x := -t) (by simpa using ht1) (n := 6) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  have hcosh_diff : Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24 =
      ((Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) +
       (Real.exp (-t) - (1 + -t + t ^ 2 / 2 + (-t) ^ 3 / 6 + t ^ 4 / 24 + (-t) ^ 5 / 120))) / 2 := by
    rw [Real.cosh_eq]; ring
  have habs_le : |Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24| ≤ t ^ 6 := by
    rw [hcosh_diff, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have htri := abs_add_le
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
      (Real.exp (-t) - (1 + -t + t ^ 2 / 2 + (-t) ^ 3 / 6 + t ^ 4 / 24 + (-t) ^ 5 / 120))
    have hpow6 : |t| ^ 6 = t ^ 6 := by rw [show 6 = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
    have h1' : |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)| ≤ |t| ^ 6 := by
      have : |t| ^ 6 * (7 / 4320 : ℝ) ≤ |t| ^ 6 := by nlinarith [pow_nonneg (abs_nonneg t) 6]
      linarith
    have h2' : |Real.exp (-t) - (1 + -t + t ^ 2 / 2 + (-t) ^ 3 / 6 + t ^ 4 / 24 + (-t) ^ 5 / 120)| ≤ |t| ^ 6 := by
      have : |t| ^ 6 * (7 / 4320 : ℝ) ≤ |t| ^ 6 := by nlinarith [pow_nonneg (abs_nonneg t) 6]
      linarith
    linarith
  refine ⟨?_, (abs_le.mp habs_le).2⟩
  suffices h : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cosh u - 1 - u ^ 2 / 2 - u ^ 4 / 24 by
    rcases le_total 0 t with ht0 | ht0
    · exact h t ht0
    · have h1 := h (-t) (by linarith)
      have h4 : (-t) ^ 4 = t ^ 4 := by ring
      have h2 : (-t) ^ 2 = t ^ 2 := neg_sq t
      rw [Real.cosh_neg, h4, h2] at h1
      exact h1
  intro u hu
  have hd2 : ∀ x : ℝ, HasDerivAt (fun s => Real.cosh s - 1 - s ^ 2 / 2) (Real.sinh x - x) x := by
    intro x
    have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      have heq : (2 : ℕ) * x ^ (2 - 1) / 2 = x := by push_cast; ring
      rw [heq] at this; exact this
    exact ((Real.hasDerivAt_cosh x).sub_const 1).sub hb
  have hd1 : ∀ x : ℝ, HasDerivAt (fun s => Real.sinh s - s - s ^ 3 / 6) (Real.cosh x - 1 - x ^ 2 / 2) x := by
    intro x
    have hb : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (x ^ 2 / 2) x := by
      have := (hasDerivAt_pow 3 x).div_const 6
      have heq : (3 : ℕ) * x ^ (3 - 1) / 6 = x ^ 2 / 2 := by push_cast; ring
      rw [heq] at this; exact this
    exact ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).sub hb
  have hd0 : ∀ x : ℝ, HasDerivAt (fun s => Real.cosh s - 1 - s ^ 2 / 2 - s ^ 4 / 24)
      (Real.sinh x - x - x ^ 3 / 6) x := by
    intro x
    have hb : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (x ^ 3 / 6) x := by
      have := (hasDerivAt_pow 4 x).div_const 24
      have heq : (4 : ℕ) * x ^ (4 - 1) / 24 = x ^ 3 / 6 := by push_cast; ring
      rw [heq] at this; exact this
    exact (hd2 x).sub hb
  have hm1 : MonotoneOn (fun s => Real.sinh s - s - s ^ 3 / 6) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd1 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
    · intro x _; rw [(hd1 x).deriv]; linarith [cosh_ge_one_add_sq_div_two x]
  have hm0 : MonotoneOn (fun s => Real.cosh s - 1 - s ^ 2 / 2 - s ^ 4 / 24) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd0 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd0 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd0 x).deriv]
      have hx0 : (0 : ℝ) ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have := hm1 (self_mem_Ici) hx0 hx0
      simpa using this
  have hval := hm0 (self_mem_Ici) hu hu
  simpa using hval

private lemma sinh_taylor_small {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |Real.sinh t - t - t ^ 3 / 6| ≤ |t| ^ 5 := by
  have ht1 : |t| ≤ 1 := by linarith
  have h1 := Real.exp_bound (x := t) ht1 (n := 5) (by omega)
  have h2 := Real.exp_bound (x := -t) (by simpa using ht1) (n := 5) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  have hsinh_diff : Real.sinh t - t - t ^ 3 / 6 =
      ((Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) -
       (Real.exp (-t) - (1 + -t + t ^ 2 / 2 + (-t) ^ 3 / 6 + t ^ 4 / 24))) / 2 := by
    rw [Real.sinh_eq]; ring
  rw [hsinh_diff, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have htri := abs_sub
    (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
    (Real.exp (-t) - (1 + -t + t ^ 2 / 2 + (-t) ^ 3 / 6 + t ^ 4 / 24))
  have h1' : |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)| ≤ |t| ^ 5 := by
    have : |t| ^ 5 * (1 / 100 : ℝ) ≤ |t| ^ 5 := by nlinarith [pow_nonneg (abs_nonneg t) 5]
    linarith
  have h2' : |Real.exp (-t) - (1 + -t + t ^ 2 / 2 + (-t) ^ 3 / 6 + t ^ 4 / 24)| ≤ |t| ^ 5 := by
    have : |t| ^ 5 * (1 / 100 : ℝ) ≤ |t| ^ 5 := by nlinarith [pow_nonneg (abs_nonneg t) 5]
    linarith
  linarith

private lemma log_one_add_taylor {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ Real.log (1 + E) - (E - E ^ 2 / 2) ∧ Real.log (1 + E) - (E - E ^ 2 / 2) ≤ E ^ 3 := by
  have hd1 : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun s => Real.log (1 + s) - (s - s ^ 2 / 2)) (x ^ 2 / (1 + x)) x := by
    intro x hx
    have hpos : 1 + x ≠ 0 := by linarith
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + x)⁻¹) x := by
      have := ((hasDerivAt_id x).const_add 1).log hpos
      simpa using this
    have hpoly : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - x) x := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const 2
        have heq : (2 : ℕ) * x ^ (2 - 1) / 2 = x := by push_cast; ring
        rw [heq] at this; exact this
      exact (hasDerivAt_id x).sub hsq
    have hsub := hlog.sub hpoly
    have heq : (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) := by field_simp [hpos]; ring
    rw [heq] at hsub
    exact hsub
  have hd2 : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun s => s ^ 3 - (Real.log (1 + s) - (s - s ^ 2 / 2)))
        (3 * x ^ 2 - x ^ 2 / (1 + x)) x := by
    intro x hx
    have hcub : HasDerivAt (fun s : ℝ => s ^ 3) (3 * x ^ 2) x := by
      have := hasDerivAt_pow 3 x
      have heq : (3 : ℕ) * x ^ (3 - 1) = 3 * x ^ 2 := by push_cast; ring
      rw [heq] at this; exact this
    exact hcub.sub (hd1 x hx)
  constructor
  · have hmono : MonotoneOn (fun s => Real.log (1 + s) - (s - s ^ 2 / 2)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun x hx => (hd1 x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hd1 x (le_of_lt (by simpa [interior_Ici] using hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [(hd1 x hx0).deriv]
        positivity
    have := hmono (self_mem_Ici) hE hE
    simpa using this
  · have hmono : MonotoneOn (fun s => s ^ 3 - (Real.log (1 + s) - (s - s ^ 2 / 2))) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun x hx => (hd2 x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hd2 x (le_of_lt (by simpa [interior_Ici] using hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [(hd2 x hx0).deriv]
        have hle : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
        linarith [sq_nonneg x]
    have := hmono (self_mem_Ici) hE hE
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      add_zero, Real.log_one, zero_div, sub_zero] at this
    linarith

private def innerSet (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) :=
  {g : Fin n → ℝ | ∀ j : Fin n, |Real.sqrt ((n : ℝ) / m) * centered g j| ≤ 1 / 4}

private lemma measurableSet_innerSet (n : ℕ) (m : ℝ) : MeasurableSet (innerSet n m) := by
  have heq : innerSet n m = ⋂ j : Fin n, {g : Fin n → ℝ | |Real.sqrt ((n : ℝ) / m) * centered g j| ≤ 1 / 4} := by
    ext g; simp [innerSet]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  have hcont : Continuous (fun g : Fin n → ℝ => |Real.sqrt ((n : ℝ) / m) * centered g j|) := by
    have hmean : Continuous (mean (n := n)) :=
      (continuous_finsetSum _ fun k _ => continuous_apply k).div_const _
    exact continuous_abs.comp (continuous_const.mul ((continuous_apply j).sub hmean))
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma innerSet_neg_preimage (n : ℕ) (m : ℝ) :
    (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) ⁻¹' innerSet n m = innerSet n m := by
  ext g
  simp only [mem_preimage, innerSet, mem_ofPred_eq]
  refine forall_congr' fun j => ?_
  have hc : centered (-g) j = -centered g j := by
    unfold centered mean
    simp [Finset.sum_neg_distrib, neg_div]
    ring
  rw [hc, mul_neg, abs_neg]

private lemma outer_tail_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m p : ℝ, 1 ≤ m → |p| ≤ 1 →
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ g in (innerSet n m)ᶜ, gaussIntegrand n m p g ≤ C / m ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set α : ℝ := 1 / (128 * (n : ℝ) * Real.sqrt (n : ℝ))
  have hα : 0 < α := by positivity
  set I0 : ℝ := ∫ g : Fin n → ℝ, ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|)
  have hI0_int : Integrable (fun g : Fin n → ℝ => ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|)) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_abs (by positivity)
  have hI0_nonneg : 0 ≤ I0 :=
    integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  set C : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    (2 * (512 * (n : ℝ)) ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ))) * I0
  refine ⟨C, by positivity, fun m p hm hp => ?_⟩
  have hm_pos : 0 < m := by linarith
  have hdom : ∀ g ∈ (innerSet n m)ᶜ,
      gaussIntegrand n m p g ≤
        ((2 * (512 * (n : ℝ)) ^ 2 / m ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ)))) *
          ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|) := by
    intro g hg
    simp only [mem_compl_iff, innerSet, mem_ofPred_eq, not_forall, not_le] at hg
    obtain ⟨j0, hj0⟩ := hg
    set z : Fin n → ℝ := fun j => Real.sqrt ((n : ℝ) / m) * centered g j
    have hz_sum : ∑ j : Fin n, z j = 0 := by
      simp only [z, ← Finset.mul_sum, sum_centered hn, mul_zero]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    obtain ⟨jm, _, hjm⟩ := Finset.exists_mem_eq_sup' hne (fun j => |z j|)
    have hle_jm : ∀ j : Fin n, |z j| ≤ |z jm| := fun j => by
      rw [← hjm]; exact Finset.le_sup' (f := fun j => |z j|) (Finset.mem_univ j)
    have hjm_big : 1 / 4 ≤ |z jm| := le_trans hj0.le (hle_jm j0)
    have hFp_jm : (1 / (64 * (n : ℝ))) * |z jm| ≤ Fp p z :=
      Fp_ge_linear_large hn hp hz_sum hjm_big
    have hhalf1 : m / (512 * (n : ℝ)) ≤ (1 / 2) * (m * Fp p z) := by
      have h1 : 1 / (256 * (n : ℝ)) ≤ Fp p z := by
        have : (1 / (64 * (n : ℝ))) * (1 / 4) ≤ (1 / (64 * (n : ℝ))) * |z jm| := by gcongr
        have heq : (1 : ℝ) / (64 * (n : ℝ)) * (1 / 4) = 1 / (256 * (n : ℝ)) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
      have h3 : m * (1 / (256 * (n : ℝ))) = 2 * (m / (512 * (n : ℝ))) := by ring
      linarith
    have hhalf2 : ∀ j : Fin n, α * |centered g j| ≤ (1 / 2) * (m * Fp p z) := by
      intro j
      have h1 : (1 / (64 * (n : ℝ))) * |z j| ≤ Fp p z :=
        le_trans (mul_le_mul_of_nonneg_left (hle_jm j) (by positivity)) hFp_jm
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2) * m)
      have hz_abs : |z j| = Real.sqrt ((n : ℝ) / m) * |centered g j| := by
        simp only [z, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hz_abs] at h2
      have hcoeff : α ≤ (1 / 2) * m * (1 / (64 * (n : ℝ))) * Real.sqrt ((n : ℝ) / m) := by
        rw [Real.sqrt_div hn'.le]
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
        have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
        have hsm : 1 ≤ Real.sqrt m := by rw [Real.le_sqrt (by norm_num) hm_pos.le]; linarith
        have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt (by norm_num) hn'.le]; linarith
        have h2n : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [div_le_iff₀ hsqrt_pos]; nlinarith
        have hdiv : m / Real.sqrt m = Real.sqrt m := by
          rw [div_eq_iff hsqrtm_pos.ne', Real.mul_self_sqrt hm_pos.le]
        have hrhs : (1 / 2) * m * (1 / (64 * (n : ℝ))) * (Real.sqrt (n : ℝ) / Real.sqrt m) =
            (1 / (128 * (n : ℝ))) * (Real.sqrt m * Real.sqrt (n : ℝ)) := by
          calc (1 / 2) * m * (1 / (64 * (n : ℝ))) * (Real.sqrt (n : ℝ) / Real.sqrt m)
              = (1 / (128 * (n : ℝ))) * ((m / Real.sqrt m) * Real.sqrt (n : ℝ)) := by ring
            _ = (1 / (128 * (n : ℝ))) * (Real.sqrt m * Real.sqrt (n : ℝ)) := by rw [hdiv]
        have hlhs : α = (1 / (128 * (n : ℝ))) * (1 / Real.sqrt (n : ℝ)) := by simp only [α]; ring
        rw [hlhs, hrhs]
        gcongr; nlinarith
      have h3 : α * |centered g j| ≤
          ((1 / 2) * m * (1 / (64 * (n : ℝ))) * Real.sqrt ((n : ℝ) / m)) * |centered g j| :=
        mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      linarith
    have hmean_sq : α * |mean g| - α ^ 2 / (2 * (n : ℝ)) ≤ ((n : ℝ) / 2) * (mean g) ^ 2 := by
      have hsq : 0 ≤ ((n : ℝ) * |mean g| - α) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have heq : ((n : ℝ) * |mean g| - α) ^ 2 / (2 * (n : ℝ)) =
          ((n : ℝ) / 2) * (mean g) ^ 2 - α * |mean g| + α ^ 2 / (2 * (n : ℝ)) := by
        rw [sub_sq, mul_pow, sq_abs]; field_simp [hn'.ne']
      linarith
    have hsum_le : ∑ j : Fin n, (α / (n : ℝ)) * |g j| ≤
        ((n : ℝ) / 2) * (mean g) ^ 2 + (1 / 2) * (m * Fp p z) + α ^ 2 / (2 * (n : ℝ)) := by
      have hstep : ∀ j : Fin n, α * |g j| ≤
          ((n : ℝ) / 2) * (mean g) ^ 2 + (1 / 2) * (m * Fp p z) + α ^ 2 / (2 * (n : ℝ)) := by
        intro j
        have htri : |g j| ≤ |mean g| + |centered g j| := by
          have : g j = mean g + centered g j := by simp [centered]
          rw [this]; exact abs_add_le _ _
        have hmul := mul_le_mul_of_nonneg_left htri hα.le
        linarith [hhalf2 j, hmean_sq]
      set Bval := ((n : ℝ) / 2) * (mean g) ^ 2 + (1 / 2) * (m * Fp p z) + α ^ 2 / (2 * (n : ℝ))
      calc ∑ j : Fin n, (α / (n : ℝ)) * |g j|
          = (∑ j : Fin n, α * |g j|) / (n : ℝ) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (∑ _j : Fin n, Bval) / (n : ℝ) := by gcongr with j _; exact hstep j
        _ = Bval := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hn'.ne']
    have hexp_decay : Real.exp (-(m / (512 * (n : ℝ)))) ≤ 2 * (512 * (n : ℝ)) ^ 2 / m ^ 2 := by
      have h := exp_neg_le_two_div_sq (by positivity : 0 < m / (512 * (n : ℝ)))
      have heq : 2 / (m / (512 * (n : ℝ))) ^ 2 = 2 * (512 * (n : ℝ)) ^ 2 / m ^ 2 := by
        field_simp [hm_pos.ne', hn'.ne']
      linarith
    have hcomb : gaussIntegrand n m p g ≤
        Real.exp (-(m / (512 * (n : ℝ)))) * Real.exp (α ^ 2 / (2 * (n : ℝ))) *
          ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|) := by
      rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [Finset.sum_neg_distrib, neg_mul] at *
      linarith
    calc gaussIntegrand n m p g
        ≤ Real.exp (-(m / (512 * (n : ℝ)))) * Real.exp (α ^ 2 / (2 * (n : ℝ))) *
            ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|) := hcomb
      _ ≤ (2 * (512 * (n : ℝ)) ^ 2 / m ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ))) *
            ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|) := by
          gcongr
  have hint_lhs : IntegrableOn (gaussIntegrand n m p) (innerSet n m)ᶜ :=
    (integrable_gaussIntegrand hn hm hp).integrableOn
  have hint_rhs : IntegrableOn (fun g : Fin n → ℝ =>
      ((2 * (512 * (n : ℝ)) ^ 2 / m ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ)))) *
        ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|)) (innerSet n m)ᶜ :=
    (hI0_int.const_mul _).integrableOn
  have hle_set : ∫ g in (innerSet n m)ᶜ, gaussIntegrand n m p g ≤
      ((2 * (512 * (n : ℝ)) ^ 2 / m ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ)))) * I0 := by
    calc ∫ g in (innerSet n m)ᶜ, gaussIntegrand n m p g
        ≤ ∫ g in (innerSet n m)ᶜ,
            ((2 * (512 * (n : ℝ)) ^ 2 / m ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ)))) *
              ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|) :=
          setIntegral_mono_on hint_lhs hint_rhs (measurableSet_innerSet n m).compl hdom
      _ = ((2 * (512 * (n : ℝ)) ^ 2 / m ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ)))) *
            ∫ g in (innerSet n m)ᶜ, ∏ j : Fin n, Real.exp (-(α / (n : ℝ)) * |g j|) :=
          integral_const_mul _ _
      _ ≤ ((2 * (512 * (n : ℝ)) ^ 2 / m ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ)))) * I0 := by
          gcongr
          exact setIntegral_le_integral hI0_int
            (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  calc (2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ g in (innerSet n m)ᶜ, gaussIntegrand n m p g
      ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (((2 * (512 * (n : ℝ)) ^ 2 / m ^ 2) * Real.exp (α ^ 2 / (2 * (n : ℝ)))) * I0) := by gcongr
    _ = C / m ^ 2 := by simp only [C]; ring

private lemma outer_poly_tail_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m p : ℝ, 1 ≤ m → |p| ≤ 1 →
      |∫ g in (innerSet n m)ᶜ, approxPoly n m p g * stdGauss n g| ≤ C / m ^ 2 := by
  set K : ℝ := 1 + (1 / 8 + (n : ℝ) / 24 + (n : ℝ) / 72) * (64 * (n : ℝ) ^ 2)
  set fdom : (Fin n → ℝ) → ℝ := fun g =>
    ((∑ j : Fin n, |g j|) ^ 4 + (∑ j : Fin n, |g j|) ^ 10) * stdGauss n g
  have hfdom_int : Integrable fdom := by
    have h4 := integrable_sum_abs_pow_mul_exp_neg_sum_sq n 4 (b := 1 / 2) (by norm_num)
    have h10 := integrable_sum_abs_pow_mul_exp_neg_sum_sq n 10 (b := 1 / 2) (by norm_num)
    have heq : fdom = fun g => (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (((∑ j : Fin n, |g j|) ^ 4 * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) +
         ((∑ j : Fin n, |g j|) ^ 10 * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2))) := by
      ext g; simp only [fdom, stdGauss_eq]
      have hexp : Real.exp (-((∑ j : Fin n, (g j) ^ 2) / 2)) =
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, (g j) ^ 2) := by congr 1; ring
      rw [hexp]; ring
    rw [heq]
    exact (integrable_add' h4 h10).const_mul _
  have hfdom_nonneg : ∀ g : Fin n → ℝ, 0 ≤ fdom g := fun g =>
    mul_nonneg (add_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) 4)
      (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) 10)) (stdGauss_pos n g).le
  set C : ℝ := 256 * (n : ℝ) ^ 2 * K * ∫ g : Fin n → ℝ, fdom g
  refine ⟨C, mul_nonneg (by positivity) (integral_nonneg hfdom_nonneg), fun m p hm hp => ?_⟩
  have hm_pos : 0 < m := by linarith
  have hpoint : ∀ g ∈ (innerSet n m)ᶜ,
      |approxPoly n m p g * stdGauss n g| ≤ (256 * (n : ℝ) ^ 2 * K / m ^ 2) * fdom g := by
    intro g hg
    simp only [mem_compl_iff, innerSet, mem_ofPred_eq, not_forall, not_le] at hg
    obtain ⟨j0, hj0⟩ := hg
    set S := ∑ j : Fin n, |g j|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsq_lb : 1 / 16 ≤ ((n : ℝ) / m) * S ^ 2 := by
      have h1 : (1 / 4 : ℝ) ^ 2 ≤ |Real.sqrt ((n : ℝ) / m) * centered g j0| ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hj0.le 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1
      have h2 : (centered g j0) ^ 2 ≤ ∑ j : Fin n, (centered g j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n => (centered g j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j0)
      have h3 : ∑ j : Fin n, (centered g j) ^ 2 ≤ ∑ j : Fin n, (g j) ^ 2 :=
        sum_centered_sq_le hn g
      have h4 : ∑ j : Fin n, (g j) ^ 2 ≤ S ^ 2 := by
        calc ∑ j : Fin n, (g j) ^ 2 = ∑ j : Fin n, |g j| ^ 2 :=
              Finset.sum_congr rfl fun j _ => (sq_abs (g j)).symm
          _ ≤ ∑ j : Fin n, |g j| * S := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun i : Fin n => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
                (abs_nonneg _)
          _ = S ^ 2 := by rw [← Finset.sum_mul, sq]
      have h5 : (centered g j0) ^ 2 ≤ S ^ 2 := le_trans (le_trans h2 h3) h4
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (n : ℝ) / m)
      norm_num at h1
      linarith
    have hone_le : 1 ≤ (256 * (n : ℝ) ^ 2 / m ^ 2) * S ^ 4 := by
      have h1 : 1 ≤ (16 * (n : ℝ) / m) * S ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsq_lb (by norm_num : (0 : ℝ) ≤ 16)
        have heq : 16 * (((n : ℝ) / m) * S ^ 2) = (16 * (n : ℝ) / m) * S ^ 2 := by ring
        linarith
      have h2 := mul_le_mul h1 h1 (by norm_num) (by positivity)
      have heq : ((16 * (n : ℝ) / m) * S ^ 2) * ((16 * (n : ℝ) / m) * S ^ 2) =
          (256 * (n : ℝ) ^ 2 / m ^ 2) * S ^ 4 := by ring
      linarith
    have hpoly := abs_approxPoly_le hn hm hp g
    rw [abs_mul, abs_of_pos (stdGauss_pos n g)]
    have hmul : |approxPoly n m p g| ≤ (256 * (n : ℝ) ^ 2 * K / m ^ 2) * (S ^ 4 + S ^ 10) := by
      calc |approxPoly n m p g| ≤ K * (1 + S ^ 6) := hpoly
        _ = (K * (1 + S ^ 6)) * 1 := (mul_one _).symm
        _ ≤ (K * (1 + S ^ 6)) * ((256 * (n : ℝ) ^ 2 / m ^ 2) * S ^ 4) := by gcongr
        _ = (256 * (n : ℝ) ^ 2 * K / m ^ 2) * (S ^ 4 + S ^ 10) := by ring
    calc |approxPoly n m p g| * stdGauss n g
        ≤ ((256 * (n : ℝ) ^ 2 * K / m ^ 2) * (S ^ 4 + S ^ 10)) * stdGauss n g := by
          gcongr; exact (stdGauss_pos n g).le
      _ = (256 * (n : ℝ) ^ 2 * K / m ^ 2) * fdom g := by simp only [fdom, S]; ring
  calc |∫ g in (innerSet n m)ᶜ, approxPoly n m p g * stdGauss n g|
      ≤ ∫ g in (innerSet n m)ᶜ, |approxPoly n m p g * stdGauss n g| := abs_integral_le_integral_abs
    _ ≤ ∫ g in (innerSet n m)ᶜ, (256 * (n : ℝ) ^ 2 * K / m ^ 2) * fdom g :=
        setIntegral_mono_on (integrable_approxPoly_stdGauss hn hm hp).norm.integrableOn
          (hfdom_int.const_mul _).integrableOn (measurableSet_innerSet n m).compl hpoint
    _ = (256 * (n : ℝ) ^ 2 * K / m ^ 2) * ∫ g in (innerSet n m)ᶜ, fdom g := integral_const_mul _ _
    _ ≤ (256 * (n : ℝ) ^ 2 * K / m ^ 2) * ∫ g : Fin n → ℝ, fdom g :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hfdom_int (Filter.Eventually.of_forall hfdom_nonneg))
          (by positivity)
    _ = C / m ^ 2 := by simp only [C]; ring

/-! ### Part 4: Symmetrized Inner Region Taylor Remainder Bound -/

private lemma inner_CD_bounds {n : ℕ} (hn : 0 < n)
    {z : Fin n → ℝ} (hz_sum : ∑ j : Fin n, z j = 0) (hsmall : ∀ j : Fin n, |z j| ≤ 1 / 4)
    {r : ℝ} (hr_nonneg : 0 ≤ r) (hr_le_quarter : r ≤ 1 / 4) (hz_le_r : ∀ j : Fin n, |z j| ≤ r) :
    let S2 : ℝ := (∑ j : Fin n, (z j) ^ 2) / (n : ℝ)
    let S3 : ℝ := (∑ j : Fin n, (z j) ^ 3) / (n : ℝ)
    let S4 : ℝ := (∑ j : Fin n, (z j) ^ 4) / (n : ℝ)
    let Ep : ℝ := (∑ j : Fin n, Real.exp (z j)) / (n : ℝ) - 1
    let Em : ℝ := (∑ j : Fin n, Real.exp (-z j)) / (n : ℝ) - 1
    S2 ≤ r ^ 2 ∧ |S3| ≤ r ^ 3 ∧ S4 ≤ r ^ 4 ∧
    (0 ≤ Ep ∧ Ep ≤ r ^ 2) ∧ (0 ≤ Em ∧ Em ≤ r ^ 2) ∧
    |(Ep + Em) / 2 - (S2 / 2 + S4 / 24)| ≤ r ^ 6 ∧
    |(Ep - Em) / 2 - S3 / 6| ≤ r ^ 5 ∧
    |(Ep ^ 2 + Em ^ 2) / 4 - S2 ^ 2 / 8| ≤ 2 * r ^ 6 ∧
    |(Ep ^ 2 - Em ^ 2) / 4| ≤ r ^ 5 := by
  intro S2 S3 S4 Ep Em
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hzneg_sum : ∑ j : Fin n, -z j = 0 := by simp [Finset.sum_neg_distrib, hz_sum]
  have hSk_bound : ∀ k : ℕ, |(∑ j : Fin n, (z j) ^ k) / (n : ℝ)| ≤ r ^ k := by
    intro k
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ j : Fin n, (z j) ^ k| ≤ ∑ j : Fin n, |(z j) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |z j| ^ k := Finset.sum_congr rfl fun j _ => abs_pow _ _
      _ ≤ ∑ _j : Fin n, r ^ k := Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (abs_nonneg _) (hz_le_r j) k
      _ = r ^ k * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS2_nonneg : 0 ≤ S2 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn'.le
  have hS2_le : S2 ≤ r ^ 2 := by
    have h := hSk_bound 2
    simpa only [S2, abs_of_nonneg hS2_nonneg] using h
  have hS3_le : |S3| ≤ r ^ 3 := hSk_bound 3
  have hS4_nonneg : 0 ≤ S4 := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hn'.le
  have hS4_le : S4 ≤ r ^ 4 := by
    have h := hSk_bound 4
    simpa only [S4, abs_of_nonneg hS4_nonneg] using h
  have hEp_bounds : 0 ≤ Ep ∧ Ep ≤ r ^ 2 := by
    constructor
    · simp only [Ep, sub_nonneg, one_le_div hn']
      calc (n : ℝ) = ∑ j : Fin n, (z j + 1) := by simp [Finset.sum_add_distrib, hz_sum]
        _ ≤ ∑ j : Fin n, Real.exp (z j) := Finset.sum_le_sum fun j _ => Real.add_one_le_exp (z j)
    · simp only [Ep]
      rw [sub_le_iff_le_add, div_le_iff₀ hn']
      calc ∑ j : Fin n, Real.exp (z j) ≤ ∑ j : Fin n, (1 + z j + (z j) ^ 2) :=
            Finset.sum_le_sum fun j _ => exp_le_one_add_sq_small (hsmall j)
        _ = (n : ℝ) + ∑ j : Fin n, (z j) ^ 2 := by
            simp [Finset.sum_add_distrib, hz_sum]
        _ ≤ (n : ℝ) + r ^ 2 * (n : ℝ) := by
            have : (∑ j : Fin n, (z j) ^ 2) / (n : ℝ) ≤ r ^ 2 := hS2_le
            rw [div_le_iff₀ hn'] at this; linarith only [this]
        _ = (r ^ 2 + 1) * (n : ℝ) := by ring
  have hEm_bounds : 0 ≤ Em ∧ Em ≤ r ^ 2 := by
    constructor
    · simp only [Em, sub_nonneg, one_le_div hn']
      calc (n : ℝ) = ∑ j : Fin n, (-z j + 1) := by simp [Finset.sum_add_distrib, hzneg_sum]
        _ ≤ ∑ j : Fin n, Real.exp (-z j) := Finset.sum_le_sum fun j _ => Real.add_one_le_exp (-z j)
    · simp only [Em]
      rw [sub_le_iff_le_add, div_le_iff₀ hn']
      calc ∑ j : Fin n, Real.exp (-z j) ≤ ∑ j : Fin n, (1 + -z j + (-z j) ^ 2) :=
            Finset.sum_le_sum fun j _ => exp_le_one_add_sq_small (by simpa using hsmall j)
        _ = (n : ℝ) + ∑ j : Fin n, (z j) ^ 2 := by
            simp [Finset.sum_add_distrib, hzneg_sum]
        _ ≤ (n : ℝ) + r ^ 2 * (n : ℝ) := by
            have : (∑ j : Fin n, (z j) ^ 2) / (n : ℝ) ≤ r ^ 2 := hS2_le
            rw [div_le_iff₀ hn'] at this; linarith only [this]
        _ = (r ^ 2 + 1) * (n : ℝ) := by ring
  set Cavg : ℝ := (Ep + Em) / 2
  set Davg : ℝ := (Ep - Em) / 2
  have hCavg_taylor : |Cavg - (S2 / 2 + S4 / 24)| ≤ r ^ 6 := by
    have heq : Cavg - (S2 / 2 + S4 / 24) =
        (∑ j : Fin n, (Real.cosh (z j) - 1 - (z j) ^ 2 / 2 - (z j) ^ 4 / 24)) / (n : ℝ) := by
      simp only [Cavg, Ep, Em, S2, S4, Real.cosh_eq]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hn'.ne']; ring
    rw [heq, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ j : Fin n, (Real.cosh (z j) - 1 - (z j) ^ 2 / 2 - (z j) ^ 4 / 24)|
        ≤ ∑ j : Fin n, |Real.cosh (z j) - 1 - (z j) ^ 2 / 2 - (z j) ^ 4 / 24| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, r ^ 6 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hb := cosh_taylor_small (hsmall j)
          rw [abs_of_nonneg hb.1]
          have hpow : (z j) ^ 6 ≤ r ^ 6 := by
            rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, ← sq_abs, ← pow_mul]
            exact pow_le_pow_left₀ (abs_nonneg _) (hz_le_r j) 6
          linarith only [hb.2, hpow]
      _ = r ^ 6 * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hDavg_taylor : |Davg - S3 / 6| ≤ r ^ 5 := by
    have heq : Davg - S3 / 6 =
        (∑ j : Fin n, (Real.sinh (z j) - z j - (z j) ^ 3 / 6)) / (n : ℝ) := by
      simp only [Davg, Ep, Em, S3, Real.sinh_eq]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hz_sum]
      field_simp [hn'.ne']; ring
    rw [heq, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ j : Fin n, (Real.sinh (z j) - z j - (z j) ^ 3 / 6)|
        ≤ ∑ j : Fin n, |Real.sinh (z j) - z j - (z j) ^ 3 / 6| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, r ^ 5 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact le_trans (sinh_taylor_small (hsmall j)) (pow_le_pow_left₀ (abs_nonneg _) (hz_le_r j) 5)
      _ = r ^ 5 * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hr_sq : r ^ 2 ≤ 1 / 16 := by nlinarith only [hr_nonneg, hr_le_quarter]
  have hCavg_le : 0 ≤ Cavg ∧ Cavg ≤ r ^ 2 := by
    simp only [Cavg]
    exact ⟨by linarith only [hEp_bounds.1, hEm_bounds.1], by linarith only [hEp_bounds.2, hEm_bounds.2]⟩
  have hDavg_le : |Davg| ≤ r ^ 3 := by
    have htri : |Davg| ≤ |Davg - S3 / 6| + |S3 / 6| := by
      simpa [sub_add_cancel] using abs_add_le (Davg - S3 / 6) (S3 / 6)
    have hS3' : |S3 / 6| ≤ r ^ 3 / 6 := by
      rw [abs_div, show |(6 : ℝ)| = 6 by norm_num]; linarith only [hS3_le]
    have hr5 : r ^ 5 ≤ r ^ 3 / 16 := by
      calc r ^ 5 = r ^ 2 * r ^ 3 := by ring
        _ ≤ (1 / 16) * r ^ 3 := mul_le_mul_of_nonneg_right hr_sq (pow_nonneg hr_nonneg 3)
        _ = r ^ 3 / 16 := by ring
    linarith only [hDavg_taylor, htri, hS3', hr5, pow_nonneg hr_nonneg 3]
  have hsq_even : |(Ep ^ 2 + Em ^ 2) / 4 - S2 ^ 2 / 8| ≤ 2 * r ^ 6 := by
    have hid : (Ep ^ 2 + Em ^ 2) / 4 - S2 ^ 2 / 8 =
        (Cavg - S2 / 2) * (Cavg + S2 / 2) / 2 + Davg ^ 2 / 2 := by
      simp only [Cavg, Davg]; ring
    rw [hid]
    have hdiff : |Cavg - S2 / 2| ≤ r ^ 4 := by
      have htri : |Cavg - S2 / 2| ≤ |Cavg - (S2 / 2 + S4 / 24)| + |S4 / 24| := by
        have : Cavg - S2 / 2 = (Cavg - (S2 / 2 + S4 / 24)) + S4 / 24 := by ring
        rw [this]; exact abs_add_le _ _
      have hS4' : |S4 / 24| ≤ r ^ 4 / 24 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ S4 / 24)]; linarith only [hS4_le]
      have hr6 : r ^ 6 ≤ r ^ 4 / 16 := by
        calc r ^ 6 = r ^ 2 * r ^ 4 := by ring
          _ ≤ (1 / 16) * r ^ 4 := mul_le_mul_of_nonneg_right hr_sq (pow_nonneg hr_nonneg 4)
          _ = r ^ 4 / 16 := by ring
      linarith only [hCavg_taylor, htri, hS4', hr6, pow_nonneg hr_nonneg 4]
    have hsum : |Cavg + S2 / 2| ≤ 2 * r ^ 2 := by
      rw [abs_of_nonneg (by linarith only [hCavg_le.1, hS2_nonneg])]; linarith only [hCavg_le.2, hS2_le, sq_nonneg r]
    have hprod : |(Cavg - S2 / 2) * (Cavg + S2 / 2) / 2| ≤ r ^ 6 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_mul]
      have hmul := mul_le_mul hdiff hsum (abs_nonneg _) (pow_nonneg hr_nonneg 4)
      have heq : r ^ 4 * (2 * r ^ 2) = 2 * r ^ 6 := by ring
      linarith only [hmul, heq]
    have hD2 : |Davg ^ 2 / 2| ≤ r ^ 6 / 2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ Davg ^ 2 / 2)]
      have hmul := mul_le_mul hDavg_le hDavg_le (abs_nonneg Davg) (pow_nonneg hr_nonneg 3)
      rw [← sq, sq_abs] at hmul
      have heq : r ^ 3 * r ^ 3 = r ^ 6 := by ring
      linarith only [hmul, heq]
    have htri := abs_add_le ((Cavg - S2 / 2) * (Cavg + S2 / 2) / 2) (Davg ^ 2 / 2)
    linarith only [htri, hprod, hD2, pow_nonneg hr_nonneg 6]
  have hsq_odd : |(Ep ^ 2 - Em ^ 2) / 4| ≤ r ^ 5 := by
    have hid : (Ep ^ 2 - Em ^ 2) / 4 = Cavg * Davg := by simp only [Cavg, Davg]; ring
    rw [hid, abs_mul, abs_of_nonneg hCavg_le.1]
    have hmul := mul_le_mul hCavg_le.2 hDavg_le (abs_nonneg Davg) (pow_nonneg hr_nonneg 2)
    have heq : r ^ 2 * r ^ 3 = r ^ 5 := by ring
    linarith only [hmul, heq]
  exact ⟨hS2_le, hS3_le, hS4_le, hEp_bounds, hEm_bounds, hCavg_taylor, hDavg_taylor, hsq_even, hsq_odd⟩

private lemma inner_AB_bounds {n : ℕ} (hn : 0 < n) {m p : ℝ} (hm : 1 ≤ m) (hp : |p| ≤ 1)
    {z : Fin n → ℝ} (hz_sum : ∑ j : Fin n, z j = 0) (hsmall : ∀ j : Fin n, |z j| ≤ 1 / 4)
    {r : ℝ} (hr_nonneg : 0 ≤ r) (hr_le_quarter : r ≤ 1 / 4) (hz_le_r : ∀ j : Fin n, |z j| ≤ r) :
    let S2 : ℝ := (∑ j : Fin n, (z j) ^ 2) / (n : ℝ)
    let S3 : ℝ := (∑ j : Fin n, (z j) ^ 3) / (n : ℝ)
    let S4 : ℝ := (∑ j : Fin n, (z j) ^ 4) / (n : ℝ)
    let A : ℝ := m * (S2 / 2 - (logAvgExp z + logAvgExp (fun j => -z j)) / 2)
    let Bo : ℝ := -m * p * ((logAvgExp z - logAvgExp (fun j => -z j)) / 2)
    let A0 : ℝ := -m * (S4 / 24 - S2 ^ 2 / 8)
    let B0 : ℝ := -m * p * (S3 / 6)
    |A - A0| ≤ 4 * m * r ^ 6 ∧ |A| ≤ 2 * m * r ^ 4 ∧
    |Bo - B0| ≤ 3 * m * r ^ 5 ∧ |B0| ≤ m * r ^ 3 ∧ |Bo| ≤ m * r ^ 3 := by
  intro S2 S3 S4 A Bo A0 B0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := by linarith only [hm]
  set Ep : ℝ := (∑ j : Fin n, Real.exp (z j)) / (n : ℝ) - 1
  set Em : ℝ := (∑ j : Fin n, Real.exp (-z j)) / (n : ℝ) - 1
  obtain ⟨hS2_le, hS3_le, hS4_le, hEp_bounds, hEm_bounds, hCavg_taylor, hDavg_taylor, hsq_even, hsq_odd⟩ :=
    inner_CD_bounds hn hz_sum hsmall hr_nonneg hr_le_quarter hz_le_r
  have hS2_nonneg : 0 ≤ S2 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn'.le
  have hS4_nonneg : 0 ≤ S4 := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hn'.le
  have hlogp := log_one_add_taylor hEp_bounds.1
  have hlogm := log_one_add_taylor hEm_bounds.1
  have hlog_eq_p : logAvgExp z = Real.log (1 + Ep) := by unfold logAvgExp; simp only [Ep]; ring_nf
  have hlog_eq_m : logAvgExp (fun j => -z j) = Real.log (1 + Em) := by
    unfold logAvgExp; simp only [Em]; ring_nf
  have hEp3 : Ep ^ 3 ≤ r ^ 6 := by
    calc Ep ^ 3 ≤ (r ^ 2) ^ 3 := pow_le_pow_left₀ hEp_bounds.1 hEp_bounds.2 3
      _ = r ^ 6 := by ring
  have hEm3 : Em ^ 3 ≤ r ^ 6 := by
    calc Em ^ 3 ≤ (r ^ 2) ^ 3 := pow_le_pow_left₀ hEm_bounds.1 hEm_bounds.2 3
      _ = r ^ 6 := by ring
  have hA_diff : |A - A0| ≤ 4 * m * r ^ 6 := by
    have heven : |(logAvgExp z + logAvgExp (fun j => -z j)) / 2 - (S2 / 2 + S4 / 24 - S2 ^ 2 / 8)| ≤ 4 * r ^ 6 := by
      set rp := Real.log (1 + Ep) - (Ep - Ep ^ 2 / 2)
      set rm := Real.log (1 + Em) - (Em - Em ^ 2 / 2)
      have hid : (logAvgExp z + logAvgExp (fun j => -z j)) / 2 - (S2 / 2 + S4 / 24 - S2 ^ 2 / 8) =
          ((Ep + Em) / 2 - (S2 / 2 + S4 / 24)) - ((Ep ^ 2 + Em ^ 2) / 4 - S2 ^ 2 / 8) + (rp + rm) / 2 := by
        rw [hlog_eq_p, hlog_eq_m]; simp only [rp, rm]; ring
      rw [hid]
      have hrp : |rp| ≤ r ^ 6 := by rw [abs_of_nonneg hlogp.1]; linarith only [hlogp.2, hEp3]
      have hrm : |rm| ≤ r ^ 6 := by rw [abs_of_nonneg hlogm.1]; linarith only [hlogm.2, hEm3]
      have hrpm : |(rp + rm) / 2| ≤ r ^ 6 := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith only [abs_add_le rp rm, hrp, hrm]
      have h1 := abs_add_le (((Ep + Em) / 2 - (S2 / 2 + S4 / 24)) - ((Ep ^ 2 + Em ^ 2) / 4 - S2 ^ 2 / 8)) ((rp + rm) / 2)
      have h2 := abs_sub ((Ep + Em) / 2 - (S2 / 2 + S4 / 24)) ((Ep ^ 2 + Em ^ 2) / 4 - S2 ^ 2 / 8)
      linarith only [h1, h2, hCavg_taylor, hsq_even, hrpm]
    have hAA0 : A - A0 = -m * ((logAvgExp z + logAvgExp (fun j => -z j)) / 2 - (S2 / 2 + S4 / 24 - S2 ^ 2 / 8)) := by
      simp only [A, A0]; ring
    rw [hAA0, abs_mul, abs_neg, abs_of_pos hm_pos]
    have hmul := mul_le_mul_of_nonneg_left heven hm_pos.le
    linarith only [hmul]
  have hA_le : |A| ≤ 2 * m * r ^ 4 := by
    have hA0_le : |A0| ≤ m * r ^ 4 := by
      simp only [A0, abs_mul, abs_neg, abs_of_pos hm_pos]
      have h1 : |S4 / 24 - S2 ^ 2 / 8| ≤ r ^ 4 := by
        have htri := abs_sub (S4 / 24) (S2 ^ 2 / 8)
        rw [abs_of_nonneg (by positivity : 0 ≤ S4 / 24), abs_of_nonneg (by positivity : 0 ≤ S2 ^ 2 / 8)] at htri
        have hS2sq : S2 ^ 2 ≤ r ^ 4 := by
          calc S2 ^ 2 ≤ (r ^ 2) ^ 2 := pow_le_pow_left₀ hS2_nonneg hS2_le 2
            _ = r ^ 4 := by ring
        linarith only [htri, hS4_le, hS2sq, pow_nonneg hr_nonneg 4]
      exact mul_le_mul_of_nonneg_left h1 hm_pos.le
    have htri : |A| ≤ |A - A0| + |A0| := by simpa [sub_add_cancel] using abs_add_le (A - A0) A0
    have hr6 : 4 * m * r ^ 6 ≤ m * r ^ 4 := by
      have hsq : 4 * r ^ 2 ≤ 1 := by nlinarith only [hr_nonneg, hr_le_quarter]
      calc 4 * m * r ^ 6 = (4 * r ^ 2) * (m * r ^ 4) := by ring
        _ ≤ 1 * (m * r ^ 4) := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = m * r ^ 4 := one_mul _
    linarith only [htri, hA_diff, hA0_le, hr6]
  have hmp : m * |p| ≤ m := by
    calc m * |p| ≤ m * 1 := mul_le_mul_of_nonneg_left hp hm_pos.le
      _ = m := mul_one m
  have hBo_diff : |Bo - B0| ≤ 3 * m * r ^ 5 := by
    have hodd : |(logAvgExp z - logAvgExp (fun j => -z j)) / 2 - S3 / 6| ≤ 3 * r ^ 5 := by
      set rp := Real.log (1 + Ep) - (Ep - Ep ^ 2 / 2)
      set rm := Real.log (1 + Em) - (Em - Em ^ 2 / 2)
      have hid : (logAvgExp z - logAvgExp (fun j => -z j)) / 2 - S3 / 6 =
          ((Ep - Em) / 2 - S3 / 6) - (Ep ^ 2 - Em ^ 2) / 4 + (rp - rm) / 2 := by
        rw [hlog_eq_p, hlog_eq_m]; simp only [rp, rm]; ring
      rw [hid]
      have hrp : |rp| ≤ r ^ 6 := by rw [abs_of_nonneg hlogp.1]; linarith only [hlogp.2, hEp3]
      have hrm : |rm| ≤ r ^ 6 := by rw [abs_of_nonneg hlogm.1]; linarith only [hlogm.2, hEm3]
      have hrpm : |(rp - rm) / 2| ≤ r ^ 5 := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        have hr6 : r ^ 6 ≤ r ^ 5 := by
          calc r ^ 6 = r ^ 5 * r := by ring
            _ ≤ r ^ 5 * 1 := mul_le_mul_of_nonneg_left (by linarith only [hr_le_quarter]) (pow_nonneg hr_nonneg 5)
            _ = r ^ 5 := mul_one _
        linarith only [abs_sub rp rm, hrp, hrm, hr6]
      have h1 := abs_add_le (((Ep - Em) / 2 - S3 / 6) - (Ep ^ 2 - Em ^ 2) / 4) ((rp - rm) / 2)
      have h2 := abs_sub ((Ep - Em) / 2 - S3 / 6) ((Ep ^ 2 - Em ^ 2) / 4)
      linarith only [h1, h2, hDavg_taylor, hsq_odd, hrpm]
    have hBB0 : Bo - B0 = -m * p * ((logAvgExp z - logAvgExp (fun j => -z j)) / 2 - S3 / 6) := by
      simp only [Bo, B0]; ring
    rw [hBB0, abs_mul, abs_mul, abs_neg, abs_of_pos hm_pos]
    calc m * |p| * |(logAvgExp z - logAvgExp (fun j => -z j)) / 2 - S3 / 6|
        ≤ m * (3 * r ^ 5) := mul_le_mul hmp hodd (abs_nonneg _) hm_pos.le
      _ = 3 * m * r ^ 5 := by ring
  have hB0' : |B0| ≤ m * r ^ 3 / 6 := by
    simp only [B0, abs_mul, abs_neg, abs_of_pos hm_pos, abs_div, show |(6 : ℝ)| = 6 by norm_num]
    have h1 := mul_le_mul hmp hS3_le (abs_nonneg S3) hm_pos.le
    linarith only [h1, show m * |p| * (|S3| / 6) = (m * |p| * |S3|) / 6 by ring]
  have hB0_le : |B0| ≤ m * r ^ 3 := by
    linarith only [hB0', show (0 : ℝ) ≤ m * r ^ 3 by positivity]
  have hBo_le : |Bo| ≤ m * r ^ 3 := by
    have htri : |Bo| ≤ |Bo - B0| + |B0| := by simpa [sub_add_cancel] using abs_add_le (Bo - B0) B0
    have hr5 : 3 * m * r ^ 5 ≤ 3 / 16 * (m * r ^ 3) := by
      have hsq : 3 * r ^ 2 ≤ 3 / 16 := by nlinarith only [hr_nonneg, hr_le_quarter]
      calc 3 * m * r ^ 5 = (3 * r ^ 2) * (m * r ^ 3) := by ring
        _ ≤ (3 / 16) * (m * r ^ 3) := mul_le_mul_of_nonneg_right hsq (by positivity)
    linarith only [htri, hBo_diff, hB0', hr5, show (0 : ℝ) ≤ m * r ^ 3 by positivity]
  exact ⟨hA_diff, hA_le, hBo_diff, hB0_le, hBo_le⟩

private lemma inner_quad_exp_bounds {n : ℕ} (hn : 0 < n) {m p : ℝ} (hm : 1 ≤ m) (hp : |p| ≤ 1)
    {g : Fin n → ℝ} (hg : g ∈ innerSet n m) :
    let z : Fin n → ℝ := fun j => Real.sqrt ((n : ℝ) / m) * centered g j
    let A : ℝ := m * (((∑ j : Fin n, (z j) ^ 2) / (n : ℝ)) / 2 -
      (logAvgExp z + logAvgExp (fun j => -z j)) / 2)
    let Bo : ℝ := (-m) * p * ((logAvgExp z - logAvgExp (fun j => -z j)) / 2)
    Real.exp A * Real.cosh Bo ≤ Real.exp ((∑ j : Fin n, (g j) ^ 2) / 4) ∧
    1 + Real.exp A ≤ 2 * Real.exp ((∑ j : Fin n, (g j) ^ 2) / 4) := by
  intro z A Bo
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := by linarith only [hm]
  have hsmall : ∀ j : Fin n, |z j| ≤ 1 / 4 := hg
  have hz_sum : ∑ j : Fin n, z j = 0 := by
    simp only [z, ← Finset.mul_sum, sum_centered hn, mul_zero]
  have hzneg_sum : ∑ j : Fin n, -z j = 0 := by simp [Finset.sum_neg_distrib, hz_sum]
  set S2 : ℝ := (∑ j : Fin n, (z j) ^ 2) / (n : ℝ)
  have hquad_pos : (1 / 4) * S2 ≤ logAvgExp z := logAvgExp_ge_quad_small hn hz_sum hsmall
  have hquad_neg : (1 / 4) * S2 ≤ logAvgExp (fun j => -z j) := by
    have h := logAvgExp_ge_quad_small hn hzneg_sum (fun j => by simpa using hsmall j)
    simpa [neg_sq] using h
  have hS2_u : m * S2 = ∑ j : Fin n, (centered g j) ^ 2 := by
    simp only [S2, z]
    have hsq : ∀ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered g j) ^ 2 =
        ((n : ℝ) / m) * (centered g j) ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp_rw [hsq, ← Finset.mul_sum]
    field_simp [hn'.ne', hm_pos.ne']
  have hA_plus_Bo : A + Bo ≤ (∑ j : Fin n, (g j) ^ 2) / 4 := by
    have hFp_lb : (1 / 4) * S2 ≤ Fp p z := by
      have hp1 : 0 ≤ (1 + p) / 2 := by linarith only [(abs_le.mp hp).1]
      have hp2 : 0 ≤ (1 - p) / 2 := by linarith only [(abs_le.mp hp).2]
      unfold Fp
      have h1 := mul_le_mul_of_nonneg_left hquad_pos hp1
      have h2 := mul_le_mul_of_nonneg_left hquad_neg hp2
      linarith only [h1, h2]
    have heq : A + Bo = m * (S2 / 2 - Fp p z) := by simp only [A, Bo, Fp]; ring
    rw [heq]
    have h1 : m * (S2 / 2 - Fp p z) ≤ m * (S2 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hFp_lb]) hm_pos.le
    have h2 := sum_centered_sq_le hn g
    linarith only [h1, h2, hS2_u]
  have hA_minus_Bo : A - Bo ≤ (∑ j : Fin n, (g j) ^ 2) / 4 := by
    have hFp_lb : (1 / 4) * S2 ≤ Fp (-p) z := by
      have hp1 : 0 ≤ (1 + -p) / 2 := by linarith only [(abs_le.mp hp).2]
      have hp2 : 0 ≤ (1 - -p) / 2 := by linarith only [(abs_le.mp hp).1]
      unfold Fp
      have h1 := mul_le_mul_of_nonneg_left hquad_pos hp1
      have h2 := mul_le_mul_of_nonneg_left hquad_neg hp2
      linarith only [h1, h2]
    have heq : A - Bo = m * (S2 / 2 - Fp (-p) z) := by simp only [A, Bo, Fp]; ring
    rw [heq]
    have h1 : m * (S2 / 2 - Fp (-p) z) ≤ m * (S2 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hFp_lb]) hm_pos.le
    have h2 := sum_centered_sq_le hn g
    linarith only [h1, h2, hS2_u]
  constructor
  · rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
    have h1 := Real.exp_le_exp.mpr hA_plus_Bo
    have h2 := Real.exp_le_exp.mpr (by linarith only [hA_minus_Bo] : A + -Bo ≤ (∑ j : Fin n, (g j) ^ 2) / 4)
    linarith only [h1, h2]
  · have hA_ub : A ≤ (∑ j : Fin n, (g j) ^ 2) / 4 := by linarith only [hA_plus_Bo, hA_minus_Bo]
    have h1 := Real.exp_le_exp.mpr hA_ub
    have h2 : (1 : ℝ) ≤ Real.exp ((∑ j : Fin n, (g j) ^ 2) / 4) :=
      Real.one_le_exp (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    linarith only [h1, h2]

private lemma inner_approxPoly_eq {n : ℕ} (hn : 0 < n) {m p : ℝ} (hm : 1 ≤ m) (g : Fin n → ℝ) :
    let z : Fin n → ℝ := fun j => Real.sqrt ((n : ℝ) / m) * centered g j
    let S2 : ℝ := (∑ j : Fin n, (z j) ^ 2) / (n : ℝ)
    let S3 : ℝ := (∑ j : Fin n, (z j) ^ 3) / (n : ℝ)
    let S4 : ℝ := (∑ j : Fin n, (z j) ^ 4) / (n : ℝ)
    approxPoly n m p g = 1 + (-m * (S4 / 24 - S2 ^ 2 / 8)) + (-m * p * (S3 / 6)) ^ 2 / 2 := by
  intro z S2 S3 S4
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := by linarith only [hm]
  unfold approxPoly
  have hS2_eq : S2 = (∑ j : Fin n, (centered g j) ^ 2) / m := by
    simp only [S2, z]
    have hsq : ∀ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered g j) ^ 2 =
        ((n : ℝ) / m) * (centered g j) ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp_rw [hsq, ← Finset.mul_sum]
    field_simp [hn'.ne', hm_pos.ne']
  have hS4_eq : S4 = ((n : ℝ) / m ^ 2) * ∑ j : Fin n, (centered g j) ^ 4 := by
    simp only [S4, z]
    have h4 : ∀ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered g j) ^ 4 =
        ((n : ℝ) / m) ^ 2 * (centered g j) ^ 4 := fun j => by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    simp_rw [h4, ← Finset.mul_sum]
    field_simp [hn'.ne', hm_pos.ne']
  have hS3_sq : S3 ^ 2 = ((n : ℝ) / m ^ 3) * (∑ j : Fin n, (centered g j) ^ 3) ^ 2 := by
    simp only [S3, z]
    have h3 : ∀ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered g j) ^ 3 =
        Real.sqrt ((n : ℝ) / m) * (((n : ℝ) / m) * (centered g j) ^ 3) := fun j => by
      rw [mul_pow, show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one,
        Real.sq_sqrt (by positivity)]
      ring
    simp_rw [h3, ← Finset.mul_sum]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hn'.ne', hm_pos.ne']
  have hB0_sq : (-m * p * (S3 / 6)) ^ 2 / 2 = m ^ 2 * p ^ 2 * S3 ^ 2 / 72 := by ring
  rw [hB0_sq, hS2_eq, hS4_eq, hS3_sq]
  field_simp [hm_pos.ne']
  ring

private lemma inner_pointwise_error {n : ℕ} (hn : 0 < n) {m p : ℝ} (hm : 1 ≤ m) (hp : |p| ≤ 1)
    {g : Fin n → ℝ} (hg : g ∈ innerSet n m) :
    let z : Fin n → ℝ := fun j => Real.sqrt ((n : ℝ) / m) * centered g j
    let A : ℝ := m * (((∑ j : Fin n, (z j) ^ 2) / (n : ℝ)) / 2 -
      (logAvgExp z + logAvgExp (fun j => -z j)) / 2)
    let Bo : ℝ := (-m) * p * ((logAvgExp z - logAvgExp (fun j => -z j)) / 2)
    |Real.exp A * Real.cosh Bo - approxPoly n m p g| * stdGauss n g ≤
      ((15 * (n : ℝ) ^ 7) / m ^ 2) * (1 + (∑ j : Fin n, |g j|) ^ 14) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) := by
  intro z A Bo
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : 0 < m := by linarith only [hm]
  have hsmall : ∀ j : Fin n, |z j| ≤ 1 / 4 := hg
  have hz_sum : ∑ j : Fin n, z j = 0 := by
    simp only [z, ← Finset.mul_sum, sum_centered hn, mul_zero]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set r : ℝ := Finset.univ.sup' hne (fun j => |z j|)
  have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg (z ⟨0, hn⟩))
    (Finset.le_sup' (f := fun j => |z j|) (Finset.mem_univ ⟨0, hn⟩))
  have hr_le_quarter : r ≤ 1 / 4 := Finset.sup'_le hne _ fun j _ => hsmall j
  have hz_le_r : ∀ j : Fin n, |z j| ≤ r := fun j =>
    Finset.le_sup' (f := fun j => |z j|) (Finset.mem_univ j)
  set S2 : ℝ := (∑ j : Fin n, (z j) ^ 2) / (n : ℝ)
  set S3 : ℝ := (∑ j : Fin n, (z j) ^ 3) / (n : ℝ)
  set S4 : ℝ := (∑ j : Fin n, (z j) ^ 4) / (n : ℝ)
  set A0 : ℝ := -m * (S4 / 24 - S2 ^ 2 / 8)
  set B0 : ℝ := -m * p * (S3 / 6)
  obtain ⟨hA_diff, hA_le, hBo_diff, hB0_le, hBo_le⟩ :=
    inner_AB_bounds hn hm hp hz_sum hsmall hr_nonneg hr_le_quarter hz_le_r
  obtain ⟨hE_ub, hEA_ub⟩ := inner_quad_exp_bounds hn hm hp hg
  have happrox_eq : approxPoly n m p g = 1 + A0 + B0 ^ 2 / 2 :=
    inner_approxPoly_eq hn hm g
  set S : ℝ := ∑ j : Fin n, |g j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr_sq_le : r ^ 2 ≤ ((n : ℝ) / m) * S ^ 2 := by
    obtain ⟨jm, _, hjm⟩ := Finset.exists_mem_eq_sup' hne (fun j => |z j|)
    have h1 : r ^ 2 = (z jm) ^ 2 := by simp only [r, hjm, sq_abs]
    rw [h1]
    have h2 : (z jm) ^ 2 = ((n : ℝ) / m) * (centered g jm) ^ 2 := by
      dsimp only [z]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (centered g jm) ^ 2 ≤ ∑ j : Fin n, (centered g j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin n => (centered g j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ jm)
      _ ≤ ∑ j : Fin n, (g j) ^ 2 := sum_centered_sq_le hn g
      _ = ∑ j : Fin n, |g j| ^ 2 := Finset.sum_congr rfl fun j _ => (sq_abs _).symm
      _ ≤ ∑ j : Fin n, |g j| * S := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i : Fin n => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
            (abs_nonneg _)
      _ = S ^ 2 := by rw [← Finset.sum_mul, sq]
  have hr_pow : ∀ k : ℕ, r ^ (2 * k) ≤ ((n : ℝ) / m) ^ k * S ^ (2 * k) := fun k => by
    calc r ^ (2 * k) = (r ^ 2) ^ k := pow_mul r 2 k
      _ ≤ (((n : ℝ) / m) * S ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg r) hr_sq_le k
      _ = ((n : ℝ) / m) ^ k * S ^ (2 * k) := by rw [mul_pow, ← pow_mul]
  have hS_pow14 : ∀ k : ℕ, k ≤ 14 → S ^ k ≤ 1 + S ^ 14 := fun k hk => by
    by_cases hS1 : S ≤ 1
    · linarith only [pow_le_one₀ hS hS1 (n := k), pow_nonneg hS 14]
    · push Not at hS1
      linarith only [pow_le_pow_right₀ hS1.le hk]
  have hn_pow7 : ∀ k : ℕ, k ≤ 7 → (n : ℝ) ^ k ≤ (n : ℝ) ^ 7 := fun k hk =>
    pow_le_pow_right₀ hn1 hk
  have hm_pow_le : ∀ k : ℕ, 2 ≤ k → 1 / m ^ k ≤ 1 / m ^ 2 := fun k hk =>
    one_div_le_one_div_of_le (pow_pos hm_pos 2) (pow_le_pow_right₀ hm hk)
  have hdecomp : Real.exp A * Real.cosh Bo - approxPoly n m p g =
      Real.exp A * (Real.cosh Bo - 1 - Bo ^ 2 / 2) +
      (Real.exp A - 1 - A) * (1 + Bo ^ 2 / 2) +
      (1 / 2) * A * Bo ^ 2 +
      (A - A0) +
      (1 / 2) * (Bo - B0) * (Bo + B0) := by
    rw [happrox_eq]; ring
  set Gq := Real.exp ((∑ j : Fin n, (g j) ^ 2) / 4)
  have hGq1 : (1 : ℝ) ≤ Gq :=
    Real.one_le_exp (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  have hm2r8 : m ^ 2 * r ^ 8 ≤ ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by
    have h1 : m ^ 2 * r ^ 8 ≤ ((n : ℝ) ^ 4 / m ^ 2) * S ^ 8 := by
      calc m ^ 2 * r ^ 8 ≤ m ^ 2 * (((n : ℝ) / m) ^ 4 * S ^ 8) := by gcongr; simpa using hr_pow 4
        _ = ((n : ℝ) ^ 4 / m ^ 2) * S ^ 8 := by field_simp [hm_pos.ne']
    have ha := hn_pow7 4 (by omega)
    have hb := hS_pow14 8 (by omega)
    have hdiv : (n : ℝ) ^ 4 / m ^ 2 ≤ (n : ℝ) ^ 7 / m ^ 2 := by gcongr
    exact le_trans h1 (mul_le_mul hdiv hb (pow_nonneg hS 8) (by positivity))
  have ht1 : |Real.exp A * (Real.cosh Bo - 1 - Bo ^ 2 / 2)| ≤
      ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq := by
    have hcb := cosh_sub_quad_bounds Bo
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hcb.1)]
    have h1 : Real.exp A * (Real.cosh Bo - 1 - Bo ^ 2 / 2) ≤ (Bo ^ 4 / 24) * (Real.exp A * Real.cosh Bo) := by
      have hmul := mul_le_mul_of_nonneg_left hcb.2 (Real.exp_pos A).le
      linarith only [hmul]
    have hBo4 : Bo ^ 4 ≤ m ^ 4 * r ^ 12 := by
      have hsq : Bo ^ 2 ≤ (m * r ^ 3) ^ 2 := by
        rw [← sq_abs Bo]; exact pow_le_pow_left₀ (abs_nonneg _) hBo_le 2
      calc Bo ^ 4 = (Bo ^ 2) ^ 2 := by ring
        _ ≤ ((m * r ^ 3) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ = m ^ 4 * r ^ 12 := by ring
    have hm4r12 : m ^ 4 * r ^ 12 ≤ ((n : ℝ) ^ 6 / m ^ 2) * S ^ 12 := by
      calc m ^ 4 * r ^ 12 ≤ m ^ 4 * (((n : ℝ) / m) ^ 6 * S ^ 12) := by
            gcongr; simpa using hr_pow 6
        _ = ((n : ℝ) ^ 6 / m ^ 2) * S ^ 12 := by field_simp [hm_pos.ne']
    have h12 : (n : ℝ) ^ 6 / m ^ 2 * S ^ 12 ≤ ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by
      have ha := hn_pow7 6 (by omega)
      have hb := hS_pow14 12 (by omega)
      have hdiv : (n : ℝ) ^ 6 / m ^ 2 ≤ (n : ℝ) ^ 7 / m ^ 2 := by gcongr
      exact mul_le_mul hdiv hb (pow_nonneg hS 12) (by positivity)
    calc Real.exp A * (Real.cosh Bo - 1 - Bo ^ 2 / 2)
        ≤ (Bo ^ 4 / 24) * (Real.exp A * Real.cosh Bo) := h1
      _ ≤ (Bo ^ 4) * Gq := by
          have hBo4_non : 0 ≤ Bo ^ 4 := by positivity
          have : Bo ^ 4 / 24 ≤ Bo ^ 4 := by linarith only [hBo4_non]
          exact mul_le_mul this hE_ub (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) hBo4_non
      _ ≤ ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq :=
          mul_le_mul_of_nonneg_right (by linarith only [hBo4, hm4r12, h12]) (by positivity)
  have ht2 : |(Real.exp A - 1 - A) * (1 + Bo ^ 2 / 2)| ≤
      (6 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq := by
    have heb := exp_sub_lin_bounds A
    rw [abs_of_nonneg (mul_nonneg heb.1 (by positivity))]
    have hA2 : A ^ 2 ≤ 4 * m ^ 2 * r ^ 8 := by
      have h := pow_le_pow_left₀ (abs_nonneg A) hA_le 2
      rw [sq_abs] at h
      linarith only [h, show (2 * m * r ^ 4) ^ 2 = 4 * m ^ 2 * r ^ 8 by ring]
    have hBo2 : Bo ^ 2 ≤ m ^ 2 * r ^ 6 := by
      have h := pow_le_pow_left₀ (abs_nonneg Bo) hBo_le 2
      rw [sq_abs] at h
      linarith only [h, show (m * r ^ 3) ^ 2 = m ^ 2 * r ^ 6 by ring]
    have hprod : A ^ 2 * (1 + Bo ^ 2 / 2) ≤ 4 * m ^ 2 * r ^ 8 + 2 * m ^ 4 * r ^ 14 := by
      have h1 : 1 + Bo ^ 2 / 2 ≤ 1 + m ^ 2 * r ^ 6 / 2 := by linarith only [hBo2]
      have h2 := mul_le_mul hA2 h1 (by positivity) (by positivity)
      linarith only [h2, show (4 * m ^ 2 * r ^ 8) * (1 + m ^ 2 * r ^ 6 / 2) = 4 * m ^ 2 * r ^ 8 + 2 * m ^ 4 * r ^ 14 by ring]
    have hm4r14 : m ^ 4 * r ^ 14 ≤ ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by
      have h1 : m ^ 4 * r ^ 14 ≤ ((n : ℝ) ^ 7 / m ^ 3) * S ^ 14 := by
        calc m ^ 4 * r ^ 14 ≤ m ^ 4 * (((n : ℝ) / m) ^ 7 * S ^ 14) := by gcongr; simpa using hr_pow 7
          _ = ((n : ℝ) ^ 7 / m ^ 3) * S ^ 14 := by field_simp [hm_pos.ne']
      have hm32 : (n : ℝ) ^ 7 / m ^ 3 ≤ (n : ℝ) ^ 7 / m ^ 2 := by
        have h := hm_pow_le 3 (by omega)
        have h7 : 0 ≤ (n : ℝ) ^ 7 := by positivity
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h h7
      have hb : S ^ 14 ≤ 1 + S ^ 14 := by linarith
      exact le_trans h1 (mul_le_mul hm32 hb (pow_nonneg hS 14) (by positivity))
    have hstep1 : (Real.exp A - 1 - A) * (1 + Bo ^ 2 / 2) ≤ (A ^ 2 * (1 + Bo ^ 2 / 2)) * Gq := by
      have h1 := mul_le_mul_of_nonneg_right heb.2 (by positivity : 0 ≤ 1 + Bo ^ 2 / 2)
      have h2 : A ^ 2 / 2 * (1 + Real.exp A) ≤ A ^ 2 * Gq := by
        have h := mul_le_mul_of_nonneg_left hEA_ub (by positivity : 0 ≤ A ^ 2 / 2)
        linarith only [h]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 + Bo ^ 2 / 2)
      linarith only [h1, h3]
    have hstep2 : A ^ 2 * (1 + Bo ^ 2 / 2) ≤ (6 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by
      linarith only [hprod, hm2r8, hm4r14,
        show 6 * (((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14)) = (6 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) by ring]
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right hstep2 (by positivity))
  have ht3 : |(1 / 2) * A * Bo ^ 2| ≤ ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    have hBo2 : |Bo| ^ 2 ≤ m ^ 2 * r ^ 6 := by
      have h := pow_le_pow_left₀ (abs_nonneg Bo) hBo_le 2
      linarith only [h, show (m * r ^ 3) ^ 2 = m ^ 2 * r ^ 6 by ring]
    have h1 : (1 / 2) * |A| * |Bo| ^ 2 ≤ m ^ 3 * r ^ 10 := by
      have hmul := mul_le_mul hA_le hBo2 (sq_nonneg _) (by positivity)
      linarith only [hmul, show (2 * m * r ^ 4) * (m ^ 2 * r ^ 6) = 2 * m ^ 3 * r ^ 10 by ring]
    have hm3r10 : m ^ 3 * r ^ 10 ≤ ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by
      have h2 : m ^ 3 * r ^ 10 ≤ ((n : ℝ) ^ 5 / m ^ 2) * S ^ 10 := by
        calc m ^ 3 * r ^ 10 ≤ m ^ 3 * (((n : ℝ) / m) ^ 5 * S ^ 10) := by gcongr; simpa using hr_pow 5
          _ = ((n : ℝ) ^ 5 / m ^ 2) * S ^ 10 := by field_simp [hm_pos.ne']
      have ha := hn_pow7 5 (by omega)
      have hb := hS_pow14 10 (by omega)
      have hdiv : (n : ℝ) ^ 5 / m ^ 2 ≤ (n : ℝ) ^ 7 / m ^ 2 := by gcongr
      exact le_trans h2 (mul_le_mul hdiv hb (pow_nonneg hS 10) (by positivity))
    have hnon : 0 ≤ ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by positivity
    exact le_trans (le_trans h1 hm3r10) (le_mul_of_one_le_right hnon hGq1)
  have ht4 : |A - A0| ≤ (4 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq := by
    have hmr6 : m * r ^ 6 ≤ ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by
      have h1 : m * r ^ 6 ≤ ((n : ℝ) ^ 3 / m ^ 2) * S ^ 6 := by
        calc m * r ^ 6 ≤ m * (((n : ℝ) / m) ^ 3 * S ^ 6) := by gcongr; simpa using hr_pow 3
          _ = ((n : ℝ) ^ 3 / m ^ 2) * S ^ 6 := by field_simp [hm_pos.ne']
      have ha := hn_pow7 3 (by omega)
      have hb := hS_pow14 6 (by omega)
      have hdiv : (n : ℝ) ^ 3 / m ^ 2 ≤ (n : ℝ) ^ 7 / m ^ 2 := by gcongr
      exact le_trans h1 (mul_le_mul hdiv hb (pow_nonneg hS 6) (by positivity))
    have hnon : 0 ≤ (4 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by positivity
    have hle : |A - A0| ≤ (4 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by
      have h4 := mul_le_mul_of_nonneg_left hmr6 (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [hA_diff, h4,
        show 4 * (((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14)) = (4 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) by ring,
        show 4 * (m * r ^ 6) = 4 * m * r ^ 6 by ring]
    exact le_trans hle (le_mul_of_one_le_right hnon hGq1)
  have ht5 : |(1 / 2) * (Bo - B0) * (Bo + B0)| ≤ (3 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |Bo + B0| ≤ 2 * m * r ^ 3 := by
      linarith only [abs_add_le Bo B0, hBo_le, hB0_le]
    have hprod : |Bo - B0| * |Bo + B0| ≤ 6 * m ^ 2 * r ^ 8 := by
      have h := mul_le_mul hBo_diff hsum (abs_nonneg _) (by positivity)
      linarith only [h, show (3 * m * r ^ 5) * (2 * m * r ^ 3) = 6 * m ^ 2 * r ^ 8 by ring]
    have hle : (1 / 2) * |Bo - B0| * |Bo + B0| ≤ (3 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by
      have h3 := mul_le_mul_of_nonneg_left hm2r8 (by norm_num : (0 : ℝ) ≤ 3)
      linarith only [hprod, h3,
        show 3 * (((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14)) = (3 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) by ring]
    have hnon : 0 ≤ (3 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) := by positivity
    exact le_trans hle (le_mul_of_one_le_right hnon hGq1)
  have htotal : |Real.exp A * Real.cosh Bo - approxPoly n m p g| ≤
      ((15 * (n : ℝ) ^ 7) / m ^ 2) * (1 + S ^ 14) * Gq := by
    rw [hdecomp]
    have h1 := abs_add_le
      (Real.exp A * (Real.cosh Bo - 1 - Bo ^ 2 / 2) + (Real.exp A - 1 - A) * (1 + Bo ^ 2 / 2) +
        1 / 2 * A * Bo ^ 2 + (A - A0))
      (1 / 2 * (Bo - B0) * (Bo + B0))
    have h2 := abs_add_le
      (Real.exp A * (Real.cosh Bo - 1 - Bo ^ 2 / 2) + (Real.exp A - 1 - A) * (1 + Bo ^ 2 / 2) +
        1 / 2 * A * Bo ^ 2) (A - A0)
    have h3 := abs_add_le
      (Real.exp A * (Real.cosh Bo - 1 - Bo ^ 2 / 2) + (Real.exp A - 1 - A) * (1 + Bo ^ 2 / 2))
      (1 / 2 * A * Bo ^ 2)
    have h4 := abs_add_le
      (Real.exp A * (Real.cosh Bo - 1 - Bo ^ 2 / 2)) ((Real.exp A - 1 - A) * (1 + Bo ^ 2 / 2))
    have hsum15 :
        ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq +
        (6 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq +
        ((n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq +
        (4 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq +
        (3 * (n : ℝ) ^ 7 / m ^ 2) * (1 + S ^ 14) * Gq =
        ((15 * (n : ℝ) ^ 7) / m ^ 2) * (1 + S ^ 14) * Gq := by ring
    linarith only [h1, h2, h3, h4, ht1, ht2, ht3, ht4, ht5, hsum15]
  have hmul_g := mul_le_mul_of_nonneg_right htotal (stdGauss_pos n g).le
  have hexp_comb : Gq * stdGauss n g =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin n, (g j) ^ 2) := by
    rw [stdGauss_eq]
    simp only [Gq]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  calc |Real.exp A * Real.cosh Bo - approxPoly n m p g| * stdGauss n g
      ≤ (((15 * (n : ℝ) ^ 7) / m ^ 2) * (1 + S ^ 14) * Gq) * stdGauss n g := hmul_g
    _ = ((15 * (n : ℝ) ^ 7) / m ^ 2) * (1 + S ^ 14) * (Gq * stdGauss n g) := by ring
    _ = ((15 * (n : ℝ) ^ 7) / m ^ 2) * (1 + S ^ 14) *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) := by
        rw [hexp_comb]

private lemma inner_error_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m p : ℝ, 1 ≤ m → |p| ≤ 1 →
      |(2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ g in innerSet n m, gaussIntegrand n m p g) -
        ∫ g in innerSet n m, approxPoly n m p g * stdGauss n g| ≤ C / m ^ 2 := by
  set fdom : (Fin n → ℝ) → ℝ := fun g =>
    (1 + (∑ j : Fin n, |g j|) ^ 14) *
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin n, (g j) ^ 2))
  have hfdom_int : Integrable fdom := by
    have h0 := integrable_sum_abs_pow_mul_exp_neg_sum_sq n 0 (b := 1 / 4) (by norm_num)
    have h14 := integrable_sum_abs_pow_mul_exp_neg_sum_sq n 14 (b := 1 / 4) (by norm_num)
    have heq : fdom = fun g => (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (((∑ j : Fin n, |g j|) ^ 0 * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin n, (g j) ^ 2)) +
         ((∑ j : Fin n, |g j|) ^ 14 * Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin n, (g j) ^ 2))) := by
      ext g; simp only [fdom, pow_zero]; ring
    rw [heq]
    exact (integrable_add' h0 h14).const_mul _
  have hfdom_nonneg : ∀ g : Fin n → ℝ, 0 ≤ fdom g := fun g =>
    mul_nonneg
      (by linarith [pow_nonneg (Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => abs_nonneg (g j))) 14])
      (by positivity)
  set C : ℝ := 15 * (n : ℝ) ^ 7 * ∫ g : Fin n → ℝ, fdom g
  refine ⟨C, mul_nonneg (by positivity) (integral_nonneg hfdom_nonneg), fun m p hm hp => ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := by linarith
  let A_fn : (Fin n → ℝ) → ℝ := fun g =>
    let z : Fin n → ℝ := fun j => Real.sqrt ((n : ℝ) / m) * centered g j;
    m * (((∑ j : Fin n, (z j) ^ 2) / (n : ℝ)) / 2 -
      (logAvgExp z + logAvgExp (fun j => -z j)) / 2)
  let Bo_fn : (Fin n → ℝ) → ℝ := fun g =>
    let z : Fin n → ℝ := fun j => Real.sqrt ((n : ℝ) / m) * centered g j;
    (-m) * p * ((logAvgExp z - logAvgExp (fun j => -z j)) / 2)
  have hgi_eq_pos : ∀ g : Fin n → ℝ,
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p g =
        Real.exp (A_fn g + Bo_fn g) * stdGauss n g := by
    intro g
    rw [stdGauss_eq]
    unfold gaussIntegrand
    have hS2_u : m * ((∑ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered g j) ^ 2) / (n : ℝ)) =
        ∑ j : Fin n, (centered g j) ^ 2 := by
      have hsq : ∀ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered g j) ^ 2 =
          ((n : ℝ) / m) * (centered g j) ^ 2 := fun j => by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      simp_rw [hsq, ← Finset.mul_sum]
      field_simp [hn'.ne', hm_pos.ne']
    have hexp_arg : A_fn g + Bo_fn g + -((∑ j : Fin n, (g j) ^ 2) / 2) =
        -((n : ℝ) / 2) * (mean g) ^ 2 -
          m * Fp p (fun j => Real.sqrt ((n : ℝ) / m) * centered g j) := by
      have hAB : A_fn g + Bo_fn g =
          (∑ j : Fin n, (centered g j) ^ 2) / 2 -
            m * Fp p (fun j => Real.sqrt ((n : ℝ) / m) * centered g j) := by
        simp only [A_fn, Bo_fn, Fp]
        have : m * ((∑ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered g j) ^ 2) / (n : ℝ) / 2) =
            (∑ j : Fin n, (centered g j) ^ 2) / 2 := by linarith [hS2_u]
        linarith
      rw [hAB, sum_sq_eq_mean_sq_add_centered_sq hn g]
      ring
    rw [mul_left_comm, ← Real.exp_add, hexp_arg]
  have hgi_eq_neg : ∀ g : Fin n → ℝ,
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p (-g) =
        Real.exp (A_fn g - Bo_fn g) * stdGauss n g := by
    intro g
    rw [hgi_eq_pos (-g)]
    have hcent_neg : ∀ j : Fin n, centered (-g) j = -centered g j := fun j => by
      unfold centered mean; simp [Finset.sum_neg_distrib, neg_div]; ring
    have hz_neg : (fun j : Fin n => Real.sqrt ((n : ℝ) / m) * centered (-g) j) =
        fun j => -(Real.sqrt ((n : ℝ) / m) * centered g j) := by
      ext j; rw [hcent_neg j, mul_neg]
    have hneg_neg : (fun j : Fin n => -(Real.sqrt ((n : ℝ) / m) * centered (-g) j)) =
        fun j => Real.sqrt ((n : ℝ) / m) * centered g j := by
      ext j; rw [hcent_neg j, mul_neg, neg_neg]
    have hA_neg : A_fn (-g) = A_fn g := by
      dsimp only [A_fn]
      rw [hz_neg, hneg_neg]
      have hsum_eq : ∑ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered (-g) j) ^ 2 =
          ∑ j : Fin n, (Real.sqrt ((n : ℝ) / m) * centered g j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcent_neg j, mul_neg, neg_sq]
      rw [hsum_eq]; ring
    have hBo_neg : Bo_fn (-g) = -Bo_fn g := by
      simp only [Bo_fn, hz_neg, hneg_neg]; ring
    have hsg_neg : stdGauss n (-g) = stdGauss n g := by
      unfold stdGauss stdGauss1
      refine Finset.prod_congr rfl fun j _ => ?_; simp
    rw [hA_neg, hBo_neg, hsg_neg, sub_eq_add_neg]
  have hsymm : ∫ g in innerSet n m, (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p g =
      ∫ g in innerSet n m, (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p (-g) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))
    have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding
      (fun g => (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p g) (innerSet n m)
    rw [innerSet_neg_preimage] at hcomp
    simpa [MeasurableEquiv.neg_apply, Function.comp_def] using hcomp.symm
  have hint_pos : IntegrableOn (fun g : Fin n → ℝ => Real.exp (A_fn g + Bo_fn g) * stdGauss n g) (innerSet n m) := by
    have heq : (fun g : Fin n → ℝ => Real.exp (A_fn g + Bo_fn g) * stdGauss n g) =
        fun g => (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p g := by
      ext g; exact (hgi_eq_pos g).symm
    rw [heq]
    exact ((integrable_gaussIntegrand hn hm hp).const_mul _).integrableOn
  have hint_neg : IntegrableOn (fun g : Fin n → ℝ => Real.exp (A_fn g - Bo_fn g) * stdGauss n g) (innerSet n m) := by
    have heq : (fun g : Fin n → ℝ => Real.exp (A_fn g - Bo_fn g) * stdGauss n g) =
        fun g => (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p (-g) := by
      ext g; exact (hgi_eq_neg g).symm
    rw [heq]
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).integrableOn_comp_preimage
      (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding (s := innerSet n m)
      (f := fun g => (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p g)).mpr
      (((integrable_gaussIntegrand hn hm hp).const_mul _).integrableOn)
    rw [innerSet_neg_preimage] at hcomp
    exact hcomp
  have hcosh_eq : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ g in innerSet n m, gaussIntegrand n m p g) =
      ∫ g in innerSet n m, (Real.exp (A_fn g) * Real.cosh (Bo_fn g)) * stdGauss n g := by
    rw [← integral_const_mul]
    have h1 : ∫ g in innerSet n m, (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p g =
        ∫ g in innerSet n m, Real.exp (A_fn g + Bo_fn g) * stdGauss n g :=
      setIntegral_congr_fun (measurableSet_innerSet n m) fun g _ => hgi_eq_pos g
    have h2 : ∫ g in innerSet n m, (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p (-g) =
        ∫ g in innerSet n m, Real.exp (A_fn g - Bo_fn g) * stdGauss n g :=
      setIntegral_congr_fun (measurableSet_innerSet n m) fun g _ => hgi_eq_neg g
    have havg : ∫ g in innerSet n m, (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussIntegrand n m p g =
        (1 / 2) * ((∫ g in innerSet n m, Real.exp (A_fn g + Bo_fn g) * stdGauss n g) +
          ∫ g in innerSet n m, Real.exp (A_fn g - Bo_fn g) * stdGauss n g) := by
      linarith [hsymm, h1, h2]
    rw [havg, ← integral_add hint_pos hint_neg, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_innerSet n m) fun g _ => ?_
    rw [Real.cosh_eq, Real.exp_add, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
    ring
  have hint_cosh : IntegrableOn (fun g : Fin n → ℝ =>
      (Real.exp (A_fn g) * Real.cosh (Bo_fn g)) * stdGauss n g) (innerSet n m) := by
    have heq : (fun g : Fin n → ℝ => (Real.exp (A_fn g) * Real.cosh (Bo_fn g)) * stdGauss n g) =
        fun g => (1 / 2 : ℝ) * (Real.exp (A_fn g + Bo_fn g) * stdGauss n g +
          Real.exp (A_fn g - Bo_fn g) * stdGauss n g) := by
      ext g
      rw [Real.cosh_eq, Real.exp_add, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
      ring
    rw [heq]
    exact (integrable_add' hint_pos hint_neg).const_mul _
  have hint_poly : IntegrableOn (fun g : Fin n → ℝ => approxPoly n m p g * stdGauss n g) (innerSet n m) :=
    (integrable_approxPoly_stdGauss hn hm hp).integrableOn
  rw [hcosh_eq, ← integral_sub hint_cosh hint_poly]
  have hsub_eq : (fun g : Fin n → ℝ => (Real.exp (A_fn g) * Real.cosh (Bo_fn g)) * stdGauss n g -
      approxPoly n m p g * stdGauss n g) =
      fun g => (Real.exp (A_fn g) * Real.cosh (Bo_fn g) - approxPoly n m p g) * stdGauss n g := by
    ext g; ring
  rw [hsub_eq]
  have hint_diff : IntegrableOn (fun g : Fin n → ℝ =>
      (Real.exp (A_fn g) * Real.cosh (Bo_fn g) - approxPoly n m p g) * stdGauss n g) (innerSet n m) := by
    rw [← hsub_eq]; exact integrable_sub' hint_cosh hint_poly
  calc |∫ g in innerSet n m, (Real.exp (A_fn g) * Real.cosh (Bo_fn g) - approxPoly n m p g) * stdGauss n g|
      ≤ ∫ g in innerSet n m, |(Real.exp (A_fn g) * Real.cosh (Bo_fn g) - approxPoly n m p g) * stdGauss n g| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ g in innerSet n m, ((15 * (n : ℝ) ^ 7) / m ^ 2) * fdom g := by
        refine setIntegral_mono_on hint_diff.norm (hfdom_int.const_mul _).integrableOn
          (measurableSet_innerSet n m) fun g hg => ?_
        rw [abs_mul, abs_of_pos (stdGauss_pos n g)]
        have hpt := inner_pointwise_error hn hm hp hg
        simpa only [fdom, A_fn, Bo_fn, mul_assoc] using hpt
    _ = ((15 * (n : ℝ) ^ 7) / m ^ 2) * ∫ g in innerSet n m, fdom g := integral_const_mul _ _
    _ ≤ ((15 * (n : ℝ) ^ 7) / m ^ 2) * ∫ g : Fin n → ℝ, fdom g :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hfdom_int (Filter.Eventually.of_forall hfdom_nonneg))
          (by positivity)
    _ = C / m ^ 2 := by simp only [C]; ring

end OMA_mo_223117

theorem OMA.solution : type_of% @OMA.S_mo_223117.main := by
  intro n hn
  obtain ⟨C_in, hC_in_nonneg, hC_in⟩ := OMA_mo_223117.inner_error_bound hn
  obtain ⟨C_out, hC_out_nonneg, hC_out⟩ := OMA_mo_223117.outer_tail_bound hn
  obtain ⟨C_poly, hC_poly_nonneg, hC_poly⟩ := OMA_mo_223117.outer_poly_tail_bound hn
  refine ⟨C_in + C_out + C_poly + 1, 1, by linarith, zero_lt_one, fun x y hx hy _ => ?_⟩
  set m : ℝ := (n : ℝ) * (x + y) + 1
  set p : ℝ := (n : ℝ) * (x - y) / m
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm1 : 1 ≤ m := by simp only [m]; nlinarith
  have hm_pos : 0 < m := by linarith
  have hp_le : |p| ≤ 1 := by
    simp only [p]
    rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos, abs_mul, abs_of_pos hn']
    have hxy : |x - y| ≤ x + y := by rw [abs_le]; constructor <;> linarith
    nlinarith
  have hlead_pos : 0 < leading n x y := OMA_mo_223117.leading_pos hn hx hy
  have hmom := OMA_mo_223117.moment_eq_leading_mul_gauss hn hx hy
  have hratio : moment n x y / leading n x y =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ g : Fin n → ℝ, OMA_mo_223117.gaussIntegrand n m p g := by
    rw [hmom, mul_div_cancel_left₀ _ hlead_pos.ne']
  have hcorr : 1 + correction n x y / m =
      ∫ g : Fin n → ℝ, OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g := by
    have h := OMA_mo_223117.gaussE_approxPoly hn m p
    unfold OMA_mo_223117.gaussE at h
    unfold correction
    rw [h]
  have hsplit_g : ∫ g : Fin n → ℝ, OMA_mo_223117.gaussIntegrand n m p g =
      (∫ g in OMA_mo_223117.innerSet n m, OMA_mo_223117.gaussIntegrand n m p g) +
      ∫ g in (OMA_mo_223117.innerSet n m)ᶜ, OMA_mo_223117.gaussIntegrand n m p g :=
    (integral_add_compl (OMA_mo_223117.measurableSet_innerSet n m)
      (OMA_mo_223117.integrable_gaussIntegrand hn hm1 hp_le)).symm
  have hsplit_p : ∫ g : Fin n → ℝ, OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g =
      (∫ g in OMA_mo_223117.innerSet n m, OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g) +
      ∫ g in (OMA_mo_223117.innerSet n m)ᶜ, OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g :=
    (integral_add_compl (OMA_mo_223117.measurableSet_innerSet n m)
      (OMA_mo_223117.integrable_approxPoly_stdGauss hn hm1 hp_le)).symm
  have hdiff_eq : moment n x y / leading n x y - 1 - correction n x y / m =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (∫ g in OMA_mo_223117.innerSet n m, OMA_mo_223117.gaussIntegrand n m p g) -
        ∫ g in OMA_mo_223117.innerSet n m,
          OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g) +
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ g in (OMA_mo_223117.innerSet n m)ᶜ, OMA_mo_223117.gaussIntegrand n m p g) -
      ∫ g in (OMA_mo_223117.innerSet n m)ᶜ,
        OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g := by
    have hsub : moment n x y / leading n x y - 1 - correction n x y / m =
        moment n x y / leading n x y - (1 + correction n x y / m) := by ring
    rw [hsub, hratio, hcorr, hsplit_g, hsplit_p]
    ring
  rw [hdiff_eq]
  have hout_nonneg : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ g in (OMA_mo_223117.innerSet n m)ᶜ, OMA_mo_223117.gaussIntegrand n m p g :=
    mul_nonneg (by positivity) (setIntegral_nonneg (OMA_mo_223117.measurableSet_innerSet n m).compl
      fun _ _ => (Real.exp_pos _).le)
  have hb1 := hC_in m p hm1 hp_le
  have hb2 : |(2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ g in (OMA_mo_223117.innerSet n m)ᶜ, OMA_mo_223117.gaussIntegrand n m p g| ≤ C_out / m ^ 2 := by
    rw [abs_of_nonneg hout_nonneg]; exact hC_out m p hm1 hp_le
  have hb3 := hC_poly m p hm1 hp_le
  have htri1 := abs_sub
    (((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (∫ g in OMA_mo_223117.innerSet n m, OMA_mo_223117.gaussIntegrand n m p g) -
      ∫ g in OMA_mo_223117.innerSet n m,
        OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g) +
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ g in (OMA_mo_223117.innerSet n m)ᶜ, OMA_mo_223117.gaussIntegrand n m p g))
    (∫ g in (OMA_mo_223117.innerSet n m)ᶜ,
      OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g)
  have htri2 := abs_add_le
    ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (∫ g in OMA_mo_223117.innerSet n m, OMA_mo_223117.gaussIntegrand n m p g) -
      ∫ g in OMA_mo_223117.innerSet n m,
        OMA_mo_223117.approxPoly n m p g * OMA_mo_223117.stdGauss n g)
    ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ g in (OMA_mo_223117.innerSet n m)ᶜ, OMA_mo_223117.gaussIntegrand n m p g)
  have hpos_m2 : 0 ≤ 1 / m ^ 2 := by positivity
  have hsum_div : C_in / m ^ 2 + C_out / m ^ 2 + C_poly / m ^ 2 + 1 / m ^ 2 =
      (C_in + C_out + C_poly + 1) / m ^ 2 := by ring
  linarith
