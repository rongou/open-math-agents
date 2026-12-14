import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

namespace Track2ShortArc
open Polynomial MeasureTheory Set
def AuxH1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ d : ℝ, 0 < d → d ≤ 1 / (64 * (n : ℝ) ^ 2) → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ d) →
    ∃ (τ : ℝ) (G : ℂ[X]) (σ : ℂ), 0 < τ ∧ τ ≤ d / 2 ∧
      G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, G.derivative.IsRoot x → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
        G.eval x = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) ∧
      (∃ x : ℂ, G.derivative.IsRoot x ∧ G.eval x = 1 / (1 - Complex.I * (τ : ℂ))) ∧
      (∃ y : ℂ, G.derivative.IsRoot y ∧ G.eval y = -1 / (1 + Complex.I * (τ : ℂ))) ∧
      σ ^ n = 2 * Complex.I * (τ : ℂ) ∧
      Erdos114.lemniscateLength q = Erdos114.lemniscateLength
        (1 + C (2 * Complex.I * (τ : ℂ)) * G.comp (C σ⁻¹ * X))

/-- Moebius continuation: F with real critical values and its deformation P from F to G. -/
def AuxH2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (G : ℂ[X]), 0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
    G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
    (∀ x : ℂ, G.derivative.IsRoot x → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
      G.eval x = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) →
    (∃ x : ℂ, G.derivative.IsRoot x ∧ G.eval x = 1 / (1 - Complex.I * (τ : ℂ))) →
    (∃ y : ℂ, G.derivative.IsRoot y ∧ G.eval y = -1 / (1 + Complex.I * (τ : ℂ))) →
    ∃ (F : ℂ[X]) (P : ℝ → ℂ[X]), F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      P 0 = F ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) ∧
      P 1 = G

def AuxH3 : Prop := ∀ q : ℂ[X], q.Monic → 1 ≤ q.natDegree → Erdos114.lemniscateLength q ≠ ⊤


end Track2ShortArc

/-!
Proof of Track2ShortArc.AuxH1:
elementary unit-circle short-arc geometry via Cayley transform and rigid-motion invariance
of lemniscateLength.
-/

namespace Erdos114ShortArcH1

open Polynomial MeasureTheory Set

private lemma exists_nth_root {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : ℂ, w ^ n = z ∧ w ≠ 0 := by
  refine ⟨Complex.exp (Complex.log z / (n : ℂ)), ?_, Complex.exp_ne_zero _⟩
  rw [← Complex.exp_nat_mul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_div_cancel₀ _ hn']
  exact Complex.exp_log hz

private lemma exists_unit_nth_root {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ u : ℂ, u ^ n = z ∧ ‖u‖ = 1 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  obtain ⟨u, hun, _⟩ := exists_nth_root hz0 hn
  refine ⟨u, hun, ?_⟩
  have h1 : ‖u‖ ^ n = (1 : ℝ) ^ n := by
    rw [← norm_pow, hun, hz, one_pow]
  exact (pow_left_inj₀ (norm_nonneg u) zero_le_one hn).mp h1

private lemma re_sq_add_im_sq_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    w.re ^ 2 + w.im ^ 2 = 1 := by
  have hsq := Complex.normSq_eq_norm_sq w
  rw [hw, one_pow, Complex.normSq_apply] at hsq
  nlinarith

private lemma cayley_unit_circle {w : ℂ} (hw : ‖w‖ = 1) (hre : 0 < 1 + w.re)
    {τ : ℝ} (hτ : 0 < τ) :
    let r : ℝ := (w.im / (1 + w.re)) / τ
    (w - 1) / (2 * Complex.I * (τ : ℂ)) = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) := by
  intro r
  have h2Iτ : (2 : ℂ) * Complex.I * (τ : ℂ) ≠ 0 := by
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hτc
  have hden : (1 : ℂ) - Complex.I * (τ : ℂ) * (r : ℂ) ≠ 0 := by
    intro h
    have h0 := congr_arg Complex.re h
    simp at h0
  rw [div_eq_div_iff h2Iτ hden]
  have hnorm : w.re ^ 2 + w.im ^ 2 = 1 := re_sq_add_im_sq_of_norm_eq_one hw
  have hτr : τ * r = w.im / (1 + w.re) := by
    dsimp [r]
    exact mul_div_cancel₀ _ (ne_of_gt hτ)
  have hre_ne : (1 : ℝ) + w.re ≠ 0 := ne_of_gt hre
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.mul_im,
      Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    have hmul : w.im * (τ * r) = 1 - w.re := by
      rw [hτr]
      field_simp [hre_ne]
      nlinarith
    nlinarith
  · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    have hmul : (1 + w.re) * (τ * r) = w.im := by
      rw [hτr]
      exact mul_div_cancel₀ _ hre_ne
    nlinarith

private lemma short_arc_bounds {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb_small : b ≤ 1 / 100)
    (hab : a ^ 2 + b ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (h1 : (x - a) ^ 2 + (y - b) ^ 2 ≤ (2 * b) ^ 2)
    (h2 : (x - a) ^ 2 + (y + b) ^ 2 ≤ (2 * b) ^ 2) :
    a ≤ x ∧ |y| ≤ b := by
  have hc1 : a ^ 2 - b ^ 2 ≤ a * x + b * y := by nlinarith
  have hc2 : a ^ 2 - b ^ 2 ≤ a * x - b * y := by nlinarith
  have hc_abs : a ^ 2 - b ^ 2 ≤ a * x - b * |y| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; exact hc2
    · rw [abs_of_nonpos hy]; linarith
  have hpos_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hx_pos : 0 < x := by
    have : 0 < a * x := by nlinarith [abs_nonneg y]
    nlinarith
  have hax : a ≤ x := by
    by_contra hlt
    push Not at hlt
    have hsq : b ^ 2 < |y| ^ 2 := by
      rw [sq_abs]
      nlinarith
    have hby : b < |y| := by
      nlinarith [abs_nonneg y]
    nlinarith
  have hyb : |y| ≤ b := by
    have hsq : |y| ^ 2 ≤ b ^ 2 := by
      rw [sq_abs]
      nlinarith
    nlinarith [abs_nonneg y]
  exact ⟨hax, hyb⟩

private lemma cayley_from_short_arc {a b τ : ℝ} {w wp wm : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hb_small : b ≤ 1 / 100)
    (hab : a ^ 2 + b ^ 2 = 1) (hτ_def : τ = b / (1 + a))
    (hw : ‖w‖ = 1)
    (hwp_re : wp.re = a) (hwp_im : wp.im = b)
    (hwm_re : wm.re = a) (hwm_im : wm.im = -b)
    (h1 : ‖w - wp‖ ≤ 2 * b) (h2 : ‖w - wm‖ ≤ 2 * b) :
    ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
      (w - 1) / (2 * Complex.I * (τ : ℂ)) = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) := by
  have hxy : w.re ^ 2 + w.im ^ 2 = 1 := re_sq_add_im_sq_of_norm_eq_one hw
  have h1_sq : (w.re - a) ^ 2 + (w.im - b) ^ 2 ≤ (2 * b) ^ 2 := by
    have hsq := Complex.normSq_eq_norm_sq (w - wp)
    rw [Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.sub_im, hwp_re, hwp_im] at hsq
    nlinarith [norm_nonneg (w - wp)]
  have h2_sq : (w.re - a) ^ 2 + (w.im + b) ^ 2 ≤ (2 * b) ^ 2 := by
    have hsq := Complex.normSq_eq_norm_sq (w - wm)
    rw [Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.sub_im, hwm_re, hwm_im, sub_neg_eq_add] at hsq
    nlinarith [norm_nonneg (w - wm)]
  obtain ⟨hax, hyb⟩ := short_arc_bounds ha hb hb_small hab hxy h1_sq h2_sq
  have hre_pos : 0 < 1 + w.re := by linarith
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos hb (by linarith)
  refine ⟨(w.im / (1 + w.re)) / τ, ?_, cayley_unit_circle hw hre_pos hτ_pos⟩
  have habs : |(w.im / (1 + w.re)) / τ| ≤ 1 := by
    rw [abs_div, abs_of_pos hτ_pos, div_le_one hτ_pos]
    rw [abs_div, abs_of_pos hre_pos, hτ_def]
    rw [div_le_div_iff₀ hre_pos (by linarith)]
    nlinarith
  exact abs_le.mp habs

private lemma linear_natDegree {a c : ℂ} (ha : a ≠ 0) :
    (C a * X + C c).natDegree = 1 := by
  have h1 : (C a * X).natDegree = 1 := by
    rw [natDegree_C_mul ha, natDegree_X]
  have h2 : (C c).natDegree < (C a * X).natDegree := by
    rw [natDegree_C, h1]
    exact Nat.zero_lt_one
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

private lemma linear_leadingCoeff {a c : ℂ} (ha : a ≠ 0) :
    (C a * X + C c).leadingCoeff = a := by
  have h1 : (C a * X).natDegree = 1 := by
    rw [natDegree_C_mul ha, natDegree_X]
  have h2 : (C c).natDegree < (C a * X).natDegree := by
    rw [natDegree_C, h1]
    exact Nat.zero_lt_one
  rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree h2)]
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]

private lemma linear_pow_natDegree {a c : ℂ} (ha : a ≠ 0) (m : ℕ) :
    ((C a * X + C c) ^ m).natDegree = m := by
  rw [natDegree_pow, linear_natDegree ha, mul_one]

private lemma linear_pow_leadingCoeff {a c : ℂ} (ha : a ≠ 0) (m : ℕ) :
    ((C a * X + C c) ^ m).leadingCoeff = a ^ m := by
  rw [leadingCoeff_pow, linear_leadingCoeff ha]

private lemma linear_pow_coeff_top {a c : ℂ} (ha : a ≠ 0) (m : ℕ) :
    ((C a * X + C c) ^ m).coeff m = a ^ m := by
  have h := linear_pow_leadingCoeff (c := c) ha m
  rw [leadingCoeff, linear_pow_natDegree ha m] at h
  exact h

private lemma linear_pow_coeff_pred {a c : ℂ} (ha : a ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → ((C a * X + C c) ^ m).coeff (m - 1) = (m : ℂ) * a ^ (m - 1) * c := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ j =>
      have hk : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have ih' := ih hk
      simp only [Nat.add_sub_cancel] at ih'
      change ((C a * X + C c) ^ (j + 2)).coeff (j + 1) =
        ((j + 2 : ℕ) : ℂ) * a ^ (j + 1) * c
      rw [pow_succ, mul_add, coeff_add]
      have hmulX : ((C a * X + C c) ^ (j + 1) * (C a * X)).coeff (j + 1) =
          a * ((C a * X + C c) ^ (j + 1)).coeff j := by
        rw [← mul_assoc, coeff_mul_X, coeff_mul_C, mul_comm]
      have hmulC : ((C a * X + C c) ^ (j + 1) * C c).coeff (j + 1) =
          c * ((C a * X + C c) ^ (j + 1)).coeff (j + 1) := by
        rw [coeff_mul_C, mul_comm]
      rw [hmulX, hmulC, ih', linear_pow_coeff_top ha (j + 1)]
      push_cast
      ring

private lemma comp_linear_coeff_pred {q : ℂ[X]} {n : ℕ} (hn : 2 ≤ n)
    (hq : q.Monic) (hdq : q.natDegree = n) {a c : ℂ} (ha : a ≠ 0) :
    (q.comp (C a * X + C c)).coeff (n - 1) =
      (q.coeff (n - 1) + (n : ℂ) * c) * a ^ (n - 1) := by
  set L : ℂ[X] := C a * X + C c
  have hqsum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
    rw [← hdq]
    exact q.as_sum_range_C_mul_X_pow
  have hcomp : q.comp L = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * L ^ k := by
    conv_lhs => rw [hqsum]
    simp [sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  rw [hcomp, finsetSum_coeff]
  have hn1 : n = (n - 1) + 1 := by omega
  have hsplit : ∑ k ∈ Finset.range (n + 1), (C (q.coeff k) * L ^ k).coeff (n - 1) =
      (∑ k ∈ Finset.range (n - 1), (C (q.coeff k) * L ^ k).coeff (n - 1)) +
      (C (q.coeff (n - 1)) * L ^ (n - 1)).coeff (n - 1) +
      (C (q.coeff n) * L ^ n).coeff (n - 1) := by
    rw [Finset.sum_range_succ]
    conv_lhs => rw [hn1, Finset.sum_range_succ, ← hn1]
  rw [hsplit]
  have hlow : ∑ k ∈ Finset.range (n - 1), (C (q.coeff k) * L ^ k).coeff (n - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_C_mul]
    have hdeg : (L ^ k).natDegree < n - 1 := by
      rw [linear_pow_natDegree ha k]
      exact hk
    rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  rw [hlow, zero_add]
  rw [coeff_C_mul, coeff_C_mul]
  rw [linear_pow_coeff_top ha (n - 1)]
  rw [linear_pow_coeff_pred ha n (by omega)]
  have hqn : q.coeff n = 1 := by
    rw [← hdq]
    exact hq.leadingCoeff
  rw [hqn]
  ring

private lemma lemniscateLength_affine_eq {q : ℂ[X]} {ω u c : ℂ}
    (hω : ‖ω‖ = 1) (hu : ‖u‖ = 1) :
    Erdos114.lemniscateLength q =
      Erdos114.lemniscateLength (C ω * q.comp (C u * X + C c)) := by
  set p : ℂ[X] := C ω * q.comp (C u * X + C c)
  set f : ℂ → ℂ := fun z => u * z + c
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp only [f, Complex.dist_eq]
    have hsub : u * x + c - (u * y + c) = u * (x - y) := by ring
    rw [hsub, norm_mul, hu, one_mul]
  have hf_img : f '' Erdos114.lemniscate p = Erdos114.lemniscate q := by
    ext w
    simp only [Set.mem_image, Erdos114.lemniscate, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hev : p.eval z = ω * q.eval (f z) := by
        simp [p, f, eval_mul, eval_comp, eval_add, eval_C, eval_X]
      rw [hev, norm_mul, hω, one_mul] at hz
      exact hz
    · intro hw
      refine ⟨u⁻¹ * (w - c), ?_, ?_⟩
      · have hfz : f (u⁻¹ * (w - c)) = w := by
          simp only [f]
          field_simp [hu0]
          ring
        have hev : p.eval (u⁻¹ * (w - c)) = ω * q.eval w := by
          have : p.eval (u⁻¹ * (w - c)) = ω * q.eval (f (u⁻¹ * (w - c))) := by
            simp [p, f, eval_mul, eval_comp, eval_add, eval_C, eval_X]
          rw [this, hfz]
        rw [hev, norm_mul, hω, one_mul]
        exact hw
      · simp only [f]
        field_simp [hu0]
        ring
  unfold Erdos114.lemniscateLength
  rw [← hf_img, hf_iso.hausdorffMeasure_image (Or.inl zero_le_one)]

private lemma exists_short_arc_rotation {n : ℕ} (hn : 28 ≤ n) (D : ℝ) (hD : D ≤ 1 / (64 * (n : ℝ) ^ 2)) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n)
    (hunit : ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1)
    (hmulti : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y)
    (hsmall : ∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ D) :
    ∃ (ω : ℂ) (τ a b : ℝ) (xp xm : ℂ),
      ‖ω‖ = 1 ∧ 0 < τ ∧ τ ≤ D / 2 ∧
      0 < a ∧ 0 < b ∧ b ≤ 1 / 100 ∧ a ^ 2 + b ^ 2 = 1 ∧ τ = b / (1 + a) ∧
      q.derivative.IsRoot xp ∧ q.derivative.IsRoot xm ∧
      (ω * q.eval xp).re = a ∧ (ω * q.eval xp).im = b ∧
      (ω * q.eval xm).re = a ∧ (ω * q.eval xm).im = -b ∧
      (∀ x : ℂ, q.derivative.IsRoot x →
        ‖ω * q.eval x - ω * q.eval xp‖ ≤ 2 * b ∧ ‖ω * q.eval x - ω * q.eval xm‖ ≤ 2 * b) := by
  have hn0 : n ≠ 0 := by omega
  have hqderiv_ne : q.derivative ≠ 0 := by
    intro h0
    have hcoeff : q.derivative.coeff (n - 1) = (n : ℂ) * q.coeff n := by
      rw [coeff_derivative]
      have h1 : n - 1 + 1 = n := by omega
      have h2 : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast h1
      rw [h1, ← h2]
      ring
    rw [h0, coeff_zero] at hcoeff
    have hqn : q.coeff n = 1 := by
      rw [← hdq]
      exact hq.leadingCoeff
    rw [hqn, mul_one] at hcoeff
    exact Nat.cast_ne_zero.mpr hn0 hcoeff.symm
  set S : Finset ℂ := q.derivative.roots.toFinset
  have hmemS : ∀ x : ℂ, x ∈ S ↔ q.derivative.IsRoot x := by
    intro x
    simp [S, mem_roots hqderiv_ne]
  obtain ⟨x0, y0, hx0, hy0, hxy0⟩ := hmulti
  have hSne : (S ×ˢ S).Nonempty :=
    ⟨(x0, y0), Finset.mem_product.mpr ⟨(hmemS x0).mpr hx0, (hmemS y0).mpr hy0⟩⟩
  obtain ⟨⟨x1, x2⟩, hpair_mem, hpair_max⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun p => ‖q.eval p.1 - q.eval p.2‖) hSne
  have hx1_root : q.derivative.IsRoot x1 := (hmemS x1).mp (Finset.mem_product.mp hpair_mem).1
  have hx2_root : q.derivative.IsRoot x2 := (hmemS x2).mp (Finset.mem_product.mp hpair_mem).2
  set v1 : ℂ := q.eval x1
  set v2 : ℂ := q.eval x2
  set d : ℝ := ‖v1 - v2‖
  have hv1_norm : ‖v1‖ = 1 := hunit x1 hx1_root
  have hv2_norm : ‖v2‖ = 1 := hunit x2 hx2_root
  have hd_pos : 0 < d := by
    have hle := hpair_max (x0, y0)
      (Finset.mem_product.mpr ⟨(hmemS x0).mpr hx0, (hmemS y0).mpr hy0⟩)
    have hpos0 : 0 < ‖q.eval x0 - q.eval y0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy0)
    exact lt_of_lt_of_le hpos0 hle
  have hd_le : d ≤ 1 / (64 * (n : ℝ) ^ 2) := (hsmall x1 x2 hx1_root hx2_root).trans hD
  have hdD : d ≤ D := hsmall x1 x2 hx1_root hx2_root
  have hd_small : d ≤ 1 / 50000 := by
    have hnR : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h64 : (50000 : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith
    have h1 : 1 / (64 * (n : ℝ) ^ 2) ≤ 1 / (50000 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) h64
    linarith
  have hd_max : ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x - v1‖ ≤ d ∧ ‖q.eval x - v2‖ ≤ d := by
    intro x hx
    exact ⟨hpair_max (x, x1) (Finset.mem_product.mpr ⟨(hmemS x).mpr hx, (hmemS x1).mpr hx1_root⟩),
      hpair_max (x, x2) (Finset.mem_product.mpr ⟨(hmemS x).mpr hx, (hmemS x2).mpr hx2_root⟩)⟩
  have hsum_norm_pos : 0 < ‖v1 + v2‖ := by
    have htri : ‖(2 : ℂ) * v1‖ ≤ ‖v1 + v2‖ + ‖v1 - v2‖ := by
      have : (2 : ℂ) * v1 = (v1 + v2) + (v1 - v2) := by ring
      rw [this]
      exact norm_add_le _ _
    have h2v1 : ‖(2 : ℂ) * v1‖ = 2 := by
      rw [norm_mul, hv1_norm, mul_one]
      norm_num
    linarith
  have hsum_ne : v1 + v2 ≠ 0 := norm_pos_iff.mp hsum_norm_pos
  set ω : ℂ := ((‖v1 + v2‖ : ℝ) : ℂ) / (v1 + v2)
  have hω_norm : ‖ω‖ = 1 := by
    simp only [ω, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (ne_of_gt hsum_norm_pos)
  have hsum_rot : ω * v1 + ω * v2 = ((‖v1 + v2‖ : ℝ) : ℂ) := by
    rw [← mul_add]
    simp only [ω]
    exact div_mul_cancel₀ _ hsum_ne
  have hre_sum_v : (ω * v1).re + (ω * v2).re = ‖v1 + v2‖ := by
    have := congr_arg Complex.re hsum_rot
    simpa using this
  have him_neg : (ω * v2).im = -(ω * v1).im := by
    have := congr_arg Complex.im hsum_rot
    simp only [Complex.add_im, Complex.ofReal_im] at this
    linarith
  have hre_eq : (ω * v1).re = (ω * v2).re := by
    have h1 := re_sq_add_im_sq_of_norm_eq_one (w := ω * v1) (by rw [norm_mul, hω_norm, hv1_norm, mul_one])
    have h2 := re_sq_add_im_sq_of_norm_eq_one (w := ω * v2) (by rw [norm_mul, hω_norm, hv2_norm, mul_one])
    have hprod : ((ω * v1).re - (ω * v2).re) * ((ω * v1).re + (ω * v2).re) = 0 := by
      rw [him_neg] at h2
      nlinarith
    rcases mul_eq_zero.mp hprod with hsub | hadd
    · linarith
    · linarith
  have him_abs : 2 * |(ω * v1).im| = d := by
    have hdiff_norm : ‖ω * v1 - ω * v2‖ = d := by
      rw [← mul_sub, norm_mul, hω_norm, one_mul]
    have hsq := Complex.normSq_eq_norm_sq (ω * v1 - ω * v2)
    rw [hdiff_norm, Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.sub_im, hre_eq, sub_self, him_neg, sub_neg_eq_add] at hsq
    have habs_sq : |(ω * v1).im| ^ 2 = (ω * v1).im ^ 2 := sq_abs _
    nlinarith [abs_nonneg (ω * v1).im]
  obtain ⟨xp, xm, hxp_root, hxm_root, hwp_re, hwp_im, hwm_re, hwm_im, hmax_pm⟩ :
      ∃ xp xm : ℂ, q.derivative.IsRoot xp ∧ q.derivative.IsRoot xm ∧
        (ω * q.eval xp).re = ‖v1 + v2‖ / 2 ∧
        (ω * q.eval xp).im = d / 2 ∧
        (ω * q.eval xm).re = ‖v1 + v2‖ / 2 ∧
        (ω * q.eval xm).im = -(d / 2) ∧
        (∀ x : ℂ, q.derivative.IsRoot x →
          ‖ω * q.eval x - ω * q.eval xp‖ ≤ d ∧ ‖ω * q.eval x - ω * q.eval xm‖ ≤ d) := by
    rcases le_total 0 (ω * v1).im with hpos | hneg
    · rw [abs_of_nonneg hpos] at him_abs
      refine ⟨x1, x2, hx1_root, hx2_root, by linarith, by linarith, by linarith, by linarith, ?_⟩
      intro x hx
      obtain ⟨h1, h2⟩ := hd_max x hx
      exact ⟨by rw [← mul_sub, norm_mul, hω_norm, one_mul]; exact h1,
        by rw [← mul_sub, norm_mul, hω_norm, one_mul]; exact h2⟩
    · rw [abs_of_nonpos hneg] at him_abs
      refine ⟨x2, x1, hx2_root, hx1_root, by linarith, by linarith, by linarith, by linarith, ?_⟩
      intro x hx
      obtain ⟨h1, h2⟩ := hd_max x hx
      exact ⟨by rw [← mul_sub, norm_mul, hω_norm, one_mul]; exact h2,
        by rw [← mul_sub, norm_mul, hω_norm, one_mul]; exact h1⟩
  set a : ℝ := ‖v1 + v2‖ / 2
  set b : ℝ := d / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hb_small : b ≤ 1 / 100 := by dsimp [b]; linarith
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h1 := re_sq_add_im_sq_of_norm_eq_one (w := ω * q.eval xp)
      (by rw [norm_mul, hω_norm, hunit xp hxp_root, mul_one])
    rw [hwp_re, hwp_im] at h1
    exact h1
  set τ : ℝ := b / (1 + a)
  have hτ_pos : 0 < τ := div_pos hb_pos (by linarith)
  have hτ_le : τ ≤ D / 2 := by
    have h1 : τ ≤ b := div_le_self (le_of_lt hb_pos) (by linarith)
    have h2 : b ≤ D / 2 := by
      dsimp [b]
      linarith
    linarith
  refine ⟨ω, τ, a, b, xp, xm, hω_norm, hτ_pos, hτ_le, ha_pos, hb_pos, hb_small, hab, rfl,
    hxp_root, hxm_root, hwp_re, hwp_im, hwm_re, hwm_im, ?_⟩
  intro x hx
  have h2b : 2 * b = d := by dsimp [b]; ring
  rw [h2b]
  exact hmax_pm x hx

theorem prove_H1 : Track2ShortArc.AuxH1 := by
  intro n hn D hDpos hD q hq hdq hunit hmulti hsmall
  have hn2 : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨ω, τ, a, b, xp, xm, hω_norm, hτ_pos, hτ_le, ha_pos, hb_pos, hb_small, hab, hτ_def,
    hxp_root, hxm_root, hwp_re, hwp_im, hwm_re, hwm_im, hmax_pm⟩ :=
    exists_short_arc_rotation hn D hD hq hdq hunit hmulti hsmall
  have hω_ne : ω ≠ 0 := by
    intro h
    rw [h, norm_zero] at hω_norm
    norm_num at hω_norm
  set α : ℂ := 2 * Complex.I * (τ : ℂ)
  have hα_ne : α ≠ 0 := by
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ_pos)
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hτc
  obtain ⟨σ, hσ_pow, hσ_ne⟩ := exists_nth_root hα_ne hn0
  have hω_inv_norm : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω_norm, inv_one]
  obtain ⟨u, hu_pow, hu_norm⟩ := exists_unit_nth_root hω_inv_norm hn0
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  have huσ_ne : u * σ ≠ 0 := mul_ne_zero hu_ne hσ_ne
  set c : ℂ := -q.coeff (n - 1) / (n : ℂ)
  set L : ℂ[X] := C (u * σ) * X + C c
  set G : ℂ[X] := C α⁻¹ * (C ω * q.comp L - 1)
  have hqL_deg : (q.comp L).natDegree = n := by
    rw [natDegree_comp, hdq, linear_natDegree huσ_ne, mul_one]
  have hqL_lc : (q.comp L).leadingCoeff = ω⁻¹ * α := by
    rw [leadingCoeff_comp (by rw [linear_natDegree huσ_ne]; exact Nat.one_ne_zero)]
    rw [hq.leadingCoeff, one_mul, linear_leadingCoeff huσ_ne, hdq, mul_pow, hu_pow, hσ_pow]
  have hωqL_deg : (C ω * q.comp L).natDegree = n := by
    rw [natDegree_C_mul hω_ne, hqL_deg]
  have hωqL_lc : (C ω * q.comp L).leadingCoeff = α := by
    rw [leadingCoeff_mul, leadingCoeff_C, hqL_lc, ← mul_assoc, mul_inv_cancel₀ hω_ne, one_mul]
  have hsub_deg : (C ω * q.comp L - 1).natDegree = n := by
    have hlt : (1 : ℂ[X]).natDegree < (C ω * q.comp L).natDegree := by
      rw [natDegree_one, hωqL_deg]
      omega
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; exact hlt),
      hωqL_deg]
  have hsub_lc : (C ω * q.comp L - 1).leadingCoeff = α := by
    have hlt : (1 : ℂ[X]).natDegree < (C ω * q.comp L).natDegree := by
      rw [natDegree_one, hωqL_deg]
      omega
    rw [sub_eq_add_neg, add_comm,
      leadingCoeff_add_of_degree_lt (degree_lt_degree (by rw [natDegree_neg]; exact hlt)),
      hωqL_lc]
  have hG_deg : G.natDegree = n := by
    rw [natDegree_C_mul (inv_ne_zero hα_ne), hsub_deg]
  have hG_monic : G.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hsub_lc, inv_mul_cancel₀ hα_ne]
  have hG_coeff : G.coeff (n - 1) = 0 := by
    simp only [G, coeff_C_mul, coeff_sub]
    have h1coeff : (1 : ℂ[X]).coeff (n - 1) = 0 := by
      rw [coeff_one]
      have : n - 1 ≠ 0 := by omega
      simp [this]
    rw [h1coeff, sub_zero, comp_linear_coeff_pred hn2 hq hdq huσ_ne]
    have hzero : q.coeff (n - 1) + (n : ℂ) * c = 0 := by
      dsimp [c]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      field_simp [hnC]
      ring
    rw [hzero, zero_mul, mul_zero, mul_zero]
  have hG_deriv : ∀ z : ℂ, G.derivative.IsRoot z ↔ q.derivative.IsRoot (u * σ * z + c) := by
    intro z
    have hdG : G.derivative = C α⁻¹ * (C ω * (C (u * σ) * q.derivative.comp L)) := by
      simp only [G, L]
      rw [derivative_C_mul, derivative_sub, derivative_one, sub_zero,
        derivative_C_mul, derivative_comp, derivative_add, derivative_C_mul,
        derivative_X, mul_one, derivative_C, add_zero]
    simp only [IsRoot, hdG, eval_mul, eval_C, eval_comp, L, eval_add, eval_X]
    constructor
    · intro h
      have h1 : (u * σ) * q.derivative.eval (u * σ * z + c) = 0 := by
        rcases mul_eq_zero.mp h with hα0 | h2
        · exact absurd hα0 (inv_ne_zero hα_ne)
        · rcases mul_eq_zero.mp h2 with hω0 | h3
          · exact absurd hω0 hω_ne
          · exact h3
      rcases mul_eq_zero.mp h1 with huσ0 | hq0
      · exact absurd huσ0 huσ_ne
      · exact hq0
    · intro h
      rw [h, mul_zero, mul_zero, mul_zero]
  have hG_eval : ∀ z : ℂ, G.eval z = (ω * q.eval (u * σ * z + c) - 1) / α := by
    intro z
    simp only [G, L, eval_mul, eval_C, eval_sub, eval_one, eval_comp, eval_add, eval_X]
    rw [div_eq_inv_mul]
  have hG_cv : ∀ z : ℂ, G.derivative.IsRoot z → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
      G.eval z = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) := by
    intro z hz
    have hx_root : q.derivative.IsRoot (u * σ * z + c) := (hG_deriv z).mp hz
    have hw_norm : ‖ω * q.eval (u * σ * z + c)‖ = 1 := by
      rw [norm_mul, hω_norm, hunit _ hx_root, mul_one]
    obtain ⟨h1, h2⟩ := hmax_pm (u * σ * z + c) hx_root
    rw [hG_eval z]
    exact cayley_from_short_arc ha_pos hb_pos hb_small hab hτ_def hw_norm
      hwp_re hwp_im hwm_re hwm_im h1 h2
  have hG_pos : ∃ z : ℂ, G.derivative.IsRoot z ∧ G.eval z = 1 / (1 - Complex.I * (τ : ℂ)) := by
    refine ⟨(xp - c) / (u * σ), ?_, ?_⟩
    · rw [hG_deriv, mul_div_cancel₀ _ huσ_ne, sub_add_cancel]
      exact hxp_root
    · rw [hG_eval, mul_div_cancel₀ _ huσ_ne, sub_add_cancel]
      have hwp_norm : ‖ω * q.eval xp‖ = 1 := by
        rw [norm_mul, hω_norm, hunit xp hxp_root, mul_one]
      have hkey := cayley_unit_circle hwp_norm (by rw [hwp_re]; linarith) hτ_pos
      have hr1 : ((ω * q.eval xp).im / (1 + (ω * q.eval xp).re)) / τ = 1 := by
        rw [hwp_re, hwp_im, ← hτ_def]
        exact div_self (ne_of_gt hτ_pos)
      rw [hr1] at hkey
      simpa using hkey
  have hG_neg : ∃ z : ℂ, G.derivative.IsRoot z ∧ G.eval z = -1 / (1 + Complex.I * (τ : ℂ)) := by
    refine ⟨(xm - c) / (u * σ), ?_, ?_⟩
    · rw [hG_deriv, mul_div_cancel₀ _ huσ_ne, sub_add_cancel]
      exact hxm_root
    · rw [hG_eval, mul_div_cancel₀ _ huσ_ne, sub_add_cancel]
      have hwm_norm : ‖ω * q.eval xm‖ = 1 := by
        rw [norm_mul, hω_norm, hunit xm hxm_root, mul_one]
      have hkey := cayley_unit_circle hwm_norm (by rw [hwm_re]; linarith) hτ_pos
      have hrn1 : ((ω * q.eval xm).im / (1 + (ω * q.eval xm).re)) / τ = -1 := by
        rw [hwm_re, hwm_im, neg_div, neg_div, ← hτ_def, div_self (ne_of_gt hτ_pos)]
      rw [hrn1] at hkey
      push_cast at hkey
      simpa [sub_neg_eq_add] using hkey
  have hcomp_id : 1 + C α * G.comp (C σ⁻¹ * X) = C ω * q.comp (C u * X + C c) := by
    have hL_comp : L.comp (C σ⁻¹ * X) = C u * X + C c := by
      simp only [L, add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul]
      have : u * σ * σ⁻¹ = u := by
        rw [mul_assoc, mul_inv_cancel₀ hσ_ne, mul_one]
      rw [this]
    have hG_comp : G.comp (C σ⁻¹ * X) = C α⁻¹ * (C ω * q.comp (C u * X + C c) - 1) := by
      simp only [G, mul_comp, sub_comp, C_comp, one_comp, comp_assoc, hL_comp]
    rw [hG_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hα_ne, C_1, one_mul, add_sub_cancel]
  have hlen : Erdos114.lemniscateLength q =
      Erdos114.lemniscateLength (1 + C α * G.comp (C σ⁻¹ * X)) := by
    rw [hcomp_id]
    exact lemniscateLength_affine_eq hω_norm hu_norm
  exact ⟨τ, G, σ, hτ_pos, hτ_le, hG_monic, hG_deg, hG_coeff, hG_cv, hG_pos, hG_neg, hσ_pow, hlen⟩

end Erdos114ShortArcH1

theorem Track2ShortArc.aux1 : Track2ShortArc.AuxH1 :=
  Erdos114ShortArcH1.prove_H1

/-!
Proof of Track2ShortArc.AuxH2
(Moebius ODE continuation, lem:mobius-deformation):
- Companion matrix representation of p^2 % p' and the critical-value polynomial C_p.
- Dual-number algebraic identity and density extension for the evolution PDE of C_{P(s)}.
- Critical-value compactness bound (lem:critical-compactness) for centered monic polynomials.
- ODE uniqueness for C_{P(s)} via Gronwall and global continuation on [0, 1] via Picard-Lindelof.
-/

namespace Erdos114MobiusH2

open Polynomial Matrix DualNumber TrivSqZeroExt Metric Set

section PolyAndCompanion

/-- Centered monic polynomial of degree n from its n - 1 lower coefficients. -/
noncomputable def polyOf {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  X ^ n + ∑ k : Fin (n - 1), C (a k) * X ^ (k : ℕ)

/-- Extract the lower n - 1 coefficients of a polynomial. -/
def coeffsOf (n : ℕ) (p : ℂ[X]) : Fin (n - 1) → ℂ :=
  fun k => p.coeff k

lemma coeff_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    (polyOf a).coeff k =
      if k = n then 1
      else if h : k < n - 1 then a ⟨k, h⟩
      else 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k = n
  · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hne : k ≠ (x : ℕ) := by omega
      simp [hne]
    rw [if_pos hkn, hsum, add_zero, if_pos hkn]
  · by_cases hk : k < n - 1
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = a ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx
          have hne : k ≠ (x : ℕ) := fun h => hx (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_pos hk]
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hne : k ≠ (x : ℕ) := by omega
        simp [hne]
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_neg hk]

lemma natDegree_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyOf hn]
    have h1 : k ≠ n := by omega
    have h2 : ¬ k < n - 1 := by omega
    simp [h1, h2]
  · apply le_natDegree_of_ne_zero
    rw [coeff_polyOf hn]
    simp

lemma monic_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyOf hn, coeff_polyOf hn]
  simp

lemma coeff_sub_one_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).coeff (n - 1) = 0 := by
  rw [coeff_polyOf hn]
  have h1 : n - 1 ≠ n := by omega
  simp [h1]

lemma polyOf_coeffsOf {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0) :
    polyOf (coeffsOf n p) = p := by
  apply Polynomial.ext
  intro k
  rw [coeff_polyOf hn]
  by_cases hkn : k = n
  · subst hkn
    simp [← hd, hm.coeff_natDegree]
  · by_cases hk : k < n - 1
    · simp [hkn, hk, coeffsOf]
    · by_cases hk1 : k = n - 1
      · subst hk1
        simp [hkn, hc]
      · have hgt : p.natDegree < k := by omega
        simp [hkn, hk, coeff_eq_zero_of_natDegree_lt hgt]

lemma coeffsOf_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    coeffsOf n (polyOf a) = a := by
  ext k
  simp only [coeffsOf, coeff_polyOf hn]
  have h1 : (k : ℕ) ≠ n := by omega
  simp [h1, k.isLt]

/-- Monic derivative of a degree-n polynomial over C. -/
noncomputable def monicDeriv (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ)⁻¹) * derivative p

lemma natDegree_derivative_of_monic {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (derivative p).natDegree = n - 1 := by
  apply le_antisymm
  · rw [← hd]; exact natDegree_derivative_le p
  · apply le_natDegree_of_ne_zero
    rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n), ← hd, hm.coeff_natDegree, one_mul]
    rw [hd]
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      have : (n - 1) + 1 = n := by omega
      exact_mod_cast this
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (by omega)

lemma leadingCoeff_derivative_of_monic {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (derivative p).leadingCoeff = (n : ℂ) := by
  rw [leadingCoeff, natDegree_derivative_of_monic hn hm hd, coeff_derivative,
    Nat.sub_add_cancel (by omega : 1 ≤ n), ← hd, hm.coeff_natDegree, one_mul, hd]
  have : (n - 1) + 1 = n := by omega
  exact_mod_cast this

lemma monicDeriv_eq_mul_inv_leadingCoeff {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    monicDeriv n p = derivative p * C (derivative p).leadingCoeff⁻¹ := by
  rw [monicDeriv, leadingCoeff_derivative_of_monic hn hm hd, mul_comm]

lemma monic_monicDeriv {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (monicDeriv n p).Monic := by
  rw [monicDeriv_eq_mul_inv_leadingCoeff hn hm hd]
  have hne : derivative p ≠ 0 := by
    intro h
    have hlc := leadingCoeff_derivative_of_monic hn hm hd
    rw [h, leadingCoeff_zero] at hlc
    exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hlc.symm
  exact monic_mul_leadingCoeff_inv hne

lemma natDegree_monicDeriv {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (monicDeriv n p).natDegree = n - 1 := by
  rw [monicDeriv, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)))]
  exact natDegree_derivative_of_monic hn hm hd

lemma coeff_monicDeriv {n : ℕ} (p : ℂ[X]) (k : ℕ) :
    (monicDeriv n p).coeff k = (n : ℂ)⁻¹ * (p.coeff (k + 1) * ((k + 1 : ℕ) : ℂ)) := by
  rw [monicDeriv, coeff_C_mul, coeff_derivative]
  push_cast
  rfl

/-- Companion matrix of a polynomial g of degree m over any commutative ring R. -/
def companion {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if (j : ℕ) + 1 = m then -g.coeff i
    else if (i : ℕ) = (j : ℕ) + 1 then 1
    else 0

lemma companion_mulVec_single {R : Type*} [CommRing R] {m : ℕ} (g : R[X])
    (k : ℕ) (hk : k + 1 < m) :
    companion m g *ᵥ Pi.single ⟨k, by omega⟩ (1 : R) = Pi.single ⟨k + 1, hk⟩ 1 := by
  ext i
  simp only [mulVec, dotProduct, companion, of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨k, by omega⟩]
  · have hne : k + 1 ≠ m := by omega
    simp only [hne, ite_false, ite_true, mul_one]
    by_cases hi : (i : ℕ) = k + 1
    · have hfi : i = ⟨k + 1, hk⟩ := Fin.ext hi
      subst hfi; simp
    · have hfi : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congr_arg Fin.val h)
      simp [hi, hfi]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma companion_pow_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (g : R[X]) :
    ∀ (k : ℕ) (hk : k < m),
      (companion m g ^ k) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = Pi.single ⟨k, hk⟩ 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, one_mulVec]
  | succ k ih =>
    intro hk
    rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
    exact companion_mulVec_single g k hk

lemma companion_pow_m_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (g : R[X]) :
    (companion m g ^ m) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = fun i : Fin m => -g.coeff i := by
  have hpow : companion m g ^ m = companion m g * companion m g ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hpow, ← mulVec_mulVec, companion_pow_mulVec_zero hm g (m - 1) (by omega)]
  ext i
  simp only [mulVec, dotProduct, companion, of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · have h1 : m - 1 + 1 = m := by omega
    simp [h1]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma aeval_companion_self_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    {g : R[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) :
    (aeval (companion m g) g) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = 0 := by
  have hg_eq : g = X ^ m + ∑ k : Fin m, C (g.coeff k) * X ^ (k : ℕ) := by
    apply Polynomial.ext
    intro k
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkm : k = m
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [hsum, add_zero, if_pos hkm, hkm, ← hg_deg, hg_monic.coeff_natDegree]
    · by_cases hk : k < m
      · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = g.coeff k := by
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [if_neg hkm, zero_add, hsum]
      · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
        rw [hsum, add_zero, if_neg hkm, coeff_eq_zero_of_natDegree_lt (by omega)]
  have h1 := congr_arg (fun q => aeval (companion m g) q *ᵥ Pi.single ⟨0, hm⟩ (1 : R)) hg_eq
  rw [h1]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [add_mulVec, sum_mulVec]
  rw [companion_pow_m_mulVec_zero hm g]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
  have hterm : ∀ k : Fin m,
      ((algebraMap R (Matrix (Fin m) (Fin m) R) (g.coeff k) * companion m g ^ (k : ℕ)) *ᵥ
        Pi.single ⟨0, hm⟩ (1 : R)) i = if i = k then g.coeff k else 0 := by
    intro k
    rw [← mulVec_mulVec, companion_pow_mulVec_zero hm g k k.isLt]
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

lemma aeval_companion_of_natDegree_lt {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (g : R[X]) {r : R[X]} (hr : r.natDegree < m) :
    (aeval (companion m g) r) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = fun i : Fin m => r.coeff i := by
  have hr_eq : r = ∑ k : Fin m, C (r.coeff k) * X ^ (k : ℕ) := by
    apply Polynomial.ext
    intro k
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < m
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro x _; simp [show k ≠ (x : ℕ) by omega]
  have h1 := congr_arg (fun q => aeval (companion m g) q *ᵥ Pi.single ⟨0, hm⟩ (1 : R)) hr_eq
  rw [h1]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [sum_mulVec]
  ext i
  simp only [Finset.sum_apply]
  have hterm : ∀ k : Fin m,
      ((algebraMap R (Matrix (Fin m) (Fin m) R) (r.coeff k) * companion m g ^ (k : ℕ)) *ᵥ
        Pi.single ⟨0, hm⟩ (1 : R)) i = if i = k then r.coeff k else 0 := by
    intro k
    rw [← mulVec_mulVec, companion_pow_mulVec_zero hm g k k.isLt]
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

lemma modByMonic_coeff_eq_aeval_companion {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 0 < m)
    {g : R[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) (h : R[X]) (k : Fin m) :
    (h %ₘ g).coeff k = (aeval (companion m g) h) k ⟨0, hm⟩ := by
  have hdiv := (modByMonic_add_div h g).symm
  have h0 : (aeval (companion m g) h) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) =
      (aeval (companion m g) (h %ₘ g)) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) := by
    conv_lhs => rw [hdiv]
    rw [map_add, map_mul, add_mulVec]
    have hcomm : aeval (companion m g) g * aeval (companion m g) (h /ₘ g) =
        aeval (companion m g) (h /ₘ g) * aeval (companion m g) g := by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [hcomm, ← mulVec_mulVec,
      aeval_companion_self_mulVec_zero hm hg_monic hg_deg, mulVec_zero, add_zero]
  have hdeg : (h %ₘ g).natDegree < m := by
    by_cases hrem : h %ₘ g = 0
    · rw [hrem, natDegree_zero]; exact hm
    · have hlt : (h %ₘ g).degree < g.degree := degree_modByMonic_lt h hg_monic
      rw [← hg_deg]
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hg_monic.ne_zero])
  rw [aeval_companion_of_natDegree_lt hm g hdeg] at h0
  have hk := congr_fun h0 k
  simp only [mulVec, dotProduct, Pi.single_apply] at hk
  rw [Finset.sum_eq_single ⟨0, hm⟩] at hk
  · simpa using hk.symm
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma vandermonde_mul_companion {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) :
    vandermonde c * companion m g = diagonal c * vandermonde c := by
  ext i j
  rw [mul_apply, diagonal_mul, vandermonde_apply]
  by_cases hj : (j : ℕ) + 1 = m
  · have hsum : (∑ k : Fin m, vandermonde c i k * companion m g k j) =
        -∑ k : Fin m, g.coeff k * c i ^ (k : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp [vandermonde_apply, companion, hj, mul_comm]
    rw [hsum]
    have heval : g.eval (c i) = c i ^ m + ∑ k : Fin m, g.coeff k * c i ^ (k : ℕ) := by
      rw [eval_eq_sum_range, hg_deg, Finset.sum_range_succ, ← hg_deg, hg_monic.coeff_natDegree,
        one_mul, add_comm, hg_deg, Fin.sum_univ_eq_sum_range (fun k => g.coeff k * c i ^ k)]
    rw [hroot i] at heval
    have hpowm : -(∑ k : Fin m, g.coeff k * c i ^ (k : ℕ)) = c i ^ m := by
      calc -(∑ k : Fin m, g.coeff k * c i ^ (k : ℕ))
          = c i ^ m - (c i ^ m + ∑ k : Fin m, g.coeff k * c i ^ (k : ℕ)) := by ring
        _ = c i ^ m - 0 := by rw [← heval]
        _ = c i ^ m := sub_zero _
    rw [hpowm, show c i ^ m = c i ^ ((j : ℕ) + 1) by rw [hj], pow_succ']
  · have hlt : (j : ℕ) + 1 < m := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hlt⟩]
    · simp [vandermonde_apply, companion, hj, pow_succ']
    · intro k _ hk
      have hne : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp [companion, hj, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma vandermonde_mul_aeval_companion {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) (p : R[X]) :
    vandermonde c * aeval (companion m g) p = diagonal (fun i => p.eval (c i)) * vandermonde c := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, eval_add]
    rw [ih₁, ih₂, ← diagonal_add, add_mul]
  | monomial k a =>
    simp only [aeval_monomial, eval_monomial]
    have hpow : ∀ k : ℕ, vandermonde c * companion m g ^ k =
        diagonal (fun i => c i ^ k) * vandermonde c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc,
          vandermonde_mul_companion c g hg_monic hg_deg hroot,
          ← mul_assoc, diagonal_mul_diagonal]
        simp_rw [← pow_succ]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, hpow k]
    ext i j
    simp [diagonal_mul, mul_assoc]

lemma charpoly_aeval_companion_of_isUnit_vandermonde {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) (hV : IsUnit (vandermonde c).det) (p : R[X]) :
    (aeval (companion m g) p).charpoly = ∏ i : Fin m, (X - C (p.eval (c i))) := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det (vandermonde c)).mpr hV
  have hUinv : (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (↑U : Matrix (Fin m) (Fin m) R) = 1 := by
    exact_mod_cast U.inv_mul
  have hUinv' : (↑U : Matrix (Fin m) (Fin m) R) * (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) = 1 := by
    exact_mod_cast U.mul_inv
  have hconj : aeval (companion m g) p =
      (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (diagonal (fun i => p.eval (c i)) * (↑U : Matrix (Fin m) (Fin m) R)) := by
    have h1 := vandermonde_mul_aeval_companion c g hg_monic hg_deg hroot p
    rw [← hU] at h1
    calc aeval (companion m g) p
        = 1 * aeval (companion m g) p := (one_mul _).symm
      _ = ((↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (↑U : Matrix (Fin m) (Fin m) R)) * aeval (companion m g) p := by
            rw [hUinv]
      _ = (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * ((↑U : Matrix (Fin m) (Fin m) R) * aeval (companion m g) p) := by
            rw [mul_assoc]
      _ = (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (diagonal (fun i => p.eval (c i)) * (↑U : Matrix (Fin m) (Fin m) R)) := by
            rw [h1]
  rw [hconj, Matrix.charpoly_mul_comm, mul_assoc, hUinv', mul_one, Matrix.charpoly_diagonal]

end PolyAndCompanion

section CriticalPolyAndDualIdentity

/-- Critical-value polynomial of a degree-n polynomial p. -/
noncomputable def critPolyOfPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (aeval (companion (n - 1) (monicDeriv n p)) p).charpoly

/-- Critical-value polynomial of a centered monic polynomial given by its lower coefficients. -/
noncomputable def critPoly {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  critPolyOfPoly n (polyOf a)

/-- Remainder vector field: lower n - 1 coefficients of p^2 % derivative p. -/
noncomputable def remCoeffs {n : ℕ} (a : Fin (n - 1) → ℂ) : Fin (n - 1) → ℂ :=
  fun k => ((polyOf a) ^ 2 % derivative (polyOf a)).coeff k

lemma remCoeffs_eq_aeval_companion {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : Fin (n - 1)) :
    remCoeffs a k =
      (aeval (companion (n - 1) (monicDeriv n (polyOf a))) ((polyOf a) ^ 2)) k ⟨0, by omega⟩ := by
  unfold remCoeffs
  rw [Polynomial.mod_def]
  rw [← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn a) (natDegree_polyOf hn a)]
  exact modByMonic_coeff_eq_aeval_companion (by omega)
    (monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    (natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    ((polyOf a) ^ 2) k

/-- Regularity helper: coefficient k of a product of polynomials with smooth coefficients is smooth. -/
lemma contDiff_coeff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p q : E → ℂ[X]} (hp : ∀ k, ContDiff ℂ 1 (fun x => (p x).coeff k))
    (hq : ∀ k, ContDiff ℂ 1 (fun x => (q x).coeff k)) (k : ℕ) :
    ContDiff ℂ 1 (fun x => (p x * q x).coeff k) := by
  simp_rw [coeff_mul]
  exact ContDiff.sum fun ij _ => (hp ij.1).mul (hq ij.2)

lemma contDiff_coeff_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {p : ι → E → ℂ[X]}
    (hp : ∀ i ∈ s, ∀ k, ContDiff ℂ 1 (fun x => (p i x).coeff k)) :
    ∀ k, ContDiff ℂ 1 (fun x => (∏ i ∈ s, p i x).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    exact contDiff_const
  | insert a s ha ih =>
    intro k
    have heq : (fun x => (∏ i ∈ insert a s, p i x).coeff k) =
        fun x => (p a x * ∏ i ∈ s, p i x).coeff k := by
      ext x; rw [Finset.prod_insert ha]
    rw [heq]
    exact contDiff_coeff_mul (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) k

lemma contDiff_charpoly_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i j, ContDiff ℂ 1 (fun x => M x i j)) (k : ℕ) :
    ContDiff ℂ 1 (fun x => (M x).charpoly.coeff k) := by
  have heq : (fun x => (M x).charpoly.coeff k) =
      fun x => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix (M x)) (σ i) i).coeff k := by
    ext x
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_coeff_prod Finset.univ (fun i _ r => ?_) k
  by_cases h : σ i = i
  · have hcm : (fun x => (charmatrix (M x) (σ i) i).coeff r) =
        fun x => (X - C (M x (σ i) i)).coeff r := by
      ext x; simp [charmatrix, h]
    rw [hcm]
    simp_rw [coeff_sub, coeff_X, coeff_C]
    exact contDiff_const.sub (by split_ifs <;> [exact hM (σ i) i; exact contDiff_const])
  · have hcm : (fun x => (charmatrix (M x) (σ i) i).coeff r) =
        fun x => (-C (M x (σ i) i)).coeff r := by
      ext x; simp [charmatrix, h]
    rw [hcm]
    simp_rw [coeff_neg, coeff_C]
    have hdiff : ContDiff ℂ 1 (fun x => if r = 0 then M x (σ i) i else 0) := by
      split_ifs
      · exact hM (σ i) i
      · exact contDiff_const
    exact hdiff.neg

lemma contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A B : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 1 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℂ 1 (fun x => B x i j)) :
    ∀ i j, ContDiff ℂ 1 (fun x => (A x * B x) i j) := by
  intro i j
  have heq : (fun x => (A x * B x) i j) = fun x => ∑ k : Fin m, A x i k * B x k j := by
    ext x; rw [Matrix.mul_apply]
  rw [heq]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

lemma contDiff_matrix_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 1 (fun x => A x i j)) :
    ∀ (d : ℕ) (i j : Fin m), ContDiff ℂ 1 (fun x => (A x ^ d) i j) := by
  intro d
  induction d with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact contDiff_const
  | succ d ih =>
    intro i j
    simp_rw [pow_succ]
    exact contDiff_matrix_mul ih hA i j

lemma contDiff_aeval_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m N : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ} {p : E → ℂ[X]}
    (hA : ∀ i j, ContDiff ℂ 1 (fun x => A x i j))
    (hp : ∀ k, ContDiff ℂ 1 (fun x => (p x).coeff k))
    (hdeg : ∀ x, (p x).natDegree ≤ N) :
    ∀ i j, ContDiff ℂ 1 (fun x => (aeval (A x) (p x)) i j) := by
  intro i j
  have heq : (fun x => (aeval (A x) (p x)) i j) =
      fun x => ∑ k ∈ Finset.range (N + 1), (p x).coeff k * (A x ^ k) i j := by
    ext x
    have hpeq : p x = ∑ k ∈ Finset.range (N + 1), C ((p x).coeff k) * X ^ k := by
      apply Polynomial.ext
      intro r
      rw [finsetSum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg x) (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h1 := congr_arg (fun q => (aeval (A x) q) i j) hpeq
    rw [h1]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun k _ => (hp k).mul (contDiff_matrix_pow hA k i j)

lemma contDiff_companion_monicDeriv_polyOf {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ =>
      companion (n - 1) (monicDeriv n (polyOf a)) i j) := by
  simp only [companion, of_apply]
  split_ifs
  · simp_rw [coeff_monicDeriv, coeff_polyOf hn]
    have hcoeff : ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ =>
        if (i : ℕ) + 1 = n then (1 : ℂ)
        else if h : (i : ℕ) + 1 < n - 1 then a ⟨(i : ℕ) + 1, h⟩
        else 0) := by
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℂ ℂ _
      · exact contDiff_const
    exact (contDiff_const.mul (hcoeff.mul contDiff_const)).neg
  · exact contDiff_const
  · exact contDiff_const

lemma contDiff_polyOf_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ => (polyOf a).coeff k) := by
  simp_rw [coeff_polyOf hn]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ _
  · exact contDiff_const

lemma contDiff_critPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) := by
  apply contDiff_charpoly_coeff
  exact contDiff_aeval_entry
    (contDiff_companion_monicDeriv_polyOf hn)
    (contDiff_polyOf_coeff hn)
    (fun a => le_of_eq (natDegree_polyOf hn a))

lemma differentiable_critPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) :=
  (contDiff_critPoly_coeff hn k).differentiable (by simp)

lemma contDiff_remCoeffs {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ => remCoeffs a) := by
  rw [contDiff_pi]
  intro k
  simp_rw [remCoeffs_eq_aeval_companion hn, sq]
  exact contDiff_aeval_entry
    (contDiff_companion_monicDeriv_polyOf hn)
    (fun r => contDiff_coeff_mul (contDiff_polyOf_coeff hn) (contDiff_polyOf_coeff hn) r)
    (fun a => by
      have := natDegree_mul_le (p := polyOf a) (q := polyOf a)
      exact le_trans this (by rw [natDegree_polyOf hn a]))
    k ⟨0, by omega⟩

lemma differentiable_remCoeffs {n : ℕ} (hn : 2 ≤ n) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => remCoeffs a) :=
  (contDiff_remCoeffs hn).differentiable (by simp)

/-- Dual-number lift predicate for connecting DualNumber ℂ algebra to HasDerivAt at 0. -/
def IsDualLift (f : ℝ → ℂ) (d : DualNumber ℂ) : Prop :=
  f 0 = d.fst ∧ HasDerivAt f d.snd 0

lemma isDualLift_const (c : ℂ) : IsDualLift (fun _ => c) (inl c) :=
  ⟨rfl, hasDerivAt_const 0 c⟩

lemma isDualLift_affine (x v : ℂ) :
    IsDualLift (fun t : ℝ => x + (t : ℂ) * v) (inl x + inr v) := by
  constructor
  · simp
  · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) (1 * v) 0 := h1.mul_const v
    simpa [one_mul] using h2.const_add x

lemma isDualLift_add {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t + g t) (d₁ + d₂) :=
  ⟨by simp [hf.1, hg.1], hf.2.add hg.2⟩

lemma isDualLift_neg {f : ℝ → ℂ} {d : DualNumber ℂ}
    (hf : IsDualLift f d) : IsDualLift (fun t => -f t) (-d) :=
  ⟨by simp [hf.1], hf.2.neg⟩

lemma isDualLift_sub {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t - g t) (d₁ - d₂) :=
  ⟨by simp [hf.1, hg.1], hf.2.sub hg.2⟩

lemma isDualLift_mul {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t * g t) (d₁ * d₂) := by
  constructor
  · simp [hf.1, hg.1]
  · have h : HasDerivAt (fun t => f t * g t) (d₁.snd * g 0 + f 0 * d₂.snd) 0 := hf.2.mul hg.2
    rw [hf.1, hg.1] at h
    refine h.congr_deriv ?_
    rw [DualNumber.snd_mul]
    ring

lemma isDualLift_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {d : ι → DualNumber ℂ}
    (h : ∀ i ∈ s, IsDualLift (f i) (d i)) :
    IsDualLift (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDualLift_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isDualLift_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isDualLift_poly_mul {p q : ℝ → ℂ[X]} {pd qd : (DualNumber ℂ)[X]}
    (hp : ∀ k, IsDualLift (fun t => (p t).coeff k) (pd.coeff k))
    (hq : ∀ k, IsDualLift (fun t => (q t).coeff k) (qd.coeff k)) (k : ℕ) :
    IsDualLift (fun t => (p t * q t).coeff k) ((pd * qd).coeff k) := by
  simp_rw [coeff_mul]
  exact isDualLift_sum _ fun ij _ => isDualLift_mul (hp ij.1) (hq ij.2)

lemma isDualLift_poly_prod {ι : Type*} (s : Finset ι) {p : ι → ℝ → ℂ[X]}
    {pd : ι → (DualNumber ℂ)[X]}
    (hp : ∀ i ∈ s, ∀ k, IsDualLift (fun t => (p i t).coeff k) ((pd i).coeff k)) :
    ∀ k, IsDualLift (fun t => (∏ i ∈ s, p i t).coeff k) ((∏ i ∈ s, pd i).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
  | insert a s ha ih =>
    intro k
    simp_rw [Finset.prod_insert ha]
    exact isDualLift_poly_mul (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) k

lemma isDualLift_charpoly {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Md : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hM : ∀ i j, IsDualLift (fun t => M t i j) (Md i j)) (k : ℕ) :
    IsDualLift (fun t => (M t).charpoly.coeff k) ((Md.charpoly).coeff k) := by
  have hL : (fun t => (M t).charpoly.coeff k) =
      fun t => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix (M t)) (σ i) i).coeff k := by
    ext t
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _; rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  have hR : (Md.charpoly).coeff k =
      ∑ σ : Equiv.Perm (Fin m),
        inl ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix Md) (σ i) i).coeff k := by
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : DualNumber ℂ) = inl ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [← map_intCast (inlHom ℂ ℂ)]; rfl
    rw [hcast]
  rw [hL, hR]
  refine isDualLift_sum Finset.univ fun σ _ => isDualLift_mul (isDualLift_const _) ?_
  refine isDualLift_poly_prod Finset.univ (fun i _ r => ?_) k
  by_cases h : σ i = i
  · have hcm1 : (fun t => (charmatrix (M t) (σ i) i).coeff r) =
        fun t => (X - C (M t (σ i) i)).coeff r := by ext t; simp [charmatrix, h]
    have hcm2 : (charmatrix Md (σ i) i).coeff r = (X - C (Md (σ i) i)).coeff r := by
      simp [charmatrix, h]
    rw [hcm1, hcm2]
    simp_rw [coeff_sub, coeff_X, coeff_C]
    refine isDualLift_sub ?_ ?_
    · split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
    · split_ifs <;> [exact hM (σ i) i; exact isDualLift_const 0]
  · have hcm1 : (fun t => (charmatrix (M t) (σ i) i).coeff r) =
        fun t => (-C (M t (σ i) i)).coeff r := by ext t; simp [charmatrix, h]
    have hcm2 : (charmatrix Md (σ i) i).coeff r = (-C (Md (σ i) i)).coeff r := by
      simp [charmatrix, h]
    rw [hcm1, hcm2]
    simp_rw [coeff_neg, coeff_C]
    exact isDualLift_neg (by split_ifs <;> [exact hM (σ i) i; exact isDualLift_const 0])

lemma isDualLift_matrix_mul {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad Bd : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j))
    (hB : ∀ i j, IsDualLift (fun t => B t i j) (Bd i j)) :
    ∀ i j, IsDualLift (fun t => (A t * B t) i j) ((Ad * Bd) i j) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact isDualLift_sum Finset.univ fun k _ => isDualLift_mul (hA i k) (hB k j)

lemma isDualLift_matrix_pow {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j)) :
    ∀ (d : ℕ) (i j : Fin m), IsDualLift (fun t => (A t ^ d) i j) ((Ad ^ d) i j) := by
  intro d
  induction d with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
  | succ d ih =>
    intro i j
    simp_rw [pow_succ]
    exact isDualLift_matrix_mul ih hA i j

lemma isDualLift_aeval {m N : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    {p : ℝ → ℂ[X]} {pd : (DualNumber ℂ)[X]}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j))
    (hp : ∀ k, IsDualLift (fun t => (p t).coeff k) (pd.coeff k))
    (hdeg : ∀ t, (p t).natDegree ≤ N) (hdegd : pd.natDegree ≤ N) :
    ∀ i j, IsDualLift (fun t => (aeval (A t) (p t)) i j) ((aeval Ad pd) i j) := by
  intro i j
  have hpeq : ∀ t, (aeval (A t) (p t)) i j =
      ∑ k ∈ Finset.range (N + 1), (p t).coeff k * (A t ^ k) i j := by
    intro t
    have h1 : p t = ∑ k ∈ Finset.range (N + 1), C ((p t).coeff k) * X ^ k := by
      apply Polynomial.ext; intro r
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg t) (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h2 := congr_arg (fun q => (aeval (A t) q) i j) h1
    rw [h2]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  have hdeq : (aeval Ad pd) i j =
      ∑ k ∈ Finset.range (N + 1), pd.coeff k * (Ad ^ k) i j := by
    have h1 : pd = ∑ k ∈ Finset.range (N + 1), C (pd.coeff k) * X ^ k := by
      apply Polynomial.ext; intro r
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegd (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h2 := congr_arg (fun q => (aeval Ad q) i j) h1
    rw [h2]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hpeq, hdeq]
  exact isDualLift_sum (Finset.range (N + 1)) fun k _ =>
    isDualLift_mul (hp k) (isDualLift_matrix_pow hA k i j)

/-- Taylor expansion of a polynomial lifted to DualNumber ℂ. -/
lemma eval_map_inl_add_inr (q : ℂ[X]) (x y : ℂ) :
    (q.map (inlHom ℂ ℂ)).eval (inl x + inr y) =
      inl (q.eval x) + inr (y * q.derivative.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, eval_add, derivative_add, ih₁, ih₂]
    ext <;> simp [mul_add]
  | monomial k a =>
    simp only [Polynomial.map_monomial, eval_monomial, derivative_monomial, inlHom_apply]
    have hpow : ∀ k : ℕ, (inl x + inr y : DualNumber ℂ) ^ k =
        inl (x ^ k) + inr ((k : ℂ) * x ^ (k - 1) * y) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        ext
        · simp [pow_succ]
        · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero,
            snd_add, snd_inl, snd_inr, zero_add]
          cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
            ring
    rw [hpow k]
    ext
    · simp
    · simp only [DualNumber.snd_mul, fst_inl, snd_inl, fst_add, fst_inr, add_zero,
        snd_add, snd_inr, zero_add, zero_mul]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring

lemma eval_eps_mul_map_inl (q : ℂ[X]) (x y : ℂ) :
    (C (eps : DualNumber ℂ) * q.map (inlHom ℂ ℂ)).eval (inl x + inr y) =
      inr (q.eval x) := by
  rw [eval_mul, eval_C, eval_map_inl_add_inr]
  ext
  · simp
  · simp

/-- Perturbation sequence making a finite tuple of complex numbers pairwise distinct. -/
lemma exists_perturbation_injective {m : ℕ} (c : Fin m → ℂ) :
    ∃ N : ℕ, ∀ k ≥ N,
      Function.Injective (fun i : Fin m =>
        c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)) := by
  let bad : Set ℕ := {k : ℕ | ∃ i j : Fin m, i ≠ j ∧
    c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2) =
    c j + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((j : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)}
  have hfin : bad.Finite := by
    have hsub : bad ⊆ ⋃ p ∈ (Finset.univ.offDiag : Finset (Fin m × Fin m)),
        {k : ℕ | c p.1 + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((p.1 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2) =
                 c p.2 + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((p.2 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)} := by
      intro k hk
      rcases hk with ⟨i, j, hij, heq⟩
      exact Set.mem_biUnion (x := (i, j))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩) heq
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_
    have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hdiff_ne : ((p.1 : ℂ) - (p.2 : ℂ)) ≠ 0 := by
      intro h
      have h1 : (p.1 : ℂ) = (p.2 : ℂ) := sub_eq_zero.mp h
      exact hij (Fin.ext (Nat.cast_injective h1))
    refine Set.Subsingleton.finite fun k₁ hk₁ k₂ hk₂ => ?_
    dsimp only [Set.mem_ofPred_eq] at hk₁ hk₂
    have h1 : (((1 / ((k₁ + 1 : ℕ) : ℝ) : ℝ) : ℂ) - ((1 / ((k₂ + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ((p.1 : ℂ) - (p.2 : ℂ)) = 0 := by
      linear_combination hk₁ - hk₂
    have h2 : ((1 / ((k₁ + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((1 / ((k₂ + 1 : ℕ) : ℝ) : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdiff_ne)
    have h3 : (1 : ℝ) / ((k₁ + 1 : ℕ) : ℝ) = 1 / ((k₂ + 1 : ℕ) : ℝ) := Complex.ofReal_injective h2
    have h4 : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) := by
      have := congr_arg Inv.inv h3
      simpa using this
    exact Nat.succ_injective (Nat.cast_injective h4)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk i j hij => ?_⟩
  by_contra hne
  have hmem : k ∈ bad := ⟨i, j, hne, hij⟩
  have hle := hN hmem
  omega

/-- Helper: product over a List equals Finset product over Fin L.length. -/
lemma list_prod_eq_fin_prod {R : Type*} [CommMonoid R] (L : List R) :
    L.prod = ∏ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ (fun i : Fin (L.length + 1) => (a :: L)[i])

/-- Every monic degree-m polynomial over C splits into m linear factors. -/
lemma exists_roots_prod_of_monic {m : ℕ} {g : ℂ[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) :
    ∃ c : Fin m → ℂ, g = ∏ i : Fin m, (X - C (c i)) := by
  have hsp : g.Splits := IsAlgClosed.splits g
  have hcard : g.roots.card = m := by rw [← hg_deg]; exact hsp.natDegree_eq_card_roots.symm
  let L := g.roots.toList
  have hlen : L.length = m := by rw [Multiset.length_toList, hcard]
  refine ⟨fun i => L[i.cast hlen.symm], ?_⟩
  have hprod := hsp.eq_prod_roots_of_monic hg_monic
  conv_lhs => rw [hprod]
  have hml : g.roots = Multiset.ofList L := (Multiset.coe_toList g.roots).symm
  conv_lhs => rw [hml]
  rw [Multiset.map_coe, Multiset.prod_coe, list_prod_eq_fin_prod]
  refine Finset.prod_equiv (finCongr (by simp [hlen])) (by simp) fun i _ => ?_
  simp

/-- For every monic degree-n polynomial p over C, critPolyOfPoly n p = prod_i (X - C (p.eval (c i))). -/
lemma critPolyOfPoly_eq_prod {n : ℕ} (_hn : 2 ≤ n) {p : ℂ[X]}
    (_hm : p.Monic) (_hd : p.natDegree = n)
    {c : Fin (n - 1) → ℂ} (hg : monicDeriv n p = ∏ i : Fin (n - 1), (X - C (c i))) :
    critPolyOfPoly n p = ∏ i : Fin (n - 1), (X - C (p.eval (c i))) := by
  obtain ⟨N, hN⟩ := exists_perturbation_injective c
  let cseq : ℕ → Fin (n - 1) → ℂ := fun k i =>
    c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let gseq : ℕ → ℂ[X] := fun k => ∏ i : Fin (n - 1), (X - C (cseq k i))
  have htend_c : ∀ i : Fin (n - 1), Filter.Tendsto (fun k : ℕ => cseq k i) Filter.atTop (nhds (c i)) := by
    intro i
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have h1 : Filter.Tendsto (fun k : ℕ => ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa [cseq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have heq_ev : ∀ k ≥ N,
      (aeval (companion (n - 1) (gseq k)) p).charpoly =
        ∏ i : Fin (n - 1), (X - C (p.eval (cseq k i))) := by
    intro k hk
    have hmon : (gseq k).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hdeg : (gseq k).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    have hroot : ∀ i : Fin (n - 1), (gseq k).eval (cseq k i) = 0 := by
      intro i
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hV : IsUnit (vandermonde (cseq k)).det :=
      isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (hN k hk))
    exact charpoly_aeval_companion_of_isUnit_vandermonde (cseq k) (gseq k) hmon hdeg hroot hV p
  apply Polynomial.ext
  intro r
  have hLHS : Filter.Tendsto (fun k => ((aeval (companion (n - 1) (gseq k)) p).charpoly).coeff r)
      Filter.atTop (nhds ((critPolyOfPoly n p).coeff r)) := by
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ =>
        ((aeval (companion (n - 1) (∏ i : Fin (n - 1), (X - C (v i)))) p).charpoly).coeff r) := by
      refine (contDiff_charpoly_coeff (m := n - 1) ?_ r).continuous
      refine contDiff_aeval_entry ?_ (fun _ => contDiff_const) (fun _ => le_rfl)
      intro i j
      simp only [companion, of_apply]
      split_ifs
      · refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) i).neg
        simp_rw [coeff_sub, coeff_X, coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
      · exact contDiff_const
      · exact contDiff_const
    have htc : Filter.Tendsto cseq Filter.atTop (nhds c) := tendsto_pi_nhds.mpr htend_c
    have hlim := (hcont.tendsto c).comp htc
    have hval : ((aeval (companion (n - 1) (∏ i : Fin (n - 1), (X - C (c i)))) p).charpoly).coeff r =
        (critPolyOfPoly n p).coeff r := by
      unfold critPolyOfPoly
      rw [← hg]
    rwa [hval] at hlim
  have hRHS : Filter.Tendsto (fun k => (∏ i : Fin (n - 1), (X - C (p.eval (cseq k i)))).coeff r)
      Filter.atTop (nhds ((∏ i : Fin (n - 1), (X - C (p.eval (c i)))).coeff r)) := by
    have hp_cd_all : ∀ q : ℂ[X], ContDiff ℂ 1 (fun z : ℂ => q.eval z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp_rw [eval_add]; exact ih₁.add ih₂
      | monomial k a => simp_rw [eval_monomial]; exact contDiff_const.mul (contDiff_id.pow k)
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ =>
        (∏ i : Fin (n - 1), (X - C (p.eval (v i)))).coeff r) := by
      refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
      simp_rw [coeff_sub, coeff_X, coeff_C]
      refine contDiff_const.sub ?_
      split_ifs
      · exact (hp_cd_all p).comp (contDiff_apply ℂ ℂ l)
      · exact contDiff_const
    exact (hcont.tendsto c).comp (tendsto_pi_nhds.mpr htend_c)
  have hLHS' : Filter.Tendsto (fun k => (∏ i : Fin (n - 1), (X - C (p.eval (cseq k i)))).coeff r)
      Filter.atTop (nhds ((critPolyOfPoly n p).coeff r)) := by
    refine hLHS.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    rw [heq_ev k hk]
  exact tendsto_nhds_unique hLHS' hRHS

/-- RHS polynomial of the critical-value PDE: -X^2 * C' + (m * X - C.coeff (m - 1)) * C. -/
noncomputable def critRHS (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  -(X ^ 2 * derivative P) + (C (m : ℂ) * X - C (P.coeff (m - 1))) * P

lemma prod_X_sub_C_coeff_sub_one {ι : Type*} (s : Finset ι) (v : ι → ℂ) (hs : 1 ≤ s.card) :
    (∏ i ∈ s, (X - C (v i))).coeff (s.card - 1) = -∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    simp only [Nat.add_sub_cancel]
    by_cases hs0 : s = ∅
    · subst hs0
      simp
    · have hs1 : 1 ≤ s.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
      have hmon : (∏ i ∈ s, (X - C (v i))).Monic :=
        monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
      have hdeg : (∏ i ∈ s, (X - C (v i))).natDegree = s.card := by
        rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
        simp
      rw [sub_mul, coeff_sub, coeff_C_mul]
      have hX : (X * ∏ i ∈ s, (X - C (v i))).coeff s.card =
          (∏ i ∈ s, (X - C (v i))).coeff (s.card - 1) := by
        conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
        rw [coeff_X_mul]
      have hc1 : (∏ i ∈ s, (X - C (v i))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmon.coeff_natDegree
      rw [hX, ih hs1, hc1, mul_one]
      ring

lemma prod_dual_sq_eq {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ∏ i ∈ s, (X - C (inl (v i) + inr ((v i) ^ 2))) =
      (∏ i ∈ s, (X - C (v i))).map (inlHom ℂ ℂ) +
      C (eps : DualNumber ℂ) *
        (-(X ^ 2 * derivative (∏ i ∈ s, (X - C (v i)))) +
          (C (s.card : ℂ) * X + C (∑ i ∈ s, v i)) * (∏ i ∈ s, (X - C (v i)))).map
            (inlHom ℂ ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha, ih]
    set P : ℂ[X] := ∏ i ∈ s, (X - C (v i))
    set S : ℂ := ∑ i ∈ s, v i
    set R : ℂ[X] := -(X ^ 2 * derivative P) + (C (s.card : ℂ) * X + C S) * P
    have hlin : X - C (inl (v a) + inr ((v a) ^ 2)) =
        (X - C (v a)).map (inlHom ℂ ℂ) -
          C (eps : DualNumber ℂ) * (C ((v a) ^ 2)).map (inlHom ℂ ℂ) := by
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, inlHom_apply, C_add, ← C_mul]
      have hinr : inr ((v a) ^ 2) = (eps : DualNumber ℂ) * inl ((v a) ^ 2) := by
        ext <;> simp
      rw [hinr]
      ring
    have heps2 : (C (eps : DualNumber ℂ)) * C (eps : DualNumber ℂ) = 0 := by
      rw [← C_mul]
      have : (eps : DualNumber ℂ) * eps = 0 := by ext <;> simp
      rw [this, map_zero]
    rw [hlin]
    set A : (DualNumber ℂ)[X] := (X - C (v a)).map (inlHom ℂ ℂ)
    set B : (DualNumber ℂ)[X] := (C ((v a) ^ 2)).map (inlHom ℂ ℂ)
    set E : (DualNumber ℂ)[X] := C (eps : DualNumber ℂ)
    set P' : (DualNumber ℂ)[X] := P.map (inlHom ℂ ℂ)
    set R' : (DualNumber ℂ)[X] := R.map (inlHom ℂ ℂ)
    have hexpand : (A - E * B) * (P' + E * R') =
        ((X - C (v a)) * P).map (inlHom ℂ ℂ) +
          E * ((X - C (v a)) * R - C ((v a) ^ 2) * P).map (inlHom ℂ ℂ) := by
      have h1 : (A - E * B) * (P' + E * R') = A * P' + E * (A * R' - B * P') - (E * E) * (B * R') := by
        rw [sub_mul, mul_add, mul_add, mul_sub]
        have h2 : E * B * (E * R') = (E * E) * (B * R') := by
          rw [mul_assoc, mul_left_comm B E, ← mul_assoc]
        have h3 : A * (E * R') = E * (A * R') := by rw [← mul_assoc, mul_comm A E, mul_assoc]
        have h4 : E * B * P' = E * (B * P') := by rw [mul_assoc]
        rw [h2, h3, h4]
        abel
      rw [h1, heps2, zero_mul, sub_zero]
      simp only [A, B, P', R', Polynomial.map_mul, Polynomial.map_sub]
    rw [hexpand]
    congr 2
    apply congr_arg (Polynomial.map (inlHom ℂ ℂ))
    have hderiv : derivative ((X - C (v a)) * P) = P + (X - C (v a)) * derivative P := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hderiv]
    simp only [R, Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow]
    ring

/-- Dual-number algebraic identity at a polynomial with distinct critical points. -/
lemma dual_critPoly_eq_of_distinct_crit {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ)
    {c : Fin (n - 1) → ℂ} (hc_inj : Function.Injective c)
    (hg : monicDeriv n (polyOf a) = ∏ i : Fin (n - 1), (X - C (c i))) :
    let p := polyOf a
    let R := p ^ 2 % derivative p
    let pd : (DualNumber ℂ)[X] := p.map (inlHom ℂ ℂ) + C eps * R.map (inlHom ℂ ℂ)
    let gd : (DualNumber ℂ)[X] :=
      (monicDeriv n p).map (inlHom ℂ ℂ) + C eps * (monicDeriv n R).map (inlHom ℂ ℂ)
    ∀ k : ℕ, (((aeval (companion (n - 1) gd) pd).charpoly).coeff k).snd =
      (critRHS (n - 1) (critPoly a)).coeff k := by
  intro p R pd gd k
  set g := monicDeriv n p
  have hg_mon : g.Monic := monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a)
  have hg_deg : g.natDegree = n - 1 := natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a)
  have hR_eq : R = p ^ 2 %ₘ g := by
    dsimp only [R, g, p]
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn a) (natDegree_polyOf hn a)]
  have hR_deg : R.natDegree < n - 1 := by
    rw [hR_eq]
    by_cases hrem : p ^ 2 %ₘ g = 0
    · rw [hrem, natDegree_zero]; omega
    · have hlt : (p ^ 2 %ₘ g).degree < g.degree := degree_modByMonic_lt (p ^ 2) hg_mon
      rw [← hg_deg]
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hg_mon.ne_zero])
  have hgd_deg_R : (monicDeriv n R).natDegree < n - 1 := by
    have h1 : (monicDeriv n R).natDegree ≤ (derivative R).natDegree := by
      rw [monicDeriv]; exact natDegree_C_mul_le _ _
    have h2 : (derivative R).natDegree ≤ R.natDegree - 1 := natDegree_derivative_le R
    omega
  have hinj : Function.Injective (inlHom ℂ ℂ) := TrivSqZeroExt.inl_injective
  have hgd_mon : gd.Monic := by
    have hgm : (g.map (inlHom ℂ ℂ)).natDegree = n - 1 := by
      rw [natDegree_map_eq_of_injective hinj _, hg_deg]
    have hlt : (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree <
        (g.map (inlHom ℂ ℂ)).natDegree := by
      rw [hgm]
      calc (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree := natDegree_map_eq_of_injective hinj _
        _ < n - 1 := hgd_deg_R
    exact (hg_mon.map (inlHom ℂ ℂ)).add_of_left (degree_lt_degree hlt)
  have hgd_deg : gd.natDegree = n - 1 := by
    have hgm : (g.map (inlHom ℂ ℂ)).natDegree = n - 1 := by
      rw [natDegree_map_eq_of_injective hinj _, hg_deg]
    have hlt : (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree <
        (g.map (inlHom ℂ ℂ)).natDegree := by
      rw [hgm]
      calc (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree := natDegree_map_eq_of_injective hinj _
        _ < n - 1 := hgd_deg_R
    dsimp only [gd]
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hgm]
  have hg_root : ∀ i : Fin (n - 1), g.eval (c i) = 0 := by
    intro i; rw [show g = ∏ j : Fin (n - 1), (X - C (c j)) from hg, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hg_deriv_ne : ∀ i : Fin (n - 1), g.derivative.eval (c i) ≠ 0 := by
    intro i
    rw [show g = ∏ j : Fin (n - 1), (X - C (c j)) from hg, derivative_prod_finset, eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun h => hji (hc_inj h.symm))
    · intro j _ hji
      rw [eval_mul, eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have hz : ∏ l ∈ Finset.univ.erase j, (X - C (c l)).eval (c i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hz, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  let δ : Fin (n - 1) → ℂ := fun i => -((monicDeriv n R).eval (c i) / g.derivative.eval (c i))
  let cd : Fin (n - 1) → DualNumber ℂ := fun i => inl (c i) + inr (δ i)
  have hgd_root : ∀ i : Fin (n - 1), gd.eval (cd i) = 0 := by
    intro i
    dsimp only [gd, cd]
    rw [eval_add, eval_map_inl_add_inr, eval_eps_mul_map_inl, hg_root i]
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, δ, snd_zero]
      rw [neg_mul, div_mul_cancel₀ _ (hg_deriv_ne i), neg_add_cancel]
  have hV_unit : IsUnit (vandermonde cd).det := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have hfst : fst (vandermonde cd).det = (vandermonde c).det := by
      have hmap : (vandermonde cd).map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) = vandermonde c := by
        ext i j
        simp only [Matrix.map_apply, vandermonde_apply, map_pow, fstHom_apply, cd,
          fst_add, fst_inl, fst_inr, add_zero]
      rw [← hmap]
      exact AlgHom.map_det (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (vandermonde cd)
    rw [hfst]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hc_inj)
  have hchar := charpoly_aeval_companion_of_isUnit_vandermonde cd gd hgd_mon hgd_deg hgd_root hV_unit pd
  have hp_eval : ∀ i : Fin (n - 1), pd.eval (cd i) = inl (p.eval (c i)) + inr ((p.eval (c i)) ^ 2) := by
    intro i
    dsimp only [pd, cd]
    rw [eval_add, eval_map_inl_add_inr, eval_eps_mul_map_inl]
    have hp'_zero : p.derivative.eval (c i) = 0 := by
      have h1 := hg_root i
      dsimp only [g, monicDeriv] at h1
      rw [eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hR_eval : R.eval (c i) = (p.eval (c i)) ^ 2 := by
      have hdiv := modByMonic_add_div (p ^ 2) g
      have he := congr_arg (eval (c i)) hdiv
      rw [eval_add, eval_mul, hg_root i, zero_mul, add_zero, eval_pow] at he
      rw [hR_eq, he]
    rw [hp'_zero, mul_zero, hR_eval]
    ext <;> simp
  simp_rw [hp_eval] at hchar
  rw [hchar, prod_dual_sq_eq]
  have hcp : critPoly a = ∏ i : Fin (n - 1), (X - C (p.eval (c i))) :=
    critPolyOfPoly_eq_prod hn (monic_polyOf hn a) (natDegree_polyOf hn a) hg
  rw [hcp]
  have hcoeff_m1 : (∏ i : Fin (n - 1), (X - C (p.eval (c i)))).coeff (n - 1 - 1) =
      -∑ i : Fin (n - 1), p.eval (c i) := by
    have := prod_X_sub_C_coeff_sub_one Finset.univ (fun i : Fin (n - 1) => p.eval (c i)) (by simp; omega)
    simpa using this
  rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
  simp only [inlHom_apply, snd_add, snd_inl, zero_add, DualNumber.snd_mul, fst_eps, snd_eps,
    zero_mul, one_mul, fst_inl, Finset.card_univ, Fintype.card_fin]
  simp only [critRHS, hcoeff_m1, map_neg, sub_neg_eq_add]

/-- Extend the fderiv identity to all centered monic polynomials by density. -/
lemma fderiv_critPoly_remCoeffs {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) a (remCoeffs a) =
      (critRHS (n - 1) (critPoly a)).coeff k := by
  obtain ⟨c, hc⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    (natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
  obtain ⟨N, hN⟩ := exists_perturbation_injective c
  let cseq : ℕ → Fin (n - 1) → ℂ := fun j i =>
    c i + ((1 / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let gseq : ℕ → ℂ[X] := fun j => ∏ i : Fin (n - 1), (X - C (cseq j i))
  let aseq : ℕ → Fin (n - 1) → ℂ := fun j r =>
    if (r : ℕ) = 0 then a ⟨0, by omega⟩
    else (n : ℂ) / ((r : ℕ) : ℂ) * (gseq j).coeff ((r : ℕ) - 1)
  have hsum_zero : ∑ i : Fin (n - 1), ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_nat : (∑ i : Fin (n - 1), (i : ℂ)) = ((n - 1 : ℕ) : ℂ) * ((n - 1 - 1 : ℕ) : ℂ) / 2 := by
      have h := Finset.sum_range_id (n - 1)
      have h2 : 2 * (∑ i ∈ Finset.range (n - 1), i) = (n - 1) * (n - 1 - 1) := by
        rw [h, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd]
      have h3 : (2 : ℂ) * (∑ i : Fin (n - 1), (i : ℂ)) = ((n - 1 : ℕ) : ℂ) * ((n - 1 - 1 : ℕ) : ℂ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ))]
        have h2c : ((2 * ∑ i ∈ Finset.range (n - 1), i : ℕ) : ℂ) = (((n - 1) * (n - 1 - 1) : ℕ) : ℂ) :=
          congr_arg Nat.cast h2
        push_cast at h2c
        exact h2c
      linear_combination h3 / 2
    rw [hsum_nat]
    ring
  have hsum_c : ∑ i : Fin (n - 1), c i = 0 := by
    have h1 := prod_X_sub_C_coeff_sub_one Finset.univ c (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [← hc, coeff_monicDeriv, Nat.sub_add_cancel (by omega : 1 ≤ n - 1)] at h1
    have h2 : (polyOf a).coeff (n - 1) = 0 := coeff_sub_one_polyOf hn a
    rw [h2, zero_mul, mul_zero] at h1
    exact neg_eq_zero.mp h1.symm
  have hgseq_m1 : ∀ j, (gseq j).coeff (n - 1 - 1) = 0 := by
    intro j
    have h1 := prod_X_sub_C_coeff_sub_one Finset.univ (cseq j) (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    have hsum : ∑ i : Fin (n - 1), cseq j i = 0 := by
      simp only [cseq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c, hsum_zero, mul_zero, add_zero]
    rw [hsum, neg_zero]
  have hmd_aseq : ∀ j, monicDeriv n (polyOf (aseq j)) = gseq j := by
    intro j
    have hg_mon : (gseq j).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hg_deg : (gseq j).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    apply Polynomial.ext
    intro r
    rw [coeff_monicDeriv, coeff_polyOf hn]
    by_cases hr : r + 1 = n
    · have hrm : r = n - 1 := by omega
      subst hrm
      have h1 : (n - 1 + 1 : ℕ) = n := by omega
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [h1, ite_true, one_mul, inv_mul_cancel₀ hn0]
      rw [← hg_deg, hg_mon.coeff_natDegree]
    · by_cases hr1 : r + 1 < n - 1
      · simp only [hr, hr1, dite_true, ite_false, aseq]
        have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
        simp only [hne0, ite_false, Nat.add_sub_cancel]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
        field_simp
      · by_cases hrm1 : r = n - 1 - 1
        · subst hrm1
          simp only [hr, hr1, dite_false, ite_false, zero_mul, mul_zero]
          exact (hgseq_m1 j).symm
        · have hgt : (gseq j).natDegree < r := by omega
          simp only [hr, hr1, dite_false, ite_false, zero_mul, mul_zero]
          exact (coeff_eq_zero_of_natDegree_lt hgt).symm
  have htend_c : ∀ i : Fin (n - 1), Filter.Tendsto (fun j : ℕ => cseq j i) Filter.atTop (nhds (c i)) := by
    intro i
    have h0 : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have h1 : Filter.Tendsto (fun j : ℕ => ((1 / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa [cseq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have htend_g : ∀ r : ℕ, Filter.Tendsto (fun j : ℕ => (gseq j).coeff r) Filter.atTop
      (nhds ((monicDeriv n (polyOf a)).coeff r)) := by
    intro r
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ => (∏ i : Fin (n - 1), (X - C (v i))).coeff r) := by
      refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
      simp_rw [coeff_sub, coeff_X, coeff_C]
      exact contDiff_const.sub
        (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
    have hlim := (hcont.tendsto c).comp (tendsto_pi_nhds.mpr htend_c)
    rwa [← hc] at hlim
  have htend_a : Filter.Tendsto aseq Filter.atTop (nhds a) := by
    rw [tendsto_pi_nhds]
    intro r
    by_cases hr0 : (r : ℕ) = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr']
      simp only [aseq, ite_true]
      exact tendsto_const_nhds
    · simp only [aseq, hr0, ite_false]
      have hlim := (tendsto_const_nhds (x := (n : ℂ) / ((r : ℕ) : ℂ))).mul (htend_g ((r : ℕ) - 1))
      have hval : (n : ℂ) / ((r : ℕ) : ℂ) * (monicDeriv n (polyOf a)).coeff ((r : ℕ) - 1) = a r := by
        rw [coeff_monicDeriv, Nat.sub_add_cancel (by omega : 1 ≤ (r : ℕ)), coeff_polyOf hn]
        have h1 : (r : ℕ) ≠ n := by omega
        simp only [h1, ite_false, r.isLt, dite_true, Fin.eta]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0' : ((r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        field_simp
      rwa [hval] at hlim
  have hLHS_eq : ∀ b : Fin (n - 1) → ℂ,
      let pb := polyOf b
      let Rb := pb ^ 2 % derivative pb
      let pbd : (DualNumber ℂ)[X] := pb.map (inlHom ℂ ℂ) + C eps * Rb.map (inlHom ℂ ℂ)
      let gbd : (DualNumber ℂ)[X] :=
        (monicDeriv n pb).map (inlHom ℂ ℂ) + C eps * (monicDeriv n Rb).map (inlHom ℂ ℂ)
      (((aeval (companion (n - 1) gbd) pbd).charpoly).coeff k).snd =
        fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b) := by
    intro b pb Rb pbd gbd
    have hinj : Function.Injective (inlHom ℂ ℂ) := TrivSqZeroExt.inl_injective
    have hR_deg : Rb.natDegree < n - 1 := by
      have hR_eq : Rb = pb ^ 2 %ₘ monicDeriv n pb := by
        dsimp only [Rb, pb]
        rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn b) (natDegree_polyOf hn b)]
      rw [hR_eq]
      by_cases hrem : pb ^ 2 %ₘ monicDeriv n pb = 0
      · rw [hrem, natDegree_zero]; omega
      · have hmon := monic_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b)
        have hdeg := natDegree_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b)
        have hlt : (pb ^ 2 %ₘ monicDeriv n pb).degree < (monicDeriv n pb).degree :=
          degree_modByMonic_lt (pb ^ 2) hmon
        rw [← hdeg]
        exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hmon.ne_zero])
    have hRb_eq : ∀ r : ℕ, Rb.coeff r = if h : r < n - 1 then remCoeffs b ⟨r, h⟩ else 0 := by
      intro r
      split_ifs with h
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hlift_p : ∀ r : ℕ,
        IsDualLift (fun t : ℝ => (polyOf (b + (t : ℂ) • remCoeffs b)).coeff r) (pbd.coeff r) := by
      intro r
      dsimp only [pbd, pb]
      rw [coeff_add, coeff_map, coeff_C_mul, coeff_map, inlHom_apply, hRb_eq, coeff_polyOf hn]
      simp_rw [coeff_polyOf hn]
      by_cases h1 : r = n
      · have h2' : ¬ n < n - 1 := by omega
        simp only [h1, ite_true, h2', dite_false, map_zero, mul_zero, add_zero]
        exact isDualLift_const 1
      · by_cases h2 : r < n - 1
        · simp only [h1, ite_false, h2, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            inlHom_apply]
          have heq : inl (b ⟨r, h2⟩) + eps * inl (remCoeffs b ⟨r, h2⟩) =
              inl (b ⟨r, h2⟩) + inr (remCoeffs b ⟨r, h2⟩) := by
            ext <;> simp
          rw [heq]
          exact isDualLift_affine (b ⟨r, h2⟩) (remCoeffs b ⟨r, h2⟩)
        · simp only [h1, ite_false, h2, dite_false, map_zero, mul_zero, add_zero]
          exact isDualLift_const 0
    have hlift_comp : ∀ i j : Fin (n - 1),
        IsDualLift (fun t : ℝ => companion (n - 1) (monicDeriv n (polyOf (b + (t : ℂ) • remCoeffs b))) i j)
          (companion (n - 1) gbd i j) := by
      intro i j
      simp only [companion, of_apply]
      split_ifs
      · refine isDualLift_neg ?_
        dsimp only [gbd, pb]
        rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
        simp_rw [coeff_monicDeriv]
        have hmul := isDualLift_mul (isDualLift_const (n : ℂ)⁻¹)
          (isDualLift_mul (hlift_p ((i : ℕ) + 1)) (isDualLift_const (((i : ℕ) + 1 : ℕ) : ℂ)))
        have heq : inl (n : ℂ)⁻¹ * (pbd.coeff ((i : ℕ) + 1) * inl (((i : ℕ) + 1 : ℕ) : ℂ)) =
            inlHom ℂ ℂ ((n : ℂ)⁻¹ * ((polyOf b).coeff ((i : ℕ) + 1) * (((i : ℕ) + 1 : ℕ) : ℂ))) +
            eps * inlHom ℂ ℂ ((n : ℂ)⁻¹ * (Rb.coeff ((i : ℕ) + 1) * (((i : ℕ) + 1 : ℕ) : ℂ))) := by
          dsimp only [pbd, pb]
          rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
          ext <;> simp [inlHom_apply]
        rwa [heq] at hmul
      · exact isDualLift_const 1
      · exact isDualLift_const 0
    have hpbd_deg : pbd.natDegree ≤ n := by
      calc pbd.natDegree
          ≤ max (pb.map (inlHom ℂ ℂ)).natDegree
              (C (eps : DualNumber ℂ) * Rb.map (inlHom ℂ ℂ)).natDegree := natDegree_add_le _ _
        _ ≤ n := by
            apply max_le
            · rw [natDegree_map_eq_of_injective hinj _, natDegree_polyOf hn b]
            · calc (C (eps : DualNumber ℂ) * Rb.map (inlHom ℂ ℂ)).natDegree
                  ≤ (Rb.map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
                _ = Rb.natDegree := natDegree_map_eq_of_injective hinj _
                _ ≤ n := by omega
    have hlift_cp := isDualLift_charpoly
      (isDualLift_aeval hlift_comp hlift_p (fun t => le_of_eq (natDegree_polyOf hn _)) hpbd_deg) k
    have hderiv_line : HasDerivAt (fun t : ℝ => (critPoly (b + (t : ℂ) • remCoeffs b)).coeff k)
        (((aeval (companion (n - 1) gbd) pbd).charpoly).coeff k).snd 0 := hlift_cp.2
    have hfderiv : HasDerivAt (fun t : ℝ => (critPoly (b + (t : ℂ) • remCoeffs b)).coeff k)
        (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b)) 0 := by
      have hfd := ((differentiable_critPoly_coeff hn k b).hasFDerivAt).restrictScalars ℝ
      have hline : HasDerivAt (fun t : ℝ => b + (t : ℂ) • remCoeffs b) (remCoeffs b) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • remCoeffs b) ((1 : ℂ) • remCoeffs b) 0 :=
          h1.smul_const (remCoeffs b)
        simpa [one_smul] using h2.const_add b
      have hb0 : b + ((0 : ℝ) : ℂ) • remCoeffs b = b := by simp
      rw [← hb0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [hb0] at hcomp
      exact hcomp
    exact hderiv_line.unique hfderiv
  have hcont_LHS : Continuous (fun b : Fin (n - 1) → ℂ =>
      fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b)) := by
    have hdiff_cp : ContDiff ℂ 1 (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) :=
      contDiff_critPoly_coeff hn k
    have hcont_fd : Continuous (fun b : Fin (n - 1) → ℂ =>
        fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b) :=
      hdiff_cp.continuous_fderiv (by simp)
    exact Continuous.clm_apply hcont_fd (differentiable_remCoeffs hn).continuous
  have hcont_RHS : Continuous (fun b : Fin (n - 1) → ℂ => (critRHS (n - 1) (critPoly b)).coeff k) := by
    have h1 : ∀ r, Continuous (fun b : Fin (n - 1) → ℂ => (critPoly b).coeff r) :=
      fun r => (differentiable_critPoly_coeff hn r).continuous
    have hRHS_eq : (fun b : Fin (n - 1) → ℂ => (critRHS (n - 1) (critPoly b)).coeff k) =
        fun b =>
          -((X ^ 2 * derivative (critPoly b)).coeff k) +
          ((C ((n - 1 : ℕ) : ℂ) * X - C ((critPoly b).coeff (n - 1 - 1))) * critPoly b).coeff k := by
      ext b; simp [critRHS]
    rw [hRHS_eq]
    have hder : ∀ r, Continuous (fun b : Fin (n - 1) → ℂ => (derivative (critPoly b)).coeff r) := by
      intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul continuous_const
    have hmul : ∀ {p q : (Fin (n - 1) → ℂ) → ℂ[X]},
        (∀ r, Continuous (fun b => (p b).coeff r)) →
        (∀ r, Continuous (fun b => (q b).coeff r)) →
        ∀ r, Continuous (fun b => (p b * q b).coeff r) := by
      intro p q hp hq r
      simp_rw [coeff_mul]
      exact continuous_finsetSum _ fun ij _ => (hp ij.1).mul (hq ij.2)
    refine (hmul (fun _ => continuous_const) hder k).neg.add (hmul (fun r => ?_) h1 k)
    simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    exact continuous_const.sub (by split_ifs <;> [exact h1 (n - 1 - 1); exact continuous_const])
  have hLimL := (hcont_LHS.tendsto a).comp htend_a
  have hLimR := (hcont_RHS.tendsto a).comp htend_a
  have hLimL' : Filter.Tendsto (fun j => (critRHS (n - 1) (critPoly (aseq j))).coeff k)
      Filter.atTop (nhds (fderiv ℂ (fun x => (critPoly x).coeff k) a (remCoeffs a))) := by
    refine hLimL.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    dsimp only [Function.comp_def]
    rw [← hLHS_eq (aseq j)]
    exact dual_critPoly_eq_of_distinct_crit hn (aseq j) (hN j hj) (hmd_aseq j) k
  exact tendsto_nhds_unique hLimL' hLimR

/-- Along any curve solving γ' = i * τ * remCoeffs(γ), critPoly(γ) solves the critical-value PDE. -/
lemma hasDerivWithinAt_critPoly_of_ode {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (fun j => Complex.I * (τ : ℂ) * remCoeffs (γ s) j) S s) (k : ℕ) :
    HasDerivWithinAt (fun t => (critPoly (γ t)).coeff k)
      (Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (γ s))).coeff k) S s := by
  have hfd := ((differentiable_critPoly_coeff hn k (γ s)).hasFDerivAt).restrictScalars ℝ
  have hcomp := hfd.comp_hasDerivWithinAt s hγ
  have hval : (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)).restrictScalars ℝ
      (fun j => Complex.I * (τ : ℂ) * remCoeffs (γ s) j) =
      Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (γ s))).coeff k := by
    change fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)
      ((Complex.I * (τ : ℂ)) • remCoeffs (γ s)) = _
    rw [map_smul, smul_eq_mul, fderiv_critPoly_remCoeffs hn (γ s) k]
  rw [hval] at hcomp
  exact hcomp

end CriticalPolyAndDualIdentity

section CriticalCompactness

lemma rootMultiplicity_derivative_of_pos {p : ℂ[X]} (hp : p ≠ 0) {ξ : ℂ}
    (hpos : 1 ≤ p.rootMultiplicity ξ) :
    p.derivative.rootMultiplicity ξ = p.rootMultiplicity ξ - 1 := by
  set k := p.rootMultiplicity ξ
  obtain ⟨q, hq_eq, hq_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp ξ
  have hq_eval : q.eval ξ ≠ 0 := by
    intro h
    exact hq_ndvd (dvd_iff_isRoot.mpr h)
  have hp' : p.derivative = (X - C ξ) ^ (k - 1) * (C (k : ℂ) * q + (X - C ξ) * q.derivative) := by
    rw [hq_eq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]
    have hpow : (X - C ξ) ^ k = (X - C ξ) ^ (k - 1) * (X - C ξ) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    conv_lhs => rw [hpow]
    ring
  have hfac_eval : (C (k : ℂ) * q + (X - C ξ) * q.derivative).eval ξ ≠ 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq_eval
  have hfac_ne : C (k : ℂ) * q + (X - C ξ) * q.derivative ≠ 0 := by
    intro h; rw [h, eval_zero] at hfac_eval; exact hfac_eval rfl
  rw [hp', rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hfac_ne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hfac_eval), add_zero]

/-- Step 1 of lem:critical-compactness: centered monic with all critical values 0 equals X^n. -/
lemma centered_monic_eq_X_pow_of_critVal_zero {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcv : ∀ c : ℂ, p.derivative.IsRoot c → p.eval c = 0) :
    p = X ^ n := by
  have hp_ne : p ≠ 0 := hm.ne_zero
  have hp'_deg : p.derivative.natDegree = n - 1 := natDegree_derivative_of_monic hn hm hd
  have hp'_ne : p.derivative ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hp'_deg; omega
  have hsp : p.Splits := IsAlgClosed.splits p
  have hsp' : p.derivative.Splits := IsAlgClosed.splits p.derivative
  let S : Finset ℂ := p.roots.toFinset
  have hsum_p : ∑ ξ ∈ S, p.rootMultiplicity ξ = n := by
    have h1 : ∑ ξ ∈ S, Multiset.count ξ p.roots = p.roots.card :=
      Multiset.toFinset_sum_count_eq p.roots
    simp_rw [count_roots] at h1
    rw [h1, ← hd]
    exact hsp.natDegree_eq_card_roots.symm
  have hsub : p.derivative.roots.toFinset ⊆ S := by
    intro c hc'
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hc'
    rw [Multiset.mem_toFinset, mem_roots hp_ne]
    exact hcv c hc'
  have hsum_p' : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = n - 1 := by
    have h1 : ∑ ξ ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity ξ = n - 1 := by
      have h0 : ∑ ξ ∈ p.derivative.roots.toFinset, Multiset.count ξ p.derivative.roots =
          p.derivative.roots.card := Multiset.toFinset_sum_count_eq p.derivative.roots
      simp_rw [count_roots] at h0
      rw [h0, ← hp'_deg]
      exact hsp'.natDegree_eq_card_roots.symm
    rw [← h1]
    apply (Finset.sum_subset hsub _).symm
    intro ξ _ hnot
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hnot
    exact rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)
  have hpos_S : ∀ ξ ∈ S, 1 ≤ p.rootMultiplicity ξ := by
    intro ξ hξ
    rw [Multiset.mem_toFinset, mem_roots hp_ne] at hξ
    exact Nat.pos_of_ne_zero (fun h => hp_ne (rootMultiplicity_eq_zero_iff.mp h hξ))
  have hsum_sub : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ + S.card = ∑ ξ ∈ S, p.rootMultiplicity ξ := by
    have hcongr : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = ∑ ξ ∈ S, (p.rootMultiplicity ξ - 1) :=
      Finset.sum_congr rfl fun ξ hξ => rootMultiplicity_derivative_of_pos hp_ne (hpos_S ξ hξ)
    rw [hcongr]
    have hadd : ∑ ξ ∈ S, ((p.rootMultiplicity ξ - 1) + 1) = ∑ ξ ∈ S, p.rootMultiplicity ξ :=
      Finset.sum_congr rfl fun ξ hξ => Nat.sub_add_cancel (hpos_S ξ hξ)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
    exact hadd
  rw [hsum_p', hsum_p] at hsum_sub
  have hScard : S.card = 1 := by omega
  obtain ⟨ξ, hS⟩ := Finset.card_eq_one.mp hScard
  have hmult : p.rootMultiplicity ξ = n := by
    rw [hS, Finset.sum_singleton] at hsum_p
    exact hsum_p
  have hroots : p.roots = Multiset.replicate n ξ := by
    ext z
    rw [count_roots, Multiset.count_replicate]
    by_cases hz : z = ξ
    · subst hz; simp [hmult]
    · have hnot : z ∉ S := by rw [hS, Finset.mem_singleton]; exact hz
      rw [Multiset.mem_toFinset, mem_roots hp_ne] at hnot
      simp [Ne.symm hz, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)]
  have hpeq : p = (X - C ξ) ^ n := by
    rw [hsp.eq_prod_roots_of_monic hm, hroots, Multiset.map_replicate, Multiset.prod_replicate]
  have hcoeff : ((X - C ξ) ^ n).coeff (n - 1) = -(n : ℂ) * ξ := by
    have h1 := prod_X_sub_C_coeff_sub_one (Finset.univ : Finset (Fin n)) (fun _ => ξ) (by simp; omega)
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1]
    ring
  rw [hpeq, hcoeff] at hc
  have hξ0 : ξ = 0 := by
    have hne : -(n : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hc).resolve_left hne
  rw [hpeq, hξ0, map_zero, sub_zero]

/-- Step 2 of lem:critical-compactness: uniform coefficient bound from critical-value bound. -/
lemma exists_coeff_bound_of_critVal_bound {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) → ‖a‖ ≤ R := by
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ k : ℕ, ∃ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) ∧
      ((k + 1 : ℕ) : ℝ) ^ n < ‖a‖ := by
    intro k
    exact hcontra (((k + 1 : ℕ) : ℝ) ^ n) (by positivity)
  choose aseq ha_cv ha_norm using hseq
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Kseq : ℕ → ℝ := fun k =>
    Finset.univ.sup' hne (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
  have hK_gt : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < Kseq k := by
    intro k
    have hex : ∃ j : Fin (n - 1), ((k + 1 : ℕ) : ℝ) ^ n < ‖aseq k j‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖aseq k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hall
      linarith [ha_norm k]
    obtain ⟨j, hj⟩ := hex
    have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
      Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
        (Finset.mem_univ j)
    have hpos_k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
      pow_le_pow_right₀ hpos_k (Nat.sub_le n j)
    have hlt_j : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) < ‖aseq k j‖ := lt_of_le_of_lt hpow_le hj
    have hexp_pos : (0 : ℝ) < 1 / ((n - (j : ℕ) : ℕ) : ℝ) := by
      have : 0 < n - (j : ℕ) := by omega
      positivity
    have hpow_lt : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) <
        ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hlt_j hexp_pos
    have hsimp : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel hne0, Real.rpow_one]
    rw [hsimp] at hpow_lt
    exact lt_of_lt_of_le hpow_lt hj_le
  have hK_pos : ∀ k : ℕ, 0 < Kseq k := fun k => lt_trans (by positivity) (hK_gt k)
  let bseq : ℕ → Fin (n - 1) → ℂ := fun k j =>
    (((Kseq k ^ (n - (j : ℕ)))⁻¹ : ℝ) : ℂ) * aseq k j
  have hb_sphere : ∀ k : ℕ, bseq k ∈ Metric.sphere (0 : Fin (n - 1) → ℂ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
      have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
        Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
          (Finset.mem_univ j)
      have hpow : ‖aseq k j‖ ≤ Kseq k ^ (n - (j : ℕ)) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hj_le
          (Nat.cast_nonneg (n - (j : ℕ)))
        rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
        have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
      rw [inv_mul_le_iff₀ (pow_pos (hK_pos k) _), mul_one]
      exact hpow
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne
        (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
      have hnorm_j0 : ‖bseq k j₀‖ = 1 := by
        simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
        have hpow : ‖aseq k j₀‖ = Kseq k ^ (n - (j₀ : ℕ)) := by
          have h1 : (‖aseq k j₀‖ ^ (1 / ((n - (j₀ : ℕ) : ℕ) : ℝ))) ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) =
              Kseq k ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) := by rw [← hj₀]
          rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
          have hne0 : ((n - (j₀ : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
        rw [hpow, inv_mul_cancel₀ (ne_of_gt (pow_pos (hK_pos k) _))]
      rw [← hnorm_j0]
      exact norm_le_pi_norm (bseq k) j₀
  obtain ⟨b, hb_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : Fin (n - 1) → ℂ) 1).tendsto_subseq hb_sphere
  -- Critical values of polyOf (bseq k) are bounded by (Kseq k)⁻¹ ^ n * M
  have hb_cv : ∀ k : ℕ, ∀ c : ℂ, (polyOf (bseq k)).derivative.IsRoot c →
      ‖(polyOf (bseq k)).eval c‖ ≤ (Kseq k ^ n)⁻¹ * M := by
    intro k c hc
    have hscale_eval : ∀ z : ℂ, (polyOf (bseq k)).eval z =
        ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * z) := by
      intro z
      simp only [polyOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
        mul_pow, mul_add, Finset.mul_sum]
      have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
      congr 1
      · field_simp
      · apply Finset.sum_congr rfl
        intro j _
        simp only [bseq, Complex.ofReal_inv, Complex.ofReal_pow]
        have hsub : n = (n - (j : ℕ)) + (j : ℕ) := by omega
        calc ((Kseq k : ℂ) ^ (n - (j : ℕ)))⁻¹ * aseq k j * z ^ (j : ℕ)
            = ((Kseq k : ℂ) ^ (n - (j : ℕ)) * (Kseq k : ℂ) ^ (j : ℕ))⁻¹ *
                (aseq k j * ((Kseq k : ℂ) ^ (j : ℕ) * z ^ (j : ℕ))) := by field_simp
          _ = ((Kseq k : ℂ) ^ n)⁻¹ * (aseq k j * ((Kseq k : ℂ) ^ (j : ℕ) * z ^ (j : ℕ))) := by
                rw [← pow_add, ← hsub]
    have hscale_deriv : ∀ z : ℂ, (polyOf (bseq k)).derivative.eval z =
        ((Kseq k : ℂ) ^ (n - 1))⁻¹ * (polyOf (aseq k)).derivative.eval ((Kseq k : ℂ) * z) := by
      intro z
      have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
      have hd1 : HasDerivAt (fun w : ℂ => (polyOf (bseq k)).eval w) ((polyOf (bseq k)).derivative.eval z) z :=
        Polynomial.hasDerivAt (polyOf (bseq k)) z
      have hd2 : HasDerivAt (fun w : ℂ => ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * w))
          (((Kseq k : ℂ) ^ n)⁻¹ * ((polyOf (aseq k)).derivative.eval ((Kseq k : ℂ) * z) * (Kseq k : ℂ))) z := by
        have hlin : HasDerivAt (fun w : ℂ => (Kseq k : ℂ) * w) ((Kseq k : ℂ) * 1) z :=
          (hasDerivAt_id z).const_mul (Kseq k : ℂ)
        rw [mul_one] at hlin
        exact ((Polynomial.hasDerivAt (polyOf (aseq k)) ((Kseq k : ℂ) * z)).comp z hlin).const_mul _
      have heq_f : (fun w : ℂ => (polyOf (bseq k)).eval w) =
          fun w : ℂ => ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * w) :=
        funext hscale_eval
      rw [heq_f] at hd1
      have huniq := hd1.unique hd2
      rw [huniq]
      have hpow : (Kseq k : ℂ) ^ n = (Kseq k : ℂ) ^ (n - 1) * (Kseq k : ℂ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hpow]
      field_simp
    have hc_a : (polyOf (aseq k)).derivative.IsRoot ((Kseq k : ℂ) * c) := by
      rw [IsRoot] at hc ⊢
      rw [hscale_deriv c] at hc
      have hne0 : ((Kseq k : ℂ) ^ (n - 1))⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))))
      exact (mul_eq_zero.mp hc).resolve_left hne0
    rw [hscale_eval c, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (hK_pos k))]
    exact mul_le_mul_of_nonneg_left (ha_cv k _ hc_a) (inv_nonneg.mpr (pow_nonneg (le_of_lt (hK_pos k)) _))
  -- Therefore critPoly (bseq (φ k)) → X^(n-1) AND critPoly (bseq (φ k)) → critPoly b
  have hcrit_eq : critPoly b = X ^ (n - 1) := by
    apply Polynomial.ext
    intro r
    have hlim1 : Filter.Tendsto (fun k => (critPoly (bseq (φ k))).coeff r) Filter.atTop
        (nhds ((critPoly b).coeff r)) :=
      ((differentiable_critPoly_coeff hn r).continuous.tendsto b).comp hφ_tend
    have hlim2 : Filter.Tendsto (fun k => (critPoly (bseq (φ k))).coeff r) Filter.atTop
        (nhds ((X ^ (n - 1) : ℂ[X]).coeff r)) := by
      have hfactor : ∀ k : ℕ, ∃ v : Fin (n - 1) → ℂ,
          critPoly (bseq (φ k)) = ∏ i : Fin (n - 1), (X - C (v i)) ∧
          ∀ i, ‖v i‖ ≤ (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M := by
        intro k
        obtain ⟨c, hc⟩ := exists_roots_prod_of_monic
          (monic_monicDeriv hn (monic_polyOf hn (bseq (φ k))) (natDegree_polyOf hn (bseq (φ k))))
          (natDegree_monicDeriv hn (monic_polyOf hn (bseq (φ k))) (natDegree_polyOf hn (bseq (φ k))))
        refine ⟨fun i => (polyOf (bseq (φ k))).eval (c i),
          critPolyOfPoly_eq_prod hn (monic_polyOf hn _) (natDegree_polyOf hn _) hc, fun i => ?_⟩
        have hroot : (polyOf (bseq (φ k))).derivative.IsRoot (c i) := by
          have h1 : (monicDeriv n (polyOf (bseq (φ k)))).eval (c i) = 0 := by
            rw [hc, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
          rw [monicDeriv, eval_mul, eval_C] at h1
          exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        refine le_trans (hb_cv (φ k) (c i) hroot) ?_
        apply mul_le_mul_of_nonneg_right _ hM
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt (hK_gt (φ k))) n)
      choose v hv_eq hv_bound using hfactor
      have hv_tend : Filter.Tendsto v Filter.atTop (nhds 0) := by
        rw [tendsto_pi_nhds]
        intro i
        change Filter.Tendsto (fun k => v k i) Filter.atTop (nhds 0)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun k => norm_nonneg _) (fun k => hv_bound k i) ?_
        have h0 : Filter.Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M) Filter.atTop (nhds (0 * M)) := by
          refine Filter.Tendsto.mul_const M ?_
          have h1 : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
            have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa [one_div, Nat.cast_add, Nat.cast_one] using h
          have h2 : Filter.Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ)⁻¹) ^ n) Filter.atTop (nhds (0 ^ n)) :=
            (h1.comp hφ_mono.tendsto_atTop).pow n
          rw [zero_pow (by omega : n ≠ 0)] at h2
          simpa [inv_pow] using h2
        simpa using h0
      have hcont : Continuous (fun w : Fin (n - 1) → ℂ => (∏ i : Fin (n - 1), (X - C (w i))).coeff r) := by
        refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
        simp_rw [coeff_sub, coeff_X, coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
      have hlim := (hcont.tendsto 0).comp hv_tend
      have hzero : (∏ i : Fin (n - 1), (X - C ((0 : Fin (n - 1) → ℂ) i))) = X ^ (n - 1) := by
        simp
      rw [hzero] at hlim
      simpa [Function.comp_def, hv_eq] using hlim
    exact tendsto_nhds_unique hlim1 hlim2
  -- Every critical value of polyOf b is a root of critPoly b = X^(n-1), hence 0
  have hb_cv0 : ∀ c : ℂ, (polyOf b).derivative.IsRoot c → (polyOf b).eval c = 0 := by
    intro c hc
    obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic
      (monic_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b))
      (natDegree_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b))
    have hc_mem : ∃ i : Fin (n - 1), c = cs i := by
      have h1 : (monicDeriv n (polyOf b)).eval c = 0 := by
        rw [monicDeriv, eval_mul, eval_C, hc, mul_zero]
      rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hc_mem
    have hprod := critPolyOfPoly_eq_prod hn (monic_polyOf hn b) (natDegree_polyOf hn b) hcs
    have hev : (critPoly b).eval ((polyOf b).eval (cs i)) = 0 := by
      change (critPolyOfPoly n (polyOf b)).eval _ = 0
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hcrit_eq, eval_pow, eval_X] at hev
    exact eq_zero_of_pow_eq_zero hev
  have hb_Xn : polyOf b = X ^ n :=
    centered_monic_eq_X_pow_of_critVal_zero hn (monic_polyOf hn b) (natDegree_polyOf hn b)
      (coeff_sub_one_polyOf hn b) hb_cv0
  have hb_zero : b = 0 := by
    rw [← coeffsOf_polyOf hn b, hb_Xn]
    ext j
    simp only [coeffsOf, coeff_X_pow, Pi.zero_apply]
    have hne : (j : ℕ) ≠ n := by omega
    simp [hne]
  rw [mem_sphere_zero_iff_norm, hb_zero, norm_zero] at hb_mem
  norm_num at hb_mem

end CriticalCompactness

section ODEAndGlobalExtension

/-- Monic polynomial of degree m from its m lower coefficients. -/
noncomputable def monicPoly (m : ℕ) (y : Fin m → ℂ) : ℂ[X] :=
  X ^ m + ∑ k : Fin m, C (y k) * X ^ (k : ℕ)

lemma coeff_monicPoly (m : ℕ) (y : Fin m → ℂ) (k : ℕ) :
    (monicPoly m y).coeff k =
      if k = m then 1
      else if h : k < m then y ⟨k, h⟩
      else 0 := by
  unfold monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkm : k = m
  · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
    rw [if_pos hkm, hsum, add_zero, if_pos hkm]
  · by_cases hk : k < m
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = y ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkm, zero_add, hsum, if_neg hkm, dif_pos hk]
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [if_neg hkm, zero_add, hsum, if_neg hkm, dif_neg hk]

lemma monicPoly_of_monic {m : ℕ} {P : ℂ[X]} (hm : P.Monic) (hd : P.natDegree = m) :
    monicPoly m (fun k : Fin m => P.coeff k) = P := by
  apply Polynomial.ext
  intro k
  rw [coeff_monicPoly]
  by_cases hkm : k = m
  · subst hkm; simp [← hd, hm.coeff_natDegree]
  · by_cases hk : k < m
    · simp [hkm, hk]
    · have hgt : P.natDegree < k := by omega
      simp [hkm, hk, coeff_eq_zero_of_natDegree_lt hgt]

/-- Vector field for the critical-value polynomial ODE on Fin m → ℂ. -/
noncomputable def critVF (m : ℕ) (τ : ℝ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k => Complex.I * (τ : ℂ) * (critRHS m (monicPoly m y)).coeff k

lemma contDiff_critVF (m : ℕ) (τ : ℝ) : ContDiff ℂ 1 (critVF m τ) := by
  rw [contDiff_pi]
  intro k
  unfold critVF
  refine contDiff_const.mul ?_
  have h1 : ∀ r, ContDiff ℂ 1 (fun y : Fin m → ℂ => (monicPoly m y).coeff r) := by
    intro r
    simp_rw [coeff_monicPoly]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ _
    · exact contDiff_const
  have hder : ∀ r, ContDiff ℂ 1 (fun y : Fin m → ℂ => (derivative (monicPoly m y)).coeff r) := by
    intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul contDiff_const
  have hRHS_eq : (fun y : Fin m → ℂ => (critRHS m (monicPoly m y)).coeff k) =
      fun y => -((X ^ 2 * derivative (monicPoly m y)).coeff k) +
        ((C (m : ℂ) * X - C ((monicPoly m y).coeff (m - 1))) * monicPoly m y).coeff k := by
    ext y; simp [critRHS]
  rw [hRHS_eq]
  refine (contDiff_coeff_mul (fun _ => contDiff_const) hder k).neg.add
    (contDiff_coeff_mul (fun r => ?_) h1 k)
  simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
  exact contDiff_const.sub
    (by split_ifs <;> [exact h1 (m - 1); exact contDiff_const])

/-- Any ContDiff ℂ 1 function on a finite-dimensional space is Lipschitz on every closed ball. -/
lemma lipschitzOnWith_closedBall_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} (hf : ContDiff ℂ 1 f) (x₀ : E) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K f (closedBall x₀ R) := by
  have hcd : ContDiff ℝ 1 f := hf.restrict_scalars ℝ
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ f x‖) (closedBall x₀ R) :=
    (hcd.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, (convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hcd.differentiable (by simp) x) (fun x hx => ?_)⟩
  have h1 : ‖fderiv ℝ f x‖ ≤ C := by
    have := hC x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact NNReal.coe_le_coe.mp (le_trans h1 (le_max_left _ _))

/-- Product rule for the Möbius critical-value polynomial M_poly(s) = prod (X - C (w_j s)). -/
lemma hasDerivAt_prod_X_sub_C_of_sq {ι : Type*} (s_set : Finset ι)
    {w : ι → ℝ → ℂ} {c : ℂ} {s : ℝ}
    (hw : ∀ j ∈ s_set, HasDerivAt (w j) (c * (w j s) ^ 2) s) :
    ∀ k : ℕ, HasDerivAt (fun t => (∏ j ∈ s_set, (X - C (w j t))).coeff k)
      (c * (-(X ^ 2 * derivative (∏ j ∈ s_set, (X - C (w j s)))) +
        (C (s_set.card : ℂ) * X + C (∑ j ∈ s_set, w j s)) * (∏ j ∈ s_set, (X - C (w j s)))).coeff k) s := by
  classical
  induction s_set using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, map_zero, zero_mul,
      Finset.sum_empty, add_zero, derivative_one, mul_zero, neg_zero, coeff_zero, coeff_one]
    exact hasDerivAt_const s _
  | insert a t ha ih =>
    intro k
    have hwa := hw a (Finset.mem_insert_self a t)
    have hwt := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have hmul_eq : (fun u => (∏ j ∈ insert a t, (X - C (w j u))).coeff k) =
        fun u => ((X - C (w a u)) * ∏ j ∈ t, (X - C (w j u))).coeff k := by
      ext u; rw [Finset.prod_insert ha]
    rw [hmul_eq]
    set P : ℝ → ℂ[X] := fun u => ∏ j ∈ t, (X - C (w j u))
    set S : ℂ := ∑ j ∈ t, w j s
    set R : ℂ[X] := -(X ^ 2 * derivative (P s)) + (C (t.card : ℂ) * X + C S) * P s
    have hlin_deriv : ∀ r : ℕ, HasDerivAt (fun u => (X - C (w a u)).coeff r)
        (c * (-C ((w a s) ^ 2)).coeff r) s := by
      intro r
      simp_rw [coeff_sub, coeff_X, coeff_C, coeff_neg, coeff_C]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [one_ne_zero, ite_false, ite_true, zero_sub]
        have hneg : HasDerivAt (fun u => -w a u) (-(c * w a s ^ 2)) s := hwa.neg
        refine hneg.congr_deriv ?_
        ring
      · simp only [hr0, ite_false, sub_zero, neg_zero, mul_zero]
        exact hasDerivAt_const s _
    have hsum_deriv : HasDerivAt (fun u => ((X - C (w a u)) * P u).coeff k)
        (c * ((X - C (w a s)) * R - C ((w a s) ^ 2) * P s).coeff k) s := by
      simp_rw [coeff_mul]
      refine (HasDerivAt.fun_sum fun ij _ => (hlin_deriv ij.1).mul (hwt ij.2)).congr_deriv ?_
      rw [coeff_sub, coeff_mul, coeff_mul, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ij _
      simp only [coeff_neg]
      ring
    refine hsum_deriv.congr_deriv ?_
    congr 1
    apply congr_arg (fun q : ℂ[X] => q.coeff k)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hderiv : derivative ((X - C (w a s)) * P s) = P s + (X - C (w a s)) * derivative (P s) := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hderiv]
    dsimp only [P, R, S]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow]
    ring

/-- Möbius evolution function w(r, τ, s) = r / (1 - i τ s r). -/
noncomputable def mobiusVal (τ : ℝ) (r : ℝ) (s : ℝ) : ℂ :=
  (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ))

lemma mobiusVal_denom_ne_zero (τ r s : ℝ) :
    1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [Complex.sub_re, Complex.mul_re] at hre

lemma norm_mobiusVal_le_one {τ r s : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    ‖mobiusVal τ r s‖ ≤ 1 := by
  unfold mobiusVal
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hden_ge : 1 ≤ ‖1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ)‖ := by
    have hre : (1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ)).re = 1 := by
      simp [Complex.sub_re, Complex.mul_re]
    calc (1 : ℝ) = |(1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ)).re| := by rw [hre, abs_one]
      _ ≤ ‖1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ)‖ := Complex.abs_re_le_norm _
  have hr_abs : |r| ≤ 1 := abs_le.mpr hr
  exact (div_le_one (lt_of_lt_of_le zero_lt_one hden_ge)).mpr (le_trans hr_abs hden_ge)

lemma hasDerivAt_mobiusVal (τ r s : ℝ) :
    HasDerivAt (mobiusVal τ r) (Complex.I * (τ : ℂ) * (mobiusVal τ r s) ^ 2) s := by
  unfold mobiusVal
  have hden_deriv : HasDerivAt (fun t : ℝ => 1 - Complex.I * (τ : ℂ) * (t : ℂ) * (r : ℂ))
      (-(Complex.I * (τ : ℂ) * (r : ℂ))) s := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (Complex.I * (τ : ℂ)) * (t : ℂ) * (r : ℂ))
        ((Complex.I * (τ : ℂ)) * 1 * (r : ℂ)) s :=
      (h1.const_mul (Complex.I * (τ : ℂ))).mul_const (r : ℂ)
    simpa [mul_one] using h2.const_sub 1
  have hdiv := (hasDerivAt_const s (r : ℂ)).div hden_deriv (mobiusVal_denom_ne_zero τ r s)
  refine hdiv.congr_deriv ?_
  have hne := mobiusVal_denom_ne_zero τ r s
  field_simp
  ring

/-- Uniqueness of critical-value polynomial along any solution of P' = i τ R_P on [s₀, 1]. -/
lemma critPoly_eq_mobius_of_ode {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    {s₀ : ℝ} (_hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_ode : ∀ s ∈ Icc s₀ 1,
      HasDerivWithinAt α (fun k => Complex.I * (τ : ℂ) * remCoeffs (α s) k) (Icc s₀ 1) s)
    {r : Fin (n - 1) → ℝ}
    (hinit : critPoly (α 1) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) 1))) :
    ∀ s ∈ Icc s₀ 1, critPoly (α s) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (α s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  -- Time-reversed trajectories on [0, 1 - s₀]
  let f₁ : ℝ → Fin (n - 1) → ℂ := fun t => cvec (1 - t)
  let f₂ : ℝ → Fin (n - 1) → ℂ := fun t => mvec (1 - t)
  have hc_mon : ∀ s, (critPoly (α s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (α s)).natDegree = n - 1 := by
    intro s; rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := by
    intro s; rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]; simp
  have hc_deriv : ∀ s ∈ Icc s₀ 1,
      HasDerivWithinAt cvec (critVF (n - 1) τ (cvec s)) (Icc s₀ 1) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivWithinAt_critPoly_of_ode hn τ (hα_ode s hs) k
    have hmp : monicPoly (n - 1) (cvec s) = critPoly (α s) :=
      monicPoly_of_monic (hc_mon s) (hc_deg s)
    have hder_eq : critVF (n - 1) τ (cvec s) k =
        Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (α s))).coeff k := by
      dsimp only [critVF]
      rw [hmp]
    rw [hder_eq]
    dsimp only [cvec]
    exact h1
  have hm_deriv : ∀ s : ℝ, HasDerivAt mvec (critVF (n - 1) τ (mvec s)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq Finset.univ (w := fun j => mobiusVal τ (r j))
      (c := Complex.I * (τ : ℂ)) (s := s) (fun j _ => hasDerivAt_mobiusVal τ (r j) s) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusVal τ (r j) s := by
      have := prod_X_sub_C_coeff_sub_one Finset.univ (fun j : Fin (n - 1) => mobiusVal τ (r j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine h1.congr_deriv ?_
    simp only [critVF, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add]
    rfl
  have hf₁_cont : ContinuousOn f₁ (Icc 0 (1 - s₀)) := by
    have hc_cont : ContinuousOn cvec (Icc s₀ 1) :=
      fun s hs => (hc_deriv s hs).continuousWithinAt
    refine hc_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht => ?_
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hf₂_cont : ContinuousOn f₂ (Icc 0 (1 - s₀)) := by
    have hm_cont : Continuous mvec := continuous_iff_continuousAt.mpr fun s => (hm_deriv s).continuousAt
    exact (hm_cont.comp (continuous_const.sub continuous_id)).continuousOn
  -- Bound both trajectories on the compact interval [0, 1 - s₀]
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₂_cont
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff_critVF (n - 1) τ).neg (0 : Fin (n - 1) → ℂ) B
  have hf₁_mem : ∀ t ∈ Ico 0 (1 - s₀), f₁ t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hf₂_mem : ∀ t ∈ Ico 0 (1 - s₀), f₂ t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hf₁_deriv : ∀ t ∈ Ico 0 (1 - s₀),
      HasDerivWithinAt f₁ (-critVF (n - 1) τ (f₁ t)) (Ici t) t := by
    intro t ht
    have hsub : 1 - t ∈ Icc s₀ 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hc_deriv (1 - t) hsub
    have hlin : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Icc t (1 - s₀)) t :=
      ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
    have hmaps : MapsTo (fun u : ℝ => 1 - u) (Icc t (1 - s₀)) (Icc s₀ 1) := by
      intro u hu; exact ⟨by linarith [hu.2], by linarith [ht.1, hu.1]⟩
    have hcomp := h1.scomp t hlin hmaps
    rw [neg_one_smul] at hcomp
    have hnhds : Icc t (1 - s₀) ∈ nhdsWithin t (Ici t) :=
      Icc_mem_nhdsGE ht.2
    exact hcomp.mono_of_mem_nhdsWithin hnhds
  have hf₂_deriv : ∀ t ∈ Ico 0 (1 - s₀),
      HasDerivWithinAt f₂ (-critVF (n - 1) τ (f₂ t)) (Ici t) t := by
    intro t _
    have hcomp := (hm_deriv (1 - t)).scomp t ((hasDerivAt_id t).const_sub 1)
    rw [neg_one_smul] at hcomp
    exact hcomp.hasDerivWithinAt
  have hinit_f : dist (f₁ 0) (f₂ 0) ≤ 0 := by
    have h0 : f₁ 0 = f₂ 0 := by
      ext k
      simp only [f₁, f₂, cvec, mvec, Mpoly, sub_zero, hinit]
    rw [h0, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => -critVF (n - 1) τ y)
    (s := fun _ => closedBall 0 B)
    (fun _ _ => hK) hf₁_cont hf₁_deriv hf₁_mem hf₂_cont hf₂_deriv hf₂_mem hinit_f
  intro s hs
  have ht : 1 - s ∈ Icc 0 (1 - s₀) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd0 : dist (f₁ (1 - s)) (f₂ (1 - s)) ≤ 0 := by
    simpa using hdist (1 - s) ht
  have heq_vec : cvec s = mvec s := by
    have := dist_le_zero.mp hd0
    simpa [f₁, f₂] using this
  change critPoly (α s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq_vec

/-- Radial clamp onto closedBall 0 M in ℂ. -/
noncomputable def clampC (M : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ M then z else ((M / ‖z‖ : ℝ) : ℂ) * z

lemma norm_clampC_le {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖clampC M z‖ ≤ M := by
  unfold clampC
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM (le_of_lt hpos)),
      div_mul_cancel₀ _ (ne_of_gt hpos)]

lemma clampC_of_norm_le {M : ℝ} {z : ℂ} (hz : ‖z‖ ≤ M) : clampC M z = z :=
  if_pos hz

lemma lipschitzWith_clampC {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 2 (clampC M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  simp only [NNReal.coe_ofNat, dist_eq_norm]
  unfold clampC
  split_ifs with hz hw hw
  · linarith [norm_nonneg (z - w)]
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_lt hM (not_le.mp hw)
    have h1 : ‖w - ((M / ‖w‖ : ℝ) : ℂ) * w‖ = ‖w‖ - M := by
      have heq : w - ((M / ‖w‖ : ℝ) : ℂ) * w = ((1 - M / ‖w‖ : ℝ) : ℂ) * w := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        rw [sub_nonneg, div_le_one hwpos]; exact le_of_lt (not_le.mp hw)),
        sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hwpos)]
    calc ‖z - ((M / ‖w‖ : ℝ) : ℂ) * w‖
        = ‖(z - w) + (w - ((M / ‖w‖ : ℝ) : ℂ) * w)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - ((M / ‖w‖ : ℝ) : ℂ) * w‖ := norm_add_le _ _
      _ = ‖z - w‖ + (‖w‖ - M) := by rw [h1]
      _ ≤ ‖z - w‖ + (‖w‖ - ‖z‖) := by linarith
      _ ≤ ‖z - w‖ + ‖z - w‖ := by linarith [norm_sub_norm_le w z, norm_sub_rev z w]
      _ = 2 * ‖z - w‖ := by ring
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp hz)
    have h1 : ‖((M / ‖z‖ : ℝ) : ℂ) * z - z‖ = ‖z‖ - M := by
      rw [norm_sub_rev]
      have heq : z - ((M / ‖z‖ : ℝ) : ℂ) * z = ((1 - M / ‖z‖ : ℝ) : ℂ) * z := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        rw [sub_nonneg, div_le_one hzpos]; exact le_of_lt (not_le.mp hz)),
        sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hzpos)]
    calc ‖((M / ‖z‖ : ℝ) : ℂ) * z - w‖
        = ‖(((M / ‖z‖ : ℝ) : ℂ) * z - z) + (z - w)‖ := by ring_nf
      _ ≤ ‖((M / ‖z‖ : ℝ) : ℂ) * z - z‖ + ‖z - w‖ := norm_add_le _ _
      _ = (‖z‖ - M) + ‖z - w‖ := by rw [h1]
      _ ≤ (‖z‖ - ‖w‖) + ‖z - w‖ := by linarith
      _ ≤ ‖z - w‖ + ‖z - w‖ := by linarith [norm_sub_norm_le z w]
      _ = 2 * ‖z - w‖ := by ring
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp hz)
    have hwpos : 0 < ‖w‖ := lt_of_le_of_lt hM (not_le.mp hw)
    have hdecomp : ((M / ‖z‖ : ℝ) : ℂ) * z - ((M / ‖w‖ : ℝ) : ℂ) * w =
        ((M / ‖z‖ : ℝ) : ℂ) * (z - w) + (((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w := by
      push_cast; ring
    rw [hdecomp]
    have hM_le_z : M / ‖z‖ ≤ 1 := (div_le_one hzpos).mpr (le_of_lt (not_le.mp hz))
    have hdiff : |M / ‖z‖ - M / ‖w‖| * ‖w‖ ≤ ‖z - w‖ := by
      have h1 : M / ‖z‖ - M / ‖w‖ = M * (‖w‖ - ‖z‖) / (‖z‖ * ‖w‖) := by field_simp
      rw [h1, abs_div, abs_mul, abs_of_nonneg hM, abs_of_pos (mul_pos hzpos hwpos)]
      calc M * |‖w‖ - ‖z‖| / (‖z‖ * ‖w‖) * ‖w‖
          = (M / ‖z‖) * |‖w‖ - ‖z‖| := by field_simp
        _ ≤ 1 * |‖w‖ - ‖z‖| := mul_le_mul_of_nonneg_right hM_le_z (abs_nonneg _)
        _ = |‖z‖ - ‖w‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
    calc ‖((M / ‖z‖ : ℝ) : ℂ) * (z - w) + (((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w‖
        ≤ ‖((M / ‖z‖ : ℝ) : ℂ) * (z - w)‖ + ‖(((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w‖ := norm_add_le _ _
      _ = (M / ‖z‖) * ‖z - w‖ + |M / ‖z‖ - M / ‖w‖| * ‖w‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hM (le_of_lt hzpos))]
      _ ≤ 1 * ‖z - w‖ + ‖z - w‖ := add_le_add (mul_le_mul_of_nonneg_right hM_le_z (norm_nonneg _)) hdiff
      _ = 2 * ‖z - w‖ := by ring

/-- Coordinatewise radial clamp onto closedBall 0 M in Fin m → ℂ. -/
noncomputable def clampVec {m : ℕ} (M : ℝ) (a : Fin m → ℂ) : Fin m → ℂ :=
  fun k => clampC M (a k)

lemma clampVec_mem_closedBall {m : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : Fin m → ℂ) :
    clampVec M a ∈ closedBall (0 : Fin m → ℂ) M := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
  intro k
  exact norm_clampC_le hM (a k)

lemma clampVec_of_norm_le {m : ℕ} {M : ℝ} {a : Fin m → ℂ} (ha : ‖a‖ ≤ M) :
    clampVec M a = a := by
  ext k
  exact clampC_of_norm_le (le_trans (norm_le_pi_norm a k) ha)

lemma lipschitzWith_clampVec {m : ℕ} {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 2 (clampVec (m := m) M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro k
  have h1 := (lipschitzWith_clampC hM).dist_le_mul (a k) (b k)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (dist_le_pi_dist a b k) (by norm_num))

/-- Main theorem proving H2 (Moebius ODE continuation on [0, 1]). -/
theorem prove_H2 :
    ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (G : ℂ[X]), 0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
      G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      (∀ x : ℂ, G.derivative.IsRoot x → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
        G.eval x = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) →
      (∃ x : ℂ, G.derivative.IsRoot x ∧ G.eval x = 1 / (1 - Complex.I * (τ : ℂ))) →
      (∃ y : ℂ, G.derivative.IsRoot y ∧ G.eval y = -1 / (1 + Complex.I * (τ : ℂ))) →
      ∃ (F : ℂ[X]) (P : ℝ → ℂ[X]), F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
        (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
        (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
        (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
        P 0 = F ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
          ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
            (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) ∧
        P 1 = G := by
  intro n hn τ G hτ _ hGm hGd hGc hGcv hGp hGn
  have hn2 : 2 ≤ n := by omega
  let aG : Fin (n - 1) → ℂ := coeffsOf n G
  have hpolyG : polyOf aG = G := polyOf_coeffsOf hn2 hGm hGd hGc
  -- Factor monicDeriv n G to extract the n - 1 critical values r_j ∈ [-1, 1]
  obtain ⟨cG, hcG⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn2 hGm hGd) (natDegree_monicDeriv hn2 hGm hGd)
  have hG_roots_r : ∀ j : Fin (n - 1), ∃ r : ℝ, r ∈ Icc (-1 : ℝ) 1 ∧
      G.eval (cG j) = mobiusVal τ r 1 := by
    intro j
    have hroot : G.derivative.IsRoot (cG j) := by
      have h1 : (monicDeriv n G).eval (cG j) = 0 := by
        rw [hcG, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [monicDeriv, eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    obtain ⟨r, hr, hev⟩ := hGcv (cG j) hroot
    exact ⟨r, hr, by simpa [mobiusVal] using hev⟩
  choose r hr_mem hr_eq using hG_roots_r
  have hcritG : critPoly aG = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) 1)) := by
    change critPolyOfPoly n (polyOf aG) = _
    rw [hpolyG, critPolyOfPoly_eq_prod hn2 hGm hGd hcG]
    apply Finset.prod_congr rfl
    intro j _
    rw [hr_eq j]
  -- A priori coefficient bound R for critical values in the closed unit disk
  obtain ⟨R, hR_pos, hR_bound⟩ := exists_coeff_bound_of_critVal_bound hn2 zero_le_one
  have hR1_pos : 0 ≤ R + 1 := by linarith
  -- Define clamped vector field V_cut on Fin (n - 1) → ℂ
  let V_true : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) :=
    fun a k => Complex.I * (τ : ℂ) * remCoeffs a k
  let V_cut : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) :=
    fun a => V_true (clampVec (R + 1) a)
  have hV_true_cd : ContDiff ℂ 1 V_true := by
    rw [contDiff_pi]
    intro k
    exact contDiff_const.mul ((contDiff_pi.mp (contDiff_remCoeffs hn2)) k)
  obtain ⟨K₀, hK₀⟩ := lipschitzOnWith_closedBall_of_contDiff hV_true_cd 0 (R + 1)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) (R + 1)).exists_bound_of_continuousOn
    hV_true_cd.continuous.continuousOn
  let L : NNReal := ⟨max L₀ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hV_bound : ∀ a : Fin (n - 1) → ℂ, ‖V_cut a‖ ≤ L := by
    intro a
    exact le_trans (hL₀ _ (clampVec_mem_closedBall hR1_pos a)) (le_max_left _ _)
  have hV_lip : LipschitzWith (K₀ * 2) V_cut := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    have h1 := hK₀.dist_le_mul _ (clampVec_mem_closedBall hR1_pos a) _ (clampVec_mem_closedBall hR1_pos b)
    have h2 := (lipschitzWith_clampVec (m := n - 1) hR1_pos).dist_le_mul a b
    calc dist (V_cut a) (V_cut b)
        ≤ (K₀ : ℝ) * dist (clampVec (R + 1) a) (clampVec (R + 1) b) := h1
      _ ≤ (K₀ : ℝ) * (2 * dist a b) := mul_le_mul_of_nonneg_left h2 K₀.coe_nonneg
      _ = ((K₀ * 2 : NNReal) : ℝ) * dist a b := by push_cast; ring
  -- Apply Picard-Lindelof in one shot on [0, 1] with t₀ = 1, x₀ = aG, a = L, r = 0
  have hPL : IsPicardLindelof (fun _ => V_cut) (tmin := (0 : ℝ)) (tmax := 1)
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ aG L 0 L (K₀ * 2) := by
    refine IsPicardLindelof.of_time_independent (fun x _ => hV_bound x) hV_lip.lipschitzOnWith ?_
    simp
  obtain ⟨α_fs, hα_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hPL
    (mem_closedBall_self le_rfl)
  let α : ℝ → Fin (n - 1) → ℂ := α_fs.compProj
  have hα_cont : Continuous α := ODE.FunSpace.continuous_compProj α_fs
  have hα_picard : ∀ t ∈ Icc (0 : ℝ) 1, α t = ODE.picard (fun _ => V_cut) 1 aG α t := by
    intro t ht
    have h1 := congr_arg (fun f : ODE.FunSpace _ _ _ _ => f.compProj t) hα_fix
    dsimp only [α]
    rw [← h1, ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply,
      projIcc_of_mem _ ht]
  have hα_one : α 1 = aG := by
    rw [hα_picard 1 (right_mem_Icc.mpr zero_le_one), ODE.picard_apply₀]
  have hα_deriv_cut : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (V_cut (α s)) (Icc 0 1) s := by
    intro s hs
    have hpic := ODE.hasDerivWithinAt_picard_Icc (E := Fin (n - 1) → ℂ)
      (f := fun _ => V_cut) (tmin := 0) (tmax := 1) (t₀ := 1) (u := univ)
      (right_mem_Icc.mpr zero_le_one)
      (hV_lip.continuous.comp _root_.continuous_snd).continuousOn
      hα_cont.continuousOn (fun _ _ => mem_univ _) aG hs
    exact hpic.congr (fun t ht => hα_picard t ht) (hα_picard s hs)
  -- Bootstrap: show ‖α t‖ ≤ R + 1 for all t ∈ [0, 1]
  have haG_norm : ‖aG‖ ≤ R := by
    apply hR_bound aG
    intro c hc
    rw [hpolyG] at hc ⊢
    obtain ⟨r₀, hr₀, hev⟩ := hGcv c hc
    have : G.eval c = mobiusVal τ r₀ 1 := by simpa [mobiusVal] using hev
    rw [this]
    exact norm_mobiusVal_le_one hr₀
  let S_good : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc s 1, ‖α t‖ ≤ R + 1}
  have h1_mem : (1 : ℝ) ∈ S_good := by
    refine ⟨right_mem_Icc.mpr zero_le_one, fun t ht => ?_⟩
    have ht1 : t = 1 := le_antisymm ht.2 ht.1
    rw [ht1, hα_one]; linarith
  have hS_bdd : BddBelow S_good := ⟨0, fun s hs => hs.1.1⟩
  let s₀ : ℝ := sInf S_good
  have hs₀_mem_Icc : s₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_csInf ⟨1, h1_mem⟩ (fun s hs => hs.1.1), csInf_le hS_bdd h1_mem⟩
  have hs₀_mem_S : s₀ ∈ S_good := by
    refine ⟨hs₀_mem_Icc, fun t ht => ?_⟩
    by_cases hts : s₀ < t
    · obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt ⟨1, h1_mem⟩ hts
      exact hs_mem.2 t ⟨le_of_lt hs_lt, ht.2⟩
    · have hteq : t = s₀ := le_antisymm (not_lt.mp hts) ht.1
      subst hteq
      by_contra hgt
      push Not at hgt
      have hcont_at : ContinuousAt (fun u => ‖α u‖) s₀ := hα_cont.norm.continuousAt
      have hev : ∀ᶠ u in nhds s₀, R + 1 < ‖α u‖ := hcont_at.eventually (Ioi_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt ⟨1, h1_mem⟩ (lt_add_of_pos_right s₀ hδ_pos)
      have hdist_s : dist s s₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hs_mem))]
        linarith
      have h1 := hδ hdist_s
      have h2 := hs_mem.2 s ⟨le_rfl, hs_mem.1.2⟩
      linarith
  have hα_ode_s₀ : ∀ s ∈ Icc s₀ 1, HasDerivWithinAt α (V_true (α s)) (Icc s₀ 1) s := by
    intro s hs
    have hs_01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs₀_mem_Icc.1 hs.1, hs.2⟩
    have h1 := (hα_deriv_cut s hs_01).mono (Icc_subset_Icc_left hs₀_mem_Icc.1)
    have hclamp : V_cut (α s) = V_true (α s) := by
      dsimp only [V_cut]
      rw [clampVec_of_norm_le (hs₀_mem_S.2 s hs)]
    rwa [hclamp] at h1
  have hcrit_s₀ := critPoly_eq_mobius_of_ode hn2 τ hs₀_mem_Icc hα_ode_s₀
    (by rw [hα_one]; exact hcritG)
  have hs₀_norm : ‖α s₀‖ ≤ R := by
    apply hR_bound (α s₀)
    intro c hc
    obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic
      (monic_monicDeriv hn2 (monic_polyOf hn2 (α s₀)) (natDegree_polyOf hn2 (α s₀)))
      (natDegree_monicDeriv hn2 (monic_polyOf hn2 (α s₀)) (natDegree_polyOf hn2 (α s₀)))
    have hc_mem : ∃ i : Fin (n - 1), c = cs i := by
      have h1 : (monicDeriv n (polyOf (α s₀))).eval c = 0 := by
        rw [monicDeriv, eval_mul, eval_C, hc, mul_zero]
      rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hc_mem
    have hprod := critPolyOfPoly_eq_prod hn2 (monic_polyOf hn2 (α s₀)) (natDegree_polyOf hn2 (α s₀)) hcs
    have hev : (critPoly (α s₀)).eval ((polyOf (α s₀)).eval (cs i)) = 0 := by
      change (critPolyOfPoly n (polyOf (α s₀))).eval _ = 0
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hcrit_s₀ s₀ ⟨le_rfl, hs₀_mem_Icc.2⟩, eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    have hval : (polyOf (α s₀)).eval (cs i) = mobiusVal τ (r j) s₀ :=
      sub_eq_zero.mp (by simpa using hj)
    rw [hval]
    exact norm_mobiusVal_le_one (hr_mem j)
  have hs₀_zero : s₀ = 0 := by
    by_contra hne0
    have hpos : 0 < s₀ := lt_of_le_of_ne hs₀_mem_Icc.1 (Ne.symm hne0)
    have hlt : ‖α s₀‖ < R + 1 := by linarith
    have hev : ∀ᶠ u in nhds s₀, ‖α u‖ < R + 1 :=
      hα_cont.norm.continuousAt.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let s₁ : ℝ := max 0 (s₀ - δ / 2)
    have hs₁_lt : s₁ < s₀ := max_lt hpos (by linarith)
    have hs₁_mem : s₁ ∈ S_good := by
      refine ⟨⟨le_max_left _ _, le_trans (le_of_lt hs₁_lt) hs₀_mem_Icc.2⟩, fun t ht => ?_⟩
      by_cases hts : s₀ ≤ t
      · exact hs₀_mem_S.2 t ⟨hts, ht.2⟩
      · have hdist : dist t s₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (not_le.mp hts))]
          have : s₀ - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
          linarith
        exact le_of_lt (hδ hdist)
    exact not_lt_of_ge (csInf_le hS_bdd hs₁_mem) hs₁_lt
  -- Now α solves the true ODE on all of [0, 1]
  have hα_ode_full : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (V_true (α s)) (Icc 0 1) s := by
    rw [← hs₀_zero]
    exact hα_ode_s₀
  have hcrit_full : ∀ s ∈ Icc (0 : ℝ) 1,
      critPoly (α s) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) s)) := by
    rw [← hs₀_zero]
    exact hcrit_s₀
  let P : ℝ → ℂ[X] := fun s => polyOf (α s)
  let F : ℂ[X] := P 0
  have hcritF : critPoly (α 0) = ∏ j : Fin (n - 1), (X - C (r j : ℂ)) := by
    have h0 := hcrit_full 0 (left_mem_Icc.mpr zero_le_one)
    rw [h0]
    apply Finset.prod_congr rfl
    intro j _
    simp [mobiusVal]
  have hF_crit_roots : ∃ cF : Fin (n - 1) → ℂ,
      monicDeriv n F = ∏ i : Fin (n - 1), (X - C (cF i)) :=
    exists_roots_prod_of_monic (monic_monicDeriv hn2 (monic_polyOf hn2 (α 0)) (natDegree_polyOf hn2 (α 0)))
      (natDegree_monicDeriv hn2 (monic_polyOf hn2 (α 0)) (natDegree_polyOf hn2 (α 0)))
  obtain ⟨cF, hcF⟩ := hF_crit_roots
  have hF_crit_prod : critPoly (α 0) = ∏ i : Fin (n - 1), (X - C (F.eval (cF i))) :=
    critPolyOfPoly_eq_prod hn2 (monic_polyOf hn2 (α 0)) (natDegree_polyOf hn2 (α 0)) hcF
  -- Helper: r ↦ r / (1 - i τ r) is injective on ℝ
  have hmob_inj : ∀ r₁ r₂ : ℝ, mobiusVal τ r₁ 1 = mobiusVal τ r₂ 1 → r₁ = r₂ := by
    intro r₁ r₂ h
    unfold mobiusVal at h
    have h1 := mobiusVal_denom_ne_zero τ r₁ 1
    have h2 := mobiusVal_denom_ne_zero τ r₂ 1
    rw [div_eq_div_iff h1 h2] at h
    have h3 : (r₁ : ℂ) = (r₂ : ℂ) := by linear_combination h
    exact Complex.ofReal_injective h3
  -- Helper: any root of critPoly (α 0) is a critical value of F
  have hroot_to_critF : ∀ w : ℂ, (critPoly (α 0)).eval w = 0 →
      ∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = w := by
    intro w hw
    rw [hF_crit_prod, eval_prod, Finset.prod_eq_zero_iff] at hw
    obtain ⟨i, _, hi⟩ := hw
    have hev : F.eval (cF i) = w := (sub_eq_zero.mp (by simpa using hi)).symm
    have hroot : F.derivative.IsRoot (cF i) := by
      have h1 : (monicDeriv n F).eval (cF i) = 0 := by
        rw [hcF, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [monicDeriv, eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    exact ⟨cF i, hroot, hev⟩
  refine ⟨F, P, monic_polyOf hn2 (α 0), natDegree_polyOf hn2 (α 0), coeff_sub_one_polyOf hn2 (α 0),
    ?_, ?_, ?_, rfl, ?_, ?_⟩
  · -- All critical values of F are real in [-1, 1]
    intro x hx
    have hx_mem : ∃ i : Fin (n - 1), x = cF i := by
      have h1 : (monicDeriv n F).eval x = 0 := by rw [monicDeriv, eval_mul, eval_C, hx, mul_zero]
      rw [hcF, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hx_mem
    have hev : (critPoly (α 0)).eval (F.eval (cF i)) = 0 := by
      rw [hF_crit_prod, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hcritF, eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    have hval : F.eval (cF i) = (r j : ℂ) := sub_eq_zero.mp (by simpa using hj)
    rw [hval]
    exact ⟨Complex.ofReal_im _, abs_le.mpr (hr_mem j)⟩
  · -- 1 is a critical value of F
    obtain ⟨xG, hxG_root, hxG_val⟩ := hGp
    have hxG_mem : ∃ i : Fin (n - 1), xG = cG i := by
      have h1 : (monicDeriv n G).eval xG = 0 := by rw [monicDeriv, eval_mul, eval_C, hxG_root, mul_zero]
      rw [hcG, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨j, rfl⟩ := hxG_mem
    have hrj : r j = 1 := by
      apply hmob_inj
      rw [← hr_eq j, hxG_val]
      simp [mobiusVal]
    apply hroot_to_critF 1
    rw [hcritF, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hrj])
  · -- -1 is a critical value of F
    obtain ⟨yG, hyG_root, hyG_val⟩ := hGn
    have hyG_mem : ∃ i : Fin (n - 1), yG = cG i := by
      have h1 : (monicDeriv n G).eval yG = 0 := by rw [monicDeriv, eval_mul, eval_C, hyG_root, mul_zero]
      rw [hcG, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨j, rfl⟩ := hyG_mem
    have hrj : r j = -1 := by
      apply hmob_inj
      rw [← hr_eq j, hyG_val]
      simp [mobiusVal, sub_neg_eq_add]
    apply hroot_to_critF (-1)
    rw [hcritF, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hrj])
  · -- Flow equation on [0, 1]
    intro s hs
    refine ⟨monic_polyOf hn2 (α s), natDegree_polyOf hn2 (α s), fun k => ?_⟩
    simp_rw [P, coeff_polyOf hn2]
    by_cases hkn : k = n
    · have hrem0 : ((polyOf (α s)) ^ 2 % derivative (polyOf (α s))).coeff k = 0 := by
        rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn2 (monic_polyOf hn2 (α s))
          (natDegree_polyOf hn2 (α s))]
        have hmon := monic_monicDeriv hn2 (monic_polyOf hn2 (α s)) (natDegree_polyOf hn2 (α s))
        have hdeg := natDegree_monicDeriv hn2 (monic_polyOf hn2 (α s)) (natDegree_polyOf hn2 (α s))
        by_cases h0 : (polyOf (α s)) ^ 2 %ₘ monicDeriv n (polyOf (α s)) = 0
        · rw [h0, coeff_zero]
        · have hlt : ((polyOf (α s)) ^ 2 %ₘ monicDeriv n (polyOf (α s))).natDegree < n - 1 := by
            rw [← hdeg]
            exact (natDegree_lt_iff_degree_lt h0).mpr
              (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hrem0, mul_zero]
      simp only [hkn, ite_true]
      exact hasDerivWithinAt_const s _ (1 : ℂ)
    · by_cases hk : k < n - 1
      · simp only [hkn, ite_false, hk, dite_true]
        exact (hasDerivWithinAt_pi.mp (hα_ode_full s hs)) ⟨k, hk⟩
      · have hrem0 : ((polyOf (α s)) ^ 2 % derivative (polyOf (α s))).coeff k = 0 := by
          rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn2 (monic_polyOf hn2 (α s))
            (natDegree_polyOf hn2 (α s))]
          have hmon := monic_monicDeriv hn2 (monic_polyOf hn2 (α s)) (natDegree_polyOf hn2 (α s))
          have hdeg := natDegree_monicDeriv hn2 (monic_polyOf hn2 (α s)) (natDegree_polyOf hn2 (α s))
          by_cases h0 : (polyOf (α s)) ^ 2 %ₘ monicDeriv n (polyOf (α s)) = 0
          · rw [h0, coeff_zero]
          · have hlt : ((polyOf (α s)) ^ 2 %ₘ monicDeriv n (polyOf (α s))).natDegree < n - 1 := by
              rw [← hdeg]
              exact (natDegree_lt_iff_degree_lt h0).mpr
                (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
            exact coeff_eq_zero_of_natDegree_lt (by omega)
        simp only [hkn, ite_false, hk, dite_false, hrem0, mul_zero]
        exact hasDerivWithinAt_const s _ (0 : ℂ)
  · -- P 1 = G
    simp only [P, hα_one, hpolyG]

end ODEAndGlobalExtension

end Erdos114MobiusH2

theorem Track2ShortArc.aux2 : Track2ShortArc.AuxH2 :=
  Erdos114MobiusH2.prove_H2

/-!
Proof of Track2ShortArc.AuxH3:
every monic nonconstant complex polynomial has finite 1D Hausdorff lemniscate length.

Elementary grid-covering proof:
1. Bound the lemniscate inside a square [-R, R] x [-R, R].
2. By the maximum modulus principle applied to p and 1/p, any closed grid square meeting
   the lemniscate either contains a root of p or meets the lemniscate on its boundary.
3. On each horizontal or vertical grid line, |p|^2 - 1 is a real polynomial of degree 2n,
   so it has at most 2n roots.
4. Summing diameters of active grid squares gives a uniform bound independent of the mesh,
   so MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum yields muH[1](L) < top.
-/

namespace OMA.Erdos114FiniteLength

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal

private lemma lemniscate_norm_le {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    {z : ℂ} (hz : z ∈ Erdos114.lemniscate p) :
    ‖z‖ ≤ 2 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  set n := p.natDegree
  set S := ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hsum : p.eval z = z ^ n + ∑ k ∈ Finset.range n, p.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hp.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖p.eval z‖ + ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖p.eval z - ∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖p.eval z‖ + ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖p.eval z‖ + ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := by
          gcongr
          exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ ≤ S * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkn) (norm_nonneg _)
  have h1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hp1 : ‖p.eval z‖ = 1 := hz
  rw [norm_pow, hp1] at hle
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_pos : 0 < ‖z‖ ^ (n - 1) := pow_pos hz_pos _
  nlinarith

private lemma exists_finset_horiz_inter {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (y : ℝ) :
    ∃ F : Finset ℝ, F.card ≤ 2 * p.natDegree ∧
      ∀ x : ℝ, ‖p.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ = 1 → x ∈ F := by
  set n := p.natDegree
  set q : ℂ[X] := p.comp (X + C ((y : ℂ) * Complex.I))
  have hlin_monic : (X + C ((y : ℂ) * Complex.I) : ℂ[X]).Monic := monic_X_add_C _
  have hlin_deg : (X + C ((y : ℂ) * Complex.I) : ℂ[X]).natDegree = 1 := natDegree_X_add_C _
  have hq_monic : q.Monic := hp.comp hlin_monic (by rw [hlin_deg]; norm_num)
  have hq_deg : q.natDegree = n := by
    rw [natDegree_comp, hlin_deg, mul_one]
  set u : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (q.coeff k).re * X ^ k
  set v : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (q.coeff k).im * X ^ k
  have hu_coeff : ∀ k, u.coeff k = if k < n + 1 then (q.coeff k).re else 0 := by
    intro k
    simp [u, finsetSum_coeff]
  have hv_coeff : ∀ k, v.coeff k = if k < n + 1 then (q.coeff k).im else 0 := by
    intro k
    simp [v, finsetSum_coeff]
  have hqn : q.coeff n = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
  have hu_deg_le : u.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hu_coeff, if_neg (by omega)]
  have hu_coeff_n : u.coeff n = 1 := by
    rw [hu_coeff, if_pos (by omega), hqn, Complex.one_re]
  have hu_deg : u.natDegree = n :=
    le_antisymm hu_deg_le (le_natDegree_of_ne_zero (by rw [hu_coeff_n]; norm_num))
  have hv_deg_lt : ∀ k, n ≤ k → v.coeff k = 0 := by
    intro k hk
    rw [hv_coeff]
    split_ifs with h
    · have hkn : k = n := by omega
      subst hkn
      rw [hqn, Complex.one_im]
    · rfl
  have hv_deg_le : v.natDegree ≤ n - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hv_deg_lt k (by omega)
  set P : ℝ[X] := u ^ 2 + v ^ 2 - 1
  have hu2_deg : (u ^ 2).natDegree = 2 * n := by
    rw [natDegree_pow, hu_deg]
  have hu2_coeff : (u ^ 2).coeff (2 * n) = 1 := by
    have hmon : u.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hu_deg, hu_coeff_n]
    have hmon2 : (u ^ 2).Monic := hmon.pow 2
    rw [← hu2_deg]
    exact hmon2.leadingCoeff
  have hv2_deg_le : (v ^ 2).natDegree ≤ 2 * (n - 1) := by
    calc (v ^ 2).natDegree ≤ 2 * v.natDegree := natDegree_pow_le
      _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left 2 hv_deg_le
  have hv2_coeff : (v ^ 2).coeff (2 * n) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have h1_coeff : (1 : ℝ[X]).coeff (2 * n) = 0 := by
    rw [coeff_one, if_neg (by omega)]
  have hP_coeff : P.coeff (2 * n) = 1 := by
    simp [P, hu2_coeff, hv2_coeff, h1_coeff]
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hP_coeff; norm_num at hP_coeff
  have hP_deg : P.natDegree ≤ 2 * n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have h1 : (u ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (v ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h3 : (1 : ℝ[X]).coeff k = 0 := by rw [coeff_one, if_neg (by omega)]
    simp [P, h1, h2, h3]
  refine ⟨P.roots.toFinset, ?_, ?_⟩
  · calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
      _ ≤ 2 * n := hP_deg
  · intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    have hq_eval : q.eval (x : ℂ) = p.eval ((x : ℂ) + (y : ℂ) * Complex.I) := by
      simp [q, eval_comp]
    have hq_sum : q.eval (x : ℂ) = ∑ k ∈ Finset.range (n + 1), q.coeff k * (x : ℂ) ^ k := by
      rw [eval_eq_sum_range' (show q.natDegree < n + 1 by omega)]
    have hre : (q.eval (x : ℂ)).re = u.eval x := by
      rw [hq_sum, Complex.re_sum]
      simp [u, eval_finsetSum, ← Complex.ofReal_pow]
    have him : (q.eval (x : ℂ)).im = v.eval x := by
      rw [hq_sum, Complex.im_sum]
      simp [v, eval_finsetSum, ← Complex.ofReal_pow]
    have hnsq : (u.eval x) ^ 2 + (v.eval x) ^ 2 = 1 := by
      rw [← hre, ← him]
      have hq_norm : ‖q.eval (x : ℂ)‖ = 1 := by rw [hq_eval]; exact hx
      have h1 : ‖q.eval (x : ℂ)‖ ^ 2 = Complex.normSq (q.eval (x : ℂ)) :=
        Complex.sq_norm (q.eval (x : ℂ))
      rw [hq_norm, one_pow, Complex.normSq_apply] at h1
      nlinarith
    simp [P, hnsq]

private lemma exists_finset_vert_inter {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (x : ℝ) :
    ∃ F : Finset ℝ, F.card ≤ 2 * p.natDegree ∧
      ∀ y : ℝ, ‖p.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ = 1 → y ∈ F := by
  set n := p.natDegree
  set r : ℂ[X] := p.comp (C Complex.I * X)
  set p' : ℂ[X] := C ((-Complex.I) ^ n) * r
  have hIX_deg : (C Complex.I * X : ℂ[X]).natDegree = 1 :=
    natDegree_C_mul_X Complex.I Complex.I_ne_zero
  have hr_deg : r.natDegree = n := by
    rw [natDegree_comp, hIX_deg, mul_one]
  have hr_lc : r.leadingCoeff = Complex.I ^ n := by
    rw [leadingCoeff_comp (by rw [hIX_deg]; norm_num), hp.leadingCoeff, one_mul,
      leadingCoeff_C_mul_X]
  have hp'_lc : p'.coeff n = 1 := by
    rw [coeff_C_mul, ← hr_deg, ← leadingCoeff, hr_lc, hr_deg, ← mul_pow]
    simp
  have hp'_deg_le : p'.natDegree ≤ n := by
    calc p'.natDegree ≤ r.natDegree := natDegree_C_mul_le _ _
      _ = n := hr_deg
  have hp'_deg : p'.natDegree = n :=
    le_antisymm hp'_deg_le (le_natDegree_of_ne_zero (by rw [hp'_lc]; norm_num))
  have hp'_monic : p'.Monic := by
    rw [Polynomial.Monic, leadingCoeff, hp'_deg, hp'_lc]
  obtain ⟨F, hcard, hmem⟩ := exists_finset_horiz_inter hp'_monic (by omega) (-x)
  refine ⟨F, by simpa [hp'_deg] using hcard, fun y hy => hmem y ?_⟩
  have hnorm_I : ‖(-Complex.I) ^ n‖ = 1 := by simp
  have heval : p'.eval ((y : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) =
      (-Complex.I) ^ n * p.eval ((x : ℂ) + (y : ℂ) * Complex.I) := by
    simp only [p', r, eval_mul, eval_C, eval_comp, eval_X, Complex.ofReal_neg]
    congr 2
    ring_nf
    simp [Complex.I_sq]
  rw [heval, norm_mul, hnorm_I, one_mul, hy]

private def openRect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo x₀ x₁ ∧ z.im ∈ Ioo y₀ y₁}

private def closedRect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc x₀ x₁ ∧ z.im ∈ Icc y₀ y₁}

private def rectBdry (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z ∈ closedRect x₀ x₁ y₀ y₁ | z.re = x₀ ∨ z.re = x₁ ∨ z.im = y₀ ∨ z.im = y₁}

private lemma isOpen_openRect (x₀ x₁ y₀ y₁ : ℝ) : IsOpen (openRect x₀ x₁ y₀ y₁) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private lemma closure_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    closure (openRect x₀ x₁ y₀ y₁) = closedRect x₀ x₁ y₀ y₁ := by
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have h1 : openRect x₀ x₁ y₀ y₁ = e ⁻¹' (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) := rfl
  have h2 : closedRect x₀ x₁ y₀ y₁ = e ⁻¹' (Icc x₀ x₁ ×ˢ Icc y₀ y₁) := rfl
  rw [h1, h2, ← e.preimage_closure, closure_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne]

private lemma frontier_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    frontier (openRect x₀ x₁ y₀ y₁) = rectBdry x₀ x₁ y₀ y₁ := by
  rw [frontier, closure_openRect hx hy, (isOpen_openRect x₀ x₁ y₀ y₁).interior_eq]
  ext z
  simp only [Set.mem_sdiff, closedRect, openRect, rectBdry, mem_ofPred_eq, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
    refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ?_⟩
    by_contra h
    push Not at h
    exact hnot ⟨⟨lt_of_le_of_ne hx0 h.1.symm, lt_of_le_of_ne hx1 h.2.1⟩,
      ⟨lt_of_le_of_ne hy0 h.2.2.1.symm, lt_of_le_of_ne hy1 h.2.2.2⟩⟩
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hor⟩
    refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ?_⟩
    rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases hor with rfl | rfl | rfl | rfl <;> linarith

private lemma isPreconnected_rectBdry {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    IsPreconnected (rectBdry x₀ x₁ y₀ y₁) := by
  let bot : Set ℂ := (fun x : ℝ => (x : ℂ) + (y₀ : ℂ) * Complex.I) '' Icc x₀ x₁
  let rgt : Set ℂ := (fun y : ℝ => (x₁ : ℂ) + (y : ℂ) * Complex.I) '' Icc y₀ y₁
  let top : Set ℂ := (fun x : ℝ => (x : ℂ) + (y₁ : ℂ) * Complex.I) '' Icc x₀ x₁
  let lft : Set ℂ := (fun y : ℝ => (x₀ : ℂ) + (y : ℂ) * Complex.I) '' Icc y₀ y₁
  have hbot : IsPreconnected bot :=
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hrgt : IsPreconnected rgt :=
    isPreconnected_Icc.image _
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have htop : IsPreconnected top :=
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hlft : IsPreconnected lft :=
    isPreconnected_Icc.image _
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hbr : IsPreconnected (bot ∪ rgt) :=
    hbot.union ((x₁ : ℂ) + (y₀ : ℂ) * Complex.I) ⟨x₁, ⟨hx, le_rfl⟩, rfl⟩ ⟨y₀, ⟨le_rfl, hy⟩, rfl⟩ hrgt
  have hbrt : IsPreconnected ((bot ∪ rgt) ∪ top) :=
    hbr.union ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I)
      (Or.inr ⟨y₁, ⟨hy, le_rfl⟩, rfl⟩) ⟨x₁, ⟨hx, le_rfl⟩, rfl⟩ htop
  have hall : IsPreconnected (((bot ∪ rgt) ∪ top) ∪ lft) :=
    hbrt.union ((x₀ : ℂ) + (y₁ : ℂ) * Complex.I)
      (Or.inr ⟨x₀, ⟨le_rfl, hx⟩, rfl⟩) ⟨y₁, ⟨hy, le_rfl⟩, rfl⟩ hlft
  convert hall using 1
  ext z
  simp only [rectBdry, closedRect, mem_ofPred_eq, mem_Icc, mem_union, mem_image, bot, rgt, top, lft]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl | rfl | rfl | rfl⟩
    · exact Or.inr ⟨z.im, ⟨hy0, hy1⟩, Complex.re_add_im z⟩
    · exact Or.inl (Or.inl (Or.inr ⟨z.im, ⟨hy0, hy1⟩, Complex.re_add_im z⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨z.re, ⟨hx0, hx1⟩, Complex.re_add_im z⟩))
    · exact Or.inl (Or.inr ⟨z.re, ⟨hx0, hx1⟩, Complex.re_add_im z⟩)
  · rintro (((⟨x, ⟨hx0, hx1⟩, rfl⟩ | ⟨y, ⟨hy0, hy1⟩, rfl⟩) | ⟨x, ⟨hx0, hx1⟩, rfl⟩) |
      ⟨y, ⟨hy0, hy1⟩, rfl⟩)
    · exact ⟨⟨⟨by simpa using hx0, by simpa using hx1⟩, ⟨by simp, by simpa using hy⟩⟩,
        Or.inr (Or.inr (Or.inl (by simp)))⟩
    · exact ⟨⟨⟨by simpa using hx, by simp⟩, ⟨by simpa using hy0, by simpa using hy1⟩⟩,
        Or.inr (Or.inl (by simp))⟩
    · exact ⟨⟨⟨by simpa using hx0, by simpa using hx1⟩, ⟨by simpa using hy, by simp⟩⟩,
        Or.inr (Or.inr (Or.inr (by simp)))⟩
    · exact ⟨⟨⟨by simp, by simpa using hx⟩, ⟨by simpa using hy0, by simpa using hy1⟩⟩,
        Or.inl (by simp)⟩

private lemma closedRect_meet_lemniscate_cases {p : ℂ[X]} {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) {z₀ : ℂ}
    (hz₀_rect : z₀ ∈ closedRect x₀ x₁ y₀ y₁) (hz₀_lem : ‖p.eval z₀‖ = 1) :
    (∃ z ∈ closedRect x₀ x₁ y₀ y₁, p.eval z = 0) ∨
      (∃ z ∈ rectBdry x₀ x₁ y₀ y₁, ‖p.eval z‖ = 1) := by
  by_contra h
  push Not at h
  obtain ⟨hno_root, hno_bdry⟩ := h
  set U := openRect x₀ x₁ y₀ y₁
  have hU_ne : U.Nonempty :=
    ⟨((x₀ + x₁) / 2 : ℝ) + ((y₀ + y₁) / 2 : ℝ) * Complex.I,
      ⟨by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩⟩
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max |x₀| |x₁| + max |y₀| |y₁|, fun z hz => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ max |x₀| |x₁| := by
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le x₀) hz.1.1.le),
        le_trans hz.1.2.le (le_trans (le_abs_self x₁) (le_max_right _ _))⟩
    have him : |z.im| ≤ max |y₀| |y₁| := by
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le y₀) hz.2.1.le),
        le_trans hz.2.2.le (le_trans (le_abs_self y₁) (le_max_right _ _))⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ max |x₀| |x₁| + max |y₀| |y₁| := add_le_add hre him
  have hcont : Continuous (fun z : ℂ => ‖p.eval z‖) := p.continuous.norm
  have hsub : rectBdry x₀ x₁ y₀ y₁ ⊆
      {z : ℂ | ‖p.eval z‖ < 1} ∪ {z : ℂ | 1 < ‖p.eval z‖} := by
    intro z hz
    exact lt_or_gt_of_ne (hno_bdry z hz)
  have hlr : rectBdry x₀ x₁ y₀ y₁ ⊆ {z : ℂ | ‖p.eval z‖ < 1} ∨
      rectBdry x₀ x₁ y₀ y₁ ⊆ {z : ℂ | 1 < ‖p.eval z‖} := by
    by_contra hboth
    rw [not_or, Set.not_subset, Set.not_subset] at hboth
    obtain ⟨⟨z₁, hz₁, hz₁_ge⟩, ⟨z₂, hz₂, hz₂_le⟩⟩ := hboth
    have hz₁' : 1 < ‖p.eval z₁‖ := lt_of_le_of_ne (not_lt.mp hz₁_ge) (hno_bdry z₁ hz₁).symm
    have hz₂' : ‖p.eval z₂‖ < 1 := lt_of_le_of_ne (not_lt.mp hz₂_le) (hno_bdry z₂ hz₂)
    obtain ⟨z₃, _, h3a, h3b⟩ := isPreconnected_rectBdry hx.le hy.le
      {z : ℂ | ‖p.eval z‖ < 1} {z : ℂ | 1 < ‖p.eval z‖}
      (isOpen_lt hcont continuous_const) (isOpen_lt continuous_const hcont)
      hsub ⟨z₂, hz₂, hz₂'⟩ ⟨z₁, hz₁, hz₁'⟩
    change ‖p.eval z₃‖ < 1 at h3a
    change 1 < ‖p.eval z₃‖ at h3b
    linarith
  rcases hlr with hlt | hgt
  · have hd : DiffContOnCl ℂ (fun z => p.eval z) U := p.differentiable.diffContOnCl
    obtain ⟨z₁, hz₁_fr, hz₁_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm hU_bdd hU_ne hd
    rw [frontier_openRect hx hy] at hz₁_fr
    rw [closure_openRect hx hy] at hz₁_max
    have hle : ‖p.eval z₀‖ ≤ ‖p.eval z₁‖ := hz₁_max hz₀_rect
    have h1 : ‖p.eval z₁‖ < 1 := hlt hz₁_fr
    linarith
  · have hd : DiffContOnCl ℂ (fun z => (p.eval z)⁻¹) U := by
      refine ⟨fun z hz => (p.differentiableAt.inv (hno_root z (by
        rw [← closure_openRect hx hy]; exact subset_closure hz))).differentiableWithinAt, ?_⟩
      rw [closure_openRect hx hy]
      exact fun z hz => (p.continuous.continuousAt.inv₀ (hno_root z hz)).continuousWithinAt
    obtain ⟨z₁, hz₁_fr, hz₁_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm hU_bdd hU_ne hd
    rw [frontier_openRect hx hy] at hz₁_fr
    rw [closure_openRect hx hy] at hz₁_max
    have hle : ‖(p.eval z₀)⁻¹‖ ≤ ‖(p.eval z₁)⁻¹‖ := hz₁_max hz₀_rect
    simp only [norm_inv, hz₀_lem, inv_one] at hle
    have h1 : 1 < ‖p.eval z₁‖ := hgt hz₁_fr
    have hinv : ‖p.eval z₁‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith

private lemma ediam_closedRect_le {x₀ x₁ y₀ y₁ s : ℝ}
    (hx : x₁ - x₀ = s) (hy : y₁ - y₀ = s) :
    Metric.ediam (closedRect x₀ x₁ y₀ y₁) ≤ ENNReal.ofReal (2 * s) := by
  refine Metric.ediam_le fun z hz w hw => ?_
  rw [edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hre : |z.re - w.re| ≤ s := by
    rw [abs_le]
    constructor <;> linarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
  have him : |z.im - w.im| ≤ s := by
    rw [abs_le]
    constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
    _ = |z.re - w.re| + |z.im - w.im| := by simp
    _ ≤ s + s := add_le_add hre him
    _ = 2 * s := by ring

private lemma card_grid_hit_le_two {N : ℕ} {R : ℝ} (hR : 0 < R) (hN : 1 ≤ N) (x : ℝ) :
    (Finset.univ.filter fun i : Fin N =>
      x ∈ Icc (-R + (i.val : ℝ) * (2 * R / (N : ℝ)))
        (-R + ((i.val + 1 : ℕ) : ℝ) * (2 * R / (N : ℝ)))).card ≤ 2 := by
  set s : ℝ := 2 * R / (N : ℝ)
  have hs : 0 < s := div_pos (by linarith) (Nat.cast_pos.mpr (by omega))
  set S := Finset.univ.filter fun i : Fin N =>
    x ∈ Icc (-R + (i.val : ℝ) * s) (-R + ((i.val + 1 : ℕ) : ℝ) * s)
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · set m := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    have hm_hi : x ≤ -R + ((m.val + 1 : ℕ) : ℝ) * s := (Finset.mem_filter.mp hm_mem).2.2
    have hsub : S.image Fin.val ⊆ {m.val, m.val + 1} := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      have hmi : m.val ≤ i.val := Finset.min'_le S i hi
      have hi_lo : -R + (i.val : ℝ) * s ≤ x := (Finset.mem_filter.mp hi).2.1
      have hle_real : (i.val : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by nlinarith
      have hle_nat : i.val ≤ m.val + 1 := by exact_mod_cast hle_real
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ ({m.val, m.val + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

private theorem lemniscateLength_ne_top (p : ℂ[X]) (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    Erdos114.lemniscateLength p ≠ ⊤ := by
  classical
  set n := p.natDegree
  set R : ℝ := 2 + ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hR_ge : 2 ≤ R := by
    have : 0 ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hR_pos : 0 < R := by linarith
  have hL_box : ∀ z ∈ Erdos114.lemniscate p, z.re ∈ Icc (-R) R ∧ z.im ∈ Icc (-R) R := by
    intro z hz
    have hnrm := lemniscate_norm_le hp hdeg hz
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hnrm),
      abs_le.mp ((Complex.abs_im_le_norm z).trans hnrm)⟩
  let g : ℕ → ℕ → ℝ := fun N k => -R + (k : ℝ) * (2 * R / (N : ℝ))
  let Q : ∀ N : ℕ, Fin N × Fin N → Set ℂ := fun N ij =>
    closedRect (g N ij.1) (g N (ij.1 + 1)) (g N ij.2) (g N (ij.2 + 1))
  let A : ∀ N : ℕ, Finset (Fin N × Fin N) := fun N =>
    Finset.univ.filter fun ij => (Erdos114.lemniscate p ∩ Q N ij).Nonempty
  have hcover : ∀ N : ℕ, 1 ≤ N →
      Erdos114.lemniscate p ⊆ ⋃ ij : A N, Q N ij.1 := by
    intro N hN z hz
    have hbox := hL_box z hz
    set s : ℝ := 2 * R / N
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hs_pos : 0 < s := div_pos (by linarith) hNpos
    have h_idx : ∀ t ∈ Icc (-R) R, ∃ i : Fin N, t ∈ Icc (g N i) (g N (i + 1)) := by
      intro t ⟨ht0, ht1⟩
      set k := min (N - 1) ⌊(t + R) / s⌋₊
      have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · have h1 : (k : ℝ) ≤ (t + R) / s := by
          have : (k : ℝ) ≤ (⌊(t + R) / s⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
          exact this.trans (Nat.floor_le (div_nonneg (by linarith) hs_pos.le))
        have h2 : (k : ℝ) * s ≤ t + R := (le_div_iff₀ hs_pos).mp h1
        change -R + (k : ℝ) * s ≤ t
        linarith
      · change t ≤ -R + ((k + 1 : ℕ) : ℝ) * s
        by_cases hfl : ⌊(t + R) / s⌋₊ ≤ N - 1
        · have hk_eq : k = ⌊(t + R) / s⌋₊ := min_eq_right hfl
          have h1 : (t + R) / s < (k : ℝ) + 1 := by
            rw [hk_eq]; exact Nat.lt_floor_add_one _
          have h2 : t + R < ((k : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp h1
          push_cast; linarith
        · have hk_eq : k = N - 1 := min_eq_left (by omega)
          have hkn : (k + 1 : ℕ) = N := by omega
          rw [hkn]
          have : (N : ℝ) * s = 2 * R := mul_div_cancel₀ (2 * R) hNpos.ne'
          linarith
    obtain ⟨i, hi⟩ := h_idx z.re hbox.1
    obtain ⟨j, hj⟩ := h_idx z.im hbox.2
    have hzQ : z ∈ Q N (i, j) := ⟨hi, hj⟩
    have hijA : (i, j) ∈ A N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, hzQ⟩⟩
    exact mem_iUnion.mpr ⟨⟨(i, j), hijA⟩, hzQ⟩
  have hcard : ∀ N : ℕ, 1 ≤ N → (A N).card ≤ 20 * n * N := by
    intro N hN
    set s : ℝ := 2 * R / N
    have hs_pos : 0 < s := div_pos (by linarith) (Nat.cast_pos.mpr (by omega))
    have hg_lt : ∀ k : ℕ, g N k < g N (k + 1) := by
      intro k; simp only [g]; push_cast; nlinarith
    have hH : ∀ k : ℕ, ∃ F : Finset ℝ, F.card ≤ 2 * n ∧
        ∀ x : ℝ, ‖p.eval ((x : ℂ) + (g N k : ℂ) * Complex.I)‖ = 1 → x ∈ F :=
      fun k => exists_finset_horiz_inter hp hdeg (g N k)
    have hV : ∀ k : ℕ, ∃ F : Finset ℝ, F.card ≤ 2 * n ∧
        ∀ y : ℝ, ‖p.eval ((g N k : ℂ) + (y : ℂ) * Complex.I)‖ = 1 → y ∈ F :=
      fun k => exists_finset_vert_inter hp hdeg (g N k)
    choose FH hFH_card hFH_mem using hH
    choose FV hFV_card hFV_mem using hV
    let S_root : Finset (Fin N × Fin N) :=
      p.roots.toFinset.biUnion fun r => Finset.univ.filter fun ij => r ∈ Q N ij
    let S_bot : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N)).biUnion fun j =>
        (FH j.val).biUnion fun x =>
          (Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image fun i => (i, j)
    let S_top : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N)).biUnion fun j =>
        (FH (j.val + 1)).biUnion fun x =>
          (Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image fun i => (i, j)
    let S_lft : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N)).biUnion fun i =>
        (FV i.val).biUnion fun y =>
          (Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image fun j => (i, j)
    let S_rgt : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N)).biUnion fun i =>
        (FV (i.val + 1)).biUnion fun y =>
          (Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image fun j => (i, j)
    have hA_sub : A N ⊆ S_root ∪ S_bot ∪ S_top ∪ S_lft ∪ S_rgt := by
      intro ij hij
      obtain ⟨z₀, hz₀L, hz₀Q⟩ := (Finset.mem_filter.mp hij).2
      rcases closedRect_meet_lemniscate_cases (hg_lt ij.1) (hg_lt ij.2) hz₀Q hz₀L with
        ⟨r, hrQ, hr0⟩ | ⟨z, hzB, hzL⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ ?_)))
        refine Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrQ⟩⟩
        rw [Multiset.mem_toFinset, mem_roots hp.ne_zero, IsRoot.def]
        exact hr0
      · obtain ⟨⟨hz_re, hz_im⟩, hside⟩ := hzB
        have hz_eq : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
        rcases hside with hre0 | hre1 | him0 | him1
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z.im, hFV_mem ij.1 z.im (by rw [← hre0, hz_eq]; exact hzL),
              Finset.mem_image.mpr ⟨ij.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_im⟩, rfl⟩⟩⟩
        · refine Finset.mem_union_right _ ?_
          refine Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z.im, hFV_mem (ij.1 + 1) z.im (by rw [← hre1, hz_eq]; exact hzL),
              Finset.mem_image.mpr ⟨ij.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_im⟩, rfl⟩⟩⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ ?_)))
          refine Finset.mem_biUnion.mpr ⟨ij.2, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z.re, hFH_mem ij.2 z.re (by rw [← him0, hz_eq]; exact hzL),
              Finset.mem_image.mpr ⟨ij.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_re⟩, rfl⟩⟩⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_biUnion.mpr ⟨ij.2, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z.re, hFH_mem (ij.2 + 1) z.re (by rw [← him1, hz_eq]; exact hzL),
              Finset.mem_image.mpr ⟨ij.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_re⟩, rfl⟩⟩⟩
    have h_root_card : S_root.card ≤ 4 * n := by
      have h1 : S_root.card ≤ ∑ r ∈ p.roots.toFinset, (Finset.univ.filter fun ij : Fin N × Fin N => r ∈ Q N ij).card :=
        Finset.card_biUnion_le
      have h2 : ∀ r : ℂ, (Finset.univ.filter fun ij : Fin N × Fin N => r ∈ Q N ij).card ≤ 4 := by
        intro r
        have hprod : (Finset.univ.filter fun ij : Fin N × Fin N => r ∈ Q N ij) =
            (Finset.univ.filter fun i : Fin N => r.re ∈ Icc (g N i) (g N (i + 1))) ×ˢ
            (Finset.univ.filter fun j : Fin N => r.im ∈ Icc (g N j) (g N (j + 1))) := by
          ext ⟨i, j⟩; simp [Q, closedRect]
        rw [hprod, Finset.card_product]
        have hci := card_grid_hit_le_two hR_pos hN r.re
        have hcj := card_grid_hit_le_two hR_pos hN r.im
        exact Nat.mul_le_mul hci hcj
      calc S_root.card ≤ ∑ _r ∈ p.roots.toFinset, 4 := h1.trans (Finset.sum_le_sum fun r _ => h2 r)
        _ = p.roots.toFinset.card * 4 := by simp
        _ ≤ n * 4 := Nat.mul_le_mul_right 4 ((Multiset.toFinset_card_le _).trans (card_roots' p))
        _ = 4 * n := mul_comm n 4
    have h_strip_card : ∀ (F : Fin N → Finset ℝ) (_ : ∀ k, (F k).card ≤ 2 * n),
        ((Finset.univ : Finset (Fin N)).biUnion fun k =>
          (F k).biUnion fun x =>
            (Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image
              fun i => (i, k)).card ≤ 4 * n * N := by
      intro F hF
      calc _ ≤ ∑ k : Fin N, ((F k).biUnion fun x =>
            (Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image
              fun i => (i, k)).card := Finset.card_biUnion_le
        _ ≤ ∑ k : Fin N, ∑ x ∈ F k,
            ((Finset.univ.filter fun i : Fin N => x ∈ Icc (g N i) (g N (i + 1))).image
              fun i => (i, k)).card := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ k : Fin N, ∑ _x ∈ F k, 2 := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ => ?_
            exact Finset.card_image_le.trans (card_grid_hit_le_two hR_pos hN x)
        _ ≤ ∑ _k : Fin N, (2 * n) * 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right 2 (hF k)
        _ = N * (2 * n * 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = 4 * n * N := by ring
    have h_strip_card' : ∀ (F : Fin N → Finset ℝ) (_ : ∀ k, (F k).card ≤ 2 * n),
        ((Finset.univ : Finset (Fin N)).biUnion fun k =>
          (F k).biUnion fun y =>
            (Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image
              fun j => (k, j)).card ≤ 4 * n * N := by
      intro F hF
      calc _ ≤ ∑ k : Fin N, ((F k).biUnion fun y =>
            (Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image
              fun j => (k, j)).card := Finset.card_biUnion_le
        _ ≤ ∑ k : Fin N, ∑ y ∈ F k,
            ((Finset.univ.filter fun j : Fin N => y ∈ Icc (g N j) (g N (j + 1))).image
              fun j => (k, j)).card := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ k : Fin N, ∑ _y ∈ F k, 2 := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y _ => ?_
            exact Finset.card_image_le.trans (card_grid_hit_le_two hR_pos hN y)
        _ ≤ ∑ _k : Fin N, (2 * n) * 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right 2 (hF k)
        _ = N * (2 * n * 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = 4 * n * N := by ring
    have hbot_c : S_bot.card ≤ 4 * n * N := h_strip_card (fun j => FH j.val) (fun j => hFH_card j.val)
    have htop_c : S_top.card ≤ 4 * n * N := h_strip_card (fun j => FH (j.val + 1)) (fun j => hFH_card (j.val + 1))
    have hlft_c : S_lft.card ≤ 4 * n * N := h_strip_card' (fun i => FV i.val) (fun i => hFV_card i.val)
    have hrgt_c : S_rgt.card ≤ 4 * n * N := h_strip_card' (fun i => FV (i.val + 1)) (fun i => hFV_card (i.val + 1))
    have h4n : 4 * n ≤ 4 * n * N := Nat.le_mul_of_pos_right _ (by omega)
    have hsum20 : 4 * n * N + 4 * n * N + 4 * n * N + 4 * n * N + 4 * n * N = 20 * n * N := by ring
    calc (A N).card
        ≤ (S_root ∪ S_bot ∪ S_top ∪ S_lft ∪ S_rgt).card := Finset.card_le_card hA_sub
      _ ≤ S_root.card + S_bot.card + S_top.card + S_lft.card + S_rgt.card := by
          have := Finset.card_union_le (S_root ∪ S_bot ∪ S_top ∪ S_lft) S_rgt
          have := Finset.card_union_le (S_root ∪ S_bot ∪ S_top) S_lft
          have := Finset.card_union_le (S_root ∪ S_bot) S_top
          have := Finset.card_union_le S_root S_bot
          omega
      _ ≤ 20 * n * N := by omega
  have hr_tendsto : Tendsto (fun N : ℕ => ENNReal.ofReal (4 * R / (N : ℝ))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hdiam : ∀ᶠ N in atTop, ∀ ij : A N,
      Metric.ediam (Q N ij.1) ≤ ENNReal.ofReal (4 * R / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN ij
    have hstep : ∀ k : ℕ, g N (k + 1) - g N k = 2 * R / (N : ℝ) := by
      intro k; simp only [g]; push_cast; ring
    have h := ediam_closedRect_le (hstep ij.1.1) (hstep ij.1.2)
    rwa [show 2 * (2 * R / (N : ℝ)) = 4 * R / (N : ℝ) by ring] at h
  have hst : ∀ᶠ N in atTop, Erdos114.lemniscate p ⊆ ⋃ ij : A N, Q N ij.1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hcover N hN
  have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (1 : ℝ) (Erdos114.lemniscate p)
    (fun N : ℕ => ENNReal.ofReal (4 * R / (N : ℝ))) hr_tendsto
    (fun N (ij : A N) => Q N ij.1) hdiam hst
  have hsum_le : ∀ᶠ N in atTop,
      ∑ ij : A N, Metric.ediam (Q N ij.1) ^ (1 : ℝ) ≤ ENNReal.ofReal (80 * (n : ℝ) * R) := by
    filter_upwards [eventually_ge_atTop 1, hdiam] with N hN hd
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    calc ∑ ij : A N, Metric.ediam (Q N ij.1) ^ (1 : ℝ)
        = ∑ ij : A N, Metric.ediam (Q N ij.1) := by simp
      _ ≤ ∑ _ij : A N, ENNReal.ofReal (4 * R / (N : ℝ)) := Finset.sum_le_sum fun ij _ => hd ij
      _ = ((A N).card : ℝ≥0∞) * ENNReal.ofReal (4 * R / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ((20 * n * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * R / (N : ℝ)) := by
          gcongr
          exact_mod_cast hcard N hN
      _ = ENNReal.ofReal ((20 * n * N : ℕ) : ℝ) * ENNReal.ofReal (4 * R / (N : ℝ)) := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (((20 * n * N : ℕ) : ℝ) * (4 * R / (N : ℝ))) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
      _ = ENNReal.ofReal (80 * (n : ℝ) * R) := by
          congr 1
          push_cast
          field_simp [hNpos.ne']
          ring
  have hliminf_le : Filter.liminf (fun N : ℕ => ∑ ij : A N, Metric.ediam (Q N ij.1) ^ (1 : ℝ)) atTop ≤
      ENNReal.ofReal (80 * (n : ℝ) * R) :=
    Filter.liminf_le_of_le (by isBoundedDefault) (fun b hb => by
      obtain ⟨N, hN1, hN2⟩ := (hb.and hsum_le).exists
      exact hN1.trans hN2)
  unfold Erdos114.lemniscateLength
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle.trans hliminf_le)

end OMA.Erdos114FiniteLength

theorem Track2ShortArc.aux3 : Track2ShortArc.AuxH3 :=
  OMA.Erdos114FiniteLength.lemniscateLength_ne_top

open Polynomial MeasureTheory Set
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro n hn d hd hdsmall q hq hdq hunit hmulti hsmall
  obtain ⟨τ, G, σ, hτ, hτ0, hGm, hGd, hGc, hGcv, hGp, hGn, hσ, hlen⟩ :=
    Track2ShortArc.aux1 n hn d hd hdsmall q hq hdq hunit hmulti hsmall
  have ht : τ ≤ 1 / (128 * (n : ℝ) ^ 2) := by
    have hh : d / 2 ≤ (1 / (64 * (n : ℝ) ^ 2)) / 2 := by linarith
    rw [show (1 / (64 * (n : ℝ) ^ 2)) / 2 = 1 / (128 * (n : ℝ) ^ 2) by ring] at hh
    exact hτ0.trans hh
  obtain ⟨F, P, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hflow, hP1⟩ :=
    Track2ShortArc.aux2 n hn τ G hτ ht hGm hGd hGc hGcv hGp hGn
  refine ⟨Track2ShortArc.aux3 q hq (by omega), τ, F, P, σ, hτ, hτ0, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hflow, hσ, ?_⟩
  rw [hlen, hP1]

