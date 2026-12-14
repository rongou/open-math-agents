import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3`:
pure analytic curved-tail bound (`6 ≤ n`, `0 < τ ≤ 1/1000`).
-/

namespace CurvH4H3Helpers

open Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology

section TrigAndRoots

lemma abs_sin_nat_mul_le (k : ℕ) (θ : ℝ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
          ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| :=
            abs_add_le _ _
        _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
            simp only [abs_mul]
        _ ≤ |Real.sin ((k : ℝ) * θ)| * 1 + 1 * |Real.sin θ| := by
            gcongr
            · exact Real.abs_cos_le_one θ
            · exact Real.abs_cos_le_one _
        _ ≤ ((k : ℝ) * |Real.sin θ|) * 1 + 1 * |Real.sin θ| := by gcongr
        _ = ((k : ℝ) + 1) * |Real.sin θ| := by ring

lemma abs_sin_int_mul_le (d : ℤ) (θ : ℝ) :
    |Real.sin ((d : ℝ) * θ)| ≤ (d.natAbs : ℝ) * |Real.sin θ| := by
  rcases Int.natAbs_eq d with h | h
  · have hd : (d : ℝ) = (d.natAbs : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) h
    rw [hd]
    exact abs_sin_nat_mul_le d.natAbs θ
  · have hd : (d : ℝ) = -(d.natAbs : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) h
    rw [hd, neg_mul, Real.sin_neg, abs_neg]
    exact abs_sin_nat_mul_le d.natAbs θ

noncomputable def symConst (d : ℤ) : ℝ := if Even d then 2 else 0

lemma sym_phase_decomp (d : ℤ) (θ : ℝ) :
    (Complex.exp (-Complex.I * (d : ℂ) * 0) +
        Complex.exp (-Complex.I * (d : ℂ) * (Real.pi - 0)) = (symConst d : ℂ)) ∧
      ‖(Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) +
          Complex.exp (-Complex.I * (d : ℂ) * ((Real.pi - θ : ℝ) : ℂ))) -
          (symConst d : ℂ)‖ ≤
        2 * (d.natAbs : ℝ) * |Real.sin θ| := by
  have hexp_pi_even : ∀ m : ℤ, Complex.exp (-Complex.I * ((2 * m : ℤ) : ℂ) * Real.pi) = 1 := by
    intro m
    have harg : -Complex.I * ((2 * m : ℤ) : ℂ) * Real.pi = (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hexp_pi_odd : ∀ m : ℤ, Complex.exp (-Complex.I * ((2 * m + 1 : ℤ) : ℂ) * Real.pi) = -1 := by
    intro m
    have harg : -Complex.I * ((2 * m + 1 : ℤ) : ℂ) * Real.pi =
        (-m : ℤ) * (2 * Real.pi * Complex.I) + (-(Real.pi * Complex.I)) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  by_cases hd : Even d
  · obtain ⟨m, rfl⟩ := hd
    have h2m : m + m = 2 * m := by ring
    rw [h2m]
    have hsym : symConst (2 * m) = 2 := if_pos ⟨m, by ring⟩
    have hsum : ∀ φ : ℝ, Complex.exp (-Complex.I * ((2 * m : ℤ) : ℂ) * (φ : ℂ)) +
        Complex.exp (-Complex.I * ((2 * m : ℤ) : ℂ) * ((Real.pi - φ : ℝ) : ℂ)) =
        (2 * Real.cos (((2 * m : ℤ) : ℝ) * φ) : ℂ) := by
      intro φ
      have harg2 : -Complex.I * ((2 * m : ℤ) : ℂ) * ((Real.pi - φ : ℝ) : ℂ) =
          (-Complex.I * ((2 * m : ℤ) : ℂ) * Real.pi) + ((((2 * m : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg2, Complex.exp_add, hexp_pi_even m, one_mul]
      have harg1 : -Complex.I * ((2 * m : ℤ) : ℂ) * (φ : ℂ) =
          ((-(((2 * m : ℤ) : ℝ) * φ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg1, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_intCast,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
      push_cast; ring
    refine ⟨?_, ?_⟩
    · simpa [hsym] using hsum 0
    · have h0 := hsum θ
      rw [show (Complex.exp (-Complex.I * ((2 * m : ℤ) : ℂ) * (θ : ℂ)) +
          Complex.exp (-Complex.I * ((2 * m : ℤ) : ℂ) * ((Real.pi - θ : ℝ) : ℂ))) -
          (symConst (2 * m) : ℂ) =
          ((2 * Real.cos (((2 * m : ℤ) : ℝ) * θ) - 2 : ℝ) : ℂ) by
        rw [h0, hsym]; push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hcos_eq : Real.cos (((2 * m : ℤ) : ℝ) * θ) =
          1 - 2 * Real.sin ((m : ℝ) * θ) ^ 2 := by
        have h1 := Real.cos_two_mul ((m : ℝ) * θ)
        have h2 : 2 * ((m : ℝ) * θ) = ((2 * m : ℤ) : ℝ) * θ := by push_cast; ring
        rw [h2] at h1
        linarith [Real.sin_sq_add_cos_sq ((m : ℝ) * θ)]
      have hdiff : |2 * Real.cos (((2 * m : ℤ) : ℝ) * θ) - 2| = 4 * Real.sin ((m : ℝ) * θ) ^ 2 := by
        rw [hcos_eq]
        have hnn : 0 ≤ 4 * Real.sin ((m : ℝ) * θ) ^ 2 := by positivity
        rw [show 2 * (1 - 2 * Real.sin ((m : ℝ) * θ) ^ 2) - 2 = -(4 * Real.sin ((m : ℝ) * θ) ^ 2) by ring,
          abs_neg, abs_of_nonneg hnn]
      rw [hdiff]
      have hsq : Real.sin ((m : ℝ) * θ) ^ 2 ≤ |Real.sin ((m : ℝ) * θ)| := by
        rw [← sq_abs]
        exact pow_le_of_le_one (abs_nonneg _) (Real.abs_sin_le_one _) (by decide)
      have hnat : ((2 * m : ℤ).natAbs : ℝ) = 2 * (m.natAbs : ℝ) := by
        have h1 : (2 * m).natAbs = 2 * m.natAbs := by
          rw [Int.natAbs_mul]; norm_num
        exact_mod_cast h1
      calc 4 * Real.sin ((m : ℝ) * θ) ^ 2
          ≤ 4 * |Real.sin ((m : ℝ) * θ)| := by gcongr
        _ ≤ 4 * ((m.natAbs : ℝ) * |Real.sin θ|) := by
            gcongr; exact abs_sin_int_mul_le m θ
        _ = 2 * ((2 * m : ℤ).natAbs : ℝ) * |Real.sin θ| := by rw [hnat]; ring
  · obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp hd
    have hsym : symConst (2 * m + 1) = 0 := if_neg hd
    have hsum : ∀ φ : ℝ, Complex.exp (-Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (φ : ℂ)) +
        Complex.exp (-Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ((Real.pi - φ : ℝ) : ℂ)) =
        -2 * Complex.I * (Real.sin (((2 * m + 1 : ℤ) : ℝ) * φ) : ℂ) := by
      intro φ
      have harg2 : -Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ((Real.pi - φ : ℝ) : ℂ) =
          (-Complex.I * ((2 * m + 1 : ℤ) : ℂ) * Real.pi) +
            ((((2 * m + 1 : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg2, Complex.exp_add, hexp_pi_odd m]
      have harg1 : -Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (φ : ℂ) =
          ((-(((2 * m + 1 : ℤ) : ℝ) * φ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg1, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    refine ⟨?_, ?_⟩
    · simpa [hsym] using hsum 0
    · rw [hsum θ, hsym, Complex.ofReal_zero, sub_zero, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (abs_sin_int_mul_le (2 * m + 1) θ) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end TrigAndRoots

section FourierOrthogonality

def finProdNatEquiv {n : ℕ} (hn : 0 < n) : Fin n × ℕ ≃ ℕ where
  toFun p := (p.1 : ℕ) + p.2 * n
  invFun j := (⟨j % n, Nat.mod_lt j hn⟩, j / n)
  left_inv p := by
    ext
    · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · simp [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.1.isLt]
  right_inv j := by
    dsimp
    rw [mul_comm (j / n) n, Nat.mod_add_div]

set_option maxHeartbeats 2400000 in
lemma tsum_fin_prod_nat {n : ℕ} (hn : 0 < n) {α : Type*} [NormedAddCommGroup α]
    [CompleteSpace α] {f : ℕ → α} (hf : Summable f) :
    ∑' j : ℕ, f j = ∑ r : Fin n, ∑' m : ℕ, f ((r : ℕ) + m * n) := by
  have hf_prod : Summable (fun p : Fin n × ℕ => f (finProdNatEquiv hn p)) :=
    (finProdNatEquiv hn).summable_iff.mpr hf
  have hrow : ∀ r : Fin n, HasSum (fun m : ℕ => f ((r : ℕ) + m * n))
      (∑' m : ℕ, f ((r : ℕ) + m * n)) := fun r => by
    have h1 := hf_prod.comp_injective
      (fun m₁ m₂ heq => by simpa using congrArg Prod.snd heq : Function.Injective (fun m : ℕ => (r, m)))
    dsimp [finProdNatEquiv] at h1
    exact h1.hasSum
  have hfib : HasSum (fun r : Fin n => ∑' m : ℕ, f ((r : ℕ) + m * n)) (∑' j : ℕ, f j) :=
    ((finProdNatEquiv hn).hasSum_iff.mpr hf.hasSum).prod_fiberwise hrow
  exact hfib.unique (hasSum_fintype fun r : Fin n => ∑' m : ℕ, f ((r : ℕ) + m * n))

lemma fin_fourier_sum {n : ℕ} (hn : 0 < n) (d : ℤ) :
    ∑ ν : Fin n, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) =
      if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ))
  have hterm : ∀ ν : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) =
        ζ ^ (ν : ℕ) := by
    intro ν
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) n]
  by_cases hd : (n : ℤ) ∣ d
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ := hd
    have hζ : ζ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (((n : ℤ) * k : ℤ) : ℂ) / (n : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hnC]
      dsimp [ζ]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · rw [if_neg hd]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk1 : (d : ℂ) / (n : ℂ) = (k : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I : ℂ) * ((d : ℂ) / (n : ℂ)) =
            (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
          calc (2 * Real.pi * Complex.I : ℂ) * ((d : ℂ) / (n : ℂ))
              = 2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
        exact mul_left_cancel₀ h2piI hmul
      have hk2 : (d : ℂ) = ((k * (n : ℤ) : ℤ) : ℂ) := by
        have h := (div_eq_iff hnC).mp hk1
        push_cast
        exact h
      have hk3 : d = k * (n : ℤ) := by exact_mod_cast hk2
      exact hd ⟨k, by linarith⟩
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ)) =
          d * (2 * Real.pi * Complex.I) := by
        field_simp [hnC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hmul := geom_sum_mul ζ n
    rw [hζn, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)

lemma summable_tail_series (h : ℕ → ℂ) {n : ℕ} (hn : 6 ≤ n)
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2)) {ρ : ℝ} (hρ : 1 < ρ) :
    Summable (fun j : ℕ => ‖h (j + 2)‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hρ_pos : 0 < ρ := by linarith
  have hq_lt : ρ ^ (-2 / (n : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hρ (div_neg_of_neg_of_pos (by norm_num) hn_pos)
  have hq_nn : 0 ≤ ρ ^ (-2 / (n : ℝ)) := Real.rpow_nonneg hρ_pos.le _
  have hgeom : Summable (fun j : ℕ => (ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) ^ 2) := by
    have hrew : (fun j : ℕ => (ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) ^ 2) =
        (fun j : ℕ => ρ ^ (-4 / (n : ℝ)) * (ρ ^ (-2 / (n : ℝ))) ^ j) := by
      ext j
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hρ_pos.le, ← Real.rpow_add hρ_pos]
      congr 1
      push_cast
      ring
    rw [hrew]
    exact (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hρ_pos.le _))
    (fun j => ?_) ((hsumm.add hgeom).mul_left (1 / 2 : ℝ))
  have hsq : 0 ≤ (‖h (j + 2)‖ - ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) ^ 2 := sq_nonneg _
  linarith

noncomputable def W_res (h : ℕ → ℂ) (n : ℕ) (ρ θ : ℝ) (r : Fin n) : ℂ :=
  ∑' m : ℕ, h ((r : ℕ) + m * n + 2) *
    ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))

lemma E_eq_fourier (h : ℕ → ℂ) {n : ℕ} (hn : 6 ≤ n)
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2)) {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) :
    (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
        (∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ,
            h (j + 2) *
              ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                  (n : ℝ) : ℝ) : ℂ))‖ ^ 2) -
      ρ ^ (1 / (n : ℝ) - 1) =
    ρ ^ (1 / (n : ℝ) - 1) *
      (2 * (W_res h n ρ θ ⟨n - 2, by omega⟩).re + ∑ r : Fin n, ‖W_res h n ρ θ r‖ ^ 2) := by
  have hn_pos : 0 < n := by omega
  have hρ_pos : 0 < ρ := by linarith
  let S : Fin n → ℂ := fun ν =>
    ∑' j : ℕ, h (j + 2) *
      ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
      Complex.exp (-Complex.I *
        ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
          (n : ℝ) : ℝ) : ℂ))
  have hs_abs : Summable (fun j : ℕ => ‖h (j + 2)‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) :=
    summable_tail_series h hn hsumm hρ
  have hs_ν : ∀ ν : Fin n, Summable (fun j : ℕ =>
      h (j + 2) * ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))) := by
    intro ν
    refine hs_abs.of_norm_bounded fun j => ?_
    let ang : ℝ := -(((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ))
    have harg : -Complex.I *
        ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ) =
        (ang : ℂ) * Complex.I := by
      dsimp [ang]; push_cast; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ_pos.le _),
      harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hS_split : ∀ ν : Fin n, S ν = ∑ r : Fin n, W_res h n ρ θ r *
      Complex.exp (-2 * Real.pi * Complex.I * (((r : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) := by
    intro ν
    dsimp [S]
    rw [tsum_fin_prod_nat hn_pos (hs_ν ν)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hterm_eq : ∀ m : ℕ,
        h ((r : ℕ) + m * n + 2) *
          ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
              (n : ℝ) : ℝ) : ℂ)) =
        (h ((r : ℕ) + m * n + 2) *
          ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (((r : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) := by
      intro m
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have harg : -Complex.I *
            (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
              (n : ℝ) : ℝ) : ℂ) =
          (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)) +
          (-2 * Real.pi * Complex.I * (((r : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) +
          ((-(m * ν : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hnC]
        ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      ring
    simp_rw [hterm_eq]
    rw [tsum_mul_right]
    rfl
  let r₀ : Fin n := ⟨n - 2, by omega⟩
  have hr₀_div : (n : ℤ) ∣ -(((r₀ : ℕ) + 2 : ℕ) : ℤ) := by
    refine ⟨-1, ?_⟩
    have hval : (r₀ : ℕ) + 2 = n := by dsimp [r₀]; omega
    exact_mod_cast (by omega : -(((r₀ : ℕ) + 2 : ℕ) : ℤ) = (n : ℤ) * (-1))
  have hr_ndiv : ∀ r : Fin n, r ≠ r₀ → ¬ ((n : ℤ) ∣ -(((r : ℕ) + 2 : ℕ) : ℤ)) := by
    intro r hne hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hr_lt : (r : ℕ) < n := r.isLt
    have hr_val : (r : ℕ) ≠ n - 2 := fun h => hne (Fin.ext h)
    have hlt1 : -(n : ℤ) - 1 ≤ -(((r : ℕ) + 2 : ℕ) : ℤ) := by omega
    have hlt2 : -(((r : ℕ) + 2 : ℕ) : ℤ) ≤ -2 := by omega
    have hk_eq : k = -1 := by
      have : (n : ℤ) * k ≤ -2 := by linarith
      have : -(n : ℤ) - 1 ≤ (n : ℤ) * k := by linarith
      nlinarith
    rw [hk_eq] at hk
    omega
  have hsum_S : ∑ ν : Fin n, S ν = (n : ℂ) * W_res h n ρ θ r₀ := by
    simp_rw [hS_split]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin n,
        ∑ ν : Fin n, W_res h n ρ θ r *
          Complex.exp (-2 * Real.pi * Complex.I * (((r : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) =
        if r = r₀ then (n : ℂ) * W_res h n ρ θ r else 0 := by
      intro r
      rw [← Finset.mul_sum]
      have harg_eq : ∀ ν : Fin n,
          Complex.exp (-2 * Real.pi * Complex.I * (((r : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((-(((r : ℕ) + 2 : ℕ) : ℤ) : ℤ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) := by
        intro ν; congr 1; push_cast; ring
      simp_rw [harg_eq, fin_fourier_sum hn_pos (-(((r : ℕ) + 2 : ℕ) : ℤ))]
      by_cases hr : r = r₀
      · subst hr; rw [if_pos hr₀_div, if_pos rfl, mul_comm]
      · rw [if_neg (hr_ndiv r hr), if_neg hr, mul_zero]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_conj_S : ∑ ν : Fin n, star (S ν) = (n : ℂ) * star (W_res h n ρ θ r₀) := by
    have h1 : ∑ ν : Fin n, star (S ν) = star (∑ ν : Fin n, S ν) := by
      rw [← star_sum]
    rw [h1, hsum_S, star_mul, mul_comm (star (W_res h n ρ θ r₀))]
    congr 1
    simp
  have hsum_sq_S : ∑ ν : Fin n, S ν * star (S ν) =
      (n : ℂ) * ∑ r : Fin n, W_res h n ρ θ r * star (W_res h n ρ θ r) := by
    simp_rw [hS_split]
    have hterm : ∀ ν : Fin n,
        (∑ r₁ : Fin n, W_res h n ρ θ r₁ *
            Complex.exp (-2 * Real.pi * Complex.I * (((r₁ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ))) *
          star (∑ r₂ : Fin n, W_res h n ρ θ r₂ *
            Complex.exp (-2 * Real.pi * Complex.I * (((r₂ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ))) =
        ∑ r₁ : Fin n, ∑ r₂ : Fin n, (W_res h n ρ θ r₁ * star (W_res h n ρ θ r₂)) *
          Complex.exp (2 * Real.pi * Complex.I * (((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ) *
            ((ν : ℕ) : ℂ) / (n : ℂ)) := by
      intro ν
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [star_mul, Complex.star_def, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ
          (-2 * Real.pi * Complex.I * (((r₂ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) =
          2 * Real.pi * Complex.I * (((r₂ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ) := by
        simp [map_div₀, map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (((r₁ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((r₂ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ) *
            ((ν : ℕ) : ℂ) / (n : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (W_res h n ρ θ r₁ *
            Complex.exp (-2 * Real.pi * Complex.I * (((r₁ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ))) *
          (Complex.exp (2 * Real.pi * Complex.I * (((r₂ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) *
            starRingEnd ℂ (W_res h n ρ θ r₂))
          = (W_res h n ρ θ r₁ * starRingEnd ℂ (W_res h n ρ θ r₂)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (((r₁ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (((r₂ : ℕ) + 2 : ℕ) : ℂ) * ((ν : ℕ) : ℂ) / (n : ℂ))) := by
            ring
        _ = (W_res h n ρ θ r₁ * starRingEnd ℂ (W_res h n ρ θ r₂)) *
            Complex.exp (2 * Real.pi * Complex.I * (((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ) *
              ((ν : ℕ) : ℂ) / (n : ℂ)) := by rw [hexp]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner2 : ∀ r₁ : Fin n,
        (∑ ν : Fin n, ∑ r₂ : Fin n, (W_res h n ρ θ r₁ * star (W_res h n ρ θ r₂)) *
          Complex.exp (2 * Real.pi * Complex.I * (((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ) *
            ((ν : ℕ) : ℂ) / (n : ℂ))) =
        (n : ℂ) * (W_res h n ρ θ r₁ * star (W_res h n ρ θ r₁)) := by
      intro r₁
      rw [Finset.sum_comm]
      have hterm2 : ∀ r₂ : Fin n,
          (∑ ν : Fin n, (W_res h n ρ θ r₁ * star (W_res h n ρ θ r₂)) *
            Complex.exp (2 * Real.pi * Complex.I * (((((r₂ : ℕ) : ℤ) - (r₁ : ℕ) : ℤ)) : ℂ) *
              ((ν : ℕ) : ℂ) / (n : ℂ))) =
          if r₂ = r₁ then (n : ℂ) * (W_res h n ρ θ r₁ * star (W_res h n ρ θ r₂)) else 0 := by
        intro r₂
        rw [← Finset.mul_sum, fin_fourier_sum hn_pos (((r₂ : ℕ) : ℤ) - (r₁ : ℕ))]
        by_cases h12 : r₂ = r₁
        · subst h12
          rw [sub_self, if_pos (dvd_zero _), if_pos rfl, mul_comm]
        · have hndiv : ¬ ((n : ℤ) ∣ (((r₂ : ℕ) : ℤ) - (r₁ : ℕ))) := by
            rintro ⟨k, hk⟩
            have : (r₂ : ℕ) < n := r₂.isLt
            have : (r₁ : ℕ) < n := r₁.isLt
            have hk0 : k = 0 := by nlinarith
            rw [hk0, mul_zero] at hk
            exact h12 (Fin.ext (by omega))
          rw [if_neg hndiv, if_neg h12, mul_zero]
      simp only [hterm2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner2, ← Finset.mul_sum]
  have hsumC : ∑ ν : Fin n, ((1 : ℂ) + S ν) * star ((1 : ℂ) + S ν) =
      (n : ℂ) * ((1 : ℂ) + W_res h n ρ θ r₀ + star (W_res h n ρ θ r₀) +
        ∑ r : Fin n, W_res h n ρ θ r * star (W_res h n ρ θ r)) := by
    have hsplit : ∀ ν : Fin n, ((1 : ℂ) + S ν) * star ((1 : ℂ) + S ν) =
        1 + S ν + star (S ν) + S ν * star (S ν) := fun ν => by
      rw [star_add, star_one]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, hsum_S, hsum_conj_S, hsum_sq_S]
    ring
  have hre : (∑ ν : Fin n, ‖(1 : ℂ) + S ν‖ ^ 2) =
      (n : ℝ) * (1 + 2 * (W_res h n ρ θ r₀).re + ∑ r : Fin n, ‖W_res h n ρ θ r‖ ^ 2) := by
    have hcongr := congrArg Complex.re hsumC
    have hlhs : (∑ ν : Fin n, ((1 : ℂ) + S ν) * star ((1 : ℂ) + S ν)).re =
        ∑ ν : Fin n, ‖(1 : ℂ) + S ν‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hrhs : ((n : ℂ) * ((1 : ℂ) + W_res h n ρ θ r₀ + star (W_res h n ρ θ r₀) +
        ∑ r : Fin n, W_res h n ρ θ r * star (W_res h n ρ θ r))).re =
        (n : ℝ) * (1 + 2 * (W_res h n ρ θ r₀).re + ∑ r : Fin n, ‖W_res h n ρ θ r‖ ^ 2) := by
      have hre_r : (∑ r : Fin n, W_res h n ρ θ r * star (W_res h n ρ θ r)).re =
          ∑ r : Fin n, ‖W_res h n ρ θ r‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hconj_re : (star (W_res h n ρ θ r₀)).re = (W_res h n ρ θ r₀).re := by
        simp [Complex.star_def]
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.one_re, hconj_re, hre_r]
      ring
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  calc (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * (∑ ν : Fin n, ‖(1 : ℂ) + S ν‖ ^ 2) - ρ ^ (1 / (n : ℝ) - 1)
      = (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
          ((n : ℝ) * (1 + 2 * (W_res h n ρ θ r₀).re + ∑ r : Fin n, ‖W_res h n ρ θ r‖ ^ 2)) -
          ρ ^ (1 / (n : ℝ) - 1) := by rw [hre]
    _ = _ := by field_simp [hn_ne]; ring

end FourierOrthogonality

section OneDimIntegrals

lemma integrableOn_Ioi_rpow_neg {a : ℝ} (ha : 0 < a) {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun r : ℝ => r ^ (-α)) (Ioi a) ∧
      ∫ r in Ioi a, r ^ (-α) = a ^ (1 - α) / (α - 1) := by
  let g : ℝ → ℝ := fun r => -(r ^ (1 - α)) / (α - 1)
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have h0 : 0 < α - 1 := sub_pos.mpr hα
  have hderiv : ∀ r ∈ Ici a, HasDerivAt g (r ^ (-α)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le ha hr
    have hd : HasDerivAt (fun x : ℝ => x ^ (1 - α)) ((1 - α) * r ^ ((1 - α) - 1)) r :=
      hasDerivAt_rpow_const (Or.inl hr_pos.ne')
    have hd2 : HasDerivAt g (-((1 - α) * r ^ ((1 - α) - 1)) / (α - 1)) r :=
      (hd.neg).div_const (α - 1)
    refine hd2.congr_deriv ?_
    have hexp : (1 - α) - 1 = -α := by ring
    rw [hexp]
    field_simp [hα1]
    ring
  have hnn : ∀ r ∈ Ioi a, 0 ≤ r ^ (-α) := fun r hr =>
    Real.rpow_nonneg (lt_trans ha hr).le _
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (-(α - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop h0
    have h2 : g = (fun r : ℝ => -(r ^ (-(α - 1))) / (α - 1)) := by
      ext r; dsimp [g]; congr 2; ring
    rw [h2]
    simpa using (h1.neg).div_const (α - 1)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim, zero_sub]
  dsimp [g]
  ring

lemma s_bounds {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    (2 : ℝ) ≤ s ∧ s < 3 ∧ (3 : ℝ) < (2 * τ)⁻¹ ∧ (2 * τ)⁻¹ < τ⁻¹ ∧
      3 - s ≤ 14 * τ ^ 2 := by
  intro s
  have hsq_pos : 0 < Real.sqrt (1 + 9 * τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq_gt1 : 1 < Real.sqrt (1 + 9 * τ ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hsq_le : Real.sqrt (1 + 9 * τ ^ 2) ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> [norm_num; nlinarith]
  have hs_ge2 : (2 : ℝ) ≤ s := by
    dsimp [s]
    rw [le_div_iff₀ hsq_pos]
    linarith
  have hs_lt3 : s < 3 := by
    dsimp [s]
    rw [div_lt_iff₀ hsq_pos]
    nlinarith
  have h3_lt : (3 : ℝ) < (2 * τ)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 3) (by positivity)]
    linarith
  have hhalf_lt : (2 * τ)⁻¹ < τ⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith
  have hdiff : 3 - s ≤ 14 * τ ^ 2 := by
    dsimp [s]
    have hmul : Real.sqrt (1 + 9 * τ ^ 2) - 1 =
        (9 * τ ^ 2) / (Real.sqrt (1 + 9 * τ ^ 2) + 1) := by
      have hne : Real.sqrt (1 + 9 * τ ^ 2) + 1 ≠ 0 := by positivity
      have hsq : Real.sqrt (1 + 9 * τ ^ 2) ^ 2 = 1 + 9 * τ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hne]
      linarith
    have hsub : 3 - 3 / Real.sqrt (1 + 9 * τ ^ 2) =
        3 * (Real.sqrt (1 + 9 * τ ^ 2) - 1) / Real.sqrt (1 + 9 * τ ^ 2) := by
      field_simp [hsq_pos.ne']
    rw [hsub, hmul]
    have hden1 : (1 : ℝ) ≤ Real.sqrt (1 + 9 * τ ^ 2) := hsq_gt1.le
    have hden2 : (2 : ℝ) ≤ Real.sqrt (1 + 9 * τ ^ 2) + 1 := by linarith
    calc 3 * (9 * τ ^ 2 / (Real.sqrt (1 + 9 * τ ^ 2) + 1)) / Real.sqrt (1 + 9 * τ ^ 2)
        ≤ 3 * (9 * τ ^ 2 / 2) / 1 := by gcongr
      _ = (27 / 2 : ℝ) * τ ^ 2 := by ring
      _ ≤ 14 * τ ^ 2 := by nlinarith
  exact ⟨hs_ge2, hs_lt3, h3_lt, hhalf_lt, hdiff⟩

lemma integrableOn_Ioo_inv_one_sub_sqrt :
    IntegrableOn (fun u : ℝ => (1 - u) ^ (-1 / 2 : ℝ)) (Ioo 0 1) ∧
      ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (-1 / 2 : ℝ) = 2 := by
  have hint_v : IntervalIntegrable (fun v : ℝ => v ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_u : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    have hcomp := (hint_v.comp_sub_left 1).symm
    simpa [sub_self, sub_zero] using hcomp
  have heq : ∫ u in (0 : ℝ)..1, (1 - u) ^ (-1 / 2 : ℝ) = 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun v : ℝ => v ^ (-1 / 2 : ℝ)) 1,
      sub_zero, sub_self, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    norm_num
  have hioo : ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (-1 / 2 : ℝ) =
      ∫ u in (0 : ℝ)..1, (1 - u) ^ (-1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_u, ?_⟩
  rw [hioo, heq]

lemma integrableOn_Ioo_inv_sqrt {τ s : ℝ} (hτ : 0 < τ) (hs0 : 0 ≤ s) (hst : s < τ⁻¹) :
    IntegrableOn (fun ρ : ℝ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹) (Ioo s τ⁻¹) ∧
      ∫ ρ in Ioo s τ⁻¹, (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ ≤ 2 * τ⁻¹ := by
  let φ : ℝ → ℝ := fun u => τ⁻¹ * u
  have hts0 : 0 ≤ τ * s := by positivity
  have hts1 : τ * s < 1 := by
    calc τ * s < τ * τ⁻¹ := mul_lt_mul_of_pos_left hst hτ
      _ = 1 := mul_inv_cancel₀ hτ.ne'
  have hφ_deriv : ∀ u ∈ Ioo (τ * s) 1, HasDerivWithinAt φ τ⁻¹ (Ioo (τ * s) 1) u := fun u _ => by
    simpa [φ] using ((hasDerivAt_id u).const_mul τ⁻¹).hasDerivWithinAt
  have hφ_mono : MonotoneOn φ (Ioo (τ * s) 1) := fun _ _ _ _ hle =>
    mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hτ.le)
  have hφ_img : φ '' Ioo (τ * s) 1 = Ioo s τ⁻¹ := by
    ext ρ
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨by calc s = τ⁻¹ * (τ * s) := by field_simp [hτ.ne']
        _ < τ⁻¹ * u := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hτ),
        by simpa using mul_lt_mul_of_pos_left h2 (inv_pos.mpr hτ)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨τ * ρ, ⟨mul_lt_mul_of_pos_left h1 hτ, ?_⟩, by field_simp [hτ.ne']⟩
      calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left h2 hτ
        _ = 1 := mul_inv_cancel₀ hτ.ne'
  obtain ⟨h1_int, h1_eq⟩ := integrableOn_Ioo_inv_one_sub_sqrt
  have hsub : Ioo (τ * s) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo hts0 le_rfl
  have h_dom_int : IntegrableOn (fun u : ℝ => τ⁻¹ * (1 - u) ^ (-1 / 2 : ℝ)) (Ioo (τ * s) 1) :=
    (h1_int.mono_set hsub).const_mul τ⁻¹
  have hcomp_eq : ∀ u ∈ Ioo (τ * s) 1,
      τ⁻¹ • (Real.sqrt (1 - τ ^ 2 * (φ u) ^ 2))⁻¹ = τ⁻¹ * (Real.sqrt (1 - u ^ 2))⁻¹ := by
    intro u _
    have hτu : τ ^ 2 * (τ⁻¹ * u) ^ 2 = u ^ 2 := by field_simp [hτ.ne']
    dsimp [φ, smul_eq_mul]
    rw [hτu]
  have hint_u : IntegrableOn (fun u : ℝ => τ⁻¹ • (Real.sqrt (1 - τ ^ 2 * (φ u) ^ 2))⁻¹)
      (Ioo (τ * s) 1) := by
    refine h_dom_int.mono' ?_ ?_
    · have hcont : ContinuousOn (fun u : ℝ => τ⁻¹ • (Real.sqrt (1 - τ ^ 2 * (φ u) ^ 2))⁻¹)
          (Ioo (τ * s) 1) := by
        refine (continuousOn_const : ContinuousOn (fun _ : ℝ => τ⁻¹) (Ioo (τ * s) 1)).smul
          (ContinuousOn.inv₀ (ContinuousOn.sqrt (f := fun u : ℝ => 1 - τ ^ 2 * (φ u) ^ 2) ?_) fun u hu => ?_)
        · exact continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow 2))
        · have hu0 : 0 < u := lt_of_le_of_lt hts0 hu.1
          have hu1 : u < 1 := hu.2
          have hlt : τ ^ 2 * (φ u) ^ 2 < 1 := by
            have hτu : τ ^ 2 * (φ u) ^ 2 = u ^ 2 := by dsimp [φ]; field_simp [hτ.ne']
            rw [hτu]; nlinarith
          exact (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := lt_of_le_of_lt hts0 hu.1
      have hu1 : u < 1 := hu.2
      rw [hcomp_eq u hu, Real.norm_of_nonneg (by positivity)]
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      have hle : 1 - u ≤ 1 - u ^ 2 := by nlinarith
      have hsqrt_le : Real.sqrt (1 - u) ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_le_sqrt hle
      have hpow : (1 - u) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 - u))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1u.le, neg_div]
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr h1u) hsqrt_le) (inv_nonneg.mpr hτ.le)
  have hint_ρ : IntegrableOn (fun ρ : ℝ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹) (Ioo s τ⁻¹) := by
    rw [← hφ_img]
    exact (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      hφ_deriv hφ_mono (fun ρ : ℝ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹)).mpr hint_u
  refine ⟨hint_ρ, ?_⟩
  have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    hφ_deriv hφ_mono (fun ρ : ℝ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹)
  rw [hφ_img] at hcov
  rw [hcov]
  calc ∫ u in Ioo (τ * s) 1, τ⁻¹ • (Real.sqrt (1 - τ ^ 2 * (φ u) ^ 2))⁻¹
      ≤ ∫ u in Ioo (τ * s) 1, τ⁻¹ * (1 - u) ^ (-1 / 2 : ℝ) := by
        refine setIntegral_mono_on hint_u h_dom_int measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_of_le_of_lt hts0 hu.1
        have hu1 : u < 1 := hu.2
        rw [hcomp_eq u hu]
        have h1u : 0 < 1 - u := sub_pos.mpr hu1
        have hpow : (1 - u) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 - u))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1u.le]; norm_num
        rw [hpow]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (Real.sqrt_pos.mpr h1u) (Real.sqrt_le_sqrt (by nlinarith [hu0, hu1])))
          (inv_nonneg.mpr hτ.le)
    _ ≤ ∫ u in Ioo (0 : ℝ) 1, τ⁻¹ * (1 - u) ^ (-1 / 2 : ℝ) := by
        rw [integral_const_mul, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hτ.le)
        exact setIntegral_mono_set h1_int ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) (Eventually.of_forall hsub)
    _ = 2 * τ⁻¹ := by rw [integral_const_mul, h1_eq, mul_comm]

lemma beta_L1_bound {n : ℕ} (hn : 6 ≤ n) {τ s : ℝ} (hτ : 0 < τ) (hs0 : 0 < s) (hst : s < τ⁻¹) :
    IntegrableOn (fun ρ : ℝ => τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
        (Ioo s τ⁻¹) ∧
      ∫ ρ in Ioo s τ⁻¹, τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
        (2 * (n : ℝ) + 3) * τ ^ (1 - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let φ : ℝ → ℝ := fun u => τ⁻¹ * u
  have hts0 : 0 < τ * s := mul_pos hτ hs0
  have hts1 : τ * s < 1 := by
    calc τ * s < τ * τ⁻¹ := mul_lt_mul_of_pos_left hst hτ
      _ = 1 := mul_inv_cancel₀ hτ.ne'
  have hφ_deriv : ∀ u ∈ Ioo (τ * s) 1, HasDerivWithinAt φ τ⁻¹ (Ioo (τ * s) 1) u := fun u _ => by
    simpa [φ] using ((hasDerivAt_id u).const_mul τ⁻¹).hasDerivWithinAt
  have hφ_mono : MonotoneOn φ (Ioo (τ * s) 1) := fun _ _ _ _ hle =>
    mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hτ.le)
  have hφ_img : φ '' Ioo (τ * s) 1 = Ioo s τ⁻¹ := by
    ext ρ
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨by calc s = τ⁻¹ * (τ * s) := by field_simp [hτ.ne']
        _ < τ⁻¹ * u := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hτ),
        by simpa using mul_lt_mul_of_pos_left h2 (inv_pos.mpr hτ)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨τ * ρ, ⟨mul_lt_mul_of_pos_left h1 hτ, ?_⟩, by field_simp [hτ.ne']⟩
      calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left h2 hτ
        _ = 1 := mul_inv_cancel₀ hτ.ne'
  let p1 : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 2)).indicator (fun u => 2 * u ^ (1 / (n : ℝ) - 1))
  let p2 : ℝ → ℝ := (Ico (1 / 2 : ℝ) 1).indicator (fun u => 2 * (1 - u) ^ (-1 / 2 : ℝ))
  have hp1_int : IntegrableOn p1 (Ioo 0 1) := by
    have hr : IntervalIntegrable (fun u : ℝ => 2 * u ^ (1 / (n : ℝ) - 1)) volume 0 (1 / 2) := by
      refine (intervalIntegral.intervalIntegrable_rpow' ?_).const_mul 2
      have : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
      linarith
    have hioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hr
    exact ((hioo.integrable_indicator measurableSet_Ioo).integrableOn).mono_set
      (fun _ hu => hu)
  have hp1_val : ∫ u in Ioo (0 : ℝ) 1, p1 u ≤ 2 * (n : ℝ) := by
    have hsplit : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by norm_num)
    have h0 : ∫ u in Ioo (0 : ℝ) 1, p1 u =
        ∫ u in Ioo (0 : ℝ) (1 / 2), 2 * u ^ (1 / (n : ℝ) - 1) := by
      have hind := setIntegral_indicator (μ := volume) measurableSet_Ioo
        (f := fun u : ℝ => 2 * u ^ (1 / (n : ℝ) - 1)) (s := Ioo 0 1) (t := Ioo 0 (1 / 2))
      rw [inter_eq_right.mpr hsplit] at hind
      exact hind
    rw [h0, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      integral_rpow (Or.inl (by have : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos; linarith))]
    have hzero : (0 : ℝ) ^ (1 / (n : ℝ) - 1 + 1) = 0 := by
      rw [show (1 / (n : ℝ) - 1 + 1 : ℝ) = 1 / (n : ℝ) by ring]
      exact Real.zero_rpow (div_ne_zero one_ne_zero hn_pos.ne')
    rw [show (1 / (n : ℝ) - 1 + 1 : ℝ) = 1 / (n : ℝ) by ring] at *
    have hrpow : (1 / 2 : ℝ) ^ (1 / (n : ℝ)) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    rw [hzero, sub_zero, div_div_eq_mul_div, div_one]
    calc 2 * ((1 / 2 : ℝ) ^ (1 / (n : ℝ)) * (n : ℝ))
        ≤ 2 * (1 * (n : ℝ)) := by gcongr
      _ = 2 * (n : ℝ) := by ring
  have hp2_int : IntegrableOn p2 (Ioo 0 1) := by
    obtain ⟨h1_int, _⟩ := integrableOn_Ioo_inv_one_sub_sqrt
    have hsub2 : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left (by norm_num)
    have h2_ioo := (h1_int.mono_set hsub2).const_mul 2
    have h2_ico : IntegrableOn (fun u : ℝ => 2 * (1 - u) ^ (-1 / 2 : ℝ)) (Ico (1 / 2 : ℝ) 1) :=
      MeasureTheory.IntegrableOn.congr_set_ae h2_ioo Ioo_ae_eq_Ico.symm
    exact (h2_ico.integrable_indicator measurableSet_Ico).integrableOn
  have hp2_val : ∫ u in Ioo (0 : ℝ) 1, p2 u ≤ 3 := by
    have hsplit2 : Ioo (0 : ℝ) 1 ∩ Ico (1 / 2 : ℝ) 1 = Ico (1 / 2 : ℝ) 1 :=
      inter_eq_right.mpr (fun u hu => ⟨by linarith [hu.1], hu.2⟩)
    have h0 : ∫ u in Ioo (0 : ℝ) 1, p2 u =
        ∫ u in Ioo (1 / 2 : ℝ) 1, 2 * (1 - u) ^ (-1 / 2 : ℝ) := by
      have hind := setIntegral_indicator (μ := volume) measurableSet_Ico
        (f := fun u : ℝ => 2 * (1 - u) ^ (-1 / 2 : ℝ)) (s := Ioo 0 1) (t := Ico (1 / 2) 1)
      rw [hsplit2] at hind
      rw [hind, MeasureTheory.integral_Ico_eq_integral_Ioo]
    rw [h0, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have h12 : ∫ u in (1 / 2 : ℝ)..1, (1 - u) ^ (-1 / 2 : ℝ) ≤
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (-1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      obtain ⟨h1_int, _⟩ := integrableOn_Ioo_inv_one_sub_sqrt
      exact setIntegral_mono_set h1_int ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
        (Eventually.of_forall (Ioo_subset_Ioo_left (by norm_num)))
    obtain ⟨_, h1_eq⟩ := integrableOn_Ioo_inv_one_sub_sqrt
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo, h1_eq] at h12
    -- Tight bound gives 2 * 2 = 4, actually direct integral gives 2 * sqrt 2 <= 3!
    have heq2 : ∫ u in (1 / 2 : ℝ)..1, (1 - u) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [intervalIntegral.integral_comp_sub_left (fun v : ℝ => v ^ (-1 / 2 : ℝ)) 1, sub_self,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
      have h0p : (0 : ℝ) ^ (-1 / 2 + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      rw [h0p, sub_zero, show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hsq2.ne']
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq2]
    have hsq_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hcomp_eq : ∀ u ∈ Ioo (τ * s) 1,
      τ⁻¹ • (τ * (φ u) ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * (φ u) ^ 2)) =
        τ ^ (1 - 1 / (n : ℝ)) * (u ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - u ^ 2)) := by
    intro u hu
    have hu_pos : 0 < u := lt_trans hts0 hu.1
    dsimp [φ, smul_eq_mul]
    rw [Real.mul_rpow (inv_nonneg.mpr hτ.le) hu_pos.le,
      show τ ^ 2 * (τ⁻¹ * u) ^ 2 = u ^ 2 by field_simp [hτ.ne']]
    have hτ_pow : τ⁻¹ * τ * (τ⁻¹) ^ (1 / (n : ℝ) - 1) = τ ^ (1 - 1 / (n : ℝ)) := by
      rw [inv_mul_cancel₀ hτ.ne', one_mul, ← Real.rpow_neg_one, ← Real.rpow_mul hτ.le,
        neg_one_mul, neg_sub]
    calc τ⁻¹ * (τ * ((τ⁻¹) ^ (1 / (n : ℝ) - 1) * u ^ (1 / (n : ℝ) - 1)) / Real.sqrt (1 - u ^ 2))
        = (τ⁻¹ * τ * (τ⁻¹) ^ (1 / (n : ℝ) - 1)) * (u ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - u ^ 2)) := by
          ring
      _ = _ := by rw [hτ_pow]
  have hdom_le : ∀ u ∈ Ioo (0 : ℝ) 1,
      u ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - u ^ 2) ≤ p1 u + p2 u := by
    intro u hu
    by_cases hhalf : u < 1 / 2
    · have hp1_eq : p1 u = 2 * u ^ (1 / (n : ℝ) - 1) := by
        dsimp [p1]; rw [Set.indicator_of_mem (show u ∈ Ioo (0 : ℝ) (1 / 2) from ⟨hu.1, hhalf⟩)]
      have hp2_nn : 0 ≤ p2 u := by
        dsimp [p2]; exact indicator_nonneg (fun x hx => mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hx.2]) _)) _
      have hsq_ge : 1 / 2 ≤ Real.sqrt (1 - u ^ 2) := by
        exact Real.le_sqrt_of_sq_le (by nlinarith [hu.1, hhalf])
      have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := lt_of_lt_of_le (by norm_num) hsq_ge
      have hle2 : u ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - u ^ 2) ≤ 2 * u ^ (1 / (n : ℝ) - 1) := by
        rw [div_le_iff₀ hsq_pos]
        have hu_nn : 0 ≤ u ^ (1 / (n : ℝ) - 1) := Real.rpow_nonneg hu.1.le _
        nlinarith
      linarith
    · push Not at hhalf
      have hp2_eq : p2 u = 2 * (1 - u) ^ (-1 / 2 : ℝ) := by
        dsimp [p2]; rw [Set.indicator_of_mem (show u ∈ Ico (1 / 2 : ℝ) 1 from ⟨by linarith, hu.2⟩)]
      have hp1_nn : 0 ≤ p1 u := by
        dsimp [p1]; exact indicator_nonneg (fun x hx => mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hx.1]) _)) _
      have hu_le2 : u ^ (1 / (n : ℝ) - 1) ≤ 2 := by
        have hinv : u ^ (-(1 - 1 / (n : ℝ))) = (u⁻¹) ^ (1 - 1 / (n : ℝ)) := by
          rw [Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le]
        have heq_e : 1 / (n : ℝ) - 1 = -(1 - 1 / (n : ℝ)) := by ring
        rw [heq_e, hinv]
        have hle1 : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
        have huinv_ge1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).mpr hu.2.le
        have huinv_le2 : u⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hu.1 (by norm_num : (0 : ℝ) < 2)]
          linarith
        calc (u⁻¹) ^ (1 - 1 / (n : ℝ))
            ≤ (u⁻¹) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le huinv_ge1 hle1
          _ = u⁻¹ := Real.rpow_one _
          _ ≤ 2 := huinv_le2
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have hpow : (1 - u) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 - u))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1u.le]; norm_num
      have hsq_le : Real.sqrt (1 - u) ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hu.1])
      have hdiv_le : (Real.sqrt (1 - u ^ 2))⁻¹ ≤ (1 - u) ^ (-1 / 2 : ℝ) := by
        rw [hpow]
        exact inv_anti₀ (Real.sqrt_pos.mpr h1u) hsq_le
      calc u ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - u ^ 2)
          = u ^ (1 / (n : ℝ) - 1) * (Real.sqrt (1 - u ^ 2))⁻¹ := div_eq_mul_inv _ _
        _ ≤ 2 * (1 - u) ^ (-1 / 2 : ℝ) := mul_le_mul hu_le2 hdiv_le (by positivity) (by norm_num)
        _ = p2 u := hp2_eq.symm
        _ ≤ p1 u + p2 u := le_add_of_nonneg_left hp1_nn
  have hsub : Ioo (τ * s) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo hts0.le le_rfl
  have hdom_int : IntegrableOn (fun u : ℝ => τ ^ (1 - 1 / (n : ℝ)) * (p1 u + p2 u)) (Ioo (τ * s) 1) :=
    IntegrableOn.mono_set ((hp1_int.add hp2_int).const_mul _) hsub
  have hint_u : IntegrableOn (fun u : ℝ =>
      τ⁻¹ • (τ * (φ u) ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * (φ u) ^ 2))) (Ioo (τ * s) 1) := by
    refine hdom_int.mono' ?_ ?_
    · have hcont : ContinuousOn (fun u : ℝ =>
          τ⁻¹ • (τ * (φ u) ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * (φ u) ^ 2)))
          (Ioo (τ * s) 1) := by
        refine (continuousOn_const : ContinuousOn (fun _ : ℝ => τ⁻¹) (Ioo (τ * s) 1)).smul (ContinuousOn.div ?_ ?_ ?_)
        · refine continuousOn_const.mul ((ContinuousOn.rpow
            (continuousOn_const.mul continuousOn_id) continuousOn_const) fun u hu => Or.inl ?_)
          have hu_pos : 0 < u := lt_trans hts0 hu.1
          dsimp [φ]; positivity
        · exact ContinuousOn.sqrt (continuousOn_const.sub
            (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow 2)))
        · intro u hu
          have h1 : τ ^ 2 * (φ u) ^ 2 = u ^ 2 := by dsimp [φ]; field_simp [hτ.ne']
          rw [h1]
          have hu0 : 0 < u := lt_trans hts0 hu.1
          exact (Real.sqrt_pos.mpr (by nlinarith [hu.2])).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [hcomp_eq u hu]
      have hu_pos : 0 < u := lt_trans hts0 hu.1
      have hnn : 0 ≤ τ ^ (1 - 1 / (n : ℝ)) * (u ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - u ^ 2)) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (hdom_le u (hsub hu)) (Real.rpow_nonneg hτ.le _)
  have hint_ρ : IntegrableOn (fun ρ : ℝ => τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
      (Ioo s τ⁻¹) := by
    rw [← hφ_img]
    exact (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      hφ_deriv hφ_mono _).mpr hint_u
  refine ⟨hint_ρ, ?_⟩
  have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    hφ_deriv hφ_mono (fun ρ : ℝ => τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
  rw [hφ_img] at hcov
  rw [hcov]
  calc ∫ u in Ioo (τ * s) 1,
        τ⁻¹ • (τ * (φ u) ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * (φ u) ^ 2))
      ≤ ∫ u in Ioo (τ * s) 1, τ ^ (1 - 1 / (n : ℝ)) * (p1 u + p2 u) := by
        refine setIntegral_mono_on hint_u hdom_int measurableSet_Ioo fun u hu => ?_
        rw [hcomp_eq u hu]
        exact mul_le_mul_of_nonneg_left (hdom_le u (hsub hu)) (Real.rpow_nonneg hτ.le _)
    _ ≤ ∫ u in Ioo (0 : ℝ) 1, τ ^ (1 - 1 / (n : ℝ)) * (p1 u + p2 u) := by
        rw [integral_const_mul, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ.le _)
        exact setIntegral_mono_set (hp1_int.add hp2_int)
          (ae_of_all _ fun u => add_nonneg
            (by dsimp [p1]; exact indicator_nonneg (fun x hx => mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hx.1]) _)) _)
            (by dsimp [p2]; exact indicator_nonneg (fun x hx => mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hx.2]) _)) _))
          (Eventually.of_forall hsub)
    _ = τ ^ (1 - 1 / (n : ℝ)) * ((∫ u in Ioo (0 : ℝ) 1, p1 u) + ∫ u in Ioo (0 : ℝ) 1, p2 u) := by
        rw [integral_const_mul, integral_add hp1_int hp2_int]
    _ ≤ τ ^ (1 - 1 / (n : ℝ)) * (2 * (n : ℝ) + 3) :=
        mul_le_mul_of_nonneg_left (add_le_add hp1_val hp2_val) (Real.rpow_nonneg hτ.le _)
    _ = (2 * (n : ℝ) + 3) * τ ^ (1 - 1 / (n : ℝ)) := by ring

lemma curved_sub_straight_le_zero {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    IntegrableOn (fun ρ : ℝ => ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) ∧
      (∫ ρ in Ioo s τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) - ∫ r in Ioi 3, r ^ (-α) ≤ 0 := by
  intro s
  let φ : ℝ → ℝ := fun r => r / Real.sqrt (1 + τ ^ 2 * r ^ 2)
  let φ' : ℝ → ℝ := fun r => (1 + τ ^ 2 * r ^ 2) ^ (-3 / 2 : ℝ)
  have hφ_deriv : ∀ r ∈ Ioi (3 : ℝ), HasDerivWithinAt φ (φ' r) (Ioi 3) r := by
    intro r _
    have hu_pos : 0 < 1 + τ ^ 2 * r ^ 2 := by positivity
    have hu_d : HasDerivAt (fun x : ℝ => 1 + τ ^ 2 * x ^ 2) (2 * τ ^ 2 * r) r := by
      have h1 := ((hasDerivAt_id r).pow 2).const_mul (τ ^ 2)
      exact ((hasDerivAt_const r (1 : ℝ)).add h1).congr_deriv (by simp; ring)
    have hsq_d : HasDerivAt (fun x : ℝ => Real.sqrt (1 + τ ^ 2 * x ^ 2))
        ((2 * τ ^ 2 * r) / (2 * Real.sqrt (1 + τ ^ 2 * r ^ 2))) r :=
      hu_d.sqrt hu_pos.ne'
    have hq_d := (hasDerivAt_id r).div hsq_d (Real.sqrt_pos.mpr hu_pos).ne'
    refine (hq_d.hasDerivWithinAt).congr_deriv ?_
    have hsq2 : Real.sqrt (1 + τ ^ 2 * r ^ 2) ^ 2 = 1 + τ ^ 2 * r ^ 2 := Real.sq_sqrt hu_pos.le
    have hpow : (1 + τ ^ 2 * r ^ 2) ^ (-3 / 2 : ℝ) =
        ((1 + τ ^ 2 * r ^ 2) * Real.sqrt (1 + τ ^ 2 * r ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hu_pos.le (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0),
        ← Real.rpow_neg hu_pos.le]
      congr 1; norm_num
    dsimp [φ']
    rw [hpow]
    have hsq_ne : Real.sqrt (1 + τ ^ 2 * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    field_simp [hsq_ne, hu_pos.ne']
    rw [hsq2]; ring
  have hφ_mono : MonotoneOn φ (Ioi 3) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 3) ?_ ?_ ?_
    · refine ContinuousOn.div continuousOn_id (ContinuousOn.sqrt (by fun_prop)) fun r _ => ?_
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · intro r hr
      rw [interior_Ioi] at hr ⊢
      exact (hφ_deriv r hr).differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [((hφ_deriv r hr).hasDerivAt (Ioi_mem_nhds hr)).deriv]
      dsimp [φ']
      exact Real.rpow_nonneg (by positivity) _
  have hφ_img : φ '' Ioi (3 : ℝ) = Ioo s τ⁻¹ := by
    ext ρ
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hu_pos : 0 < 1 + τ ^ 2 * r ^ 2 := by positivity
      have hr_pos : 0 < r := by linarith
      refine ⟨?_, ?_⟩
      · have hsq1 : Real.sqrt (1 + τ ^ 2 * r ^ 2) * 3 < Real.sqrt (1 + 9 * τ ^ 2) * r := by
          have h1 : (Real.sqrt (1 + τ ^ 2 * r ^ 2) * 3) ^ 2 = 9 + 9 * τ ^ 2 * r ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hu_pos.le]; ring
          have h2 : (Real.sqrt (1 + 9 * τ ^ 2) * r) ^ 2 = r ^ 2 + 9 * τ ^ 2 * r ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + τ ^ 2 * r ^ 2)) (by norm_num : (0 : ℝ) ≤ 3),
            mul_nonneg (Real.sqrt_nonneg (1 + 9 * τ ^ 2)) hr_pos.le]
        dsimp [s]
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hu_pos)]
        linarith
      · rw [div_lt_iff₀ (Real.sqrt_pos.mpr hu_pos)]
        calc r = τ⁻¹ * (τ * r) := by field_simp [hτ.ne']
          _ < τ⁻¹ * Real.sqrt (1 + τ ^ 2 * r ^ 2) :=
              mul_lt_mul_of_pos_left (by rw [Real.lt_sqrt (by positivity)]; nlinarith) (inv_pos.mpr hτ)
    · rintro ⟨h1, h2⟩
      have hρ_pos : 0 < ρ := by
        have hsq : 0 < Real.sqrt (1 + 9 * τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hs_pos : 0 < s := by dsimp [s]; positivity
        linarith
      have hden_pos : 0 < 1 - τ ^ 2 * ρ ^ 2 := by
        have hτρ : τ * ρ < 1 := by
          calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left h2 hτ
            _ = 1 := mul_inv_cancel₀ hτ.ne'
        nlinarith [mul_pos hτ hρ_pos]
      let r : ℝ := ρ / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
      have hr_gt3 : 3 < r := by
        dsimp [r]
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr hden_pos)]
        have hs_eq : Real.sqrt (1 + 9 * τ ^ 2) * s = 3 := by
          dsimp [s]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + 9 * τ ^ 2)).ne']
        have hlt_sq : 9 * (1 - τ ^ 2 * ρ ^ 2) < ρ ^ 2 := by
          have hs2 : s ^ 2 = 9 / (1 + 9 * τ ^ 2) := by
            dsimp [s]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
          have hs_pos : 0 < s := by dsimp [s]; positivity
          have hρ2 : s ^ 2 < ρ ^ 2 := by nlinarith
          have h9 : 9 < (1 + 9 * τ ^ 2) * ρ ^ 2 := by
            rw [hs2, div_lt_iff₀ (by positivity), mul_comm] at hρ2; exact hρ2
          linarith
        have hsq : (3 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) ^ 2 < ρ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hden_pos.le]; linarith
        nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.sqrt_nonneg (1 - τ ^ 2 * ρ ^ 2)), hρ_pos]
      refine ⟨r, hr_gt3, ?_⟩
      have harg : 1 + τ ^ 2 * r ^ 2 = (1 - τ ^ 2 * ρ ^ 2)⁻¹ := by
        dsimp [r]
        rw [div_pow, Real.sq_sqrt hden_pos.le]
        field_simp [hden_pos.ne']
        ring
      have hsq_r : Real.sqrt (1 + τ ^ 2 * r ^ 2) = (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by
        rw [harg, Real.sqrt_inv]
      dsimp [r]
      rw [hsq_r, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hden_pos).ne']
  obtain ⟨hIoi_int, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3) hα1
  have hcomp_eq : ∀ r ∈ Ioi (3 : ℝ),
      φ' r • ((φ r) ^ (-α) / Real.sqrt (1 - τ ^ 2 * (φ r) ^ 2)) =
        r ^ (-α) * (1 + τ ^ 2 * r ^ 2) ^ (α / 2 - 1) := by
    intro r hr
    have hu_pos : 0 < 1 + τ ^ 2 * r ^ 2 := by positivity
    have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
    have h1m : 1 - τ ^ 2 * (φ r) ^ 2 = (1 + τ ^ 2 * r ^ 2)⁻¹ := by
      dsimp [φ]
      rw [div_pow, Real.sq_sqrt hu_pos.le]
      field_simp [hu_pos.ne']
      ring
    have hsq_m : Real.sqrt (1 - τ ^ 2 * (φ r) ^ 2) = (Real.sqrt (1 + τ ^ 2 * r ^ 2))⁻¹ := by
      rw [h1m, Real.sqrt_inv]
    have hpow_φ : (φ r) ^ (-α) = r ^ (-α) * (1 + τ ^ 2 * r ^ 2) ^ (α / 2) := by
      dsimp [φ]
      rw [Real.div_rpow hr_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
      congr 2; ring
    have hpow_m : φ' r / Real.sqrt (1 - τ ^ 2 * (φ r) ^ 2) = (1 + τ ^ 2 * r ^ 2) ^ (-1 : ℝ) := by
      dsimp [φ']
      rw [hsq_m, div_inv_eq_mul, Real.sqrt_eq_rpow, ← Real.rpow_add hu_pos]
      congr 1; norm_num
    dsimp [smul_eq_mul]
    rw [mul_div_assoc', mul_comm (φ' r) _, ← mul_div_assoc', hpow_m, hpow_φ, mul_assoc,
      ← Real.rpow_add hu_pos]
    congr 2
  have hdom_le : ∀ r ∈ Ioi (3 : ℝ), r ^ (-α) * (1 + τ ^ 2 * r ^ 2) ^ (α / 2 - 1) ≤ r ^ (-α) := by
    intro r hr
    have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
    have hge1 : 1 ≤ 1 + τ ^ 2 * r ^ 2 := by nlinarith [sq_nonneg τ, sq_nonneg r]
    have hexp_le : α / 2 - 1 ≤ 0 := by linarith
    have hp_le1 : (1 + τ ^ 2 * r ^ 2) ^ (α / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 hexp_le
    have hr_nn : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr_pos.le _
    calc r ^ (-α) * (1 + τ ^ 2 * r ^ 2) ^ (α / 2 - 1)
        ≤ r ^ (-α) * 1 := mul_le_mul_of_nonneg_left hp_le1 hr_nn
      _ = r ^ (-α) := mul_one _
  have hint_r : IntegrableOn (fun r : ℝ => φ' r • ((φ r) ^ (-α) / Real.sqrt (1 - τ ^ 2 * (φ r) ^ 2)))
      (Ioi 3) := by
    refine hIoi_int.mono' ?_ ?_
    · have hcont : ContinuousOn (fun r : ℝ => r ^ (-α) * (1 + τ ^ 2 * r ^ 2) ^ (α / 2 - 1)) (Ioi 3) :=
        (ContinuousOn.rpow continuousOn_id continuousOn_const
          fun r hr => Or.inl (by linarith [mem_Ioi.mp hr] : (0 : ℝ) < r).ne').mul
          (ContinuousOn.rpow
            (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
            continuousOn_const fun r _ => Or.inl (by positivity))
      exact (hcont.aestronglyMeasurable measurableSet_Ioi).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => (hcomp_eq r hr).symm))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [hcomp_eq r hr]
      have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
      have hnn : 0 ≤ r ^ (-α) * (1 + τ ^ 2 * r ^ 2) ^ (α / 2 - 1) := by positivity
      rw [Real.norm_of_nonneg hnn]
      exact hdom_le r hr
  have hint_ρ : IntegrableOn (fun ρ : ℝ => ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
    rw [← hφ_img]
    exact (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
      hφ_deriv hφ_mono _).mpr hint_r
  refine ⟨hint_ρ, ?_⟩
  have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    hφ_deriv hφ_mono (fun ρ : ℝ => ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
  rw [hφ_img] at hcov
  rw [hcov]
  have hle : ∫ r in Ioi (3 : ℝ), φ' r • ((φ r) ^ (-α) / Real.sqrt (1 - τ ^ 2 * (φ r) ^ 2)) ≤
      ∫ r in Ioi (3 : ℝ), r ^ (-α) := by
    refine setIntegral_mono_on hint_r hIoi_int measurableSet_Ioi fun r hr => ?_
    rw [hcomp_eq r hr]
    exact hdom_le r hr
  linarith

lemma setIntegral_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a c)) :
    ∫ x in Ioo a c, f x = (∫ x in Ioo a b, f x) + ∫ x in Ioo b c, f x := by
  have hdisj : Disjoint (Ioo a b) (Ioo b c) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hdiff : (Ioo a c \ {b} : Set ℝ) = Ioo a b ∪ Ioo b c := by
    ext x
    simp only [mem_diff, mem_Ioo, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, h2.trans_le hbc⟩, h2.ne⟩
      · exact ⟨⟨hab.trans_lt h1, h2⟩, h1.ne'⟩
  have hae : (Ioo a c : Set ℝ) =ᵐ[volume] (Ioo a b ∪ Ioo b c : Set ℝ) := by
    rw [← hdiff]
    exact (diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right volume_singleton)).symm
  rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioo
    (hf.mono_set (Ioo_subset_Ioo_right hbc)) (hf.mono_set (Ioo_subset_Ioo_left hab))]

lemma setIntegral_Ioi_split {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi a)) :
    ∫ x in Ioi a, f x = (∫ x in Ioo a b, f x) + ∫ x in Ioi b, f x := by
  have hdisj : Disjoint (Ioo a b) (Ioi b) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, mem_Ioi.mp h2]
  have hdiff : (Ioi a \ {b} : Set ℝ) = Ioo a b ∪ Ioi b := by
    ext x
    simp only [mem_diff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
    constructor
    · rintro ⟨hx, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h1, h2.ne⟩
      · exact ⟨by linarith, h.ne'⟩
  have hae : (Ioi a : Set ℝ) =ᵐ[volume] (Ioo a b ∪ Ioi b : Set ℝ) := by
    rw [← hdiff]
    exact (diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right volume_singleton)).symm
  rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set (fun x hx => hx.1)) (hf.mono_set (Ioi_subset_Ioi hab))]

lemma integrableOn_curved_rpow {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000) {α : ℝ} (hα : 0 ≤ α) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    IntegrableOn (fun ρ : ℝ => ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
  intro s
  obtain ⟨hs2, hs3, h3_lt, hhalf_lt, _⟩ := s_bounds hτ hτ1
  obtain ⟨hinv_int, _⟩ := integrableOn_Ioo_inv_sqrt (s := s) hτ (by linarith [hs2]) (by linarith [hs3, h3_lt, hhalf_lt])
  have hcont : ContinuousOn (fun ρ : ℝ => ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
    refine ContinuousOn.div
      (ContinuousOn.rpow continuousOn_id continuousOn_const fun ρ hρ => Or.inl (by linarith [hs2, hρ.1] : 0 < ρ).ne')
      (ContinuousOn.sqrt (by fun_prop)) fun ρ hρ => ?_
    have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
    have hτρ : τ * ρ < 1 := by
      calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
        _ = 1 := mul_inv_cancel₀ hτ.ne'
    exact (Real.sqrt_pos.mpr (by nlinarith [mul_pos hτ hρ0])).ne'
  refine hinv_int.mono' (ContinuousOn.aestronglyMeasurable (μ := volume) hcont measurableSet_Ioo) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hρ1 : 1 ≤ ρ := by linarith [hs2, hρ.1]
    have hpow : ρ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
    have hsq_nn : 0 ≤ (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by positivity
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hs2, hρ.1]) _) (Real.sqrt_nonneg _)),
      div_eq_mul_inv]
    calc ρ ^ (-α) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹
        ≤ 1 * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := mul_le_mul_of_nonneg_right hpow hsq_nn
      _ = (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := one_mul _

set_option maxHeartbeats 800000 in
lemma curved_sub_straight_decay {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000) {α : ℝ} (hα2 : 2 ≤ α) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    |((∫ ρ in Ioo s τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) - ∫ r in Ioi 3, r ^ (-α))| ≤
      12 * (if α ≤ 17 / 6 then 1 else (2 : ℝ) ^ (2 - α)) * τ := by
  intro s
  obtain ⟨hs2, hs3, h3_lt, hhalf_lt, hdiff_s⟩ := s_bounds hτ hτ1
  have hint_c := integrableOn_curved_rpow hτ hτ1 (by linarith : 0 ≤ α)
  obtain ⟨hint_s, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3) (by linarith : 1 < α)
  have hcs_1 : ∫ ρ in Ioo s τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
      (∫ ρ in Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
      (∫ ρ in Ioo 3 (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
      (∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
    rw [setIntegral_Ioo_split hs3.le (by linarith) hint_c,
      setIntegral_Ioo_split h3_lt.le hhalf_lt.le (hint_c.mono_set (Ioo_subset_Ioo_left hs3.le))]
    ring
  have hst_1 : ∫ r in Ioi (3 : ℝ), r ^ (-α) =
      (∫ r in Ioo 3 (2 * τ)⁻¹, r ^ (-α)) +
      (∫ r in Ioo (2 * τ)⁻¹ τ⁻¹, r ^ (-α)) +
      (∫ r in Ioi τ⁻¹, r ^ (-α)) := by
    rw [setIntegral_Ioi_split h3_lt.le hint_s,
      setIntegral_Ioi_split hhalf_lt.le (hint_s.mono_set (Ioi_subset_Ioi h3_lt.le))]
    ring
  let w : ℝ := if α ≤ 17 / 6 then 1 else (2 : ℝ) ^ (2 - α)
  have hw_pos : 0 < w := by dsimp [w]; split_ifs <;> positivity
  have hsub_s3 : |∫ ρ in Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)| ≤ w * τ := by
    have hint_s3 := hint_c.mono_set (Ioo_subset_Ioo_right (by linarith : (3 : ℝ) ≤ τ⁻¹))
    have hbd : ∀ ρ ∈ Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 2 * (2 : ℝ) ^ (-α) := by
      intro ρ hρ
      have hρ2 : 2 ≤ ρ := by linarith [hs2, hρ.1]
      have hp : ρ ^ (-α) ≤ (2 : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hρ2 (by linarith)
      have hsq : 1 / 2 ≤ Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        have hτρ : τ * ρ ≤ 3 / 1000 := by nlinarith [hs2, hρ.1, hρ.2, hτ, hτ1]
        have hτρ2 : τ ^ 2 * ρ ^ 2 ≤ (3 / 1000 : ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hτρ 2
        exact Real.le_sqrt_of_sq_le (by linarith)
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := lt_of_lt_of_le (by norm_num) hsq
      rw [div_le_iff₀ hsq_pos]
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (-α)]
    have hnn : 0 ≤ ∫ ρ in Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) :=
      setIntegral_nonneg measurableSet_Ioo fun ρ hρ =>
        div_nonneg (Real.rpow_nonneg (by linarith [hs2, hρ.1]) _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hnn]
    have hint_c3 : IntegrableOn (fun _ : ℝ => 2 * (2 : ℝ) ^ (-α)) (Ioo s 3) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hmono := setIntegral_mono_on hint_s3 hint_c3 measurableSet_Ioo hbd
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hs3.le] at hmono
    have h2_le : (2 : ℝ) ^ (-α) ≤ (1 / 4 : ℝ) * w := by
      dsimp [w]
      split_ifs with hle
      · calc (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 4 := by norm_num
          _ = 1 / 4 * 1 := by ring
      · have heq : (2 : ℝ) ^ (-α) = (1 / 4 : ℝ) * (2 : ℝ) ^ (2 - α) := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
          congr 1; ring
        rw [heq]
    calc ∫ ρ in Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
        ≤ (3 - s) * (2 * (2 : ℝ) ^ (-α)) := hmono
      _ ≤ (14 * τ ^ 2) * (2 * ((1 / 4 : ℝ) * w)) := by gcongr <;> exact hdiff_s
      _ = 7 * τ * (w * τ) := by ring
      _ ≤ 1 * (w * τ) := by gcongr; nlinarith
      _ = w * τ := one_mul _
  have hint_mid_s : IntegrableOn (fun r : ℝ => r ^ (-α)) (Ioo 3 (2 * τ)⁻¹) :=
    hint_s.mono_set (fun _ h => h.1)
  have hint_mid_c : IntegrableOn (fun ρ : ℝ => ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo 3 (2 * τ)⁻¹) :=
    hint_c.mono_set (Ioo_subset_Ioo hs3.le hhalf_lt.le)
  have hsub_mid : |(∫ ρ in Ioo 3 (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
      ∫ r in Ioo 3 (2 * τ)⁻¹, r ^ (-α)| ≤ 2 * w * τ := by
    rw [← integral_sub hint_mid_c hint_mid_s]
    have hpt : ∀ ρ ∈ Ioo 3 (2 * τ)⁻¹,
        |ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α)| ≤
          2 * τ ^ 2 * ρ ^ (2 - α) := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := by linarith [hρ.1]
      have hτρ : τ * ρ < 1 / 2 := by
        calc τ * ρ < τ * (2 * τ)⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
          _ = 1 / 2 := by field_simp [hτ.ne']
      have h1u : 1 / 2 ≤ Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        exact Real.le_sqrt_of_sq_le (by nlinarith [hτρ, mul_pos hτ hρ_pos])
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := lt_of_lt_of_le (by norm_num) h1u
      have hsq_le1 : Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [sq_nonneg τ, sq_nonneg ρ]
      have hfact : ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α) =
          ρ ^ (-α) * ((1 - Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
        field_simp [hsq_pos.ne']
      have hnn_diff : 0 ≤ ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α) := by
        rw [hfact]
        exact mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (div_nonneg (by linarith) hsq_pos.le)
      rw [abs_of_nonneg hnn_diff, hfact]
      have hnum : 1 - Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ τ ^ 2 * ρ ^ 2 := by
        have hsq2 : Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ^ 2 = 1 - τ ^ 2 * ρ ^ 2 :=
          Real.sq_sqrt (by nlinarith [mul_pos hτ hρ_pos])
        have hge : 1 ≤ 1 + Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by linarith [hsq_pos]
        nlinarith
      have hpow2 : ρ ^ (-α) * ρ ^ 2 = ρ ^ (2 - α) := by
        rw [← Real.rpow_two ρ, ← Real.rpow_add hρ_pos]; congr 1; ring
      calc ρ ^ (-α) * ((1 - Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
          ≤ ρ ^ (-α) * ((τ ^ 2 * ρ ^ 2) / (1 / 2)) := by
            gcongr <;> exact Real.rpow_nonneg hρ_pos.le _
        _ = 2 * τ ^ 2 * (ρ ^ (-α) * ρ ^ 2) := by ring
        _ = 2 * τ ^ 2 * ρ ^ (2 - α) := by rw [hpow2]
    have hnn_int : 0 ≤ ∫ ρ in Ioo 3 (2 * τ)⁻¹,
        (ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α)) :=
      setIntegral_nonneg measurableSet_Ioo fun ρ hρ => by
        have h1u : 1 - τ ^ 2 * ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg τ, sq_nonneg ρ]
        have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) :=
          Real.sqrt_pos.mpr (by
            have hτρ : τ * ρ < 1 / 2 := by
              calc τ * ρ < τ * (2 * τ)⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
                _ = 1 / 2 := by field_simp [hτ.ne']
            nlinarith [hτρ, mul_pos hτ (by linarith [hρ.1])])
        have hsq_le1 : Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr h1u
        have hrpow_nn : 0 ≤ ρ ^ (-α) := Real.rpow_nonneg (by linarith [hρ.1]) _
        rw [sub_nonneg, le_div_iff₀ hsq_pos]
        nlinarith
    rw [abs_of_nonneg hnn_int]
    by_cases hle : α ≤ 17 / 6
    · have hw1 : w = 1 := if_pos hle
      rw [hw1, mul_one]
      have hdom : ∀ ρ ∈ Ioo 3 (2 * τ)⁻¹,
          ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α) ≤ 2 * τ ^ 2 := by
        intro ρ hρ
        have habs := hpt ρ hρ
        have hρ1 : 1 ≤ ρ := by linarith [hρ.1]
        have hp1 : ρ ^ (2 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
        linarith [le_abs_self (ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α)),
          show 2 * τ ^ 2 * ρ ^ (2 - α) ≤ 2 * τ ^ 2 * 1 from by gcongr]
      have hmono := setIntegral_mono_on (hint_mid_c.sub hint_mid_s)
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioo hdom
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le h3_lt.le] at hmono
      calc ∫ ρ in Ioo 3 (2 * τ)⁻¹, (ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α))
          ≤ ((2 * τ)⁻¹ - 3) * (2 * τ ^ 2) := hmono
        _ ≤ (2 * τ)⁻¹ * (2 * τ ^ 2) := by
            gcongr; linarith
        _ = τ := by field_simp [hτ.ne']
        _ ≤ 2 * τ := by linarith
    · push Not at hle
      have hwn : w = (2 : ℝ) ^ (2 - α) := if_neg (not_le.mpr hle)
      rw [hwn]
      have hsplit_exp : ∀ ρ : ℝ, 0 < ρ →
          ρ ^ (2 - α) = ρ ^ (-(α - 17 / 6)) * ρ ^ (-5 / 6 : ℝ) := by
        intro ρ hρ_pos
        rw [← Real.rpow_add hρ_pos]
        congr 1; ring
      have hbd_pow : ∀ ρ ∈ Ioo 3 (2 * τ)⁻¹,
          ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α) ≤
            (2 * (2 : ℝ) ^ (2 - α)) * (2 * τ ^ 2 * ρ ^ (-5 / 6 : ℝ)) := by
        intro ρ hρ
        have hρ2 : 2 ≤ ρ := by linarith [hs2, hρ.1]
        have hρ_pos : 0 < ρ := by linarith
        have h1 : ρ ^ (-(α - 17 / 6)) ≤ (2 : ℝ) ^ (-(α - 17 / 6)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hρ2 (by linarith)
        have h2' : (2 : ℝ) ^ (-(α - 17 / 6)) ≤ 2 * (2 : ℝ) ^ (2 - α) := by
          have heq : (2 : ℝ) ^ (-(α - 17 / 6)) = (2 : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (2 - α) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          rw [heq]
          have hp : (2 : ℝ) ^ (5 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at hp
          gcongr
        have habs := hpt ρ hρ
        have hle1 : ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α) ≤ 2 * τ ^ 2 * ρ ^ (2 - α) :=
          (le_abs_self _).trans habs
        rw [hsplit_exp ρ hρ_pos] at hle1
        have hle2 : 2 * τ ^ 2 * (ρ ^ (-(α - 17 / 6)) * ρ ^ (-5 / 6 : ℝ)) ≤
            2 * τ ^ 2 * ((2 * (2 : ℝ) ^ (2 - α)) * ρ ^ (-5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1.trans h2') (by positivity)) (by positivity)
        linarith
      have hint_56 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (-5 / 6 : ℝ)) volume 0 (2 * τ)⁻¹ :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hint_56_ioo : IntegrableOn (fun ρ : ℝ => (2 * (2 : ℝ) ^ (2 - α)) * (2 * τ ^ 2 * ρ ^ (-5 / 6 : ℝ)))
          (Ioo 3 (2 * τ)⁻¹) := by
        have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : (0 : ℝ) ≤ (2 * τ)⁻¹)).mp hint_56
        exact MeasureTheory.IntegrableOn.mono_set ((hi.const_mul (2 * τ ^ 2)).const_mul _) (Ioo_subset_Ioo_left (by norm_num))
      have hmono := setIntegral_mono_on (hint_mid_c.sub hint_mid_s) hint_56_ioo measurableSet_Ioo hbd_pow
      have hval56 : ∫ ρ in Ioo 3 (2 * τ)⁻¹, ρ ^ (-5 / 6 : ℝ) ≤ 6 * ((2 * τ)⁻¹) ^ (1 / 6 : ℝ) := by
        have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : (0 : ℝ) ≤ (2 * τ)⁻¹)).mp hint_56
        have hsub_le : ∫ ρ in Ioo (3 : ℝ) (2 * τ)⁻¹, ρ ^ (-5 / 6 : ℝ) ≤
            ∫ ρ in Ioo (0 : ℝ) (2 * τ)⁻¹, ρ ^ (-5 / 6 : ℝ) :=
          setIntegral_mono_set hi
            ((ae_restrict_mem measurableSet_Ioo).mono fun ρ (hρ : ρ ∈ Ioo (0 : ℝ) (2 * τ)⁻¹) =>
              Real.rpow_nonneg hρ.1.le _)
            (HasSubset.Subset.eventuallyLE (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 3)))
        have heval : ∫ ρ in Ioo (0 : ℝ) (2 * τ)⁻¹, ρ ^ (-5 / 6 : ℝ) = 6 * ((2 * τ)⁻¹) ^ (1 / 6 : ℝ) := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (2 * τ)⁻¹),
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -5 / 6))]
          have hz : (0 : ℝ) ^ (-5 / 6 + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
          rw [hz, sub_zero, show (-5 / 6 + 1 : ℝ) = 1 / 6 by norm_num]; ring
        exact hsub_le.trans_eq heval
      rw [integral_const_mul, integral_const_mul] at hmono
      have h16 : 12 * τ * ((2 * τ)⁻¹) ^ (1 / 6 : ℝ) ≤ 1 := by
        have hlt_sq : ((2 * τ)⁻¹) ^ (1 / 6 : ℝ) ≤ ((2 * τ)⁻¹) ^ (1 / 2 : ℝ) := by
          have hge1 : 1 ≤ (2 * τ)⁻¹ := by
            rw [one_le_inv₀ (by positivity)]; linarith
          exact Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        have hle_sqrt : τ * ((2 * τ)⁻¹) ^ (1 / 2 : ℝ) ≤ Real.sqrt τ := by
          rw [Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow,
            Real.sqrt_mul (by norm_num), mul_inv]
          have hτ_eq : τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.le).symm
          calc τ * ((Real.sqrt 2)⁻¹ * (Real.sqrt τ)⁻¹)
              = (Real.sqrt τ * Real.sqrt τ) * ((Real.sqrt 2)⁻¹ * (Real.sqrt τ)⁻¹) := by
                nth_rw 1 [hτ_eq]
            _ = (Real.sqrt 2)⁻¹ * Real.sqrt τ := by
                field_simp [(Real.sqrt_pos.mpr hτ).ne']
            _ ≤ 1 * Real.sqrt τ := by
                gcongr
                exact inv_le_one_of_one_le₀ ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
            _ = Real.sqrt τ := one_mul _
        have hsqrt_τ : 12 * Real.sqrt τ ≤ 1 := by
          have hsq : Real.sqrt τ ≤ 1 / 12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hτ1]⟩
          linarith
        calc 12 * τ * ((2 * τ)⁻¹) ^ (1 / 6 : ℝ)
            ≤ 12 * (τ * ((2 * τ)⁻¹) ^ (1 / 2 : ℝ)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt_sq hτ.le) (by norm_num)
          _ ≤ 12 * Real.sqrt τ := by linarith [hle_sqrt]
          _ ≤ 1 := hsqrt_τ
      calc ∫ ρ in Ioo 3 (2 * τ)⁻¹, (ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) - ρ ^ (-α))
          ≤ (2 * (2 : ℝ) ^ (2 - α)) * (2 * τ ^ 2 * (6 * ((2 * τ)⁻¹) ^ (1 / 6 : ℝ))) := by
            refine hmono.trans ?_; gcongr
        _ = (2 * (2 : ℝ) ^ (2 - α)) * τ * (12 * τ * ((2 * τ)⁻¹) ^ (1 / 6 : ℝ)) := by ring
        _ ≤ (2 * (2 : ℝ) ^ (2 - α)) * τ * 1 := by gcongr
        _ = 2 * (2 : ℝ) ^ (2 - α) * τ := by ring
  have hsub_tail : |(∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
      ∫ r in Ioo (2 * τ)⁻¹ τ⁻¹, r ^ (-α)| ≤ 8 * w * τ := by
    have hint_t1 := hint_c.mono_set (Ioo_subset_Ioo (by linarith [hs3, h3_lt] : s ≤ (2 * τ)⁻¹) le_rfl)
    have hint_t2 := hint_s.mono_set (fun _ (hx : _ ∈ Ioo (2 * τ)⁻¹ τ⁻¹) => lt_trans h3_lt hx.1)
    have hnn_int : 0 ≤ (∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
        ∫ r in Ioo (2 * τ)⁻¹ τ⁻¹, r ^ (-α) := by
      rw [← integral_sub hint_t1 hint_t2]
      refine setIntegral_nonneg measurableSet_Ioo fun ρ hρ => ?_
      have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
      have hτρ : τ * ρ < 1 := by
        calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
          _ = 1 := mul_inv_cancel₀ hτ.ne'
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [mul_pos hτ hρ0])
      have hsq_le1 : Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg τ, sq_nonneg ρ])
      rw [sub_nonneg, le_div_iff₀ hsq_pos]
      nlinarith [Real.rpow_nonneg hρ0.le (-α)]
    have hle_pos : ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 8 * w * τ := by
      have h2τ_le : (2 * τ) ^ α ≤ 4 * w * τ ^ 2 := by
        dsimp [w]
        have h2τ1 : 2 * τ ≤ 1 / 2 := by linarith
        split_ifs with hle
        · calc (2 * τ) ^ α ≤ (2 * τ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hα2
            _ = 4 * τ ^ 2 := by norm_num; ring
            _ = 4 * 1 * τ ^ 2 := by ring
        · have heq : (2 * τ) ^ α = (2 * τ) ^ (2 : ℝ) * (2 * τ) ^ (α - 2) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          rw [heq]
          have hpow_le : (2 * τ) ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (α - 2) :=
            Real.rpow_le_rpow (by positivity) h2τ1 (by linarith)
          have hhalf_eq : (1 / 2 : ℝ) ^ (α - 2) = (2 : ℝ) ^ (2 - α) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
          rw [hhalf_eq] at hpow_le
          have h2sq : (2 * τ) ^ (2 : ℝ) = 4 * τ ^ 2 := by norm_num; ring
          rw [h2sq]
          calc (4 * τ ^ 2) * (2 * τ) ^ (α - 2) ≤ (4 * τ ^ 2) * (2 : ℝ) ^ (2 - α) := by gcongr
            _ = 4 * (2 : ℝ) ^ (2 - α) * τ ^ 2 := by ring
      obtain ⟨hinv_int, hinv_le⟩ := integrableOn_Ioo_inv_sqrt (s := (2 * τ)⁻¹) hτ (by positivity) hhalf_lt
      have hinv_sub : IntegrableOn (fun ρ : ℝ => (4 * w * τ ^ 2) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹)
          (Ioo (2 * τ)⁻¹ τ⁻¹) :=
        hinv_int.const_mul _
      have hbd : ∀ ρ ∈ Ioo (2 * τ)⁻¹ τ⁻¹,
          ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
            (4 * w * τ ^ 2) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by
        intro ρ hρ
        have hρ_ge : (2 * τ)⁻¹ ≤ ρ := hρ.1.le
        have hpow : ρ ^ (-α) ≤ (2 * τ) ^ α := by
          calc ρ ^ (-α) ≤ ((2 * τ)⁻¹) ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hρ_ge (by linarith)
            _ = (2 * τ) ^ α := by
                rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hpow.trans h2τ_le) (by positivity)
      have hmono1 := setIntegral_mono_on hint_t1 hinv_sub measurableSet_Ioo hbd
      rw [integral_const_mul] at hmono1
      have hmono2 : ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ ≤ 2 * τ⁻¹ := by
        exact hinv_le
      calc ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
          ≤ (4 * w * τ ^ 2) * ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := hmono1
        _ ≤ (4 * w * τ ^ 2) * (2 * τ⁻¹) := by gcongr
        _ = 8 * w * τ := by field_simp [hτ.ne']; ring
    have hnn_s2 : 0 ≤ ∫ r in Ioo (2 * τ)⁻¹ τ⁻¹, r ^ (-α) :=
      setIntegral_nonneg measurableSet_Ioo fun r hr => Real.rpow_nonneg (by linarith [hr.1]) _
    rw [abs_of_nonneg hnn_int]
    linarith
  have hsub_ioi : |∫ r in Ioi τ⁻¹, r ^ (-α)| ≤ w * τ := by
    obtain ⟨_, hval⟩ := integrableOn_Ioi_rpow_neg (inv_pos.mpr hτ) (by linarith : 1 < α)
    rw [hval]
    have hnn : 0 ≤ (τ⁻¹) ^ (1 - α) / (α - 1) := div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
    rw [abs_of_nonneg hnn]
    have heq : (τ⁻¹) ^ (1 - α) = τ ^ (α - 1) := by
      rw [Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le, neg_sub]
    rw [heq]
    have hτ_pow : τ ^ (α - 1) ≤ w * τ := by
      dsimp [w]
      split_ifs with hle
      · calc τ ^ (α - 1) ≤ τ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ (by linarith : τ ≤ 1) (by linarith : 1 ≤ α - 1)
          _ = 1 * τ := by rw [Real.rpow_one, one_mul]
      · have heq2 : τ ^ (α - 1) = τ * τ ^ (α - 2) := by
          conv_lhs => rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hτ, Real.rpow_one]
        rw [heq2]
        have hτ12 : τ ^ (α - 2) ≤ (2 : ℝ) ^ (2 - α) := by
          have hle12 : τ ≤ 1 / 2 := by linarith
          calc τ ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (α - 2) := Real.rpow_le_rpow hτ.le hle12 (by linarith : 0 ≤ α - 2)
            _ = (2 : ℝ) ^ (2 - α) := by
                rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
        nlinarith [hτ]
    have hden1 : 1 ≤ α - 1 := by linarith
    calc τ ^ (α - 1) / (α - 1) ≤ τ ^ (α - 1) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden1
      _ = τ ^ (α - 1) := div_one _
      _ ≤ w * τ := hτ_pow
  rw [hcs_1, hst_1]
  have hrearr : ((∫ ρ in Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
        (∫ ρ in Ioo 3 (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
        (∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) -
      ((∫ r in Ioo 3 (2 * τ)⁻¹, r ^ (-α)) + (∫ r in Ioo (2 * τ)⁻¹ τ⁻¹, r ^ (-α)) +
        ∫ r in Ioi τ⁻¹, r ^ (-α)) =
      (∫ ρ in Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
      ((∫ ρ in Ioo 3 (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
        ∫ r in Ioo 3 (2 * τ)⁻¹, r ^ (-α)) +
      ((∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
        ∫ r in Ioo (2 * τ)⁻¹ τ⁻¹, r ^ (-α)) -
      ∫ r in Ioi τ⁻¹, r ^ (-α) := by ring
  rw [hrearr]
  calc |((∫ ρ in Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
          ((∫ ρ in Ioo 3 (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
            ∫ r in Ioo 3 (2 * τ)⁻¹, r ^ (-α)) +
          ((∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
            ∫ r in Ioo (2 * τ)⁻¹ τ⁻¹, r ^ (-α))) - ∫ r in Ioi τ⁻¹, r ^ (-α)|
      ≤ |∫ ρ in Ioo s 3, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)| +
        |(∫ ρ in Ioo 3 (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
          ∫ r in Ioo 3 (2 * τ)⁻¹, r ^ (-α)| +
        |(∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
          ∫ r in Ioo (2 * τ)⁻¹ τ⁻¹, r ^ (-α)| +
        |∫ r in Ioi τ⁻¹, r ^ (-α)| := by
        refine (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ w * τ + 2 * w * τ + 8 * w * τ + w * τ := by gcongr
    _ = 12 * w * τ := by ring

lemma curved_pow_n_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000) {n : ℕ} (hn : 6 ≤ n)
    {α : ℝ} (hα : 1 + 3 / (n : ℝ) ≤ α) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    ∫ ρ in Ioo s τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      ((2 : ℝ) * (n : ℝ) / 3 + 4) * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by
  intro s
  obtain ⟨hs2, hs3, h3_lt, hhalf_lt, _⟩ := s_bounds hτ hτ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hα_nn : 0 ≤ α := by
    have h1 : (0 : ℝ) ≤ 1 + 3 / (n : ℝ) := by positivity
    linarith
  have hint_c := integrableOn_curved_rpow hτ hτ1 hα_nn
  rw [setIntegral_Ioo_split (by linarith [hs3, h3_lt]) hhalf_lt.le hint_c]
  have hint_1 : IntegrableOn (fun ρ : ℝ => ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s (2 * τ)⁻¹) :=
    hint_c.mono_set (Ioo_subset_Ioo_right hhalf_lt.le)
  have hint_2 : IntegrableOn (fun ρ : ℝ => ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo (2 * τ)⁻¹ τ⁻¹) :=
    hint_c.mono_set (Ioo_subset_Ioo (by linarith [hs3, h3_lt] : s ≤ (2 * τ)⁻¹) le_rfl)
  have hs_pos : 0 < s := by linarith [hs2]
  have hα_gt1 : 1 < α := by
    have h1 : (0 : ℝ) < 3 / (n : ℝ) := by positivity
    linarith
  obtain ⟨hioi_int, hioi_val⟩ := integrableOn_Ioi_rpow_neg hs_pos hα_gt1
  have hp1 : ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      (2 * (n : ℝ) / 3) * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by
    have hbd1 : ∀ ρ ∈ Ioo s (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 2 * ρ ^ (-α) := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := by linarith [hρ.1]
      have hτρ : τ * ρ < 1 / 2 := by
        calc τ * ρ < τ * (2 * τ)⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
          _ = 1 / 2 := by field_simp [hτ.ne']
      have hsq : 1 / 2 ≤ Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        exact Real.le_sqrt_of_sq_le (by nlinarith [hτρ, mul_pos hτ hρ_pos])
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := lt_of_lt_of_le (by norm_num) hsq
      rw [div_le_iff₀ hsq_pos]
      nlinarith [Real.rpow_nonneg hρ_pos.le (-α)]
    have hmono1 := setIntegral_mono_on hint_1 ((hioi_int.mono_set fun x hx => hx.1).const_mul 2)
      measurableSet_Ioo hbd1
    rw [integral_const_mul] at hmono1
    have hsub1 := setIntegral_mono_set hioi_int ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => Real.rpow_nonneg (lt_trans hs_pos hr).le _)
      (Eventually.of_forall (fun x hx => hx.1 : Ioo s (2 * τ)⁻¹ ⊆ Ioi s))
    rw [hioi_val] at hsub1
    have hs_pow : s ^ (1 - α) ≤ (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by
      have h3n : (0 : ℝ) ≤ 3 / (n : ℝ) := by positivity
      calc s ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hs2 (by linarith)
        _ ≤ (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h3n])
    have hden : 3 / (n : ℝ) ≤ α - 1 := by linarith
    calc ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
        ≤ 2 * (s ^ (1 - α) / (α - 1)) := hmono1.trans (mul_le_mul_of_nonneg_left hsub1 (by norm_num))
      _ ≤ 2 * ((2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) / (3 / (n : ℝ))) := by gcongr
      _ = (2 * (n : ℝ) / 3) * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by
          field_simp [hn_pos.ne']
  have hp2 : ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      4 * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by
    obtain ⟨hinv_int, hinv_le⟩ := integrableOn_Ioo_inv_sqrt (s := (2 * τ)⁻¹) hτ (by positivity) hhalf_lt
    have h2τ_le : (2 * τ) ^ α ≤ 2 * τ * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by
      have heq : (2 * τ) ^ α = (2 * τ) ^ (1 + 3 / (n : ℝ)) * (2 * τ) ^ (α - (1 + 3 / (n : ℝ))) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      rw [heq]
      have h1 : (2 * τ) ^ (1 + 3 / (n : ℝ)) ≤ 2 * τ := by
        calc (2 * τ) ^ (1 + 3 / (n : ℝ)) ≤ (2 * τ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith [hτ1] : 2 * τ ≤ 1) (by have hpos : (0 : ℝ) ≤ 3 / (n : ℝ) := by { positivity }; linarith)
          _ = 2 * τ := Real.rpow_one _
      have h2 : (2 * τ) ^ (α - (1 + 3 / (n : ℝ))) ≤ (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by
        calc (2 * τ) ^ (α - (1 + 3 / (n : ℝ))) ≤ (1 / 2 : ℝ) ^ (α - (1 + 3 / (n : ℝ))) :=
              Real.rpow_le_rpow (by positivity) (by linarith [hτ1] : 2 * τ ≤ 1 / 2) (by linarith)
          _ = (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hbd2 : ∀ ρ ∈ Ioo (2 * τ)⁻¹ τ⁻¹,
        ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
          (2 * τ * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ))))) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by
      intro ρ hρ
      have hpow : ρ ^ (-α) ≤ (2 * τ) ^ α := by
        calc ρ ^ (-α) ≤ ((2 * τ)⁻¹) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hρ.1.le (by linarith [hα_nn])
          _ = (2 * τ) ^ α := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hpow.trans h2τ_le) (by positivity)
    have hinv_sub := hinv_int.const_mul (2 * τ * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))))
    have hmono := setIntegral_mono_on hint_2 hinv_sub measurableSet_Ioo hbd2
    rw [integral_const_mul] at hmono
    have hmono_inv : ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ ≤ 2 * τ⁻¹ := hinv_le
    calc ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
        ≤ (2 * τ * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ))))) * (2 * τ⁻¹) :=
          hmono.trans (mul_le_mul_of_nonneg_left hmono_inv (by positivity))
      _ = 4 * (2 : ℝ) ^ (-(α - (1 + 3 / (n : ℝ)))) := by field_simp [hτ.ne']; ring
  linarith

lemma curved_pow_ge2_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    {α : ℝ} (hα : 2 ≤ α) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    ∫ ρ in Ioo s τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 3 * (2 : ℝ) ^ (2 - α) := by
  intro s
  obtain ⟨hs2, hs3, h3_lt, hhalf_lt, _⟩ := s_bounds hτ hτ1
  have hα_nn : 0 ≤ α := by linarith
  have hint_c := integrableOn_curved_rpow hτ hτ1 hα_nn
  rw [setIntegral_Ioo_split (by linarith [hs3, h3_lt]) hhalf_lt.le hint_c]
  have hint_1 := hint_c.mono_set (Ioo_subset_Ioo_right hhalf_lt.le)
  have hint_2 := hint_c.mono_set (Ioo_subset_Ioo (by linarith [hs3, h3_lt] : s ≤ (2 * τ)⁻¹) le_rfl)
  obtain ⟨hioi_int, hioi_val⟩ := integrableOn_Ioi_rpow_neg (by linarith [hs2] : 0 < s) (by linarith : 1 < α)
  have hp1 : ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ (2 : ℝ) ^ (2 - α) := by
    have hbd1 : ∀ ρ ∈ Ioo s (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 2 * ρ ^ (-α) := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := by linarith [hρ.1]
      have hτρ : τ * ρ < 1 / 2 := by
        calc τ * ρ < τ * (2 * τ)⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
          _ = 1 / 2 := by field_simp [hτ.ne']
      have hsq : 1 / 2 ≤ Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        exact Real.le_sqrt_of_sq_le (by nlinarith [hτρ, mul_pos hτ hρ_pos])
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsq)]
      nlinarith [Real.rpow_nonneg hρ_pos.le (-α)]
    have hmono1 := setIntegral_mono_on hint_1 ((hioi_int.mono_set fun x hx => hx.1).const_mul 2)
      measurableSet_Ioo hbd1
    rw [integral_const_mul] at hmono1
    have hsub1 := setIntegral_mono_set hioi_int ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => Real.rpow_nonneg (lt_trans (by linarith [hs2] : (0 : ℝ) < s) hr).le _)
      (Eventually.of_forall (fun x hx => hx.1 : Ioo s (2 * τ)⁻¹ ⊆ Ioi s))
    rw [hioi_val] at hsub1
    have hs_pow : s ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hs2 (by linarith)
    have hden1 : 1 ≤ α - 1 := by linarith
    have heq2 : 2 * (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (2 - α) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
        ≤ 2 * (s ^ (1 - α) / (α - 1)) := hmono1.trans (mul_le_mul_of_nonneg_left hsub1 (by norm_num))
      _ ≤ 2 * ((2 : ℝ) ^ (1 - α) / 1) := by gcongr
      _ = (2 : ℝ) ^ (2 - α) := by rw [div_one, heq2]
  have hp2 : ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      (2 : ℝ) ^ (2 - α) := by
    obtain ⟨hinv_int, hinv_le⟩ := integrableOn_Ioo_inv_sqrt (s := (2 * τ)⁻¹) hτ (by positivity) hhalf_lt
    have h2τ_le : (2 * τ) ^ α ≤ (1 / 2 : ℝ) * τ * (2 : ℝ) ^ (2 - α) := by
      have heq : (2 * τ) ^ α = (2 * τ) ^ (2 : ℝ) * (2 * τ) ^ (α - 2) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      rw [heq]
      have h2sq : (2 * τ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) * τ := by
        rw [show (2 * τ) ^ (2 : ℝ) = 4 * τ ^ 2 by norm_num; ring]
        nlinarith
      have hpow : (2 * τ) ^ (α - 2) ≤ (2 : ℝ) ^ (2 - α) := by
        calc (2 * τ) ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (α - 2) :=
              Real.rpow_le_rpow (by positivity) (by linarith [hτ1] : 2 * τ ≤ 1 / 2) (by linarith)
          _ = (2 : ℝ) ^ (2 - α) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
      exact mul_le_mul h2sq hpow (by positivity) (by positivity)
    have hbd2 : ∀ ρ ∈ Ioo (2 * τ)⁻¹ τ⁻¹,
        ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
          ((1 / 2 : ℝ) * τ * (2 : ℝ) ^ (2 - α)) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by
      intro ρ hρ
      have hpow : ρ ^ (-α) ≤ (2 * τ) ^ α := by
        calc ρ ^ (-α) ≤ ((2 * τ)⁻¹) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hρ.1.le (by linarith [hα_nn])
          _ = (2 * τ) ^ α := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hpow.trans h2τ_le) (by positivity)
    have hinv_sub := hinv_int.const_mul ((1 / 2 : ℝ) * τ * (2 : ℝ) ^ (2 - α))
    have hmono := setIntegral_mono_on hint_2 hinv_sub measurableSet_Ioo hbd2
    rw [integral_const_mul] at hmono
    have hmono_inv : ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ ≤ 2 * τ⁻¹ := hinv_le
    calc ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
        ≤ ((1 / 2 : ℝ) * τ * (2 : ℝ) ^ (2 - α)) * (2 * τ⁻¹) :=
          hmono.trans (mul_le_mul_of_nonneg_left hmono_inv (by positivity))
      _ = (2 : ℝ) ^ (2 - α) := by field_simp [hτ.ne']
  linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 - α)]

end OneDimIntegrals

section SumAndTermwise

lemma amgm_sym_weight_sum {w a : ℕ → ℝ} (hw_nn : ∀ d : ℕ, 0 ≤ w d) (hw_sum : Summable w)
    (ha_nn : ∀ m : ℕ, 0 ≤ a m) (ha_sq : Summable (fun m : ℕ => a m ^ 2)) :
    Summable (fun pq : ℕ × ℕ => w ((pq.1 : ℤ) - pq.2).natAbs * (a pq.1 * a pq.2)) ∧
      ∑' pq : ℕ × ℕ, w ((pq.1 : ℤ) - pq.2).natAbs * (a pq.1 * a pq.2) ≤
        2 * (∑' d : ℕ, w d) * ∑' m : ℕ, a m ^ 2 := by
  let g : ℕ × ℕ → ℝ := fun pq => w ((pq.1 : ℤ) - pq.2).natAbs * ((a pq.1 ^ 2 + a pq.2 ^ 2) / 2)
  have hg_nn : ∀ pq : ℕ × ℕ, 0 ≤ g pq := fun pq => by
    dsimp [g]; exact mul_nonneg (hw_nn _) (by positivity)
  have hfin_q : ∀ (p : ℕ) (s2 : Finset ℕ),
      ∑ q ∈ s2, w ((p : ℤ) - q).natAbs ≤ 2 * ∑' d : ℕ, w d := by
    intro p s2
    let s2_lt := s2.filter (fun q => q < p)
    let s2_ge := s2.filter (fun q => p ≤ q)
    have hsplit : ∑ q ∈ s2, w ((p : ℤ) - q).natAbs =
        (∑ q ∈ s2_lt, w ((p : ℤ) - q).natAbs) + ∑ q ∈ s2_ge, w ((p : ℤ) - q).natAbs := by
      have hdisj : Disjoint s2_lt s2_ge := Finset.disjoint_filter.mpr fun q _ h1 h2 => by omega
      have hunion : s2_lt ∪ s2_ge = s2 := by
        ext q; simp only [s2_lt, s2_ge, Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_ge q p with hq | hq <;> [exact Or.inl ⟨h, hq⟩; exact Or.inr ⟨h, hq⟩]
      rw [← hunion, Finset.sum_union hdisj]
    have hlt_le : ∑ q ∈ s2_lt, w ((p : ℤ) - q).natAbs ≤ ∑' d : ℕ, w d := by
      have hcongr : ∑ q ∈ s2_lt, w ((p : ℤ) - q).natAbs = ∑ q ∈ s2_lt, w (p - q) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q < p := (Finset.mem_filter.mp hq).2
        have hsub : (p : ℤ) - (q : ℤ) = ((p - q : ℕ) : ℤ) := by rw [Nat.cast_sub hqp.le]
        rw [hsub, Int.natAbs_natCast]
      rw [hcongr]
      have hinj : Set.InjOn (fun q : ℕ => p - q) ↑s2_lt := fun q₁ hq₁ q₂ hq₂ heq => by
        have h1 : q₁ < p := (Finset.mem_filter.mp hq₁).2
        have h2 : q₂ < p := (Finset.mem_filter.mp hq₂).2
        zify [h1.le, h2.le] at heq; linarith
      rw [← Finset.sum_image hinj]
      exact hw_sum.sum_le_tsum _ (fun d _ => hw_nn d)
    have hge_le : ∑ q ∈ s2_ge, w ((p : ℤ) - q).natAbs ≤ ∑' d : ℕ, w d := by
      have hcongr : ∑ q ∈ s2_ge, w ((p : ℤ) - q).natAbs = ∑ q ∈ s2_ge, w (q - p) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hpq : p ≤ q := (Finset.mem_filter.mp hq).2
        have hsub : (p : ℤ) - (q : ℤ) = -((q - p : ℕ) : ℤ) := by rw [Nat.cast_sub hpq]; ring
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hcongr]
      have hinj : Set.InjOn (fun q : ℕ => q - p) ↑s2_ge := fun q₁ hq₁ q₂ hq₂ heq => by
        have h1 : p ≤ q₁ := (Finset.mem_filter.mp hq₁).2
        have h2 : p ≤ q₂ := (Finset.mem_filter.mp hq₂).2
        zify [h1, h2] at heq; linarith
      rw [← Finset.sum_image hinj]
      exact hw_sum.sum_le_tsum _ (fun d _ => hw_nn d)
    linarith
  have hg_bound : ∀ s : Finset (ℕ × ℕ), ∑ pq ∈ s, g pq ≤ 2 * (∑' d : ℕ, w d) * ∑' m : ℕ, a m ^ 2 := by
    intro s
    let s1 := s.image Prod.fst
    let s2 := s.image Prod.snd
    have hsub : s ⊆ s1 ×ˢ s2 := fun pq hpq =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpq, Finset.mem_image_of_mem _ hpq⟩
    have hle1 : ∑ pq ∈ s, g pq ≤ ∑ pq ∈ s1 ×ˢ s2, g pq :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun pq _ _ => hg_nn pq)
    have hsplit_g : ∑ pq ∈ s1 ×ˢ s2, g pq =
        (∑ p ∈ s1, a p ^ 2 * ∑ q ∈ s2, w ((p : ℤ) - q).natAbs) / 2 +
        (∑ q ∈ s2, a q ^ 2 * ∑ p ∈ s1, w ((q : ℤ) - p).natAbs) / 2 := by
      rw [Finset.sum_product]
      have hs1_eq : (∑ p ∈ s1, ∑ q ∈ s2, w ((p : ℤ) - q).natAbs * ((a p ^ 2 + a q ^ 2) / 2)) =
          (∑ p ∈ s1, ∑ q ∈ s2, w ((p : ℤ) - q).natAbs * a p ^ 2 / 2) +
          (∑ q ∈ s2, ∑ p ∈ s1, w ((q : ℤ) - p).natAbs * a q ^ 2 / 2) := by
        have hexp : ∀ p q : ℕ,
            w ((p : ℤ) - q).natAbs * ((a p ^ 2 + a q ^ 2) / 2) =
            w ((p : ℤ) - q).natAbs * a p ^ 2 / 2 + w ((p : ℤ) - q).natAbs * a q ^ 2 / 2 :=
          fun p q => by ring
        simp_rw [hexp, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        have hab : ((p : ℤ) - q).natAbs = ((q : ℤ) - p).natAbs := by rw [← Int.natAbs_neg, neg_sub]
        rw [hab]
      dsimp [g]
      rw [hs1_eq]
      congr 1
      · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_div, Finset.mul_sum]
        refine congrArg (· / 2) (Finset.sum_congr rfl fun _ _ => by ring)
      · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_div, Finset.mul_sum]
        refine congrArg (· / 2) (Finset.sum_congr rfl fun _ _ => by ring)
    have hb1 : ∑ p ∈ s1, a p ^ 2 * ∑ q ∈ s2, w ((p : ℤ) - q).natAbs ≤
        (2 * ∑' d : ℕ, w d) * ∑' m : ℕ, a m ^ 2 := by
      calc ∑ p ∈ s1, a p ^ 2 * ∑ q ∈ s2, w ((p : ℤ) - q).natAbs
          ≤ ∑ p ∈ s1, a p ^ 2 * (2 * ∑' d : ℕ, w d) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hfin_q p s2) (sq_nonneg _)
        _ = (2 * ∑' d : ℕ, w d) * ∑ p ∈ s1, a p ^ 2 := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ (2 * ∑' d : ℕ, w d) * ∑' m : ℕ, a m ^ 2 :=
            mul_le_mul_of_nonneg_left (ha_sq.sum_le_tsum _ fun m _ => sq_nonneg _)
              (mul_nonneg (by norm_num) (tsum_nonneg hw_nn))
    have hb2 : ∑ q ∈ s2, a q ^ 2 * ∑ p ∈ s1, w ((q : ℤ) - p).natAbs ≤
        (2 * ∑' d : ℕ, w d) * ∑' m : ℕ, a m ^ 2 := by
      calc ∑ q ∈ s2, a q ^ 2 * ∑ p ∈ s1, w ((q : ℤ) - p).natAbs
          ≤ ∑ q ∈ s2, a q ^ 2 * (2 * ∑' d : ℕ, w d) :=
            Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hfin_q q s1) (sq_nonneg _)
        _ = (2 * ∑' d : ℕ, w d) * ∑ q ∈ s2, a q ^ 2 := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ (2 * ∑' d : ℕ, w d) * ∑' m : ℕ, a m ^ 2 :=
            mul_le_mul_of_nonneg_left (ha_sq.sum_le_tsum _ fun m _ => sq_nonneg _)
              (mul_nonneg (by norm_num) (tsum_nonneg hw_nn))
    linarith
  have hg_sum : Summable g := summable_of_sum_le hg_nn hg_bound
  have hg_tsum : ∑' pq : ℕ × ℕ, g pq ≤ 2 * (∑' d : ℕ, w d) * ∑' m : ℕ, a m ^ 2 :=
    hg_sum.tsum_le_of_sum_le hg_bound
  have hpt : ∀ pq : ℕ × ℕ,
      w ((pq.1 : ℤ) - pq.2).natAbs * (a pq.1 * a pq.2) ≤ g pq := fun pq => by
    dsimp [g]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn _)
    have hsq : 0 ≤ (a pq.1 - a pq.2) ^ 2 := sq_nonneg _
    linarith
  have hf_sum : Summable (fun pq : ℕ × ℕ => w ((pq.1 : ℤ) - pq.2).natAbs * (a pq.1 * a pq.2)) :=
    Summable.of_nonneg_of_le (fun pq => mul_nonneg (hw_nn _) (mul_nonneg (ha_nn _) (ha_nn _))) hpt hg_sum
  exact ⟨hf_sum, (hf_sum.tsum_le_tsum hpt hg_sum).trans hg_tsum⟩

lemma sum_norm_sq_tail_geom {n : ℕ} (hn : 6 ≤ n) (h : ℕ → ℂ)
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2)) (r : Fin n) :
    Summable (fun m : ℕ => ‖h ((r : ℕ) + m * n + 2)‖ ^ 2) ∧
      ∑' r : Fin n, ∑' m : ℕ, ‖h ((r : ℕ) + m * n + 2)‖ ^ 2 = ∑' j : ℕ, ‖h (j + 2)‖ ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hr_sum : ∀ r : Fin n, Summable (fun m : ℕ => ‖h ((r : ℕ) + m * n + 2)‖ ^ 2) := by
    intro r
    have h1 := ((finProdNatEquiv hn_pos).summable_iff.mpr hsumm).comp_injective
      (fun m₁ m₂ heq => by simpa using congrArg Prod.snd heq : Function.Injective (fun m : ℕ => (r, m)))
    dsimp [finProdNatEquiv] at h1; exact h1
  exact ⟨hr_sum r, (tsum_fintype _).trans (tsum_fin_prod_nat hn_pos hsumm).symm⟩

lemma W_res_norm_le {n : ℕ} (hn : 6 ≤ n) (h : ℕ → ℂ)
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2)) (r : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ}, 2 ≤ ρ → ∀ θ : ℝ,
      ‖W_res h n ρ θ r‖ ≤ C * ρ ^ (-2 / (n : ℝ)) := by
  have h2_sum : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h4_sum : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsq_sum := (sum_norm_sq_tail_geom hn h hsumm r).1
  have hC_sum : Summable (fun m : ℕ => ‖h ((r : ℕ) + m * n + 2)‖ * (1 / 2 : ℝ) ^ m) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) ((hsq_sum.add h4_sum).mul_left (1 / 2 : ℝ))
    have hsq : 0 ≤ (‖h ((r : ℕ) + m * n + 2)‖ - (1 / 2 : ℝ) ^ m) ^ 2 := sq_nonneg _
    have h4 : (1 / 4 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith
  refine ⟨∑' m : ℕ, ‖h ((r : ℕ) + m * n + 2)‖ * (1 / 2 : ℝ) ^ m, tsum_nonneg (fun _ => by positivity), ?_⟩
  intro ρ hρ θ
  have hρ_pos : 0 < ρ := by linarith
  have hterm_le : ∀ m : ℕ,
      ‖h ((r : ℕ) + m * n + 2)‖ * ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) ≤
        (‖h ((r : ℕ) + m * n + 2)‖ * (1 / 2 : ℝ) ^ m) * ρ ^ (-2 / (n : ℝ)) := by
    intro m
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsplit : ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) =
        ρ ^ (-((r : ℕ) : ℝ) / (n : ℝ) - (m : ℝ)) * ρ ^ (-2 / (n : ℝ)) := by
      rw [← Real.rpow_add hρ_pos]
      congr 1; push_cast; field_simp [hn_pos.ne']; ring
    have hle1 : ρ ^ (-((r : ℕ) : ℝ) / (n : ℝ) - (m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
      have hexp : -((r : ℕ) : ℝ) / (n : ℝ) - (m : ℝ) ≤ -(m : ℝ) := by
        have hnn : 0 ≤ ((r : ℕ) : ℝ) / (n : ℝ) := by positivity
        rw [neg_div]
        linarith
      calc ρ ^ (-((r : ℕ) : ℝ) / (n : ℝ) - (m : ℝ))
          ≤ ρ ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hρ (neg_nonpos.mpr (Nat.cast_nonneg _))
        _ = (1 / 2 : ℝ) ^ m := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num)]
    rw [hsplit]
    calc ‖h ((r : ℕ) + m * n + 2)‖ * (ρ ^ (-((r : ℕ) : ℝ) / (n : ℝ) - (m : ℝ)) * ρ ^ (-2 / (n : ℝ)))
        ≤ ‖h ((r : ℕ) + m * n + 2)‖ * ((1 / 2 : ℝ) ^ m * ρ ^ (-2 / (n : ℝ))) := by
          gcongr
      _ = (‖h ((r : ℕ) + m * n + 2)‖ * (1 / 2 : ℝ) ^ m) * ρ ^ (-2 / (n : ℝ)) := by ring
  have hs_n : Summable (fun m : ℕ =>
      ‖h ((r : ℕ) + m * n + 2) *
        ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hC_sum.mul_right (ρ ^ (-2 / (n : ℝ))))
    let ang : ℝ := -((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ))
    have harg : -Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ) =
        (ang : ℂ) * Complex.I := by
      dsimp [ang]; push_cast; ring
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hρ_pos.le _), harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hterm_le m
  calc ‖W_res h n ρ θ r‖
      ≤ ∑' m : ℕ, ‖h ((r : ℕ) + m * n + 2) *
          ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))‖ :=
        norm_tsum_le_tsum_norm hs_n
    _ ≤ ∑' m : ℕ, (‖h ((r : ℕ) + m * n + 2)‖ * (1 / 2 : ℝ) ^ m) * ρ ^ (-2 / (n : ℝ)) := by
        refine hs_n.tsum_le_tsum (fun m => ?_) (hC_sum.mul_right _)
        let ang : ℝ := -((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ))
        have harg : -Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ) =
            (ang : ℂ) * Complex.I := by
          dsimp [ang]; push_cast; ring
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hρ_pos.le _), harg, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hterm_le m
    _ = (∑' m : ℕ, ‖h ((r : ℕ) + m * n + 2)‖ * (1 / 2 : ℝ) ^ m) * ρ ^ (-2 / (n : ℝ)) :=
        tsum_mul_right

set_option maxHeartbeats 2400000 in
private lemma norm_sq_tsum_fourier (u : ℕ → ℂ) (hu : Summable (fun m : ℕ => ‖u m‖)) (θ : ℝ) :
    ‖∑' m : ℕ, u m * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ ^ 2 =
      ∑' pq : ℕ × ℕ,
        (u pq.1 * star (u pq.2) *
          Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re := by
  have hgen : ∀ g : ℕ → ℂ, Summable (fun m : ℕ => ‖g m‖) →
      ‖∑' m : ℕ, g m‖ ^ 2 = ∑' pq : ℕ × ℕ, (g pq.1 * star (g pq.2)).re := by
    intro g hg
    have hgs : Summable (fun m : ℕ => ‖star (g m)‖) := by simpa only [norm_star] using hg
    have hsq : ‖∑' m : ℕ, g m‖ ^ 2 = ((∑' m : ℕ, g m) * star (∑' m : ℕ, g m)).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hprod : Summable (fun pq : ℕ × ℕ => g pq.1 * star (g pq.2)) :=
      summable_mul_of_summable_norm hg hgs
    rw [hsq, tsum_star, tsum_mul_tsum_of_summable_norm hg hgs, Complex.re_tsum hprod]
  have hs_f : Summable (fun m : ℕ => ‖u m * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖) := by
    have hf_eq : (fun m : ℕ => ‖u m * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖) = fun m : ℕ => ‖u m‖ := by
      ext m
      have harg : -Complex.I * (m : ℂ) * (θ : ℂ) = ((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hf_eq]; exact hu
  refine (hgen (fun m => u m * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) hs_f).trans (tsum_congr fun pq => congrArg Complex.re ?_)
  have hconj : starRingEnd ℂ (-Complex.I * (pq.2 : ℂ) * (θ : ℂ)) = Complex.I * (pq.2 : ℂ) * (θ : ℂ) := by
    simp [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
  have hstar_f : star (u pq.2 * Complex.exp (-Complex.I * (pq.2 : ℂ) * (θ : ℂ))) =
      star (u pq.2) * Complex.exp (Complex.I * (pq.2 : ℂ) * (θ : ℂ)) := by
    rw [Complex.star_def, map_mul, ← Complex.exp_conj, hconj, ← Complex.star_def]
  have hexp : Complex.exp (-Complex.I * (pq.1 : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (pq.2 : ℂ) * (θ : ℂ)) =
      Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hstar_f, mul_mul_mul_comm, hexp]

lemma W_res_norm_sq_eq_tsum (h : ℕ → ℂ) {n : ℕ} (hn : 6 ≤ n)
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2)) {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) (r : Fin n) :
    ‖W_res h n ρ θ r‖ ^ 2 =
      ∑' pq : ℕ × ℕ,
        ((h ((r : ℕ) + pq.1 * n + 2) * ((ρ ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
          star (h ((r : ℕ) + pq.2 * n + 2) * ((ρ ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re := by
  have hn_pos : 0 < n := by omega
  have hρ_pos : 0 < ρ := by linarith
  have hs_abs : Summable (fun j : ℕ => ‖h (j + 2)‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) :=
    summable_tail_series h hn hsumm hρ
  have hs_u : Summable (fun m : ℕ =>
      ‖h ((r : ℕ) + m * n + 2) * ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)‖) := by
    have h1 := hs_abs.comp_injective
      (fun m₁ m₂ heq => Nat.mul_right_cancel hn_pos (Nat.add_left_cancel heq) :
        Function.Injective (fun m : ℕ => (r : ℕ) + m * n))
    have heq : (fun m : ℕ =>
        ‖h ((r : ℕ) + m * n + 2) * ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)‖) =
        ((fun j : ℕ => ‖h (j + 2)‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) ∘
          fun m : ℕ => (r : ℕ) + m * n) := by
      ext m
      dsimp only [Function.comp_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ_pos.le _)]
    rw [heq]
    exact h1
  have hW_factor : W_res h n ρ θ r =
      Complex.exp (-Complex.I * (((((r : ℕ) + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)) *
        ∑' m : ℕ, (h ((r : ℕ) + m * n + 2) *
          ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    dsimp only [W_res]
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have harg : -Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ) =
        (-Complex.I * (((((r : ℕ) + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)) +
          (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      push_cast
      field_simp [hnC]
      ring
    rw [harg, Complex.exp_add]
    ring
  have hnorm_eq : ‖W_res h n ρ θ r‖ =
      ‖∑' m : ℕ, (h ((r : ℕ) + m * n + 2) *
        ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ := by
    have harg : -Complex.I * (((((r : ℕ) + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ) =
        ((-((((r : ℕ) + 2 : ℕ) : ℝ) * θ / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hW_factor, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_eq]
  exact norm_sq_tsum_fourier _ hs_u θ

end SumAndTermwise

section FinalBounds

set_option maxHeartbeats 2400000 in
lemma curved_ltail_bound {n : ℕ} (hn : 6 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (h : ℕ → ℂ) (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    let r₀ : Fin n := ⟨n - 2, by omega⟩
    let Lf : ℝ → ℝ → ℝ := fun ρ θ =>
      2 * ρ ^ (1 / (n : ℝ) - 1) * (W_res h n ρ θ r₀).re
    IntegrableOn (fun ρ : ℝ => (Lf ρ (Real.arcsin (τ * ρ)) + Lf ρ (Real.pi - Real.arcsin (τ * ρ))) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) ∧
      IntegrableOn (fun r : ℝ => Lf r 0 + Lf r Real.pi) (Ioi 3) ∧
      (∫ ρ in Ioo s τ⁻¹, (Lf ρ (Real.arcsin (τ * ρ)) + Lf ρ (Real.pi - Real.arcsin (τ * ρ))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
        (∫ r in Ioi (3 : ℝ), Lf r 0 + Lf r Real.pi) ≤
          10 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) := by
  intro s r₀ Lf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hs2, hs3, _, _, _⟩ := s_bounds hτ hτ1
  have hr₀_eq : (r₀ : ℕ) + 2 = n := by dsimp [r₀]; omega
  have hnorm_le : ∀ m : ℕ, ‖h ((m + 1) * n)‖ ≤ Real.sqrt ((n : ℝ) / Real.pi) := by
    intro m
    have hidx_ge : 2 ≤ (m + 1) * n := by nlinarith
    let j : ℕ := (m + 1) * n - 2
    have hj : j + 2 = (m + 1) * n := by dsimp [j]; omega
    rw [← hj]
    have hsq : ‖h (j + 2)‖ ^ 2 ≤ (n : ℝ) / Real.pi :=
      (hsumm.le_tsum j fun k _ => sq_nonneg _).trans henergy
    exact Real.le_sqrt_of_sq_le hsq
  have hterm_re_split : ∀ {ρ : ℝ}, 1 < ρ → ∀ θ : ℝ,
      Lf ρ θ =
        2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (θ : ℂ))).re +
        ∑' m : ℕ, 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
          (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (θ : ℂ))).re := by
    intro ρ hρ θ
    have hρ_pos : 0 < ρ := by linarith
    have hs_abs := summable_tail_series h hn hsumm hρ
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hw_sum : Summable (fun m : ℕ =>
        h ((r₀ : ℕ) + m * n + 2) *
          ((ρ ^ (-((((r₀ : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((((r₀ : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))) := by
      have hn_pos' : 0 < n := by omega
      have hs_m : Summable (fun m : ℕ =>
          ‖h ((r₀ : ℕ) + m * n + 2)‖ * ρ ^ (-((((r₀ : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ)))) := by
        have h1 := ((finProdNatEquiv hn_pos').summable_iff.mpr hs_abs).comp_injective
          (fun m₁ m₂ heq => by simpa using congrArg Prod.snd heq : Function.Injective (fun m : ℕ => (r₀, m)))
        have heq : (fun m : ℕ => ‖h ((r₀ : ℕ) + m * n + 2)‖ * ρ ^ (-((((r₀ : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ)))) =
            (((fun j : ℕ => ‖h (j + 2)‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) ∘ finProdNatEquiv hn_pos') ∘
              fun m : ℕ => (r₀, m)) := by
          ext m; simp [finProdNatEquiv]
        rw [heq]
        exact h1
      refine hs_m.of_norm_bounded fun m => ?_
      let ang : ℝ := -((((r₀ : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ))
      have harg : -Complex.I * (((((r₀ : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ) =
          (ang : ℂ) * Complex.I := by
        dsimp [ang]; push_cast; ring
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hρ_pos.le _), harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp [Lf, W_res]
    rw [hw_sum.tsum_eq_zero_add, Complex.add_re, Complex.re_tsum (summable_nat_add_iff 1 |>.mpr hw_sum)]
    have hm0 : (h ((r₀ : ℕ) + 0 * n + 2) *
        ((ρ ^ (-((((r₀ : ℕ) + 0 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((((r₀ : ℕ) + 0 * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))).re =
        ρ ^ (-1 : ℝ) * (h n * Complex.exp (-Complex.I * (θ : ℂ))).re := by
      have hidx0 : (r₀ : ℕ) + 0 * n + 2 = n := by omega
      rw [hidx0]
      simp only [Nat.cast_mul, div_self hn_ne, Real.rpow_neg_one]
      have harg : -Complex.I * (((n : ℝ) * θ / (n : ℝ) : ℝ) : ℂ) = -Complex.I * (θ : ℂ) := by
        have hdiv : (n : ℝ) * θ / (n : ℝ) = θ := by field_simp [hn_ne]
        rw [hdiv]
      rw [harg]
      have heq : h n * ((ρ⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) =
          ((ρ⁻¹ : ℝ) : ℂ) * (h n * Complex.exp (-Complex.I * (θ : ℂ))) := by ring
      rw [heq, Complex.re_ofReal_mul]
    rw [hm0, mul_add, ← tsum_mul_left]
    congr 1
    · rw [← mul_assoc, mul_assoc 2, ← Real.rpow_add hρ_pos]
      congr 2; ring
    · refine tsum_congr fun m => ?_
      have hidxm : (r₀ : ℕ) + (m + 1) * n + 2 = (m + 2) * n := by
        calc (r₀ : ℕ) + (m + 1) * n + 2 = ((r₀ : ℕ) + 2) + (m + 1) * n := by ring
          _ = n + (m + 1) * n := by rw [hr₀_eq]
          _ = (m + 2) * n := by ring
      rw [hidxm]
      have hdiv1 : ((((m + 2) * n : ℕ) : ℝ) / (n : ℝ)) = ((m + 2 : ℕ) : ℝ) := by
        push_cast; field_simp [hn_ne]
      have hdiv2 : ((((m + 2) * n : ℕ) : ℝ) * θ / (n : ℝ)) = ((m + 2 : ℕ) : ℝ) * θ := by
        push_cast; field_simp [hn_ne]
      rw [hdiv1, hdiv2]
      have heq : h ((m + 2) * n) * ((ρ ^ (-((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((((m + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ)) =
          ((ρ ^ (-((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (θ : ℂ))) := by
        push_cast; ring
      rw [heq, Complex.re_ofReal_mul, ← mul_assoc, mul_assoc 2, ← Real.rpow_add hρ_pos]
      congr 2
  have hL1_int_c : IntegrableOn (fun ρ : ℝ =>
      (2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
        2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) /
      Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
    have hbd : IntegrableOn (fun ρ : ℝ => (4 * ‖h n‖ * τ) * (ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)))
        (Ioo s τ⁻¹) := by
      have hsb := s_bounds hτ hτ1
      obtain ⟨hb, _⟩ := beta_L1_bound (s := s) hn hτ (by linarith [hsb.1]) (hsb.2.1.trans (hsb.2.2.1.trans hsb.2.2.2.1))
      have heq : (fun ρ : ℝ => (4 * ‖h n‖ * τ) * (ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) =
          (fun ρ : ℝ => (4 * ‖h n‖) * (τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) := by
        ext ρ; ring
      rw [heq]
      exact hb.const_mul _
    refine hbd.mono' ?_ ?_
    · have hcont : ContinuousOn (fun ρ : ℝ =>
          (2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
            2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
        refine ContinuousOn.div ?_ (ContinuousOn.sqrt (by fun_prop)) fun ρ hρ => ?_
        · have hpow : ContinuousOn (fun ρ : ℝ => ρ ^ (1 / (n : ℝ) - 2)) (Ioo s τ⁻¹) :=
            ContinuousOn.rpow continuousOn_id continuousOn_const fun ρ hρ => Or.inl (by linarith [hs2, hρ.1] : (0 : ℝ) < ρ).ne'
          have has : ContinuousOn (fun ρ : ℝ => Real.arcsin (τ * ρ)) (Ioo s τ⁻¹) :=
            Real.continuous_arcsin.continuousOn.comp (by fun_prop) (mapsTo_univ _ _)
          have he1 : ContinuousOn (fun ρ : ℝ =>
              (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re) (Ioo s τ⁻¹) :=
            Complex.continuous_re.continuousOn.comp
              (continuousOn_const.mul (Complex.continuous_exp.continuousOn.comp
                (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp has (mapsTo_univ _ _)))
                (mapsTo_univ _ _))) (mapsTo_univ _ _)
          have he2 : ContinuousOn (fun ρ : ℝ =>
              (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) (Ioo s τ⁻¹) :=
            Complex.continuous_re.continuousOn.comp
              (continuousOn_const.mul (Complex.continuous_exp.continuousOn.comp
                (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
                  (continuousOn_const.sub has) (mapsTo_univ _ _)))
                (mapsTo_univ _ _))) (mapsTo_univ _ _)
          exact ((continuousOn_const.mul hpow).mul he1).add ((continuousOn_const.mul hpow).mul he2)
        · have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
          have hτρ : τ * ρ < 1 := by
            calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
              _ = 1 := mul_inv_cancel₀ hτ.ne'
          exact (Real.sqrt_pos.mpr (by nlinarith [mul_pos hτ hρ0])).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
      have hτρ0 : 0 < τ * ρ := mul_pos hτ hρ0
      have hτρ1 : τ * ρ < 1 := by
        calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
          _ = 1 := mul_inv_cancel₀ hτ.ne'
      have hphase := sym_phase_decomp 1 (Real.arcsin (τ * ρ))
      have hsin : |Real.sin (Real.arcsin (τ * ρ))| = τ * ρ := by
        rw [Real.sin_arcsin (by linarith) hτρ1.le, abs_of_pos hτρ0]
      have hdiff_s : symConst 1 = 0 := if_neg (by decide)
      have hph_bd : ‖Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
          Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))‖ ≤ 2 * (τ * ρ) := by
        simpa [hdiff_s, hsin] using hphase.2
      have hre_bd : |(h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
          Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| ≤
          2 * ‖h n‖ * τ * ρ := by
        calc |(h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
            Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re|
            ≤ ‖h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
                Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))‖ :=
              Complex.abs_re_le_norm _
          _ = ‖h n‖ * ‖Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
                Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))‖ := norm_mul _ _
          _ ≤ ‖h n‖ * (2 * (τ * ρ)) := mul_le_mul_of_nonneg_left hph_bd (norm_nonneg _)
          _ = 2 * ‖h n‖ * τ * ρ := by ring
      have hfact : 2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
          2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re =
          2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
            Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re := by
        rw [mul_add, Complex.add_re]; ring
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      rw [hfact, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
      have hpow_ρ : ρ ^ (1 / (n : ℝ) - 2) * ρ = ρ ^ (1 / (n : ℝ) - 1) := by
        conv_rhs => rw [show 1 / (n : ℝ) - 1 = (1 / (n : ℝ) - 2) + 1 by ring, Real.rpow_add hρ0, Real.rpow_one]
      calc 2 * ρ ^ (1 / (n : ℝ) - 2) *
            |(h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| /
            Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
          ≤ 2 * ρ ^ (1 / (n : ℝ) - 2) * (2 * ‖h n‖ * τ * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by gcongr
        _ = (4 * ‖h n‖ * τ) * ((ρ ^ (1 / (n : ℝ) - 2) * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
        _ = (4 * ‖h n‖ * τ) * (ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by rw [hpow_ρ]
  have hL1_int_s : IntegrableOn (fun r : ℝ =>
      2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))).re +
        2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.pi : ℂ))).re) (Ioi 3) := by
    have hzero : ∀ r ∈ Ioi (3 : ℝ),
        2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))).re +
          2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.pi : ℂ))).re = 0 := by
      intro r _
      have hphase0 := (sym_phase_decomp 1 0).1
      have hsym0 : symConst 1 = 0 := if_neg (by decide)
      rw [hsym0, Complex.ofReal_zero] at hphase0
      have hsum : Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) + Complex.exp (-Complex.I * (Real.pi : ℂ)) = 0 := by
        simpa using hphase0
      rw [← mul_add, ← Complex.add_re, ← mul_add, hsum, mul_zero, Complex.zero_re, mul_zero]
    exact (integrableOn_zero (μ := volume) (s := Ioi (3 : ℝ))).congr_fun (fun r hr => (hzero r hr).symm)
      measurableSet_Ioi
  -- Ltail termwise functions:
  let g_c : ℕ → ℝ → ℝ := fun m ρ =>
    (2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
      (h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
        Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re) /
      Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
  let g_s : ℕ → ℝ → ℝ := fun m r =>
    2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
      (h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)))).re
  let M_norm : ℝ := Real.sqrt ((n : ℝ) / Real.pi)
  have hM_nn : 0 ≤ M_norm := Real.sqrt_nonneg _
  have hm_bd : ∀ m : ℕ, ‖h ((m + 2) * n)‖ ≤ M_norm := fun m => by
    simpa [M_norm, Nat.add_assoc] using hnorm_le (m + 1)
  have hgc_int : ∀ m : ℕ, IntegrableOn (g_c m) (Ioo s τ⁻¹) := fun m => by
    have hα : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ) := by
      have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hint := (integrableOn_curved_rpow hτ hτ1 hα).const_mul (4 * M_norm)
    refine hint.mono' ?_ ?_
    · have hcont : ContinuousOn (g_c m) (Ioo s τ⁻¹) := by
        refine ContinuousOn.div ?_ (ContinuousOn.sqrt (by fun_prop)) fun ρ hρ => ?_
        · have hpow : ContinuousOn (fun ρ : ℝ => ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ))) (Ioo s τ⁻¹) :=
            ContinuousOn.rpow continuousOn_id continuousOn_const fun ρ hρ => Or.inl (by linarith [hs2, hρ.1] : (0 : ℝ) < ρ).ne'
          have has : ContinuousOn (fun ρ : ℝ => Real.arcsin (τ * ρ)) (Ioo s τ⁻¹) :=
            Real.continuous_arcsin.continuousOn.comp (by fun_prop) (mapsTo_univ _ _)
          refine (continuousOn_const.mul hpow).mul ?_
          exact Complex.continuous_re.continuousOn.comp (continuousOn_const.mul
            ((Complex.continuous_exp.continuousOn.comp
              (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp has (mapsTo_univ _ _)))
              (mapsTo_univ _ _)).add
            (Complex.continuous_exp.continuousOn.comp
              (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
                (continuousOn_const.sub has) (mapsTo_univ _ _)))
              (mapsTo_univ _ _)))) (mapsTo_univ _ _)
        · have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
          have hτρ : τ * ρ < 1 := by
            calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
              _ = 1 := mul_inv_cancel₀ hτ.ne'
          exact (Real.sqrt_pos.mpr (by nlinarith [mul_pos hτ hρ0])).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        have hτρ : τ * ρ < 1 := by
          calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
            _ = 1 := mul_inv_cancel₀ hτ.ne'
        exact Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)
      rw [Real.norm_eq_abs]

      dsimp [g_c]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
      have hre1 : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
          Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| ≤
          2 * M_norm := by
        calc _ ≤ ‖h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))‖ :=
            Complex.abs_re_le_norm _
          _ = ‖h ((m + 2) * n)‖ * ‖Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))‖ :=
            norm_mul _ _
          _ ≤ M_norm * (1 + 1) := by
            refine mul_le_mul (hm_bd m) ?_ (norm_nonneg _) hM_nn
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * Real.arcsin (τ * ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
          _ = 2 * M_norm := by ring
      have hexp : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) = -(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)) := by ring
      rw [hexp]
      calc 2 * ρ ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) *
            |(h ((m + 2) * n) * _).re| / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
          ≤ 2 * ρ ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) * (2 * M_norm) /
            Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by gcongr
        _ = 4 * M_norm * (ρ ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
  have hgs_int : ∀ m : ℕ, IntegrableOn (g_s m) (Ioi 3) := fun m => by
    have hα : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ) := by
      have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
      linarith
    obtain ⟨hs_m, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3) hα
    refine (hs_m.const_mul (4 * M_norm)).mono' ?_ ?_
    · have hcont : ContinuousOn (g_s m) (Ioi 3) :=
        (continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const
          fun r hr => Or.inl (by linarith [mem_Ioi.mp hr] : (0 : ℝ) < r).ne')).mul continuousOn_const
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
      rw [Real.norm_eq_abs]

      dsimp [g_s]
      rw [abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      have hre1 : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)))).re| ≤ 2 * M_norm := by
        calc _ ≤ ‖h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)))‖ := Complex.abs_re_le_norm _
          _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
          _ ≤ M_norm * (1 + 1) := by
            refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
            · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) * Complex.I by simp,
                Complex.norm_exp_ofReal_mul_I]
            · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
          _ = 2 * M_norm := by ring
      have hexp : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) = -(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)) := by ring
      rw [hexp]
      calc 2 * r ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) * |(h ((m + 2) * n) * _).re|
          ≤ 2 * r ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) * (2 * M_norm) :=
            mul_le_mul_of_nonneg_left (by simpa using hre1) (by positivity)
        _ = 4 * M_norm * r ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) := by ring
  have hgc_sum_norm : Summable (fun m : ℕ => ∫ ρ in Ioo s τ⁻¹, ‖g_c m ρ‖) := by
    have h2_sum : Summable (fun m : ℕ => (12 * M_norm) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) h2_sum
    have hα : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ) := by
      have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
      linarith
    have hbd_int : ∫ ρ in Ioo s τ⁻¹, ‖g_c m ρ‖ ≤
        4 * M_norm * ∫ ρ in Ioo s τ⁻¹, ρ ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
      have h0 : IntegrableOn (fun ρ : ℝ => 4 * M_norm *
          (ρ ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) (Ioo s τ⁻¹) :=
        (integrableOn_curved_rpow hτ hτ1 (by linarith)).const_mul _
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hgc_int m).norm h0 measurableSet_Ioo fun ρ hρ => ?_
      have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        have hτρ : τ * ρ < 1 := by
          calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
            _ = 1 := mul_inv_cancel₀ hτ.ne'
        exact Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)
      rw [Real.norm_eq_abs]

      dsimp [g_c]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
      have hre1 : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| ≤ 2 * M_norm := by
        calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
          _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
          _ ≤ M_norm * (1 + 1) := by
            refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
            · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * Real.arcsin (τ * ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
          _ = 2 * M_norm := by ring
      have hexp : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) = -(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)) := by ring
      rw [hexp]
      calc 2 * ρ ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) * |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| /
            Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
          ≤ 2 * ρ ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) * (2 * M_norm) /
            Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by gcongr
        _ = 4 * M_norm * _ := by ring
    have hpow_le := curved_pow_ge2_le hτ hτ1 hα
    have h2_le : (2 : ℝ) ^ (2 - (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) ≤ (1 / 2 : ℝ) ^ m := by
      have hexp_le : 2 - (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)) ≤ -(m : ℝ) := by
        have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
        push_cast; linarith
      calc (2 : ℝ) ^ (2 - (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)))
          ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = (1 / 2 : ℝ) ^ m := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num)]
    calc ∫ ρ in Ioo s τ⁻¹, ‖g_c m ρ‖
        ≤ 4 * M_norm * (3 * (2 : ℝ) ^ (2 - (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)))) :=
          hbd_int.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      _ ≤ 4 * M_norm * (3 * (1 / 2 : ℝ) ^ m) := by gcongr
      _ = 12 * M_norm * (1 / 2 : ℝ) ^ m := by ring
  have hgs_sum_norm : Summable (fun m : ℕ => ∫ r in Ioi (3 : ℝ), ‖g_s m r‖) := by
    have h2_sum : Summable (fun m : ℕ => (4 * M_norm) * (1 / 3 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) h2_sum
    have hα : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ) := by
      have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
      linarith
    obtain ⟨hs_m, hs_val⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3) hα
    have hbd_int : ∫ r in Ioi (3 : ℝ), ‖g_s m r‖ ≤ 4 * M_norm * ∫ r in Ioi (3 : ℝ),
        r ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hgs_int m).norm (hs_m.const_mul _) measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
      rw [Real.norm_eq_abs]

      dsimp [g_s]
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      have hre1 : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)))).re| ≤ 2 * M_norm := by
        calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
          _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
          _ ≤ M_norm * (1 + 1) := by
            refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
            · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) * Complex.I by simp,
                Complex.norm_exp_ofReal_mul_I]
            · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
          _ = 2 * M_norm := by ring
      have hexp : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) = -(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)) := by ring
      rw [hexp]
      calc 2 * r ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) * |(h ((m + 2) * n) * _).re|
          ≤ 2 * r ^ (-(((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) * (2 * M_norm) :=
            mul_le_mul_of_nonneg_left (by simpa using hre1) (by positivity)
        _ = 4 * M_norm * _ := by ring
    rw [hs_val] at hbd_int
    have hden1 : 1 ≤ ((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
      linarith
    have h3_le : (3 : ℝ) ^ (1 - (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) ≤ (1 / 3 : ℝ) ^ m := by
      have hexp_le : 1 - (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)) ≤ -(m : ℝ) := by
        have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
        push_cast; linarith
      calc (3 : ℝ) ^ (1 - (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ)))
          ≤ (3 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = (1 / 3 : ℝ) ^ m := by
            rw [← Real.rpow_natCast (1 / 3 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num)]
    calc ∫ r in Ioi (3 : ℝ), ‖g_s m r‖
        ≤ 4 * M_norm * ((3 : ℝ) ^ (1 - (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ))) /
            (((m + 2 : ℕ) : ℝ) + 1 - 1 / (n : ℝ) - 1)) := hbd_int
      _ ≤ 4 * M_norm * ((1 / 3 : ℝ) ^ m / 1) := by gcongr
      _ = 4 * M_norm * (1 / 3 : ℝ) ^ m := by rw [div_one]
  -- Pointwise equality on (s, τ⁻¹) and (3, ∞) connecting Lf to L1 + ∑' m, g m:
  have hLf_c_eq : ∀ ρ ∈ Ioo s τ⁻¹,
      (Lf ρ (Real.arcsin (τ * ρ)) + Lf ρ (Real.pi - Real.arcsin (τ * ρ))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
      ((2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
        2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
      ∑' m : ℕ, g_c m ρ := by
    intro ρ hρ
    have hρ1 : 1 < ρ := by linarith [hs2, hρ.1]
    rw [hterm_re_split hρ1 (Real.arcsin (τ * ρ)), hterm_re_split hρ1 (Real.pi - Real.arcsin (τ * ρ))]
    have hs1 : Summable (fun m : ℕ => 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
        (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ))).re) := by
      have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (2 * M_norm * ρ ^ (1 / (n : ℝ) - 1))
      refine hgeom.of_norm_bounded fun m => ?_
      have hρ0 : 0 < ρ := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hρ0.le _)]
      have hre : |(h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ))).re| ≤
          M_norm := by
        calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
          _ = ‖h ((m + 2) * n)‖ * 1 := by
            rw [norm_mul,
              show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * Real.arcsin (τ * ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          _ ≤ M_norm := by rw [mul_one]; exact hm_bd m
      have hpow : ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤
          ρ ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m := by
        have hsplit : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) = (1 / (n : ℝ) - 1) + (-((m + 2 : ℕ) : ℝ)) := by ring
        rw [hsplit, Real.rpow_add hρ0]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ0.le _)
        calc ρ ^ (-((m + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs2, hρ.1]) (neg_nonpos.mpr (Nat.cast_nonneg _))
            _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            _ = (1 / 2 : ℝ) ^ m := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)]
      calc 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re|
          ≤ 2 * (ρ ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m) * M_norm := by gcongr
        _ = 2 * M_norm * ρ ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m := by ring
    have hs2 : Summable (fun m : ℕ => 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
        (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) := by
      have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (2 * M_norm * ρ ^ (1 / (n : ℝ) - 1))
      refine hgeom.of_norm_bounded fun m => ?_
      have hρ0 : 0 < ρ := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hρ0.le _)]
      have hre : |(h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re| ≤
          M_norm := by
        calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
          _ = ‖h ((m + 2) * n)‖ * 1 := by
            rw [norm_mul,
              show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          _ ≤ M_norm := by rw [mul_one]; exact hm_bd m
      have hpow : ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤
          ρ ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m := by
        have hsplit : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) = (1 / (n : ℝ) - 1) + (-((m + 2 : ℕ) : ℝ)) := by ring
        rw [hsplit, Real.rpow_add hρ0]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ0.le _)
        calc ρ ^ (-((m + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs2, hρ.1]) (neg_nonpos.mpr (Nat.cast_nonneg _))
            _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            _ = (1 / 2 : ℝ) ^ m := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)]
      calc 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re|
          ≤ 2 * (ρ ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m) * M_norm := by gcongr
        _ = 2 * M_norm * ρ ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m := by ring
    rw [show (2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
          ∑' m : ℕ, 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
            (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ))).re) +
          (2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re +
          ∑' m : ℕ, 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
            (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) =
        (2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
          2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) +
        (∑' m : ℕ, 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
            (h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re) by
      rw [add_add_add_comm, ← hs1.tsum_add hs2]
      refine congrArg (_ + ·) (tsum_congr fun m => by rw [mul_add, Complex.add_re]; ring)]
    rw [add_div]
    congr 1
    rw [div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun m => by dsimp [g_c]; rw [div_eq_mul_inv]; ring
  -- Similarly on (3, ∞)
  have hLf_s_eq : ∀ r ∈ Ioi (3 : ℝ),
      Lf r 0 + Lf r Real.pi =
      (2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))).re +
        2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.pi : ℂ))).re) +
      ∑' m : ℕ, g_s m r := by
    intro r hr
    have hr1 : 1 < r := by linarith [mem_Ioi.mp hr]
    rw [hterm_re_split hr1 0, hterm_re_split hr1 Real.pi]
    have hs1 : Summable (fun m : ℕ => 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
        (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ))).re) := by
      have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (2 * M_norm * r ^ (1 / (n : ℝ) - 1))
      refine hgeom.of_norm_bounded fun m => ?_
      have hr0 : 0 < r := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      have hre : |(h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ))).re| ≤ M_norm := by
        calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
          _ = ‖h ((m + 2) * n)‖ * 1 := by
            rw [norm_mul, show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) * Complex.I by simp,
              Complex.norm_exp_ofReal_mul_I]
          _ ≤ M_norm := by rw [mul_one]; exact hm_bd m
      have hpow : r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤ r ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m := by
        have hsplit : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) = (1 / (n : ℝ) - 1) + (-((m + 2 : ℕ) : ℝ)) := by ring
        rw [hsplit, Real.rpow_add hr0]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
        calc r ^ (-((m + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt (lt_trans (by norm_num : (2 : ℝ) < 3) hr)) (neg_nonpos.mpr (Nat.cast_nonneg _))
            _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            _ = (1 / 2 : ℝ) ^ m := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)]
      calc 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re|
          ≤ 2 * (r ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m) * M_norm := by gcongr
        _ = 2 * M_norm * r ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m := by ring
    have hs2 : Summable (fun m : ℕ => 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
        (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ))).re) := by
      have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (2 * M_norm * r ^ (1 / (n : ℝ) - 1))
      refine hgeom.of_norm_bounded fun m => ?_
      have hr0 : 0 < r := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      have hre : |(h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ))).re| ≤ M_norm := by
        calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
          _ = ‖h ((m + 2) * n)‖ * 1 := by
            rw [norm_mul,
              show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)) =
                ((-(((m + 2 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          _ ≤ M_norm := by rw [mul_one]; exact hm_bd m
      have hpow : r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤ r ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m := by
        have hsplit : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) = (1 / (n : ℝ) - 1) + (-((m + 2 : ℕ) : ℝ)) := by ring
        rw [hsplit, Real.rpow_add hr0]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
        calc r ^ (-((m + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt (lt_trans (by norm_num : (2 : ℝ) < 3) hr)) (neg_nonpos.mpr (Nat.cast_nonneg _))
            _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            _ = (1 / 2 : ℝ) ^ m := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)]
      calc 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re|
          ≤ 2 * (r ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m) * M_norm := by gcongr
        _ = 2 * M_norm * r ^ (1 / (n : ℝ) - 1) * (1 / 2 : ℝ) ^ m := by ring
    rw [show (2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))).re +
          ∑' m : ℕ, 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
            (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ))).re) +
          (2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.pi : ℂ))).re +
          ∑' m : ℕ, 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) *
            (h ((m + 2) * n) * Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ))).re) =
        (2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))).re +
          2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.pi : ℂ))).re) +
        (∑' m : ℕ, g_s m r) by
      rw [add_add_add_comm, ← hs1.tsum_add hs2]
      refine congrArg (_ + ·) (tsum_congr fun m => by dsimp [g_s]; rw [mul_add, Complex.add_re]; ring)]
  -- Integrability of tsum g_c and tsum g_s by comparison:
  have htsum_gc_int : IntegrableOn (fun ρ : ℝ => ∑' m : ℕ, g_c m ρ) (Ioo s τ⁻¹) := by
    have h1_int := integrableOn_curved_rpow hτ hτ1 (by norm_num : (0 : ℝ) ≤ 2)
    refine MeasureTheory.Integrable.mono' (h1_int.const_mul (8 * M_norm)) ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun M ρ => ∑ m ∈ Finset.range M, g_c m ρ) ?_ ?_
      · intro M
        refine Finset.aestronglyMeasurable_fun_sum _ fun m _ => (hgc_int m).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        have hsum_g : Summable (fun m : ℕ => g_c m ρ) := by
          have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
            (4 * M_norm * ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
          refine hgeom.of_norm_bounded fun m => ?_
          have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
          have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
            have hτρ : τ * ρ < 1 := by
              calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
                _ = 1 := mul_inv_cancel₀ hτ.ne'
            exact Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)
          rw [Real.norm_eq_abs]

          dsimp [g_c]
          rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
          have hre : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| ≤ 2 * M_norm := by
            calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
              _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
              _ ≤ M_norm * (1 + 1) := by
                refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
                · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) =
                    ((-(((m + 2 : ℕ) : ℝ) * Real.arcsin (τ * ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                    Complex.norm_exp_ofReal_mul_I]
                · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
                    ((-(((m + 2 : ℕ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                    Complex.norm_exp_ofReal_mul_I]
              _ = 2 * M_norm := by ring
          have hpow : ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤ ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
            have h1 : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) ≤ -2 - (m : ℝ) := by
              have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
              push_cast; linarith
            calc ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ))
                ≤ ρ ^ (-2 - (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith [hs2, hρ.1]) h1
              _ = ρ ^ (-2 : ℝ) * ρ ^ (-(m : ℝ)) := Real.rpow_add hρ0 _ _
              _ ≤ ρ ^ (-2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hρ.1]) (neg_nonpos.mpr (Nat.cast_nonneg _)))
                    (Real.rpow_nonneg hρ0.le _)
              _ = ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
                  rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                    ← Real.rpow_neg (by norm_num)]
          calc 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re| /
                Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
              ≤ 2 * (ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m) * (2 * M_norm) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
                gcongr
            _ = 4 * M_norm * ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) * (1 / 2 : ℝ) ^ m := by ring
        exact hsum_g.hasSum.tendsto_sum_nat
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hsum_bd : Summable (fun m : ℕ => ‖g_c m ρ‖) := by
        have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          (4 * M_norm * ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
        refine hgeom.of_norm_bounded fun m => ?_
        have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
        have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
          have hτρ : τ * ρ < 1 := by
            calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
              _ = 1 := mul_inv_cancel₀ hτ.ne'
          exact Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)
        rw [norm_norm, Real.norm_eq_abs]
        dsimp [g_c]
        rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
        have hre : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| ≤ 2 * M_norm := by
          calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
            _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
            _ ≤ M_norm * (1 + 1) := by
              refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
              · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) =
                  ((-(((m + 2 : ℕ) : ℝ) * Real.arcsin (τ * ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
              · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
                  ((-(((m + 2 : ℕ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ = 2 * M_norm := by ring
        have hpow : ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤ ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          have h1 : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) ≤ -2 - (m : ℝ) := by
            have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
            push_cast; linarith
          calc ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ))
              ≤ ρ ^ (-2 - (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith [hρ.1]) h1
            _ = ρ ^ (-2 : ℝ) * ρ ^ (-(m : ℝ)) := Real.rpow_add hρ0 _ _
            _ ≤ ρ ^ (-2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hρ.1]) (neg_nonpos.mpr (Nat.cast_nonneg _)))
                  (Real.rpow_nonneg hρ0.le _)
            _ = ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)]
        calc 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re| /
              Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
            ≤ 2 * (ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m) * (2 * M_norm) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
              gcongr
          _ = 4 * M_norm * ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) * (1 / 2 : ℝ) ^ m := by ring
      have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (4 * M_norm * ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
      have hts := norm_tsum_le_tsum_norm hsum_bd
      have hts2 : ∑' m : ℕ, ‖g_c m ρ‖ ≤
          (4 * M_norm * ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
        rw [← tsum_mul_left]
        refine hsum_bd.tsum_le_tsum (fun m => ?_) hgeom
        have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
        have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
          have hτρ : τ * ρ < 1 := by
            calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
              _ = 1 := mul_inv_cancel₀ hτ.ne'
          exact Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)
        rw [Real.norm_eq_abs]
        dsimp [g_c]
        rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
        have hre : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| ≤ 2 * M_norm := by
          calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
            _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
            _ ≤ M_norm * (1 + 1) := by
              refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
              · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) =
                  ((-(((m + 2 : ℕ) : ℝ) * Real.arcsin (τ * ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
              · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
                  ((-(((m + 2 : ℕ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ = 2 * M_norm := by ring
        have hpow : ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤ ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          have h1 : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) ≤ -2 - (m : ℝ) := by
            have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
            push_cast; linarith
          calc ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ))
              ≤ ρ ^ (-2 - (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith [hρ.1]) h1
            _ = ρ ^ (-2 : ℝ) * ρ ^ (-(m : ℝ)) := Real.rpow_add hρ0 _ _
            _ ≤ ρ ^ (-2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hρ.1]) (neg_nonpos.mpr (Nat.cast_nonneg _)))
                  (Real.rpow_nonneg hρ0.le _)
            _ = ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)]
        calc 2 * ρ ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re| /
              Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
            ≤ 2 * (ρ ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m) * (2 * M_norm) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
              gcongr
          _ = 4 * M_norm * ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) * (1 / 2 : ℝ) ^ m := by ring
      have hgeom2 : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      rw [hgeom2] at hts2
      calc ‖∑' m : ℕ, g_c m ρ‖ ≤ ∑' m : ℕ, ‖g_c m ρ‖ := hts
        _ ≤ (4 * M_norm * ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) * 2 := hts2
        _ = 8 * M_norm * (ρ ^ (-2 : ℝ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
  have htsum_gs_int : IntegrableOn (fun r : ℝ => ∑' m : ℕ, g_s m r) (Ioi 3) := by
    obtain ⟨h1_int, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3) (by norm_num : (1 : ℝ) < 2)
    refine MeasureTheory.Integrable.mono' (h1_int.const_mul (8 * M_norm)) ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun M r => ∑ m ∈ Finset.range M, g_s m r) ?_ ?_
      · intro M
        refine Finset.aestronglyMeasurable_fun_sum _ fun m _ => (hgs_int m).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
        have hsum_g : Summable (fun m : ℕ => g_s m r) := by
          have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
            (4 * M_norm * r ^ (-2 : ℝ))
          refine hgeom.of_norm_bounded fun m => ?_
          rw [Real.norm_eq_abs]

          dsimp [g_s]
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
          have hre : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)))).re| ≤ 2 * M_norm := by
            calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
              _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
              _ ≤ M_norm * (1 + 1) := by
                refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
                · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) * Complex.I by simp,
                    Complex.norm_exp_ofReal_mul_I]
                · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)) =
                    ((-(((m + 2 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                    Complex.norm_exp_ofReal_mul_I]
              _ = 2 * M_norm := by ring
          have hpow : r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤ r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
            have h1 : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) ≤ -2 - (m : ℝ) := by
              have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
              push_cast; linarith
            calc r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ))
                ≤ r ^ (-2 - (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith [mem_Ioi.mp hr]) h1
              _ = r ^ (-2 : ℝ) * r ^ (-(m : ℝ)) := Real.rpow_add hr0 _ _
              _ ≤ r ^ (-2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
                  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [mem_Ioi.mp hr]) (neg_nonpos.mpr (Nat.cast_nonneg _))
              _ = r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
                  rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                    ← Real.rpow_neg (by norm_num)]
          calc 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re|
              ≤ 2 * (r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m) * (2 * M_norm) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by simpa using hre) (abs_nonneg _) (by positivity)
            _ = 4 * M_norm * r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
        exact hsum_g.hasSum.tendsto_sum_nat
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
      have hgeom := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (4 * M_norm * r ^ (-2 : ℝ))
      have hsum_bd : Summable (fun m : ℕ => ‖g_s m r‖) := by
        refine hgeom.of_norm_bounded fun m => ?_
        rw [norm_norm, Real.norm_eq_abs]
        dsimp [g_s]
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
        have hre : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)))).re| ≤ 2 * M_norm := by
          calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
            _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
            _ ≤ M_norm * (1 + 1) := by
              refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
              · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) * Complex.I by simp,
                  Complex.norm_exp_ofReal_mul_I]
              · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)) =
                  ((-(((m + 2 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ = 2 * M_norm := by ring
        have hpow : r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤ r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          have h1 : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) ≤ -2 - (m : ℝ) := by
            have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
            push_cast; linarith
          calc r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ))
              ≤ r ^ (-2 - (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith [mem_Ioi.mp hr]) h1
            _ = r ^ (-2 : ℝ) * r ^ (-(m : ℝ)) := Real.rpow_add hr0 _ _
            _ ≤ r ^ (-2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
                exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [mem_Ioi.mp hr]) (neg_nonpos.mpr (Nat.cast_nonneg _))
            _ = r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)]
        calc 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re|
            ≤ 2 * (r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m) * (2 * M_norm) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by simpa using hre) (abs_nonneg _) (by positivity)
          _ = 4 * M_norm * r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
      have hts := norm_tsum_le_tsum_norm hsum_bd
      have hts2 : ∑' m : ℕ, ‖g_s m r‖ ≤ (4 * M_norm * r ^ (-2 : ℝ)) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
        rw [← tsum_mul_left]
        refine hsum_bd.tsum_le_tsum (fun m => ?_) hgeom
        rw [Real.norm_eq_abs]
        dsimp [g_s]
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
        have hre : |(h ((m + 2) * n) * (Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) + Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)))).re| ≤ 2 * M_norm := by
          calc _ ≤ ‖h ((m + 2) * n) * _‖ := Complex.abs_re_le_norm _
            _ = ‖h ((m + 2) * n)‖ * _ := norm_mul _ _
            _ ≤ M_norm * (1 + 1) := by
              refine mul_le_mul (hm_bd m) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hM_nn
              · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) * Complex.I by simp,
                  Complex.norm_exp_ofReal_mul_I]
              · rw [show (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)) =
                  ((-(((m + 2 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ = 2 * M_norm := by ring
        have hpow : r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) ≤ r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          have h1 : 1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ) ≤ -2 - (m : ℝ) := by
            have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
            push_cast; linarith
          calc r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ))
              ≤ r ^ (-2 - (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith [mem_Ioi.mp hr]) h1
            _ = r ^ (-2 : ℝ) * r ^ (-(m : ℝ)) := Real.rpow_add hr0 _ _
            _ ≤ r ^ (-2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
                exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [mem_Ioi.mp hr]) (neg_nonpos.mpr (Nat.cast_nonneg _))
            _ = r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                  ← Real.rpow_neg (by norm_num)]
        calc 2 * r ^ (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) * |(h ((m + 2) * n) * _).re|
            ≤ 2 * (r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m) * (2 * M_norm) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by simpa using hre) (abs_nonneg _) (by positivity)
          _ = 4 * M_norm * r ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
      have hgeom2 : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      rw [hgeom2] at hts2
      calc ‖∑' m : ℕ, g_s m r‖ ≤ ∑' m : ℕ, ‖g_s m r‖ := hts
        _ ≤ 8 * M_norm * r ^ (-2 : ℝ) := by linarith
  -- Integrability conclusions:
  have hint_main_c : IntegrableOn (fun ρ : ℝ => (Lf ρ (Real.arcsin (τ * ρ)) + Lf ρ (Real.pi - Real.arcsin (τ * ρ))) /
      Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) :=
    (hL1_int_c.add htsum_gc_int).congr_fun (fun ρ hρ => (hLf_c_eq ρ hρ).symm) measurableSet_Ioo
  have hint_main_s : IntegrableOn (fun r : ℝ => Lf r 0 + Lf r Real.pi) (Ioi 3) :=
    (hL1_int_s.add htsum_gs_int).congr_fun (fun r hr => (hLf_s_eq r hr).symm) measurableSet_Ioi
  refine ⟨hint_main_c, hint_main_s, ?_⟩
  -- Swap sums and bound L1 and Ltail:
  have hL1_bd : ∫ ρ in Ioo s τ⁻¹,
      (2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
        2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) /
      Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) := by
    have hsb := s_bounds hτ hτ1
    obtain ⟨hb_int, hb_le⟩ := beta_L1_bound (s := s) hn hτ (by linarith [hsb.1]) (hsb.2.1.trans (hsb.2.2.1.trans hsb.2.2.2.1))
    have hpt : ∀ ρ ∈ Ioo s τ⁻¹,
        (2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
          2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
        (4 * ‖h n‖) * (τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
      have hτρ0 : 0 < τ * ρ := mul_pos hτ hρ0
      have hτρ1 : τ * ρ < 1 := by
        calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
          _ = 1 := mul_inv_cancel₀ hτ.ne'
      have hphase := sym_phase_decomp 1 (Real.arcsin (τ * ρ))
      have hsin : |Real.sin (Real.arcsin (τ * ρ))| = τ * ρ := by
        rw [Real.sin_arcsin (by linarith) hτρ1.le, abs_of_pos hτρ0]
      have hph_bd : ‖Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
          Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))‖ ≤ 2 * (τ * ρ) := by
        simpa [show symConst 1 = 0 by exact if_neg (by decide), hsin] using hphase.2
      have hre_bd : (h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
          Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re ≤
          2 * ‖h n‖ * τ * ρ := by
        calc (h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re
            ≤ ‖h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
                Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ = ‖h n‖ * ‖Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
                Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))‖ := norm_mul _ _
          _ ≤ ‖h n‖ * (2 * (τ * ρ)) := mul_le_mul_of_nonneg_left hph_bd (norm_nonneg _)
          _ = 2 * ‖h n‖ * τ * ρ := by ring
      have hfact : 2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ))).re +
          2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))).re =
          2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * (Complex.exp (-Complex.I * (Real.arcsin (τ * ρ) : ℂ)) +
            Complex.exp (-Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re := by
        rw [mul_add, Complex.add_re]; ring
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hpow_ρ : ρ ^ (1 / (n : ℝ) - 2) * ρ = ρ ^ (1 / (n : ℝ) - 1) := by
        conv_rhs => rw [show 1 / (n : ℝ) - 1 = (1 / (n : ℝ) - 2) + 1 by ring, Real.rpow_add hρ0, Real.rpow_one]
      rw [hfact]
      calc 2 * ρ ^ (1 / (n : ℝ) - 2) * (h n * _).re / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
          ≤ 2 * ρ ^ (1 / (n : ℝ) - 2) * (2 * ‖h n‖ * τ * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hre_bd (mul_nonneg (by norm_num) (Real.rpow_nonneg hρ0.le _)))
              hsq_pos.le
        _ = (4 * ‖h n‖) * (τ * (ρ ^ (1 / (n : ℝ) - 2) * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
        _ = (4 * ‖h n‖) * (τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by rw [hpow_ρ]
    have hmono := setIntegral_mono_on hL1_int_c (hb_int.const_mul _) measurableSet_Ioo hpt
    rw [integral_const_mul] at hmono
    have hn_0 : ‖h n‖ ≤ M_norm := by simpa [M_norm, Real.sqrt_div (Nat.cast_nonneg n)] using hnorm_le 0
    have hconst_le : 4 * M_norm * (2 * (n : ℝ) + 3) ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have hsq : (4 * M_norm * (2 * (n : ℝ) + 3)) ^ 2 ≤ (8 * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
        have hM2 : M_norm ^ 2 = (n : ℝ) / Real.pi := Real.sq_sqrt (by positivity)
        have hn3_sq : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h1 : (4 * M_norm * (2 * (n : ℝ) + 3)) ^ 2 = 16 * ((n : ℝ) / Real.pi) * (2 * (n : ℝ) + 3) ^ 2 := by
          rw [mul_pow, mul_pow, hM2]; ring
        have h2 : (8 * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 64 * (n : ℝ) ^ 3 := by
          rw [mul_pow, hn3_sq]; norm_num
        rw [h1, h2]
        have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hdiv3 : (n : ℝ) / Real.pi ≤ (n : ℝ) / 3 :=
          div_le_div_of_nonneg_left hn_pos.le (by norm_num) hpi3.le
        have h2n3 : 2 * (n : ℝ) + 3 ≤ (5 / 2 : ℝ) * (n : ℝ) := by linarith
        calc 16 * ((n : ℝ) / Real.pi) * (2 * (n : ℝ) + 3) ^ 2
            ≤ 16 * ((n : ℝ) / 3) * ((5 / 2 : ℝ) * (n : ℝ)) ^ 2 := by gcongr
          _ = (100 / 3 : ℝ) * (n : ℝ) ^ 3 := by ring
          _ ≤ 64 * (n : ℝ) ^ 3 := by gcongr; norm_num
      have hnn1 : 0 ≤ 4 * M_norm * (2 * (n : ℝ) + 3) := by positivity
      have hnn2 : 0 ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      nlinarith
    have hnn_int : 0 ≤ ∫ ρ in Ioo s τ⁻¹, τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) :=
      setIntegral_nonneg measurableSet_Ioo fun ρ hρ =>
        div_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (by linarith [hs2, hρ.1]) _)) (Real.sqrt_nonneg _)
    calc ∫ ρ in Ioo s τ⁻¹, _
        ≤ (4 * ‖h n‖) * ∫ ρ in Ioo s τ⁻¹, τ * ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := hmono
      _ ≤ (4 * M_norm) * ((2 * (n : ℝ) + 3) * τ ^ (1 - 1 / (n : ℝ))) := by
          gcongr
      _ = (4 * M_norm * (2 * (n : ℝ) + 3)) * τ ^ (1 - 1 / (n : ℝ)) := by ring
      _ ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) := by gcongr
  -- Termwise bound on Ltail:
  have hdiff_tail : (∑' m : ℕ, ∫ ρ in Ioo s τ⁻¹, g_c m ρ) - (∑' m : ℕ, ∫ r in Ioi (3 : ℝ), g_s m r) ≤
      10 * (n : ℝ) ^ 2 * τ := by
    have hsum_c : Summable (fun m : ℕ => ∫ ρ in Ioo s τ⁻¹, g_c m ρ) :=
      hgc_sum_norm.of_norm_bounded fun m => norm_integral_le_integral_norm _
    have hsum_s : Summable (fun m : ℕ => ∫ r in Ioi (3 : ℝ), g_s m r) :=
      hgs_sum_norm.of_norm_bounded fun m => norm_integral_le_integral_norm _
    rw [← hsum_c.tsum_sub hsum_s]
    let B : ℕ → ℝ := fun m => M_norm * (48 * (1 / 2 : ℝ) ^ m + 16 * ((m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) * τ
    have hB_sum : Summable B := by
      have h1 : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 : Summable (fun m : ℕ => ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) := by
        have htel : ∀ M : ℕ, ∑ m ∈ Finset.range M, (m : ℝ) * (1 / 2 : ℝ) ^ m ≤ 2 := by
          intro M
          have hsub : ∀ m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ m =
              2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m - 2 * (((m + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
            intro m; push_cast; ring
          simp_rw [hsub]
          rw [Finset.sum_range_sub' (fun m => 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) M]
          have hnn : 0 ≤ 2 * ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M := by positivity
          norm_num; linarith
        have hm_sum : Summable (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ m) :=
          summable_of_sum_range_le (fun _ => by positivity) htel
        have heq : (fun m : ℕ => ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) =
            (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ m) := by
          ext m; ring
        rw [heq]
        exact hm_sum.add (h1.mul_left 2)
      have heqB : B = fun m : ℕ => M_norm * τ * (48 * (1 / 2 : ℝ) ^ m + 16 * (((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m)) := by
        ext m; dsimp [B]; push_cast; ring
      rw [heqB]
      exact ((h1.mul_left 48).add (h2.mul_left 16)).mul_left _
    have hterm_bd : ∀ m : ℕ,
        (∫ ρ in Ioo s τ⁻¹, g_c m ρ) - (∫ r in Ioi (3 : ℝ), g_s m r) ≤ B m := by
      intro m
      let k : ℕ := m + 2
      have hk2 : 2 ≤ k := by omega
      let a_m : ℂ := h (k * n)
      let sym_k : ℝ := symConst (k : ℤ)
      have hsym_bd : |sym_k| ≤ 2 := by
        dsimp [sym_k, symConst]; split_ifs <;> norm_num
      have hre_sym : |(a_m * (sym_k : ℂ)).re| ≤ 2 * M_norm := by
        calc _ ≤ ‖a_m * (sym_k : ℂ)‖ := Complex.abs_re_le_norm _
          _ = ‖a_m‖ * |sym_k| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ M_norm * 2 := mul_le_mul (hm_bd m) hsym_bd (abs_nonneg _) hM_nn
          _ = 2 * M_norm := by ring
      let α₁ : ℝ := (k : ℝ) + 1 - 1 / (n : ℝ)
      let α₂ : ℝ := (k : ℝ) - 1 / (n : ℝ)
      have hα₁ : 17 / 6 ≤ α₁ := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
        dsimp [α₁]; linarith
      have hα₂ : 2 ≤ α₂ + 1 / 6 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
        dsimp [α₂]; linarith
      -- Wait: for k = 2, α₂ = 2 - 1/n < 2! Note we can integrate ρ^(-α₂) on (s, τ⁻¹) for α₂ ≥ 2 - 1/6 directly or with curved_pow_n_le!
      -- Specifically for k = 2, α₂ = 2 - 1/n ≥ 1 + 5/6 ≥ 1 + 3/n (with curved_pow_n_le or direct 2-piece)!
      -- Wait: let's prove 11/6 ≤ α₂ gives ∫_s^{τ⁻¹} ρ^(-α₂)/sqrt(...) ≤ 4 * (1/2)^m cleanly!
      have hα₂_nn : 0 ≤ α₂ := by linarith
      have hsb := s_bounds hτ hτ1
      have hphase_int : ∫ ρ in Ioo s τ⁻¹, ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 4 * (1 / 2 : ℝ) ^ m := by
        rw [setIntegral_Ioo_split (by linarith [hsb.2.1, hsb.2.2.1]) hsb.2.2.2.1.le
          (integrableOn_curved_rpow hτ hτ1 hα₂_nn)]
        have hsub1 : ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 3 * (1 / 2 : ℝ) ^ m := by
          obtain ⟨hioi_int, hioi_val⟩ := integrableOn_Ioi_rpow_neg (by linarith : 0 < s)
            (by
              have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
              have hn_r : 1 / (n : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
              dsimp [α₂]; linarith [hk_r, hn_r] : 1 < α₂)
          have hbd1 : ∀ ρ ∈ Ioo s (2 * τ)⁻¹, ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 2 * ρ ^ (-α₂) := by
            intro ρ hρ
            have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
            have hτρ : τ * ρ < 1 / 2 := by
              calc τ * ρ < τ * (2 * τ)⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
                _ = 1 / 2 := by field_simp [hτ.ne']
            have hsq : 1 / 2 ≤ Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
              exact Real.le_sqrt_of_sq_le (by nlinarith [hτρ, mul_pos hτ hρ0])
            rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsq)]
            nlinarith [Real.rpow_nonneg hρ0.le (-α₂)]
          have hmono1 : ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
              2 * ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α₂) := by
            rw [← integral_const_mul]
            exact setIntegral_mono_on
              ((integrableOn_curved_rpow hτ hτ1 hα₂_nn).mono_set (Ioo_subset_Ioo_right hsb.2.2.2.1.le))
              ((hioi_int.mono_set fun x hx => hx.1).const_mul 2) measurableSet_Ioo hbd1
          have hsub_s : ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α₂) ≤ s ^ (1 - α₂) / (α₂ - 1) := by
            have hsub := setIntegral_mono_set hioi_int
              (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
                Real.rpow_nonneg (lt_trans (by linarith : 0 < s) hx).le (-α₂))
              (Eventually.of_forall (fun x hx => hx.1 : Ioo s (2 * τ)⁻¹ ⊆ Ioi s))
            exact hsub.trans_eq hioi_val
          have hs_le : s ^ (1 - α₂) ≤ (1 / 2 : ℝ) ^ m := by
            have hexp : 1 - α₂ ≤ -(m : ℝ) := by
              have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
              dsimp [α₂, k]; push_cast; linarith
            calc s ^ (1 - α₂) ≤ (2 : ℝ) ^ (1 - α₂) := Real.rpow_le_rpow_of_nonpos (by norm_num) hs2 (by linarith)
              _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
              _ = (1 / 2 : ℝ) ^ m := by
                  rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                    ← Real.rpow_neg (by norm_num)]
          have hden : 5 / 6 ≤ α₂ - 1 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
            dsimp [α₂]; linarith
          calc ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
              ≤ 2 * ∫ ρ in Ioo s (2 * τ)⁻¹, ρ ^ (-α₂) := hmono1
            _ ≤ 2 * (s ^ (1 - α₂) / (α₂ - 1)) := by gcongr
            _ ≤ 2 * ((1 / 2 : ℝ) ^ m / (5 / 6 : ℝ)) := by gcongr
            _ = (12 / 5 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
            _ ≤ 3 * (1 / 2 : ℝ) ^ m := by gcongr; norm_num
        have hsub2 : ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ (1 / 2 : ℝ) ^ m := by
          obtain ⟨hinv_int, hinv_le⟩ := integrableOn_Ioo_inv_sqrt (s := (2 * τ)⁻¹) hτ (by positivity) hsb.2.2.2.1
          have h2τ_le : (2 * τ) ^ α₂ ≤ (1 / 2 : ℝ) * τ * (1 / 2 : ℝ) ^ m := by
            have h1 : (2 * τ) ^ α₂ ≤ (2 * τ) ^ ((m : ℝ) + 1 + 5 / 6) := by
              have hlt1 : 2 * τ ≤ 1 := by linarith
              have hexp : (m : ℝ) + 1 + 5 / 6 ≤ α₂ := by
                have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
                dsimp [α₂, k]; push_cast; linarith
              exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1 hexp
            have heq : (2 * τ) ^ ((m : ℝ) + 1 + 5 / 6) = (2 * τ) ^ (11 / 6 : ℝ) * (2 * τ) ^ (m : ℝ) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; ring
            rw [heq] at h1
            have h11 : (2 * τ) ^ (11 / 6 : ℝ) ≤ (1 / 2 : ℝ) * τ := by
              have h3 : (2 * τ) ^ (11 / 6 : ℝ) ≤ (2 * τ) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by norm_num)
              have h4 : (2 * τ) ^ (3 / 2 : ℝ) ≤ (1 / 2 : ℝ) * τ := by
                have hsq2 : ((2 * τ) ^ (3 / 2 : ℝ)) ^ 2 = 8 * τ ^ 3 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; ring
                have hsq1 : ((1 / 2 : ℝ) * τ) ^ 2 = (1 / 4 : ℝ) * τ ^ 2 := by ring
                nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * τ) (3 / 2 : ℝ), sq_nonneg τ]
              exact h3.trans h4
            have hm_le : (2 * τ) ^ (m : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
              rw [← Real.rpow_natCast (1 / 2 : ℝ) m]
              exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
            exact h1.trans (mul_le_mul h11 hm_le (by positivity) (by positivity))
          have hbd2 : ∀ ρ ∈ Ioo (2 * τ)⁻¹ τ⁻¹,
              ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
                ((1 / 2 : ℝ) * τ * (1 / 2 : ℝ) ^ m) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by
            intro ρ hρ
            have hpow : ρ ^ (-α₂) ≤ (2 * τ) ^ α₂ := by
              calc ρ ^ (-α₂) ≤ ((2 * τ)⁻¹) ^ (-α₂) :=
                    Real.rpow_le_rpow_of_nonpos (by positivity) hρ.1.le (by linarith)
                _ = (2 * τ) ^ α₂ := by
                    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hpow.trans h2τ_le) (by positivity)
          have hinv_sub := hinv_int.const_mul ((1 / 2 : ℝ) * τ * (1 / 2 : ℝ) ^ m)
          have hmono := setIntegral_mono_on
            ((integrableOn_curved_rpow hτ hτ1 (by linarith)).mono_set (Ioo_subset_Ioo (by linarith) le_rfl))
            hinv_sub measurableSet_Ioo hbd2
          rw [integral_const_mul] at hmono
          have hmono_inv : ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ ≤ 2 * τ⁻¹ := hinv_le
          calc ∫ ρ in Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
              ≤ ((1 / 2 : ℝ) * τ * (1 / 2 : ℝ) ^ m) * (2 * τ⁻¹) :=
                hmono.trans (mul_le_mul_of_nonneg_left hmono_inv (by positivity))
            _ = (1 / 2 : ℝ) ^ m := by field_simp [hτ.ne']
        linarith
      -- Now split g_c m and g_s m into symConst part and phase-error part!
      have hsplit_gc : ∀ ρ ∈ Ioo s τ⁻¹,
          g_c m ρ =
            (2 * (a_m * (sym_k : ℂ)).re) * (ρ ^ (-α₁) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
            (2 * ρ ^ (-α₁) * (a_m * ((Complex.exp (-Complex.I * (k : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
              (sym_k : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        intro ρ _
        have hre_id : (a_m * (Complex.exp (-Complex.I * (k : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
            Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re =
            (a_m * (sym_k : ℂ)).re +
            (a_m * ((Complex.exp (-Complex.I * (k : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
              (sym_k : ℂ))).re := by
          rw [← Complex.add_re, ← mul_add, add_sub_cancel]
        have hexp_eq : (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) = -α₁ := by
          dsimp [α₁, k]; push_cast; ring
        have hk_eq : ((m + 2 : ℕ) : ℂ) = (k : ℂ) := rfl
        have ha_eq : h ((m + 2) * n) = a_m := rfl
        dsimp [g_c]
        rw [hk_eq, ha_eq, hexp_eq, hre_id]; ring
      have hgs_eq : ∀ r ∈ Ioi (3 : ℝ),
          g_s m r = (2 * (a_m * (sym_k : ℂ)).re) * r ^ (-α₁) := by
        intro r _
        have h0 := (sym_phase_decomp (k : ℤ) 0).1
        have hsum0 : Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (0 : ℂ)) +
            Complex.exp (-Complex.I * ((m + 2 : ℕ) : ℂ) * (Real.pi : ℂ)) = (sym_k : ℂ) := by
          simpa [sym_k, k] using h0
        have hexp2 : (1 / (n : ℝ) - 1 - ((m + 2 : ℕ) : ℝ)) = -α₁ := by
          dsimp [α₁, k]; push_cast; ring
        have ha_eq : h ((m + 2) * n) = a_m := rfl
        dsimp [g_s]
        rw [ha_eq, hsum0, hexp2]; ring
      have hsym_c_int : IntegrableOn (fun ρ : ℝ => (2 * (a_m * (sym_k : ℂ)).re) *
          (ρ ^ (-α₁) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) (Ioo s τ⁻¹) :=
        (integrableOn_curved_rpow hτ hτ1 (by linarith)).const_mul _
      have herr_c_int : IntegrableOn (fun ρ : ℝ => (2 * ρ ^ (-α₁) *
          (a_m * ((Complex.exp (-Complex.I * (k : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
            Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
            (sym_k : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
        have hcon : ∀ ρ ∈ Ioo s τ⁻¹, _ = _ := fun ρ hρ => sub_eq_iff_eq_add'.mpr (hsplit_gc ρ hρ)
        exact ((hgc_int m).sub hsym_c_int).congr_fun hcon measurableSet_Ioo
      have hsym_sub_bd : |(∫ ρ in Ioo s τ⁻¹, (2 * (a_m * (sym_k : ℂ)).re) *
          (ρ ^ (-α₁) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) -
          ∫ r in Ioi (3 : ℝ), g_s m r| ≤ M_norm * 48 * (1 / 2 : ℝ) ^ m * τ := by
        rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hgs_eq, integral_const_mul,
          ← mul_sub, abs_mul, abs_mul, abs_of_pos two_pos]
        have hdec := curved_sub_straight_decay hτ hτ1 (by linarith : 2 ≤ α₁)
        have hif_le : (if α₁ ≤ 17 / 6 then (1 : ℝ) else (2 : ℝ) ^ (2 - α₁)) ≤ (1 / 2 : ℝ) ^ m := by
          split_ifs with hle
          · have hm0 : m = 0 := by
              by_contra hmn
              have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hmn
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
              have hn6 : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
              dsimp [α₁] at hle; linarith
            rw [hm0]; norm_num
          · have hexp : 2 - α₁ ≤ -(m : ℝ) := by
              have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
              dsimp [α₁, k]; push_cast; linarith
            calc (2 : ℝ) ^ (2 - α₁) ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
              _ = (1 / 2 : ℝ) ^ m := by
                  rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
                    ← Real.rpow_neg (by norm_num)]
        calc (2 : ℝ) * |(a_m * (sym_k : ℂ)).re| *
              |(∫ ρ in Ioo s τ⁻¹, ρ ^ (-α₁) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) - ∫ r in Ioi (3 : ℝ), r ^ (-α₁)|
            ≤ (2 : ℝ) * (2 * M_norm) * (12 * (if α₁ ≤ 17 / 6 then 1 else (2 : ℝ) ^ (2 - α₁)) * τ) := by
              gcongr
          _ ≤ (2 : ℝ) * (2 * M_norm) * (12 * (1 / 2 : ℝ) ^ m * τ) := by gcongr
          _ = M_norm * 48 * (1 / 2 : ℝ) ^ m * τ := by ring
      have herr_bd : |∫ ρ in Ioo s τ⁻¹, (2 * ρ ^ (-α₁) *
          (a_m * ((Complex.exp (-Complex.I * (k : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
            Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
            (sym_k : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)| ≤
          M_norm * 16 * (k : ℝ) * (1 / 2 : ℝ) ^ m * τ := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom : IntegrableOn (fun ρ : ℝ => (4 * M_norm * (k : ℝ) * τ) *
            (ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) (Ioo s τ⁻¹) :=
          (integrableOn_curved_rpow hτ hτ1 (by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left one_pos.le (by norm_num) (by exact_mod_cast hn)
            dsimp [α₂]; linarith)).const_mul _
        have hpt : ∀ ρ ∈ Ioo s τ⁻¹,
            ‖(2 * ρ ^ (-α₁) *
              (a_m * ((Complex.exp (-Complex.I * (k : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
                Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
                (sym_k : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)‖ ≤
            (4 * M_norm * (k : ℝ) * τ) * (ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
          intro ρ hρ
          have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
          have hτρ0 : 0 < τ * ρ := mul_pos hτ hρ0
          have hτρ1 : τ * ρ < 1 := by
            calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
              _ = 1 := mul_inv_cancel₀ hτ.ne'
          have hphase := sym_phase_decomp (k : ℤ) (Real.arcsin (τ * ρ))
          have hsin : |Real.sin (Real.arcsin (τ * ρ))| = τ * ρ := by
            rw [Real.sin_arcsin (by linarith) hτρ1.le, abs_of_pos hτρ0]
          have hph_bd : ‖(Complex.exp (-Complex.I * (k : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
              (sym_k : ℂ)‖ ≤ 2 * (k : ℝ) * (τ * ρ) := by
            simpa [sym_k, Int.natAbs_natCast, hsin] using hphase.2
          have hre_bd : |(a_m * ((Complex.exp (-Complex.I * (k : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
              (sym_k : ℂ))).re| ≤ 2 * M_norm * (k : ℝ) * τ * ρ := by
            calc _ ≤ ‖a_m * _‖ := Complex.abs_re_le_norm _
              _ = ‖a_m‖ * ‖_‖ := norm_mul _ _
              _ ≤ M_norm * (2 * (k : ℝ) * (τ * ρ)) := mul_le_mul (hm_bd m) hph_bd (norm_nonneg _) hM_nn
              _ = 2 * M_norm * (k : ℝ) * τ * ρ := by ring
          have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
          have hpow_eq : ρ ^ (-α₁) * ρ = ρ ^ (-α₂) := by
            conv_rhs => rw [show -α₂ = -α₁ + 1 by dsimp [α₁, α₂]; ring, Real.rpow_add hρ0, Real.rpow_one]
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
          calc 2 * ρ ^ (-α₁) * |(a_m * _).re| / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
              ≤ 2 * ρ ^ (-α₁) * (2 * M_norm * (k : ℝ) * τ * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
                gcongr
            _ = (4 * M_norm * (k : ℝ) * τ) * ((ρ ^ (-α₁) * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
            _ = (4 * M_norm * (k : ℝ) * τ) * (ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by rw [hpow_eq]
        have hmono := setIntegral_mono_on herr_c_int.norm hdom measurableSet_Ioo hpt
        rw [integral_const_mul] at hmono
        calc ∫ ρ in Ioo s τ⁻¹, ‖_‖
            ≤ (4 * M_norm * (k : ℝ) * τ) * ∫ ρ in Ioo s τ⁻¹, ρ ^ (-α₂) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := hmono
          _ ≤ (4 * M_norm * (k : ℝ) * τ) * (4 * (1 / 2 : ℝ) ^ m) := by gcongr
          _ = M_norm * 16 * (k : ℝ) * (1 / 2 : ℝ) ^ m * τ := by ring
      rw [setIntegral_congr_fun measurableSet_Ioo hsplit_gc, integral_add hsym_c_int herr_c_int]
      have h1 : _ ≤ M_norm * 48 * (1 / 2 : ℝ) ^ m * τ := (le_abs_self _).trans hsym_sub_bd
      have h2 : _ ≤ M_norm * 16 * (k : ℝ) * (1 / 2 : ℝ) ^ m * τ := (le_abs_self _).trans herr_bd
      dsimp [B, k] at *
      linarith
    have hsum_B_le : ∑' m : ℕ, B m ≤ 10 * (n : ℝ) ^ 2 * τ := by
      have h1_val : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have htel : ∀ M : ℕ, ∑ m ∈ Finset.range M, (m : ℝ) * (1 / 2 : ℝ) ^ m ≤ 2 := by
        intro M
        have hsub : ∀ m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ m =
            2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m - 2 * (((m + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
          intro m; push_cast; ring
        simp_rw [hsub]
        rw [Finset.sum_range_sub' (fun m => 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) M]
        have hnn : 0 ≤ 2 * ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M := by positivity
        norm_num; linarith
      have hm_sum : Summable (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ m) :=
        summable_of_sum_range_le (fun _ => by positivity) htel
      have hm_val : ∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ m ≤ 2 := hm_sum.tsum_le_of_sum_range_le htel
      have h1_sum : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2_sum : Summable (fun m : ℕ => ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) :=
        (hm_sum.add (h1_sum.mul_left 2)).congr fun m => by ring
      have h2_val : ∑' m : ℕ, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m ≤ 6 := by
        have heq : (fun m : ℕ => ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m) =
            (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ m) := by ext m; ring
        rw [heq, hm_sum.tsum_add (h1_sum.mul_left 2), tsum_mul_left, h1_val]
        linarith
      have heqB : B = fun m : ℕ => (M_norm * τ) * (48 * (1 / 2 : ℝ) ^ m + 16 * (((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m)) := by
        ext m; dsimp [B]; push_cast; ring
      rw [heqB, tsum_mul_left, (h1_sum.mul_left 48).tsum_add (h2_sum.mul_left 16), tsum_mul_left,
        tsum_mul_left, h1_val]
      have hconst192 : M_norm * 192 ≤ 10 * (n : ℝ) ^ 2 := by
        have hsq : (M_norm * 192) ^ 2 ≤ (10 * (n : ℝ) ^ 2) ^ 2 := by
          have hM2 : M_norm ^ 2 = (n : ℝ) / Real.pi := Real.sq_sqrt (by positivity)
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hdiv3 : (n : ℝ) / Real.pi ≤ (n : ℝ) / 3 :=
            div_le_div_of_nonneg_left hn_pos.le (by norm_num) hpi3.le
          have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hn4 : 216 * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
            have hn3 : (216 : ℝ) ≤ (n : ℝ) ^ 3 := by
              calc (216 : ℝ) = (6 : ℝ) ^ 3 := by norm_num
                _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn6 3
            nlinarith
          rw [mul_pow, mul_pow, hM2]
          calc ((n : ℝ) / Real.pi) * 192 ^ 2 ≤ ((n : ℝ) / 3) * 192 ^ 2 := by gcongr
            _ = 12288 * (n : ℝ) := by norm_num; ring
            _ ≤ 100 * (n : ℝ) ^ 4 := by linarith
            _ = 10 ^ 2 * ((n : ℝ) ^ 2) ^ 2 := by ring
        have hnn1 : 0 ≤ M_norm * 192 := by positivity
        have hnn2 : 0 ≤ 10 * (n : ℝ) ^ 2 := by positivity
        nlinarith
      have hsum_le1 : 48 * 2 + 16 * ∑' m : ℕ, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m ≤ 192 := by linarith [h2_val]
      calc (M_norm * τ) * (48 * 2 + 16 * ∑' m : ℕ, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m)
          ≤ (M_norm * τ) * 192 := by gcongr
        _ = (M_norm * 192) * τ := by ring
        _ ≤ (10 * (n : ℝ) ^ 2) * τ := by gcongr
    exact (hsum_c.sub hsum_s).tsum_le_tsum hterm_bd hB_sum |>.trans hsum_B_le
  have hswap_c : ∫ ρ in Ioo s τ⁻¹, ∑' m : ℕ, g_c m ρ = ∑' m : ℕ, ∫ ρ in Ioo s τ⁻¹, g_c m ρ :=
    (integral_tsum_of_summable_integral_norm hgc_int hgc_sum_norm).symm
  have hswap_s : ∫ r in Ioi (3 : ℝ), ∑' m : ℕ, g_s m r = ∑' m : ℕ, ∫ r in Ioi (3 : ℝ), g_s m r :=
    (integral_tsum_of_summable_integral_norm hgs_int hgs_sum_norm).symm
  rw [setIntegral_congr_fun measurableSet_Ioo hLf_c_eq, integral_add hL1_int_c htsum_gc_int, hswap_c,
    setIntegral_congr_fun measurableSet_Ioi hLf_s_eq, integral_add hL1_int_s htsum_gs_int, hswap_s]
  have hL1_s0 : ∫ r in Ioi (3 : ℝ),
      (2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))).re +
        2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.pi : ℂ))).re) = 0 := by
    have hzero : ∀ r ∈ Ioi (3 : ℝ),
        2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))).re +
          2 * r ^ (1 / (n : ℝ) - 2) * (h n * Complex.exp (-Complex.I * (Real.pi : ℂ))).re = 0 := by
      intro r _
      have hphase0 := (sym_phase_decomp 1 0).1
      have hsym0 : symConst 1 = 0 := if_neg (by decide)
      rw [hsym0, Complex.ofReal_zero] at hphase0
      have hsum : Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) + Complex.exp (-Complex.I * (Real.pi : ℂ)) = 0 := by
        simpa using hphase0
      rw [← mul_add, ← Complex.add_re, ← mul_add, hsum, mul_zero, Complex.zero_re, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
  rw [hL1_s0, zero_add]
  linarith

set_option maxHeartbeats 800000 in
lemma curved_q_bound {n : ℕ} (hn : 6 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (h : ℕ → ℂ) (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    let Qf : ℝ → ℝ → ℝ := fun ρ θ =>
      ρ ^ (1 / (n : ℝ) - 1) * ∑ r : Fin n, ‖W_res h n ρ θ r‖ ^ 2
    IntegrableOn (fun ρ : ℝ => (Qf ρ (Real.arcsin (τ * ρ)) + Qf ρ (Real.pi - Real.arcsin (τ * ρ))) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) ∧
      IntegrableOn (fun r : ℝ => Qf r 0 + Qf r Real.pi) (Ioi 3) ∧
      (∫ ρ in Ioo s τ⁻¹, (Qf ρ (Real.arcsin (τ * ρ)) + Qf ρ (Real.pi - Real.arcsin (τ * ρ))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
        (∫ r in Ioi (3 : ℝ), Qf r 0 + Qf r Real.pi) ≤ 17 * (n : ℝ) ^ 2 * τ := by
  intro s Qf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hs2, hs3, _, _, _⟩ := s_bounds hτ hτ1
  have hW_int_c : ∀ r : Fin n, IntegrableOn (fun ρ : ℝ =>
      (ρ ^ (1 / (n : ℝ) - 1) * (‖W_res h n ρ (Real.arcsin (τ * ρ)) r‖ ^ 2 +
        ‖W_res h n ρ (Real.pi - Real.arcsin (τ * ρ)) r‖ ^ 2)) /
      Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
    intro r
    obtain ⟨C, hC_nn, hC_bd⟩ := W_res_norm_le hn h hsumm r
    have hα : 0 ≤ 1 + 3 / (n : ℝ) := by positivity
    have hdom := (integrableOn_curved_rpow hτ hτ1 hα).const_mul (2 * C ^ 2)
    refine hdom.mono' ?_ ?_
    · have hmeas_W : ∀ (φ : ℝ → ℝ), ContinuousOn φ (Ioo s τ⁻¹) →
          AEStronglyMeasurable (fun ρ : ℝ => W_res h n ρ (φ ρ) r) (volume.restrict (Ioo s τ⁻¹)) := by
        intro φ hφ
        refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun M ρ => ∑ m ∈ Finset.range M,
            h ((r : ℕ) + m * n + 2) *
              ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * φ ρ / (n : ℝ) : ℝ) : ℂ))) ?_ ?_
        · intro M
          refine Finset.aestronglyMeasurable_fun_sum _ fun m _ => ?_
          have hcont : ContinuousOn (fun ρ : ℝ => h ((r : ℕ) + m * n + 2) *
              ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * φ ρ / (n : ℝ) : ℝ) : ℂ)))
              (Ioo s τ⁻¹) := by
            refine (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
              (ContinuousOn.rpow continuousOn_id continuousOn_const fun ρ hρ => Or.inl (by linarith [hs2, hρ.1] : (0 : ℝ) < ρ).ne')
              (mapsTo_univ _ _))).mul ?_
            exact Complex.continuous_exp.continuousOn.comp
              (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
                (((continuousOn_const.mul hφ).div_const (n : ℝ))) (mapsTo_univ _ _)))
              (mapsTo_univ _ _)
          exact hcont.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
          have hρ1 : 1 < ρ := by linarith [hs2, hρ.1]
          have hρ0 : 0 < ρ := by linarith
          have hs_abs := summable_tail_series h hn hsumm hρ1
          have hn_pos' : 0 < n := by omega
          have hs_m : Summable (fun m : ℕ =>
              h ((r : ℕ) + m * n + 2) *
                ((ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * φ ρ / (n : ℝ) : ℝ) : ℂ))) := by
            have h1 := ((finProdNatEquiv hn_pos').summable_iff.mpr hs_abs).comp_injective
              (fun m₁ m₂ heq => by simpa using congrArg Prod.snd heq : Function.Injective (fun m : ℕ => (r, m)))
            have h1' : Summable (fun m : ℕ =>
                ‖h ((r : ℕ) + m * n + 2)‖ * ρ ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ)))) := by
              simpa [Function.comp_def, finProdNatEquiv] using h1
            refine h1'.of_norm_bounded fun m => ?_
            have hce : ‖Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * φ ρ / (n : ℝ) : ℝ) : ℂ))‖ = 1 := by
              have harg : -Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * φ ρ / (n : ℝ) : ℝ) : ℂ) =
                  (((-(((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * φ ρ / (n : ℝ))) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ0.le _), hce, mul_one]
          exact hs_m.hasSum.tendsto_sum_nat
      have has : ContinuousOn (fun ρ : ℝ => Real.arcsin (τ * ρ)) (Ioo s τ⁻¹) :=
        Real.continuous_arcsin.continuousOn.comp (by fun_prop) (mapsTo_univ _ _)
      have hm1 := (hmeas_W _ has).norm.pow 2
      have hm2 := (hmeas_W _ ((continuousOn_const (c := Real.pi)).sub has)).norm.pow 2
      have hm_pow : AEStronglyMeasurable (fun ρ : ℝ => ρ ^ (1 / (n : ℝ) - 1)) (volume.restrict (Ioo s τ⁻¹)) :=
        (ContinuousOn.rpow continuousOn_id continuousOn_const fun ρ hρ => Or.inl (by linarith [hs2, hρ.1] : (0 : ℝ) < ρ).ne').aestronglyMeasurable
          measurableSet_Ioo
      have hm_den : AEStronglyMeasurable (fun ρ : ℝ => Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
          (volume.restrict (Ioo s τ⁻¹)) :=
        (ContinuousOn.sqrt (by fun_prop)).aestronglyMeasurable measurableSet_Ioo
      exact (hm_pow.mul (hm1.add hm2)).div₀ hm_den
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ2 : 2 ≤ ρ := by linarith [hs2, hρ.1]
      have hρ0 : 0 < ρ := by linarith
      have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        have hτρ : τ * ρ < 1 := by
          calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
            _ = 1 := mul_inv_cancel₀ hτ.ne'
        exact Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)
      have h1 := hC_bd hρ2 (Real.arcsin (τ * ρ))
      have h2 := hC_bd hρ2 (Real.pi - Real.arcsin (τ * ρ))
      have hsq1 : ‖W_res h n ρ (Real.arcsin (τ * ρ)) r‖ ^ 2 ≤ C ^ 2 * ρ ^ (-4 / (n : ℝ)) := by
        have hp : (ρ ^ (-2 / (n : ℝ))) ^ 2 = ρ ^ (-4 / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; congr 1; ring
        calc ‖W_res h n ρ (Real.arcsin (τ * ρ)) r‖ ^ 2 ≤ (C * ρ ^ (-2 / (n : ℝ))) ^ 2 := by
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = C ^ 2 * ρ ^ (-4 / (n : ℝ)) := by rw [mul_pow, hp]
      have hsq2 : ‖W_res h n ρ (Real.pi - Real.arcsin (τ * ρ)) r‖ ^ 2 ≤ C ^ 2 * ρ ^ (-4 / (n : ℝ)) := by
        have hp : (ρ ^ (-2 / (n : ℝ))) ^ 2 = ρ ^ (-4 / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; congr 1; ring
        calc ‖W_res h n ρ (Real.pi - Real.arcsin (τ * ρ)) r‖ ^ 2 ≤ (C * ρ ^ (-2 / (n : ℝ))) ^ 2 := by
              exact pow_le_pow_left₀ (norm_nonneg _) h2 2
          _ = C ^ 2 * ρ ^ (-4 / (n : ℝ)) := by rw [mul_pow, hp]
      have hexp : ρ ^ (1 / (n : ℝ) - 1) * ρ ^ (-4 / (n : ℝ)) = ρ ^ (-(1 + 3 / (n : ℝ))) := by
        rw [← Real.rpow_add hρ0]; congr 1; ring
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hρ0.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        hsq_pos.le)]
      calc (ρ ^ (1 / (n : ℝ) - 1) * (‖W_res h n ρ (Real.arcsin (τ * ρ)) r‖ ^ 2 +
            ‖W_res h n ρ (Real.pi - Real.arcsin (τ * ρ)) r‖ ^ 2)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
          ≤ (ρ ^ (1 / (n : ℝ) - 1) * (C ^ 2 * ρ ^ (-4 / (n : ℝ)) + C ^ 2 * ρ ^ (-4 / (n : ℝ)))) /
              Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
            gcongr
        _ = (2 * C ^ 2) * ((ρ ^ (1 / (n : ℝ) - 1) * ρ ^ (-4 / (n : ℝ))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
        _ = (2 * C ^ 2) * (ρ ^ (-(1 + 3 / (n : ℝ))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by rw [hexp]
  have hW_int_s : ∀ r : Fin n, IntegrableOn (fun rv : ℝ =>
      rv ^ (1 / (n : ℝ) - 1) * (‖W_res h n rv 0 r‖ ^ 2 + ‖W_res h n rv Real.pi r‖ ^ 2)) (Ioi 3) := by
    intro r
    obtain ⟨C, hC_nn, hC_bd⟩ := W_res_norm_le hn h hsumm r
    obtain ⟨hs_ioi, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3)
      (by have hpos : (0 : ℝ) < 3 / (n : ℝ) := by { positivity }; exact (by linarith : (1 : ℝ) < 1 + 3 / (n : ℝ)))
    refine (hs_ioi.const_mul (2 * C ^ 2)).mono' ?_ ?_
    · have hmeas_W : ∀ θ : ℝ, AEStronglyMeasurable (fun rv : ℝ => W_res h n rv θ r) (volume.restrict (Ioi 3)) := by
        intro θ
        refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun M rv => ∑ m ∈ Finset.range M,
            h ((r : ℕ) + m * n + 2) *
              ((rv ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))) ?_ ?_
        · intro M
          refine Finset.aestronglyMeasurable_fun_sum _ fun m _ => ?_
          have hcont : ContinuousOn (fun rv : ℝ => h ((r : ℕ) + m * n + 2) *
              ((rv ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))) (Ioi 3) :=
            (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
              (ContinuousOn.rpow continuousOn_id continuousOn_const fun rv hr => Or.inl (by linarith [mem_Ioi.mp hr] : (0 : ℝ) < rv).ne')
              (mapsTo_univ _ _))).mul continuousOn_const
          exact hcont.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with rv hr
          have hr1 : 1 < rv := by linarith [mem_Ioi.mp hr]
          have hr0 : 0 < rv := by linarith
          have hs_abs := summable_tail_series h hn hsumm hr1
          have hn_pos' : 0 < n := by omega
          have hs_m : Summable (fun m : ℕ =>
              h ((r : ℕ) + m * n + 2) *
                ((rv ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))) := by
            have h1 := ((finProdNatEquiv hn_pos').summable_iff.mpr hs_abs).comp_injective
              (fun m₁ m₂ heq => by simpa using congrArg Prod.snd heq : Function.Injective (fun m : ℕ => (r, m)))
            have h1' : Summable (fun m : ℕ =>
                ‖h ((r : ℕ) + m * n + 2)‖ * rv ^ (-((((r : ℕ) + m * n + 2 : ℕ) : ℝ) / (n : ℝ)))) := by
              simpa [Function.comp_def, finProdNatEquiv] using h1
            refine h1'.of_norm_bounded fun m => ?_
            have hce : ‖Complex.exp (-Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))‖ = 1 := by
              have harg : -Complex.I * (((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ) =
                  (((-(((((r : ℕ) + m * n + 2 : ℕ) : ℝ) * θ / (n : ℝ))) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), hce, mul_one]
          exact hs_m.hasSum.tendsto_sum_nat
      have hm1 := (hmeas_W 0).norm.pow 2
      have hm2 := (hmeas_W Real.pi).norm.pow 2
      have hm_pow : AEStronglyMeasurable (fun rv : ℝ => rv ^ (1 / (n : ℝ) - 1)) (volume.restrict (Ioi 3)) :=
        (ContinuousOn.rpow continuousOn_id continuousOn_const fun rv hr =>
          Or.inl (by linarith [mem_Ioi.mp hr] : (0 : ℝ) < rv).ne').aestronglyMeasurable measurableSet_Ioi
      exact hm_pow.mul (hm1.add hm2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with rv hr
      have hr2 : 2 ≤ rv := by linarith [mem_Ioi.mp hr]
      have hr0 : 0 < rv := by linarith
      have h1 := hC_bd hr2 0
      have h2 := hC_bd hr2 Real.pi
      have hp : (rv ^ (-2 / (n : ℝ))) ^ 2 = rv ^ (-4 / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; ring
      have hsq1 : ‖W_res h n rv 0 r‖ ^ 2 ≤ C ^ 2 * rv ^ (-4 / (n : ℝ)) :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by rw [mul_pow, hp])
      have hsq2 : ‖W_res h n rv Real.pi r‖ ^ 2 ≤ C ^ 2 * rv ^ (-4 / (n : ℝ)) :=
        (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by rw [mul_pow, hp])
      have hexp : rv ^ (1 / (n : ℝ) - 1) * rv ^ (-4 / (n : ℝ)) = rv ^ (-(1 + 3 / (n : ℝ))) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
      calc rv ^ (1 / (n : ℝ) - 1) * (‖W_res h n rv 0 r‖ ^ 2 + ‖W_res h n rv Real.pi r‖ ^ 2)
          ≤ rv ^ (1 / (n : ℝ) - 1) * (C ^ 2 * rv ^ (-4 / (n : ℝ)) + C ^ 2 * rv ^ (-4 / (n : ℝ))) := by gcongr
        _ = (2 * C ^ 2) * (rv ^ (1 / (n : ℝ) - 1) * rv ^ (-4 / (n : ℝ))) := by ring
        _ = (2 * C ^ 2) * rv ^ (-(1 + 3 / (n : ℝ))) := by rw [hexp]
  have hQ_int_c : IntegrableOn (fun ρ : ℝ => (Qf ρ (Real.arcsin (τ * ρ)) + Qf ρ (Real.pi - Real.arcsin (τ * ρ))) /
      Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
    have hsum_int : IntegrableOn (fun ρ : ℝ => ∑ r : Fin n,
        (ρ ^ (1 / (n : ℝ) - 1) * (‖W_res h n ρ (Real.arcsin (τ * ρ)) r‖ ^ 2 +
          ‖W_res h n ρ (Real.pi - Real.arcsin (τ * ρ)) r‖ ^ 2)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) :=
      integrable_finset_sum _ fun r _ => hW_int_c r
    refine hsum_int.congr_fun (fun ρ _ => ?_) measurableSet_Ioo
    dsimp [Qf]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  have hQ_int_s : IntegrableOn (fun r : ℝ => Qf r 0 + Qf r Real.pi) (Ioi 3) := by
    have hsum_int : IntegrableOn (fun rv : ℝ => ∑ r : Fin n,
        rv ^ (1 / (n : ℝ) - 1) * (‖W_res h n rv 0 r‖ ^ 2 + ‖W_res h n rv Real.pi r‖ ^ 2)) (Ioi 3) :=
      integrable_finset_sum _ fun r _ => hW_int_s r
    refine hsum_int.congr_fun (fun rv _ => ?_) measurableSet_Ioi
    dsimp [Qf]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨hQ_int_c, hQ_int_s, ?_⟩
  -- Rewrite LHS via sum over r : Fin n:
  have hL_eq : ∫ ρ in Ioo s τ⁻¹, (Qf ρ (Real.arcsin (τ * ρ)) + Qf ρ (Real.pi - Real.arcsin (τ * ρ))) /
      Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
      ∑ r : Fin n, ∫ ρ in Ioo s τ⁻¹, (ρ ^ (1 / (n : ℝ) - 1) *
        (‖W_res h n ρ (Real.arcsin (τ * ρ)) r‖ ^ 2 +
          ‖W_res h n ρ (Real.pi - Real.arcsin (τ * ρ)) r‖ ^ 2)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
    rw [← integral_finset_sum _ fun r _ => hW_int_c r]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
    dsimp [Qf]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  have hR_eq : ∫ rv in Ioi (3 : ℝ), Qf rv 0 + Qf rv Real.pi =
      ∑ r : Fin n, ∫ rv in Ioi (3 : ℝ), rv ^ (1 / (n : ℝ) - 1) *
        (‖W_res h n rv 0 r‖ ^ 2 + ‖W_res h n rv Real.pi r‖ ^ 2) := by
    rw [← integral_finset_sum _ fun r _ => hW_int_s r]
    refine setIntegral_congr_fun measurableSet_Ioi fun rv _ => ?_
    dsimp [Qf]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [hL_eq, hR_eq, ← Finset.sum_sub_distrib]
  -- Bound each residue r by C * ∑' m, ‖h (r + m * n + 2)‖ ^ 2 * τ, then sum over r:
  have hres_bd : ∀ r : Fin n,
      (∫ ρ in Ioo s τ⁻¹, (ρ ^ (1 / (n : ℝ) - 1) *
        (‖W_res h n ρ (Real.arcsin (τ * ρ)) r‖ ^ 2 +
          ‖W_res h n ρ (Real.pi - Real.arcsin (τ * ρ)) r‖ ^ 2)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
      (∫ rv in Ioi (3 : ℝ), rv ^ (1 / (n : ℝ) - 1) *
        (‖W_res h n rv 0 r‖ ^ 2 + ‖W_res h n rv Real.pi r‖ ^ 2)) ≤
      (24 + 8 * (n : ℝ) + 48 * 3) * τ * ∑' m : ℕ, ‖h ((r : ℕ) + m * n + 2)‖ ^ 2 := by
    intro r
    let hr_sq_sum := (sum_norm_sq_tail_geom hn h hsumm r).1
    let a : ℕ → ℝ := fun m => ‖h ((r : ℕ) + m * n + 2)‖
    let αr : ℕ × ℕ → ℝ := fun pq =>
      1 - 1 / (n : ℝ) + ((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ) +
        (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))
    have hαr_lb : ∀ pq : ℕ × ℕ, 1 + 3 / (n : ℝ) + (pq.1 : ℝ) + (pq.2 : ℝ) ≤ αr pq := by
      intro pq
      dsimp [αr]
      have h1 : (2 : ℝ) / (n : ℝ) + (pq.1 : ℝ) ≤ (((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ) := by
        have h2 : (2 : ℝ) + (pq.1 : ℝ) * (n : ℝ) ≤ (((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) (r : ℕ)]
        calc (2 : ℝ) / (n : ℝ) + (pq.1 : ℝ) = (2 + (pq.1 : ℝ) * (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
          _ ≤ _ := div_le_div_of_nonneg_right h2 hn_pos.le
      have h2 : (2 : ℝ) / (n : ℝ) + (pq.2 : ℝ) ≤ (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ) := by
        have h2' : (2 : ℝ) + (pq.2 : ℝ) * (n : ℝ) ≤ (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) (r : ℕ)]
        calc (2 : ℝ) / (n : ℝ) + (pq.2 : ℝ) = (2 + (pq.2 : ℝ) * (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
          _ ≤ _ := div_le_div_of_nonneg_right h2' hn_pos.le
      have hcomb : (1 : ℝ) + 3 / (n : ℝ) + (pq.1 : ℝ) + (pq.2 : ℝ) =
          1 - 1 / (n : ℝ) + (((2 : ℝ) / (n : ℝ) + (pq.1 : ℝ)) + ((2 : ℝ) / (n : ℝ) + (pq.2 : ℝ))) := by ring
      linarith
    let cp : ℕ × ℕ → ℂ := fun pq => h ((r : ℕ) + pq.1 * n + 2) * star (h ((r : ℕ) + pq.2 * n + 2))
    let q_c : ℕ × ℕ → ℝ → ℝ := fun pq ρ =>
      (ρ ^ (-αr pq) * (cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) *
          (Real.arcsin (τ * ρ) : ℂ)) +
        Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) *
          ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
    let q_s : ℕ × ℕ → ℝ → ℝ := fun pq rv =>
      rv ^ (-αr pq) * (cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ)))).re
    have ha2_sum : Summable (fun m : ℕ => a m * (1 / 2 : ℝ) ^ m) := by
      have h4_sum : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) ((hr_sq_sum.add h4_sum).mul_left (1 / 2 : ℝ))
      have hsq : 0 ≤ (a m - (1 / 2 : ℝ) ^ m) ^ 2 := sq_nonneg _
      have h4 : (1 / 4 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      dsimp [a] at *
      linarith
    have ha_norm_sum : Summable (fun m : ℕ => ‖a m * (1 / 2 : ℝ) ^ m‖) := by
      have heq : (fun m : ℕ => ‖a m * (1 / 2 : ℝ) ^ m‖) = fun m : ℕ => a m * (1 / 2 : ℝ) ^ m := by
        ext m; exact Real.norm_of_nonneg (by positivity)
      rw [heq]; exact ha2_sum
    have hprod_sum : Summable (fun pq : ℕ × ℕ => a pq.1 * a pq.2 * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) := by
      have h := summable_mul_of_summable_norm ha_norm_sum ha_norm_sum
      have heq : (fun pq : ℕ × ℕ => a pq.1 * a pq.2 * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) =
          fun pq : ℕ × ℕ => (a pq.1 * (1 / 2 : ℝ) ^ pq.1) * (a pq.2 * (1 / 2 : ℝ) ^ pq.2) := by
        ext pq; ring
      rw [heq]; exact h
    have hqc_int : ∀ pq : ℕ × ℕ, IntegrableOn (q_c pq) (Ioo s τ⁻¹) := fun pq => by
      have hbd := (integrableOn_curved_rpow hτ hτ1 ((by positivity : (0 : ℝ) ≤ 1 + 3 / (n : ℝ) + (pq.1 : ℝ) + (pq.2 : ℝ)).trans (hαr_lb pq))).const_mul (2 * a pq.1 * a pq.2)
      refine hbd.mono' ?_ ?_
      · have hcont : ContinuousOn (q_c pq) (Ioo s τ⁻¹) := by
          refine ContinuousOn.div ?_ (ContinuousOn.sqrt (by fun_prop)) fun ρ hρ => ?_
          · have hpow : ContinuousOn (fun ρ : ℝ => ρ ^ (-αr pq)) (Ioo s τ⁻¹) :=
              ContinuousOn.rpow continuousOn_id continuousOn_const fun ρ hρ => Or.inl (by linarith [hs2, hρ.1] : (0 : ℝ) < ρ).ne'
            have has : ContinuousOn (fun ρ : ℝ => Real.arcsin (τ * ρ)) (Ioo s τ⁻¹) :=
              Real.continuous_arcsin.continuousOn.comp (by fun_prop) (mapsTo_univ _ _)
            refine hpow.mul ?_
            exact Complex.continuous_re.continuousOn.comp (continuousOn_const.mul
              ((Complex.continuous_exp.continuousOn.comp
                (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp has (mapsTo_univ _ _)))
                (mapsTo_univ _ _)).add
              (Complex.continuous_exp.continuousOn.comp
                (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
                  (continuousOn_const.sub has) (mapsTo_univ _ _)))
                (mapsTo_univ _ _)))) (mapsTo_univ _ _)
          · have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
            have hτρ : τ * ρ < 1 := by
              calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
                _ = 1 := mul_inv_cancel₀ hτ.ne'
            exact (Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)).ne'
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
        have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
          have hτρ : τ * ρ < 1 := by
            calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
              _ = 1 := mul_inv_cancel₀ hτ.ne'
          exact Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)
        rw [Real.norm_eq_abs]

        dsimp [q_c]
        rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
        have hre : |(cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| ≤ 2 * a pq.1 * a pq.2 := by
          calc _ ≤ ‖cp pq * _‖ := Complex.abs_re_le_norm _
            _ = ‖cp pq‖ * _ := norm_mul _ _
            _ ≤ (a pq.1 * a pq.2) * (1 + 1) := by
              have hcp : ‖cp pq‖ = a pq.1 * a pq.2 := by dsimp [cp, a]; rw [norm_mul, Complex.norm_conj]
              rw [hcp]
              refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
              · rw [show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) =
                  ((-((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) * Real.arcsin (τ * ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
              · rw [show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
                  ((-((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ = 2 * a pq.1 * a pq.2 := by ring
        calc ρ ^ (-αr pq) * |(cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
            ≤ ρ ^ (-αr pq) * (2 * a pq.1 * a pq.2) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by gcongr
          _ = 2 * a pq.1 * a pq.2 * (ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
    have hqs_int : ∀ pq : ℕ × ℕ, IntegrableOn (q_s pq) (Ioi 3) := fun pq => by
      obtain ⟨hs_pq, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3)
        (by have hlb := hαr_lb pq; have hpos : (0 : ℝ) < 3 / (n : ℝ) := by { positivity }; exact (by linarith : (1 : ℝ) < αr pq))
      refine (hs_pq.const_mul (2 * a pq.1 * a pq.2)).mono' ?_ ?_
      · have hcont : ContinuousOn (q_s pq) (Ioi 3) :=
          (ContinuousOn.rpow continuousOn_id continuousOn_const fun rv hr => Or.inl (by linarith [mem_Ioi.mp hr] : (0 : ℝ) < rv).ne').mul
            continuousOn_const
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with rv hr
        have hr0 : 0 < rv := by linarith [mem_Ioi.mp hr]
        rw [Real.norm_eq_abs]

        dsimp [q_s]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
        have hre : |(cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) + Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ)))).re| ≤ 2 * a pq.1 * a pq.2 := by
          calc _ ≤ ‖cp pq * _‖ := Complex.abs_re_le_norm _
            _ = ‖cp pq‖ * _ := norm_mul _ _
            _ ≤ (a pq.1 * a pq.2) * (1 + 1) := by
              have hcp : ‖cp pq‖ = a pq.1 * a pq.2 := by dsimp [cp, a]; rw [norm_mul, Complex.norm_conj]
              rw [hcp]
              refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
              · rw [show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) =
                  ((0 : ℝ) : ℂ) * Complex.I by simp, Complex.norm_exp_ofReal_mul_I]
              · rw [show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ)) =
                  ((-((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ = 2 * a pq.1 * a pq.2 := by ring
        calc rv ^ (-αr pq) * |(cp pq * _).re| ≤ rv ^ (-αr pq) * (2 * a pq.1 * a pq.2) :=
            mul_le_mul_of_nonneg_left hre (Real.rpow_nonneg hr0.le _)
          _ = 2 * a pq.1 * a pq.2 * rv ^ (-αr pq) := by ring
    have hqc_sum_norm : Summable (fun pq : ℕ × ℕ => ∫ ρ in Ioo s τ⁻¹, ‖q_c pq ρ‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun pq => ?_)
        (hprod_sum.mul_left (4 * (n : ℝ)))
      have hα := hαr_lb pq
      have hpow_int : ∫ ρ in Ioo s τ⁻¹, ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
          (2 * (n : ℝ) / 3 + 4) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
        have hp_le := curved_pow_n_le hτ hτ1 hn (by linarith : 1 + 3 / (n : ℝ) ≤ αr pq)
        have h2_le : (2 : ℝ) ^ (-(αr pq - (1 + 3 / (n : ℝ)))) ≤ (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
          have hexp : -(αr pq - (1 + 3 / (n : ℝ))) ≤ -((pq.1 : ℝ) + (pq.2 : ℝ)) := by linarith
          calc (2 : ℝ) ^ (-(αr pq - (1 + 3 / (n : ℝ)))) ≤ (2 : ℝ) ^ (-((pq.1 : ℝ) + (pq.2 : ℝ))) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ = (2 : ℝ) ^ (-(pq.1 : ℝ)) * (2 : ℝ) ^ (-(pq.2 : ℝ)) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            _ = (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
                rw [← Real.rpow_natCast (1 / 2 : ℝ) pq.1, ← Real.rpow_natCast (1 / 2 : ℝ) pq.2,
                  one_div, Real.inv_rpow (by norm_num), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num)]
        calc _ ≤ ((2 : ℝ) * (n : ℝ) / 3 + 4) * ((1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) :=
              hp_le.trans (mul_le_mul_of_nonneg_left h2_le (by positivity))
          _ = _ := by ring
      have hbd_int : ∫ ρ in Ioo s τ⁻¹, ‖q_c pq ρ‖ ≤
          (2 * a pq.1 * a pq.2) * ∫ ρ in Ioo s τ⁻¹, ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hqc_int pq).norm
          ((integrableOn_curved_rpow hτ hτ1 ((by positivity : (0 : ℝ) ≤ 1 + 3 / (n : ℝ) + (pq.1 : ℝ) + (pq.2 : ℝ)).trans (hαr_lb pq))).const_mul _) measurableSet_Ioo fun ρ hρ => ?_
        have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
        have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
          have hτρ : τ * ρ < 1 := by
            calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
              _ = 1 := mul_inv_cancel₀ hτ.ne'
          exact Real.sqrt_pos.mpr (by have hτρ2 : τ ^ 2 * ρ ^ 2 < 1 := by { rw [← mul_pow]; nlinarith [mul_pos hτ hρ0] }; linarith)
        rw [Real.norm_eq_abs]

        dsimp [q_c]
        rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
        have hre : |(cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| ≤ 2 * a pq.1 * a pq.2 := by
          calc _ ≤ ‖cp pq * _‖ := Complex.abs_re_le_norm _
            _ = ‖cp pq‖ * _ := norm_mul _ _
            _ ≤ (a pq.1 * a pq.2) * (1 + 1) := by
              have hcp : ‖cp pq‖ = a pq.1 * a pq.2 := by dsimp [cp, a]; rw [norm_mul, Complex.norm_conj]
              rw [hcp]
              refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
              · rw [show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) =
                  ((-((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) * Real.arcsin (τ * ρ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
              · rw [show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
                  ((-((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ = 2 * a pq.1 * a pq.2 := by ring
        calc ρ ^ (-αr pq) * |(cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) + Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re| / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
            ≤ ρ ^ (-αr pq) * (2 * a pq.1 * a pq.2) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by gcongr
          _ = 2 * a pq.1 * a pq.2 * (ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
      have hn_bd : (2 : ℝ) * (n : ℝ) / 3 + 4 ≤ 2 * (n : ℝ) := by
        have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc ∫ ρ in Ioo s τ⁻¹, ‖q_c pq ρ‖
          ≤ (2 * a pq.1 * a pq.2) * ((2 * (n : ℝ) / 3 + 4) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) :=
            hbd_int.trans (mul_le_mul_of_nonneg_left hpow_int (by positivity))
        _ ≤ (2 * a pq.1 * a pq.2) * ((2 * (n : ℝ)) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) := by gcongr
        _ = 4 * (n : ℝ) * (a pq.1 * a pq.2 * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) := by ring
    have hqs_sum_norm : Summable (fun pq : ℕ × ℕ => ∫ rv in Ioi (3 : ℝ), ‖q_s pq rv‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun pq => ?_)
        (hprod_sum.mul_left (4 * (n : ℝ)))
      have hα := hαr_lb pq
      obtain ⟨hs_pq, hs_val⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3)
        ((by
          have : (0 : ℝ) < 3 / (n : ℝ) := by positivity
          linarith [Nat.cast_nonneg (α := ℝ) pq.1, Nat.cast_nonneg (α := ℝ) pq.2] :
            (1 : ℝ) < 1 + 3 / (n : ℝ) + (pq.1 : ℝ) + (pq.2 : ℝ)).trans_le (hαr_lb pq))
      have hbd_int : ∫ rv in Ioi (3 : ℝ), ‖q_s pq rv‖ ≤
          (2 * a pq.1 * a pq.2) * ∫ rv in Ioi (3 : ℝ), rv ^ (-αr pq) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hqs_int pq).norm (hs_pq.const_mul _) measurableSet_Ioi fun rv hr => ?_
        have hr0 : 0 < rv := by linarith [mem_Ioi.mp hr]
        rw [Real.norm_eq_abs]

        dsimp [q_s]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
        have hre : |(cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) + Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ)))).re| ≤ 2 * a pq.1 * a pq.2 := by
          calc _ ≤ ‖cp pq * _‖ := Complex.abs_re_le_norm _
            _ = ‖cp pq‖ * _ := norm_mul _ _
            _ ≤ (a pq.1 * a pq.2) * (1 + 1) := by
              have hcp : ‖cp pq‖ = a pq.1 * a pq.2 := by dsimp [cp, a]; rw [norm_mul, Complex.norm_conj]
              rw [hcp]
              refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
              · rw [show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) =
                  ((0 : ℝ) : ℂ) * Complex.I by simp, Complex.norm_exp_ofReal_mul_I]
              · rw [show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ)) =
                  ((-((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ = 2 * a pq.1 * a pq.2 := by ring
        calc rv ^ (-αr pq) * |(cp pq * _).re| ≤ rv ^ (-αr pq) * (2 * a pq.1 * a pq.2) :=
            mul_le_mul_of_nonneg_left hre (Real.rpow_nonneg hr0.le _)
          _ = 2 * a pq.1 * a pq.2 * rv ^ (-αr pq) := by ring
      rw [hs_val] at hbd_int
      have hden : 3 / (n : ℝ) ≤ αr pq - 1 := by linarith
      have h3_le : (3 : ℝ) ^ (1 - αr pq) ≤ (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
        have h3n : (0 : ℝ) ≤ 3 / (n : ℝ) := by positivity
        have hexp : 1 - αr pq ≤ -((pq.1 : ℝ) + (pq.2 : ℝ)) := by linarith [h3n]
        calc (3 : ℝ) ^ (1 - αr pq) ≤ (2 : ℝ) ^ (1 - αr pq) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by linarith [h3n])
          _ ≤ (2 : ℝ) ^ (-((pq.1 : ℝ) + (pq.2 : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
              rw [← Real.rpow_natCast (1 / 2 : ℝ) pq.1, ← Real.rpow_natCast (1 / 2 : ℝ) pq.2,
                one_div, Real.inv_rpow (by norm_num), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
                ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
      calc ∫ rv in Ioi (3 : ℝ), ‖q_s pq rv‖
          ≤ (2 * a pq.1 * a pq.2) * ((1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 / (3 / (n : ℝ))) := by
            refine hbd_int.trans (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h3_le (by positivity) hden)
              (by positivity))
        _ = (2 / 3 * (n : ℝ)) * (a pq.1 * a pq.2 * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) := by
            field_simp [hn_pos.ne']
        _ ≤ 4 * (n : ℝ) * (a pq.1 * a pq.2 * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) := by
            have hnn : 0 ≤ (n : ℝ) * (a pq.1 * a pq.2 * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) := by positivity
            linarith
    -- Rewrite integrands of r using W_res_norm_sq_eq_tsum:
    have hsplit_c : ∀ ρ ∈ Ioo s τ⁻¹,
        (ρ ^ (1 / (n : ℝ) - 1) * (‖W_res h n ρ (Real.arcsin (τ * ρ)) r‖ ^ 2 +
          ‖W_res h n ρ (Real.pi - Real.arcsin (τ * ρ)) r‖ ^ 2)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
        ∑' pq : ℕ × ℕ, q_c pq ρ := by
      intro ρ hρ
      have hρ1 : 1 < ρ := by linarith [hs2, hρ.1]
      have hρ0 : 0 < ρ := by linarith
      rw [W_res_norm_sq_eq_tsum h hn hsumm hρ1 _ r, W_res_norm_sq_eq_tsum h hn hsumm hρ1 _ r]
      have hterm_rew : ∀ θ : ℝ, Summable (fun pq : ℕ × ℕ =>
          ρ ^ (-αr pq) * (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re) ∧
          ρ ^ (1 / (n : ℝ) - 1) * (∑' pq : ℕ × ℕ,
            ((h ((r : ℕ) + pq.1 * n + 2) * ((ρ ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              star (h ((r : ℕ) + pq.2 * n + 2) * ((ρ ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re) =
          ∑' pq : ℕ × ℕ, ρ ^ (-αr pq) * (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re := by
        intro θ
        have hs_eq : Summable (fun pq : ℕ × ℕ =>
            ρ ^ (-αr pq) * (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re) := by
          refine (hprod_sum.mul_left (ρ ^ (-(1 + 3 / (n : ℝ))))).of_norm_bounded (fun pq => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hρ0.le _)]
          have hre : |(cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re| ≤ a pq.1 * a pq.2 := by
            calc _ ≤ ‖cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))‖ := Complex.abs_re_le_norm _
              _ = ‖cp pq‖ * 1 := by
                rw [norm_mul,
                  show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ)) =
                    ((-((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
              _ = a pq.1 * a pq.2 := by rw [mul_one]; dsimp [cp, a]; rw [norm_mul, Complex.norm_conj]
          have hpow_le : ρ ^ (-αr pq) ≤ ρ ^ (-(1 + 3 / (n : ℝ))) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
            have hα := hαr_lb pq
            calc ρ ^ (-αr pq) ≤ ρ ^ (-(1 + 3 / (n : ℝ)) - ((pq.1 : ℝ) + (pq.2 : ℝ))) :=
                  Real.rpow_le_rpow_of_exponent_le hρ1.le (by linarith)
              _ = ρ ^ (-(1 + 3 / (n : ℝ))) * ρ ^ (-(pq.1 : ℝ)) * ρ ^ (-(pq.2 : ℝ)) := by
                  rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; congr 1; ring
              _ ≤ ρ ^ (-(1 + 3 / (n : ℝ))) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
                  have h21 : ρ ^ (-(pq.1 : ℝ)) ≤ (1 / 2 : ℝ) ^ pq.1 := by
                    calc ρ ^ (-(pq.1 : ℝ)) ≤ (2 : ℝ) ^ (-(pq.1 : ℝ)) :=
                          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hρ.1]) (neg_nonpos.mpr (Nat.cast_nonneg _))
                      _ = (1 / 2 : ℝ) ^ pq.1 := by
                          rw [← Real.rpow_natCast (1 / 2 : ℝ) pq.1, one_div, Real.inv_rpow (by norm_num),
                            ← Real.rpow_neg (by norm_num)]
                  have h22 : ρ ^ (-(pq.2 : ℝ)) ≤ (1 / 2 : ℝ) ^ pq.2 := by
                    calc ρ ^ (-(pq.2 : ℝ)) ≤ (2 : ℝ) ^ (-(pq.2 : ℝ)) :=
                          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hρ.1]) (neg_nonpos.mpr (Nat.cast_nonneg _))
                      _ = (1 / 2 : ℝ) ^ pq.2 := by
                          rw [← Real.rpow_natCast (1 / 2 : ℝ) pq.2, one_div, Real.inv_rpow (by norm_num),
                            ← Real.rpow_neg (by norm_num)]
                  gcongr
          calc ρ ^ (-αr pq) * |(cp pq * _).re| ≤ (ρ ^ (-(1 + 3 / (n : ℝ))) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) *
                (a pq.1 * a pq.2) := by gcongr
            _ = _ := by ring
        refine ⟨hs_eq, ?_⟩
        rw [← tsum_mul_left]
        refine tsum_congr fun pq => ?_
        have hre_pq : ((h ((r : ℕ) + pq.1 * n + 2) * ((ρ ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              star (h ((r : ℕ) + pq.2 * n + 2) * ((ρ ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re =
            (ρ ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) *
              ρ ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ)))) *
            (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re := by
          have heq : (h ((r : ℕ) + pq.1 * n + 2) * ((ρ ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
                star (h ((r : ℕ) + pq.2 * n + 2) * ((ρ ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ)) =
              (((ρ ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) *
                ρ ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))) := by
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]
            dsimp [cp]; push_cast; ring
          rw [heq, Complex.re_ofReal_mul]
        rw [hre_pq, ← mul_assoc, ← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
        congr 2; dsimp [αr]; ring
      obtain ⟨hs1, heq1⟩ := hterm_rew (Real.arcsin (τ * ρ))
      obtain ⟨hs2, heq2⟩ := hterm_rew (Real.pi - Real.arcsin (τ * ρ))
      rw [mul_add, heq1, heq2, ← hs1.tsum_add hs2, div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun pq => ?_
      dsimp [q_c]
      rw [← mul_add, ← Complex.add_re, ← mul_add, div_eq_mul_inv]
    have hsplit_s : ∀ rv ∈ Ioi (3 : ℝ),
        rv ^ (1 / (n : ℝ) - 1) * (‖W_res h n rv 0 r‖ ^ 2 + ‖W_res h n rv Real.pi r‖ ^ 2) =
        ∑' pq : ℕ × ℕ, q_s pq rv := by
      intro rv hr
      have hr1 : 1 < rv := by linarith [mem_Ioi.mp hr]
      have hr0 : 0 < rv := by linarith
      rw [W_res_norm_sq_eq_tsum h hn hsumm hr1 _ r, W_res_norm_sq_eq_tsum h hn hsumm hr1 _ r]
      have hterm_rew : ∀ θ : ℝ, Summable (fun pq : ℕ × ℕ =>
          rv ^ (-αr pq) * (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re) ∧
          rv ^ (1 / (n : ℝ) - 1) * (∑' pq : ℕ × ℕ,
            ((h ((r : ℕ) + pq.1 * n + 2) * ((rv ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              star (h ((r : ℕ) + pq.2 * n + 2) * ((rv ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re) =
          ∑' pq : ℕ × ℕ, rv ^ (-αr pq) * (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re := by
        intro θ
        have hs_eq : Summable (fun pq : ℕ × ℕ =>
            rv ^ (-αr pq) * (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re) := by
          refine (hprod_sum.mul_left (rv ^ (-(1 + 3 / (n : ℝ))))).of_norm_bounded (fun pq => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
          have hre : |(cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re| ≤ a pq.1 * a pq.2 := by
            calc _ ≤ ‖cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))‖ := Complex.abs_re_le_norm _
              _ = ‖cp pq‖ * 1 := by
                rw [norm_mul,
                  show (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ)) =
                    ((-((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
              _ = a pq.1 * a pq.2 := by rw [mul_one]; dsimp [cp, a]; rw [norm_mul, Complex.norm_conj]
          have hpow_le : rv ^ (-αr pq) ≤ rv ^ (-(1 + 3 / (n : ℝ))) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
            have hα := hαr_lb pq
            calc rv ^ (-αr pq) ≤ rv ^ (-(1 + 3 / (n : ℝ)) - ((pq.1 : ℝ) + (pq.2 : ℝ))) :=
                  Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
              _ = rv ^ (-(1 + 3 / (n : ℝ))) * rv ^ (-(pq.1 : ℝ)) * rv ^ (-(pq.2 : ℝ)) := by
                  rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
              _ ≤ rv ^ (-(1 + 3 / (n : ℝ))) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2 := by
                  have h21 : rv ^ (-(pq.1 : ℝ)) ≤ (1 / 2 : ℝ) ^ pq.1 := by
                    calc rv ^ (-(pq.1 : ℝ)) ≤ (2 : ℝ) ^ (-(pq.1 : ℝ)) :=
                          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [mem_Ioi.mp hr]) (neg_nonpos.mpr (Nat.cast_nonneg _))
                      _ = (1 / 2 : ℝ) ^ pq.1 := by
                          rw [← Real.rpow_natCast (1 / 2 : ℝ) pq.1, one_div, Real.inv_rpow (by norm_num),
                            ← Real.rpow_neg (by norm_num)]
                  have h22 : rv ^ (-(pq.2 : ℝ)) ≤ (1 / 2 : ℝ) ^ pq.2 := by
                    calc rv ^ (-(pq.2 : ℝ)) ≤ (2 : ℝ) ^ (-(pq.2 : ℝ)) :=
                          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [mem_Ioi.mp hr]) (neg_nonpos.mpr (Nat.cast_nonneg _))
                      _ = (1 / 2 : ℝ) ^ pq.2 := by
                          rw [← Real.rpow_natCast (1 / 2 : ℝ) pq.2, one_div, Real.inv_rpow (by norm_num),
                            ← Real.rpow_neg (by norm_num)]
                  gcongr
          calc rv ^ (-αr pq) * |(cp pq * _).re| ≤ (rv ^ (-(1 + 3 / (n : ℝ))) * (1 / 2 : ℝ) ^ pq.1 * (1 / 2 : ℝ) ^ pq.2) *
                (a pq.1 * a pq.2) := by gcongr
            _ = _ := by ring
        refine ⟨hs_eq, ?_⟩
        rw [← tsum_mul_left]
        refine tsum_congr fun pq => ?_
        have hre_pq : ((h ((r : ℕ) + pq.1 * n + 2) * ((rv ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              star (h ((r : ℕ) + pq.2 * n + 2) * ((rv ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re =
            (rv ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) *
              rv ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ)))) *
            (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))).re := by
          have heq : (h ((r : ℕ) + pq.1 * n + 2) * ((rv ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
                star (h ((r : ℕ) + pq.2 * n + 2) * ((rv ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ)) =
              (((rv ^ (-((((r : ℕ) + pq.1 * n + 2 : ℕ) : ℝ) / (n : ℝ))) *
                rv ^ (-((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) *
              (cp pq * Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (θ : ℂ))) := by
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]
            dsimp [cp]; push_cast; ring
          rw [heq, Complex.re_ofReal_mul]
        rw [hre_pq, ← mul_assoc, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 2; dsimp [αr]; ring
      obtain ⟨hs1, heq1⟩ := hterm_rew 0
      obtain ⟨hs2, heq2⟩ := hterm_rew Real.pi
      rw [mul_add, heq1, heq2, ← hs1.tsum_add hs2]
      refine tsum_congr fun pq => ?_
      dsimp [q_s]
      rw [← mul_add, ← Complex.add_re, ← mul_add]
    rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioo hsplit_c,
      (integral_tsum_of_summable_integral_norm hqc_int hqc_sum_norm).symm,
      setIntegral_congr_fun (μ := volume) measurableSet_Ioi hsplit_s,
      (integral_tsum_of_summable_integral_norm hqs_int hqs_sum_norm).symm]
    have hq_sum_c : Summable (fun pq : ℕ × ℕ => ∫ ρ in Ioo s τ⁻¹, q_c pq ρ) :=
      hqc_sum_norm.of_norm_bounded fun pq => norm_integral_le_integral_norm _
    have hq_sum_s : Summable (fun pq : ℕ × ℕ => ∫ rv in Ioi (3 : ℝ), q_s pq rv) :=
      hqs_sum_norm.of_norm_bounded fun pq => norm_integral_le_integral_norm _
    rw [← hq_sum_c.tsum_sub hq_sum_s]
    -- Define clean symmetric weight w_Q:
    let wQ : ℕ → ℝ := fun d =>
      if d = 0 then 0 else if d = 1 then 4 * (n : ℝ) * τ else 12 * (d : ℝ) * (2 : ℝ) ^ (2 - (d : ℝ)) * τ
    let Bdiag : ℕ × ℕ → ℝ := fun pq => if pq.1 = pq.2 then 24 * τ * a pq.1 ^ 2 else 0
    have hwQ_nn : ∀ d : ℕ, 0 ≤ wQ d := fun d => by
      dsimp [wQ]; split_ifs <;> positivity
    have hwQ_sum : Summable wQ := by
      have htel : ∀ M : ℕ, ∑ d ∈ Finset.range M, (d : ℝ) * (1 / 2 : ℝ) ^ d ≤ 2 := by
        intro M
        have hsub : ∀ d : ℕ, (d : ℝ) * (1 / 2 : ℝ) ^ d =
            2 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ d - 2 * (((d + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (d + 1) := by
          intro d; push_cast; ring
        simp_rw [hsub]
        rw [Finset.sum_range_sub' (fun d => 2 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ d) M]
        have hnn : 0 ≤ 2 * ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ M := by positivity
        norm_num; linarith
      have hd_sum : Summable (fun d : ℕ => (d : ℝ) * (1 / 2 : ℝ) ^ d) :=
        summable_of_sum_range_le (fun _ => by positivity) htel
      have hdom : Summable (fun d : ℕ => (48 * τ) * ((d : ℝ) * (1 / 2 : ℝ) ^ d) +
          if d = 1 then 4 * (n : ℝ) * τ else 0) :=
        (hd_sum.mul_left _).add (summable_of_ne_finset_zero (s := {1}) fun d hd => by
          simp only [Finset.mem_singleton] at hd; simp [hd])
      refine Summable.of_nonneg_of_le hwQ_nn (fun d => ?_) hdom
      dsimp [wQ]
      by_cases h0 : d = 0
      · simp [h0]
      · by_cases h1 : d = 1
        · subst h1; norm_num; positivity
        · have h2d : (2 : ℝ) ^ (2 - (d : ℝ)) = 4 * (1 / 2 : ℝ) ^ d := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_two, ← Real.rpow_natCast (1 / 2 : ℝ) d,
              one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num
          rw [if_neg h0, if_neg h1, if_neg h1, add_zero, h2d]
          have hnn : 0 ≤ 48 * τ * ((d : ℝ) * (1 / 2 : ℝ) ^ d) := by positivity
          linarith
    obtain ⟨hBoff_sum, hBoff_le⟩ := amgm_sym_weight_sum hwQ_nn hwQ_sum (fun _ => norm_nonneg _) hr_sq_sum
    have hBdiag_sum : Summable Bdiag := by
      have heq : (fun m : ℕ => Bdiag (m, m)) = (fun m : ℕ => 24 * τ * a m ^ 2) := by
        ext m; dsimp [Bdiag]; simp
      have hinj : Function.Injective (fun m : ℕ => (m, m)) := fun m₁ m₂ heq => by simpa using heq
      have hsub : Summable (fun m : ℕ => 24 * τ * a m ^ 2) := hr_sq_sum.mul_left _
      rw [← (Function.Injective.summable_iff (f := Bdiag) hinj fun pq hpq => by
        dsimp [Bdiag]; rw [if_neg (fun h => hpq ⟨pq.1, Prod.ext rfl h⟩)])]
      simpa only [Function.comp_def, Bdiag, if_true] using hsub
    have hterm_bd : ∀ pq : ℕ × ℕ,
        (∫ ρ in Ioo s τ⁻¹, q_c pq ρ) - (∫ rv in Ioi (3 : ℝ), q_s pq rv) ≤
          Bdiag pq + wQ ((pq.1 : ℤ) - pq.2).natAbs * (a pq.1 * a pq.2) := by
      intro pq
      let d : ℤ := (pq.1 : ℤ) - pq.2
      let sym_d : ℝ := symConst d
      by_cases hpq : pq.1 = pq.2
      · have hd0 : d = 0 := by dsimp [d]; omega
        have hsym2 : sym_d = 2 := by dsimp [sym_d, symConst]; rw [hd0]; exact if_pos ⟨0, by ring⟩
        have hcp_real : cp pq = ((a pq.1 ^ 2 : ℝ) : ℂ) := by
          dsimp [cp, a]; rw [hpq, Complex.mul_conj', Complex.ofReal_pow]
        have hcexp0 : ∀ θ : ℝ, Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) +
            Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * ((Real.pi - θ : ℝ) : ℂ)) = 2 := by
          intro θ; rw [hd0]; simp; norm_num
        have hqc_eq : ∀ ρ ∈ Ioo s τ⁻¹, q_c pq ρ = (2 * a pq.1 ^ 2) * (ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
          intro ρ _
          dsimp [q_c]
          rw [hcp_real]
          simp only [hpq, sub_self, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
          rw [show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        have hqs_eq : ∀ rv ∈ Ioi (3 : ℝ), q_s pq rv = (2 * a pq.1 ^ 2) * rv ^ (-αr pq) := by
          intro rv _
          dsimp [q_s]
          rw [hcp_real]
          simp only [hpq, sub_self, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
          rw [show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        rw [setIntegral_congr_fun measurableSet_Ioo hqc_eq, integral_const_mul,
          setIntegral_congr_fun measurableSet_Ioi hqs_eq, integral_const_mul, ← mul_sub]
        have hdn : ((pq.1 : ℤ) - pq.2).natAbs = 0 := by omega
        have hw0 : wQ ((pq.1 : ℤ) - pq.2).natAbs = 0 := by rw [hdn]; exact if_pos rfl
        have hBdiag_eq : Bdiag pq = 24 * τ * a pq.1 ^ 2 := if_pos hpq
        rw [hw0, zero_mul, add_zero, hBdiag_eq]
        by_cases hsmall : 2 * ((r : ℕ) + pq.1 * n + 2) ≤ n + 1
        · have hα1 : 1 < αr pq :=
            ((by have : (0 : ℝ) < 3 / (n : ℝ) := by positivity
                 linarith [Nat.cast_nonneg (α := ℝ) pq.1, Nat.cast_nonneg (α := ℝ) pq.2] :
              (1 : ℝ) < 1 + 3 / (n : ℝ) + (pq.1 : ℝ) + (pq.2 : ℝ)).trans_le (hαr_lb pq))
          have hα2 : αr pq ≤ 2 := by
            dsimp [αr]
            rw [hpq]
            rw [hpq] at hsmall
            have hle : (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) + (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
              exact_mod_cast (by omega : ((r : ℕ) + pq.2 * n + 2) + ((r : ℕ) + pq.2 * n + 2) ≤ n + 1)
            have hdiv : ((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ) +
                (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
              rw [← add_div]
              exact div_le_div_of_nonneg_right hle hn_pos.le
            have hn_eq : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
            linarith
          obtain ⟨_, hle0⟩ := curved_sub_straight_le_zero hτ hτ1 hα1 hα2
          have hmul_le : 2 * a pq.1 ^ 2 * ((∫ ρ in Ioo s τ⁻¹, ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
              ∫ rv in Ioi (3 : ℝ), rv ^ (-αr pq)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
          exact hmul_le.trans (by positivity)
        · push Not at hsmall
          have hα2 : 2 ≤ αr pq := by
            dsimp [αr]
            rw [hpq]
            rw [hpq] at hsmall
            have hge : (n : ℝ) + 2 ≤ (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) + (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n + 2 ≤ ((r : ℕ) + pq.2 * n + 2) + ((r : ℕ) + pq.2 * n + 2))
            have hdiv : ((n : ℝ) + 2) / (n : ℝ) ≤ ((((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ) +
                (((r : ℕ) + pq.2 * n + 2 : ℕ) : ℝ) / (n : ℝ)) := by
              rw [← add_div]
              exact div_le_div_of_nonneg_right hge hn_pos.le
            have hn_eq : ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 / (n : ℝ) := by field_simp [hn_pos.ne']
            have h2n : 1 / (n : ℝ) ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
            linarith [h2n, div_nonneg zero_le_one hn_pos.le]
          have hdec := curved_sub_straight_decay hτ hτ1 hα2
          have hif1 : (if αr pq ≤ 17 / 6 then (1 : ℝ) else (2 : ℝ) ^ (2 - αr pq)) ≤ 1 := by
            split_ifs with h
            · exact le_rfl
            · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
          have hsub_le : (∫ ρ in Ioo s τ⁻¹, ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
              ∫ rv in Ioi (3 : ℝ), rv ^ (-αr pq) ≤ 12 * τ := by
            have h1 := (le_abs_self _).trans hdec
            nlinarith [hτ]
          calc 2 * a pq.1 ^ 2 * ((∫ ρ in Ioo s τ⁻¹, ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
                ∫ rv in Ioi (3 : ℝ), rv ^ (-αr pq))
              ≤ 2 * a pq.1 ^ 2 * (12 * τ) := mul_le_mul_of_nonneg_left hsub_le (by positivity)
            _ = 24 * τ * a pq.1 ^ 2 := by ring
      · have hB0 : Bdiag pq = 0 := if_neg hpq
        rw [hB0, zero_add]
        have hd_pos : 0 < d.natAbs := by dsimp [d]; omega
        have hsum_ge_d : (d.natAbs : ℝ) ≤ (pq.1 : ℝ) + (pq.2 : ℝ) := by
          have : d.natAbs ≤ pq.1 + pq.2 := by dsimp [d]; omega
          exact_mod_cast this
        have hsplit_c : ∀ ρ ∈ Ioo s τ⁻¹,
            q_c pq ρ =
              (cp pq * (sym_d : ℂ)).re * (ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
              (ρ ^ (-αr pq) * (cp pq * ((Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
                Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
                (sym_d : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
          intro ρ _
          dsimp [q_c, d, sym_d]
          have hre_id : (cp pq * (Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) *
                (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) *
                ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).re =
              (cp pq * (symConst ((pq.1 : ℤ) - pq.2) : ℂ)).re +
              (cp pq * ((Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) *
                (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) *
                ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
                (symConst ((pq.1 : ℤ) - pq.2) : ℂ))).re := by
            rw [← Complex.add_re, ← mul_add, add_sub_cancel]
          simp only [Complex.ofReal_intCast, Complex.ofReal_sub] at hre_id ⊢
          rw [hre_id]; ring
        have hqs_eq : ∀ rv ∈ Ioi (3 : ℝ), q_s pq rv = (cp pq * (sym_d : ℂ)).re * rv ^ (-αr pq) := by
          intro rv _
          have h0 : Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((((pq.1 : ℤ) - pq.2 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ)) =
              (symConst d : ℂ) := by
            simpa [d] using (sym_phase_decomp d 0).1
          dsimp only [q_s, sym_d]
          rw [h0]; ring
        have hsym_c_int : IntegrableOn (fun ρ : ℝ => (cp pq * (sym_d : ℂ)).re *
            (ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) (Ioo s τ⁻¹) :=
          (integrableOn_curved_rpow hτ hτ1 (by linarith [hαr_lb pq, show (0 : ℝ) < 3 / (n : ℝ) by positivity])).const_mul _
        have herr_c_int : IntegrableOn (fun ρ : ℝ => (ρ ^ (-αr pq) * (cp pq *
            ((Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
              (sym_d : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
          have hcon : ∀ ρ ∈ Ioo s τ⁻¹, _ = _ := fun ρ hρ => sub_eq_iff_eq_add'.mpr (hsplit_c ρ hρ)
          exact ((hqc_int pq).sub hsym_c_int).congr_fun hcon measurableSet_Ioo
        have herr_bd_gen : |∫ ρ in Ioo s τ⁻¹, (ρ ^ (-αr pq) * (cp pq *
            ((Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
              Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
              (sym_d : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)| ≤
            2 * (d.natAbs : ℝ) * τ * (a pq.1 * a pq.2) *
              ∫ ρ in Ioo s τ⁻¹, ρ ^ (-(αr pq - 1)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hα1_nn : 0 ≤ αr pq - 1 := by
            have := hαr_lb pq
            have hpos3 : (0 : ℝ) < 3 / (n : ℝ) := by positivity
            linarith [Nat.cast_nonneg (α := ℝ) pq.1, Nat.cast_nonneg (α := ℝ) pq.2, hpos3]
          have hdom := (integrableOn_curved_rpow hτ hτ1 hα1_nn).const_mul (2 * (d.natAbs : ℝ) * τ * (a pq.1 * a pq.2))
          have hpt : ∀ ρ ∈ Ioo s τ⁻¹,
              ‖(ρ ^ (-αr pq) * (cp pq *
                ((Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
                  Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
                  (sym_d : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)‖ ≤
              (2 * (d.natAbs : ℝ) * τ * (a pq.1 * a pq.2)) *
                (ρ ^ (-(αr pq - 1)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
            intro ρ hρ
            have hρ0 : 0 < ρ := by linarith [hs2, hρ.1]
            have hτρ0 : 0 < τ * ρ := mul_pos hτ hρ0
            have hτρ1 : τ * ρ < 1 := by
              calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
                _ = 1 := mul_inv_cancel₀ hτ.ne'
            have hphase := sym_phase_decomp d (Real.arcsin (τ * ρ))
            have hsin : |Real.sin (Real.arcsin (τ * ρ))| = τ * ρ := by
              rw [Real.sin_arcsin (by linarith) hτρ1.le, abs_of_pos hτρ0]
            let ph_diff : ℂ :=
              (Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
                Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
              (sym_d : ℂ)
            have hph_bd : ‖ph_diff‖ ≤ 2 * (d.natAbs : ℝ) * (τ * ρ) := by
              simpa [ph_diff, sym_d, hsin] using hphase.2
            have hre_bd : |(cp pq * ph_diff).re| ≤ 2 * (d.natAbs : ℝ) * (τ * ρ) * (a pq.1 * a pq.2) := by
              calc |(cp pq * ph_diff).re| ≤ ‖cp pq * ph_diff‖ := Complex.abs_re_le_norm _
                _ = ‖cp pq‖ * ‖ph_diff‖ := norm_mul _ _
                _ ≤ (a pq.1 * a pq.2) * (2 * (d.natAbs : ℝ) * (τ * ρ)) := by
                  have hcp : ‖cp pq‖ = a pq.1 * a pq.2 := by dsimp [cp, a]; rw [norm_mul, Complex.norm_conj]
                  rw [hcp]
                  exact mul_le_mul_of_nonneg_left hph_bd (by positivity)
                _ = 2 * (d.natAbs : ℝ) * (τ * ρ) * (a pq.1 * a pq.2) := by ring
            have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
            have hpow_eq : ρ ^ (-αr pq) * ρ = ρ ^ (-(αr pq - 1)) := by
              conv_rhs => rw [show -(αr pq - 1) = -αr pq + 1 by ring, Real.rpow_add hρ0, Real.rpow_one]
            rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hρ0.le _), abs_of_pos hsq_pos]
            calc ρ ^ (-αr pq) * |(cp pq * ph_diff).re| / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
                ≤ ρ ^ (-αr pq) * (2 * (d.natAbs : ℝ) * (τ * ρ) * (a pq.1 * a pq.2)) /
                    Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by gcongr
              _ = (2 * (d.natAbs : ℝ) * τ * (a pq.1 * a pq.2)) *
                    ((ρ ^ (-αr pq) * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
              _ = _ := by rw [hpow_eq]
          have hmono := setIntegral_mono_on herr_c_int.norm hdom measurableSet_Ioo hpt
          rw [integral_const_mul] at hmono
          exact hmono
        rw [setIntegral_congr_fun measurableSet_Ioo hsplit_c, integral_add hsym_c_int herr_c_int]
        by_cases hd1 : d.natAbs = 1
        · have hw1 : wQ d.natAbs = 4 * (n : ℝ) * τ := by
            rw [hd1]; dsimp [wQ]
          have hodd_d : ¬ Even d := by
            intro ⟨m, hm⟩
            have : d.natAbs = 2 * m.natAbs := by
              have : d = 2 * m := by omega
              rw [this, Int.natAbs_mul]; norm_num
            omega
          have hsym0 : sym_d = 0 := if_neg hodd_d
          have hsym_c0 : ∫ ρ in Ioo s τ⁻¹, (cp pq * (sym_d : ℂ)).re *
              (ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) = 0 := by
            simp [hsym0]
          have hqs_0 : ∫ rv in Ioi (3 : ℝ), q_s pq rv = 0 := by
            rw [setIntegral_congr_fun measurableSet_Ioi hqs_eq]
            simp [hsym0]
          rw [hsym_c0, zero_add, hqs_0, sub_zero, hw1]
          have hsum1 : (1 : ℝ) ≤ (pq.1 : ℝ) + (pq.2 : ℝ) := by
            have hd_cast1 : (1 : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hd_pos
            linarith [hsum_ge_d]
          have hpow1 := curved_pow_n_le hτ hτ1 hn (by linarith [hαr_lb pq] : 1 + 3 / (n : ℝ) ≤ αr pq - 1)
          have h2_le1 : (2 : ℝ) ^ (-((αr pq - 1) - (1 + 3 / (n : ℝ)))) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [hαr_lb pq])
          have hn_bd : (2 : ℝ) * (n : ℝ) / 3 + 4 ≤ 2 * (n : ℝ) := by
            have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have herr1 : ∫ ρ in Ioo s τ⁻¹, ρ ^ (-(αr pq - 1)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 2 * (n : ℝ) := by
            calc _ ≤ ((2 : ℝ) * (n : ℝ) / 3 + 4) * (2 : ℝ) ^ (-((αr pq - 1) - (1 + 3 / (n : ℝ)))) := hpow1
              _ ≤ ((2 : ℝ) * (n : ℝ) / 3 + 4) * 1 := by gcongr
              _ ≤ 2 * (n : ℝ) := by linarith
          have hfinal := (le_abs_self _).trans herr_bd_gen
          have hd_cast : (d.natAbs : ℝ) = 1 := by exact_mod_cast hd1
          rw [hd_cast, mul_one] at hfinal
          calc _ ≤ 2 * τ * (a pq.1 * a pq.2) * (2 * (n : ℝ)) :=
                hfinal.trans (mul_le_mul_of_nonneg_left herr1 (by positivity))
            _ = 4 * (n : ℝ) * τ * (a pq.1 * a pq.2) := by ring
        · have hd2 : 2 ≤ d.natAbs := by omega
          have hw2 : wQ d.natAbs = 12 * (d.natAbs : ℝ) * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) * τ := by
            dsimp [wQ]; rw [if_neg (by omega), if_neg hd1]
          rw [hw2]
          have hd2_r : (2 : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hd2
          have hαr_gt : 17 / 6 < αr pq := by
            have := hαr_lb pq
            have : 0 < 3 / (n : ℝ) := by positivity
            linarith
          have hsym_sub : |(∫ ρ in Ioo s τ⁻¹, (cp pq * (sym_d : ℂ)).re *
              (ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) - ∫ rv in Ioi (3 : ℝ), q_s pq rv| ≤
              12 * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) * τ * (a pq.1 * a pq.2) := by
            rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hqs_eq, integral_const_mul,
              ← mul_sub, abs_mul]
            have hdec := curved_sub_straight_decay hτ hτ1 (by linarith : 2 ≤ αr pq)
            rw [if_neg (not_le.mpr hαr_gt)] at hdec
            have hsym_bd : |sym_d| ≤ 2 := by dsimp [sym_d, symConst]; split_ifs <;> norm_num
            have hre_bd : |(cp pq * (sym_d : ℂ)).re| ≤ 2 * (a pq.1 * a pq.2) := by
              calc _ ≤ ‖cp pq * (sym_d : ℂ)‖ := Complex.abs_re_le_norm _
                _ = ‖cp pq‖ * |sym_d| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                _ ≤ (a pq.1 * a pq.2) * 2 := by
                  have hcp : ‖cp pq‖ = a pq.1 * a pq.2 := by dsimp [cp, a]; rw [norm_mul, Complex.norm_conj]
                  rw [hcp]; exact mul_le_mul_of_nonneg_left hsym_bd (by positivity)
                _ = 2 * (a pq.1 * a pq.2) := by ring
            have h2_le : (2 : ℝ) ^ (2 - αr pq) ≤ (2 : ℝ) ^ (1 - (d.natAbs : ℝ)) := by
              have := hαr_lb pq
              have : 0 ≤ 3 / (n : ℝ) := by positivity
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have h2_eq : 2 * (2 : ℝ) ^ (1 - (d.natAbs : ℝ)) = (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) := by
              nth_rw 1 [← Real.rpow_one (2 : ℝ)]
              rw [← Real.rpow_add (by norm_num)]
              congr 1; ring
            calc |(cp pq * (sym_d : ℂ)).re| *
                  |(∫ ρ in Ioo s τ⁻¹, ρ ^ (-αr pq) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
                    ∫ rv in Ioi (3 : ℝ), rv ^ (-αr pq)|
                ≤ (2 * (a pq.1 * a pq.2)) * (12 * (2 : ℝ) ^ (2 - αr pq) * τ) := by gcongr
              _ ≤ (2 * (a pq.1 * a pq.2)) * (12 * (2 : ℝ) ^ (1 - (d.natAbs : ℝ)) * τ) := by gcongr
              _ = 12 * (2 * (2 : ℝ) ^ (1 - (d.natAbs : ℝ))) * τ * (a pq.1 * a pq.2) := by ring
              _ = 12 * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) * τ * (a pq.1 * a pq.2) := by rw [h2_eq]
          have herr2 : |∫ ρ in Ioo s τ⁻¹, (ρ ^ (-αr pq) * (cp pq *
              ((Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * (Real.arcsin (τ * ρ) : ℂ)) +
                Complex.exp (-Complex.I * ((d : ℝ) : ℂ) * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
                (sym_d : ℂ))).re) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)| ≤
              6 * (d.natAbs : ℝ) * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) * τ * (a pq.1 * a pq.2) := by
            have hpow2 := curved_pow_ge2_le hτ hτ1 (by
              have h1 := hαr_lb pq
              have h2 : (0 : ℝ) ≤ 3 / (n : ℝ) := by positivity
              linarith : 2 ≤ αr pq - 1)
            have h2_le : (2 : ℝ) ^ (2 - (αr pq - 1)) ≤ (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) := by
              have := hαr_lb pq
              have : 0 ≤ 3 / (n : ℝ) := by positivity
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            calc _ ≤ 2 * (d.natAbs : ℝ) * τ * (a pq.1 * a pq.2) *
                    ∫ ρ in Ioo s τ⁻¹, ρ ^ (-(αr pq - 1)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := herr_bd_gen
              _ ≤ 2 * (d.natAbs : ℝ) * τ * (a pq.1 * a pq.2) * (3 * (2 : ℝ) ^ (2 - (αr pq - 1))) := by gcongr
              _ ≤ 2 * (d.natAbs : ℝ) * τ * (a pq.1 * a pq.2) * (3 * (2 : ℝ) ^ (2 - (d.natAbs : ℝ))) := by gcongr
              _ = 6 * (d.natAbs : ℝ) * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) * τ * (a pq.1 * a pq.2) := by ring
          have h12_le : 12 * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) ≤ 6 * (d.natAbs : ℝ) * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) := by
            have h2pos : 0 ≤ (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) := Real.rpow_nonneg (by norm_num) _
            have h6d : (12 : ℝ) ≤ 6 * (d.natAbs : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right h6d h2pos
          have h1 := (le_abs_self _).trans hsym_sub
          have h2 := (le_abs_self _).trans herr2
          have hadd : (12 * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) * τ * (a pq.1 * a pq.2)) +
              (6 * (d.natAbs : ℝ) * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) * τ * (a pq.1 * a pq.2)) ≤
              12 * (d.natAbs : ℝ) * (2 : ℝ) ^ (2 - (d.natAbs : ℝ)) * τ * (a pq.1 * a pq.2) := by
            nlinarith [mul_nonneg hτ.le (mul_nonneg (norm_nonneg (h ((r : ℕ) + pq.1 * n + 2)))
              (norm_nonneg (h ((r : ℕ) + pq.2 * n + 2))))]
          linarith
    have hwQ_tsum_le : ∑' d : ℕ, wQ d ≤ 4 * (n : ℝ) * τ + 48 * τ * (3 / 2 : ℝ) := by
      let w_ge2 : ℕ → ℝ := fun d => if d < 2 then 0 else (d : ℝ) * (1 / 2 : ℝ) ^ d
      have htel2 : ∀ M : ℕ, ∑ d ∈ Finset.range M, w_ge2 d ≤ 3 / 2 := by
        intro M
        rcases le_or_gt M 2 with hM | hM
        · have hz : ∑ d ∈ Finset.range M, w_ge2 d = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have : d < 2 := (Finset.mem_range.mp hd).trans_le hM
            dsimp [w_ge2]; rw [if_pos this]
          rw [hz]; norm_num
        · have hsplit : Finset.range M = Finset.range 2 ∪ (Finset.range M \ Finset.range 2) :=
            (Finset.union_sdiff_of_subset (Finset.range_mono hM.le)).symm
          have hsum_0 : ∑ d ∈ Finset.range 2, w_ge2 d = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have : d < 2 := Finset.mem_range.mp hd
            dsimp [w_ge2]; rw [if_pos this]
          have hdiff_sum : ∑ d ∈ Finset.range M \ Finset.range 2, w_ge2 d =
              ∑ d ∈ Finset.range (M - 2), ((d + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (d + 2) := by
            have hbi : Finset.range M \ Finset.range 2 = (Finset.range (M - 2)).image (· + 2) := by
              ext d; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image]; constructor
              · rintro ⟨hd1, hd2⟩; refine ⟨d - 2, by omega, by omega⟩
              · rintro ⟨k, hk, rfl⟩; omega
            rw [hbi, Finset.sum_image (fun a _ b _ h => by omega)]
            refine Finset.sum_congr rfl fun d _ => ?_
            simp [w_ge2]
          have htel' : ∑ d ∈ Finset.range (M - 2), ((d + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (d + 2) ≤ 3 / 2 := by
            have hsub : ∀ d : ℕ, ((d + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (d + 2) =
                2 * (((d + 2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (d + 2) -
                  2 * ((((d + 1 + 2 : ℕ) : ℝ) + 1)) * (1 / 2 : ℝ) ^ (d + 1 + 2) := by
              intro d; push_cast; ring
            simp_rw [hsub]
            rw [Finset.sum_range_sub' (fun d => 2 * (((d + 2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (d + 2)) (M - 2)]
            have hnn : 0 ≤ 2 * (((M - 2 + 2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (M - 2 + 2) := by positivity
            norm_num; linarith
          rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, hsum_0, zero_add, hdiff_sum]
          exact htel'
      have hwge2_sum : Summable w_ge2 := summable_of_sum_range_le (fun d => by dsimp [w_ge2]; split_ifs <;> positivity) htel2
      have hwge2_le : ∑' d : ℕ, w_ge2 d ≤ 3 / 2 := hwge2_sum.tsum_le_of_sum_range_le htel2
      let w_upper : ℕ → ℝ := fun d => (if d = 1 then 4 * (n : ℝ) * τ else 0) + (48 * τ) * w_ge2 d
      have hu_sum : Summable w_upper :=
        (summable_of_ne_finset_zero (s := {1}) fun d hd => by
          simp only [Finset.mem_singleton] at hd; simp [hd]).add (hwge2_sum.mul_left _)
      have hle_pt : ∀ d : ℕ, wQ d ≤ w_upper d := fun d => by
        dsimp [wQ, w_upper, w_ge2]
        by_cases h0 : d = 0
        · subst h0; simp
        · by_cases h1 : d = 1
          · subst h1; simp
          · have hd2 : ¬ d < 2 := by omega
            rw [if_neg h0, if_neg h1, if_neg h1, if_neg hd2, zero_add]
            have h2d : (2 : ℝ) ^ (2 - (d : ℝ)) = 4 * (1 / 2 : ℝ) ^ d := by
              rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_two, ← Real.rpow_natCast (1 / 2 : ℝ) d,
                one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num
            rw [h2d]; ring_nf; exact le_rfl
      have hs1_sum : Summable (fun d : ℕ => if d = 1 then 4 * (n : ℝ) * τ else 0) :=
        summable_of_ne_finset_zero (s := {1}) fun d hd => by simp only [Finset.mem_singleton] at hd; simp [hd]
      have hs1_val : ∑' d : ℕ, (if d = 1 then 4 * (n : ℝ) * τ else 0) = 4 * (n : ℝ) * τ := by
        rw [tsum_ite_eq]
      calc ∑' d : ℕ, wQ d ≤ ∑' d : ℕ, w_upper d := hwQ_sum.tsum_le_tsum hle_pt hu_sum
        _ = (∑' d : ℕ, if d = 1 then 4 * (n : ℝ) * τ else 0) + (48 * τ) * ∑' d : ℕ, w_ge2 d := by
            dsimp [w_upper]; rw [hs1_sum.tsum_add (hwge2_sum.mul_left _), tsum_mul_left]
        _ ≤ 4 * (n : ℝ) * τ + 48 * τ * (3 / 2 : ℝ) := by rw [hs1_val]; gcongr
    have hdiag_val : ∑' pq : ℕ × ℕ, Bdiag pq = 24 * τ * ∑' m : ℕ, a m ^ 2 := by
      have hinj : Function.Injective (fun m : ℕ => (m, m)) := fun m₁ m₂ heq => by simpa using heq
      have hsupp : Function.support Bdiag ⊆ Set.range (fun m : ℕ => (m, m)) := by
        intro pq hpq
        by_cases h : pq.1 = pq.2
        · exact ⟨pq.1, Prod.ext rfl h⟩
        · exfalso; exact hpq (by simp [Bdiag, h])
      rw [← hinj.tsum_eq hsupp]
      have heq : (fun m : ℕ => Bdiag (m, m)) = (fun m : ℕ => 24 * τ * a m ^ 2) := by
        ext m; dsimp [Bdiag]; simp
      rw [heq, tsum_mul_left]
    calc ∑' pq : ℕ × ℕ, ((∫ ρ in Ioo s τ⁻¹, q_c pq ρ) - ∫ rv in Ioi (3 : ℝ), q_s pq rv)
        ≤ ∑' pq : ℕ × ℕ, (Bdiag pq + wQ ((pq.1 : ℤ) - pq.2).natAbs * (a pq.1 * a pq.2)) :=
          (hq_sum_c.sub hq_sum_s).tsum_le_tsum hterm_bd (hBdiag_sum.add hBoff_sum)
      _ = (∑' pq : ℕ × ℕ, Bdiag pq) + ∑' pq : ℕ × ℕ, wQ ((pq.1 : ℤ) - pq.2).natAbs * (a pq.1 * a pq.2) :=
          hBdiag_sum.tsum_add hBoff_sum
      _ ≤ 24 * τ * ∑' m : ℕ, a m ^ 2 + 2 * (∑' d : ℕ, wQ d) * ∑' m : ℕ, a m ^ 2 := by
          rw [hdiag_val]; gcongr
      _ ≤ 24 * τ * ∑' m : ℕ, a m ^ 2 + 2 * (4 * (n : ℝ) * τ + 48 * τ * (3 / 2 : ℝ)) * ∑' m : ℕ, a m ^ 2 := by
          gcongr
      _ = (24 + 8 * (n : ℝ) + 48 * 3) * τ * ∑' m : ℕ, ‖h ((r : ℕ) + m * n + 2)‖ ^ 2 := by
          dsimp [a]; ring
  calc ∑ r : Fin n, ((∫ ρ in Ioo s τ⁻¹, _) - (∫ rv in Ioi (3 : ℝ), _))
      ≤ ∑ r : Fin n, (24 + 8 * (n : ℝ) + 48 * 3) * τ * ∑' m : ℕ, ‖h ((r : ℕ) + m * n + 2)‖ ^ 2 :=
        Finset.sum_le_sum fun r _ => hres_bd r
    _ = (24 + 8 * (n : ℝ) + 48 * 3) * τ * ∑ r : Fin n, ∑' m : ℕ, ‖h ((r : ℕ) + m * n + 2)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (24 + 8 * (n : ℝ) + 48 * 3) * τ * ∑' j : ℕ, ‖h (j + 2)‖ ^ 2 := by
        have htot := (sum_norm_sq_tail_geom hn h hsumm ⟨0, by omega⟩).2
        rw [tsum_fintype] at htot
        rw [htot]
    _ ≤ (24 + 8 * (n : ℝ) + 48 * 3) * τ * ((n : ℝ) / Real.pi) := by gcongr
    _ ≤ (24 + 8 * (n : ℝ) + 48 * 3) * τ * ((n : ℝ) / 3) := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hdiv : (n : ℝ) / Real.pi ≤ (n : ℝ) / 3 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hpi3.le
        gcongr
    _ ≤ 17 * (n : ℝ) ^ 2 * τ := by
        have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1 : (24 + 8 * (n : ℝ) + 48 * 3) * ((n : ℝ) / 3) ≤ 17 * (n : ℝ) ^ 2 := by nlinarith
        have heq : (24 + 8 * (n : ℝ) + 48 * 3) * τ * ((n : ℝ) / 3) =
            ((24 + 8 * (n : ℝ) + 48 * 3) * ((n : ℝ) / 3)) * τ := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right h1 hτ.le

end FinalBounds

end CurvH4H3Helpers

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro n hn τ h hτ hτ0 hsumm henergy
  dsimp only
  have hn6 : 6 ≤ n := hn
  set s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
  let r₀ : Fin n := ⟨n - 2, by omega⟩
  let Lf : ℝ → ℝ → ℝ := fun ρ θ =>
    2 * ρ ^ (1 / (n : ℝ) - 1) * (CurvH4H3Helpers.W_res h n ρ θ r₀).re
  let Qf : ℝ → ℝ → ℝ := fun ρ θ =>
    ρ ^ (1 / (n : ℝ) - 1) * ∑ r : Fin n, ‖CurvH4H3Helpers.W_res h n ρ θ r‖ ^ 2
  obtain ⟨hLc_int, hLs_int, hL_bd⟩ := CurvH4H3Helpers.curved_ltail_bound hn6 hτ hτ0 h hsumm henergy
  obtain ⟨hQc_int, hQs_int, hQ_bd⟩ := CurvH4H3Helpers.curved_q_bound hn6 hτ hτ0 h hsumm henergy
  obtain ⟨hs2, _, _, _, _⟩ := CurvH4H3Helpers.s_bounds hτ hτ0
  have hE_c : ∀ ρ ∈ Set.Ioo s τ⁻¹,
      (((ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * ∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ, h (j + 2) * ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * (Real.arcsin (τ * ρ) +
              2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
          ρ ^ (1 / (n : ℝ) - 1)) +
        ((ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * ∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ, h (j + 2) * ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * ((Real.pi - Real.arcsin (τ * ρ)) +
              2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
          ρ ^ (1 / (n : ℝ) - 1))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
      (Lf ρ (Real.arcsin (τ * ρ)) + Lf ρ (Real.pi - Real.arcsin (τ * ρ))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) +
      (Qf ρ (Real.arcsin (τ * ρ)) + Qf ρ (Real.pi - Real.arcsin (τ * ρ))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
    intro ρ hρ
    have hρ1 : 1 < ρ := by linarith [hs2, hρ.1]
    rw [CurvH4H3Helpers.E_eq_fourier h hn6 hsumm hρ1 (Real.arcsin (τ * ρ)),
      CurvH4H3Helpers.E_eq_fourier h hn6 hsumm hρ1 (Real.pi - Real.arcsin (τ * ρ))]
    dsimp [Lf, Qf, r₀]
    ring
  have hE_s : ∀ rv ∈ Set.Ioi (3 : ℝ),
      (((rv ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * ∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ, h (j + 2) * ((rv ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * (0 + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
              (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
          rv ^ (1 / (n : ℝ) - 1)) +
        ((rv ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * ∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ, h (j + 2) * ((rv ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * (Real.pi + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
              (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
          rv ^ (1 / (n : ℝ) - 1))) =
      (Lf rv 0 + Lf rv Real.pi) + (Qf rv 0 + Qf rv Real.pi) := by
    intro rv hr
    have hr1 : 1 < rv := by linarith [Set.mem_Ioi.mp hr]
    rw [CurvH4H3Helpers.E_eq_fourier h hn6 hsumm hr1 0,
      CurvH4H3Helpers.E_eq_fourier h hn6 hsumm hr1 Real.pi]
    dsimp [Lf, Qf, r₀]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hE_c,
    MeasureTheory.integral_add hLc_int hQc_int,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hE_s,
    MeasureTheory.integral_add hLs_int hQs_int]
  have htot_bd : (10 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))) +
      17 * (n : ℝ) ^ 2 * τ ≤
      39 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) := by
    have hnn : 0 ≤ (n : ℝ) ^ 2 * τ := by positivity
    linarith
  linarith
