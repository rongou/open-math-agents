import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Proof of `Green93.green_93.variants.bskk_small.R1.H2.R1.H2`

Multi-prime polynomial Bombieri–Vinogradov bound for `𝒫 = {2, 3, 5, 7}` (mod 210):
1. Fourier & residue character expansion reducing `Δ_𝒫(n; m)` to `(m+1)^4 ∑ δ_𝒫(n; ℓ)`.
2. Small-degree (`1 ≤ L ≤ ⌊n^(1/3)⌋`) exponential decay bound and iterative polynomial
   large-sieve bound for `δ_𝒫(n; ℓ)`.
3. Three-regime assembly yielding `Δ_𝒫(n; m) ≤ n^(-30)` for all sufficiently large `n`.
-/

open scoped BigOperators Classical
open Polynomial

namespace BSKKH2

/- ### Four-prime setup `𝒫 = {2, 3, 5, 7}` -/

def p4 : Fin 4 → ℕ := ![2, 3, 5, 7]

lemma p4_prime (i : Fin 4) : (p4 i).Prime := by
  fin_cases i <;> decide

instance instFactP4Prime (i : Fin 4) : Fact (p4 i).Prime := ⟨p4_prime i⟩

lemma p4_pos (i : Fin 4) : 0 < p4 i := (p4_prime i).pos

lemma prod_p4 : (∏ i : Fin 4, p4 i) = 210 := by decide

lemma p4_dvd_210 (i : Fin 4) : p4 i ∣ 210 := by
  fin_cases i <;> decide

lemma p4_coprime {i j : Fin 4} (hij : i ≠ j) : Nat.Coprime (p4 i) (p4 j) := by
  fin_cases i <;> fin_cases j <;> simp_all [p4] <;> decide

/- ### Additive character `e(x) = exp(2πix)` and Fourier transform `muHat` -/

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  simp only [e, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma e_sub (x y : ℝ) : e (x - y) = e x * (e y)⁻¹ := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_nat_mul (k : ℕ) (x : ℝ) : e (k * x) = (e x) ^ k := by
  simp only [e, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1; ring

lemma e_int_mul (k : ℤ) (x : ℝ) : e (k * x) = (e x) ^ k := by
  simp only [e, Complex.ofReal_mul, Complex.ofReal_intCast, ← Complex.exp_int_mul]
  congr 1; ring

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  simp only [e, h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

lemma e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (x : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hn]; ring
    exact_mod_cast h1
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

lemma phase_pow_eq_e {Q R l k : ℕ} (hQR : Q * R = 210) :
    Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q) =
      e ((k : ℝ) / Q + (l : ℝ) / R) := by
  have hQ : (Q : ℝ) ≠ 0 := by
    intro h; rw [Nat.cast_eq_zero] at h; rw [h, zero_mul] at hQR; omega
  have hR : (R : ℝ) ≠ 0 := by
    intro h; rw [Nat.cast_eq_zero] at h; rw [h, mul_zero] at hQR; omega
  have hQR' : (Q : ℂ) * (R : ℂ) = 210 := by exact_mod_cast hQR
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  rw [← Complex.exp_nat_mul, e]
  congr 1
  have hfracC : (((k * R + l * Q : ℕ) : ℂ) / 210) = ((k : ℂ) / Q + (l : ℂ) / R) := by
    push_cast
    rw [← hQR']
    field_simp
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [← hfracC]
  push_cast
  ring

noncomputable def muHat (M : ℕ) (x : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (M + 1), e ((j : ℝ) * x)) / ((M + 1 : ℕ) : ℂ)

lemma muHat_zero (M : ℕ) : muHat M 0 = 1 := by
  simp only [muHat, mul_zero, e_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M))

lemma muHat_add_int (M : ℕ) (x : ℝ) (k : ℤ) : muHat M (x + k) = muHat M x := by
  simp only [muHat]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h : (j : ℝ) * (x + (k : ℝ)) = (j : ℝ) * x + ((j : ℤ) * k : ℤ) := by push_cast; ring
  rw [h, e_add_int]

lemma norm_muHat_le_one (M : ℕ) (x : ℝ) : ‖muHat M x‖ ≤ 1 := by
  rw [muHat, norm_div]
  have hpos : (0 : ℝ) < ‖((M + 1 : ℕ) : ℂ)‖ := by rw [Complex.norm_natCast]; positivity
  rw [div_le_one hpos]
  calc ‖∑ j ∈ Finset.range (M + 1), e ((j : ℝ) * x)‖
      ≤ ∑ j ∈ Finset.range (M + 1), ‖e ((j : ℝ) * x)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.range (M + 1), (1 : ℝ) := Finset.sum_congr rfl (fun j _ => norm_e _)
    _ = ((M + 1 : ℕ) : ℝ) := by simp
    _ = ‖((M + 1 : ℕ) : ℂ)‖ := (Complex.norm_natCast (M + 1)).symm

lemma norm_muHat_lt_one_of_not_int {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k) :
    ‖muHat M x‖ < 1 := by
  have he_ne : e x ≠ 1 := fun h => hx ((e_eq_one_iff x).mp h)
  have hpair_lt : ‖1 + e x‖ < 2 := by
    have hre_lt : (e x).re < 1 := by
      have hle : (e x).re ≤ 1 := by
        calc (e x).re ≤ ‖e x‖ := Complex.re_le_norm (e x)
          _ = 1 := norm_e x
      refine lt_of_le_of_ne hle ?_
      intro hre
      apply he_ne
      have hsq : (e x).re ^ 2 + (e x).im ^ 2 = 1 := by
        have h1 : Complex.normSq (e x) = 1 := by
          rw [← Complex.sq_norm, norm_e]; norm_num
        simpa [Complex.normSq_apply, sq] using h1
      have him : (e x).im = 0 := by nlinarith
      exact Complex.ext hre him
    have hnsq : ‖1 + e x‖ ^ 2 < 4 := by
      have h1 : ‖1 + e x‖ ^ 2 = Complex.normSq (1 + e x) := Complex.sq_norm _
      have h2 : Complex.normSq (e x) = 1 := by rw [← Complex.sq_norm, norm_e]; norm_num
      rw [h1, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      have h3 : (e x).re * (e x).re + (e x).im * (e x).im = 1 := by simpa [Complex.normSq_apply] using h2
      nlinarith
    nlinarith [norm_nonneg (1 + e x)]
  rw [muHat, norm_div]
  have hpos : (0 : ℝ) < ‖((M + 1 : ℕ) : ℂ)‖ := by rw [Complex.norm_natCast]; positivity
  rw [div_lt_one hpos]
  have hsplit : ∑ j ∈ Finset.range (M + 1), e ((j : ℝ) * x) =
      (1 + e x) + ∑ j ∈ Finset.Ico 2 (M + 1), e ((j : ℝ) * x) := by
    have h2 : 2 ≤ M + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ h2]
    simp [Finset.sum_range_succ, e_zero]
  calc ‖∑ j ∈ Finset.range (M + 1), e ((j : ℝ) * x)‖
      = ‖(1 + e x) + ∑ j ∈ Finset.Ico 2 (M + 1), e ((j : ℝ) * x)‖ := by rw [hsplit]
    _ ≤ ‖1 + e x‖ + ‖∑ j ∈ Finset.Ico 2 (M + 1), e ((j : ℝ) * x)‖ := norm_add_le _ _
    _ ≤ ‖1 + e x‖ + ∑ j ∈ Finset.Ico 2 (M + 1), ‖e ((j : ℝ) * x)‖ :=
        add_le_add le_rfl (norm_sum_le _ _)
    _ = ‖1 + e x‖ + ((M + 1 - 2 : ℕ) : ℝ) := by
        congr 1
        calc ∑ j ∈ Finset.Ico 2 (M + 1), ‖e ((j : ℝ) * x)‖
            = ∑ _j ∈ Finset.Ico 2 (M + 1), (1 : ℝ) := Finset.sum_congr rfl (fun j _ => norm_e _)
          _ = ((M + 1 - 2 : ℕ) : ℝ) := by simp
    _ < 2 + ((M + 1 - 2 : ℕ) : ℝ) := by linarith
    _ = ((M + 1 : ℕ) : ℝ) := by
        have : (M + 1 - 2 : ℕ) + 2 = M + 1 := by omega
        have : ((M + 1 - 2 : ℕ) : ℝ) + 2 = ((M + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
    _ = ‖((M + 1 : ℕ) : ℂ)‖ := (Complex.norm_natCast (M + 1)).symm

lemma exists_beta_lt_one {M : ℕ} (hM : 1 ≤ M) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ k : ℤ, ¬((210 : ℤ) ∣ k) → ‖muHat M ((k : ℝ) / 210)‖ ≤ β := by
  let S : Finset ℕ := Finset.Ico 1 210
  have hS : S.Nonempty := ⟨1, by simp [S]⟩
  let g : ℕ → ℝ := fun r => ‖muHat M ((r : ℝ) / 210)‖
  let β := S.sup' hS g
  refine ⟨β, ?_, ?_, ?_⟩
  · exact le_trans (norm_nonneg _) (Finset.le_sup' g (show 1 ∈ S by simp [S]))
  · rw [Finset.sup'_lt_iff]
    intro r hr
    rw [Finset.mem_Ico] at hr
    apply norm_muHat_lt_one_of_not_int hM
    rintro ⟨q, hq⟩
    have h1 : (r : ℝ) = (q : ℝ) * 210 := by linarith
    have h2 : (r : ℤ) = q * 210 := by exact_mod_cast h1
    omega
  · intro k hk
    let r : ℕ := (k % 210).toNat
    have hmod_nn : 0 ≤ k % 210 := Int.emod_nonneg k (by norm_num)
    have hmod_lt : k % 210 < 210 := Int.emod_lt_of_pos k (by norm_num)
    have hmod_ne : k % 210 ≠ 0 := fun h => hk (Int.dvd_iff_emod_eq_zero.mpr h)
    have hr_mem : r ∈ S := by
      rw [Finset.mem_Ico]
      omega
    have hdiv : (k : ℝ) / 210 = (r : ℝ) / 210 + ((k / 210 : ℤ) : ℝ) := by
      have h1 : (k : ℤ) = (r : ℤ) + (k / 210) * 210 := by
        have h2 : (r : ℤ) = k % 210 := Int.toNat_of_nonneg hmod_nn
        rw [h2]
        linarith [Int.emod_add_mul_ediv k 210]
      have h2 : (k : ℝ) = (r : ℝ) + ((k / 210 : ℤ) : ℝ) * 210 := by exact_mod_cast h1
      linarith
    rw [hdiv, muHat_add_int]
    exact Finset.le_sup' g hr_mem

lemma gamma_lt_one_and_exists_alpha {M s : ℕ} {γ : ℝ}
    (hF : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖(∑ j ∈ Finset.range (M + 1),
        (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) /
          ((M + 1 : ℕ) : ℂ)‖ ^ s < (Q : ℝ) ^ (1 - γ)) :
    γ < 1 ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
        ∑ k ∈ Finset.range Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s ≤ α * (Q : ℝ) ^ (1 - γ) := by
  have hF' : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s < (Q : ℝ) ^ (1 - γ) := by
    intro Q R l hQR hQ hl
    have h := hF Q R l hQR hQ hl
    convert h using 2 with k _
    congr 1
    congr 1
    simp only [muHat]
    apply congrArg (· / ((M + 1 : ℕ) : ℂ))
    apply Finset.sum_congr rfl
    intro j _
    rw [phase_pow_eq_e hQR, ← e_nat_mul]
  have hγ_lt : γ < 1 := by
    have h210 := hF' 210 1 0 (by norm_num) (by norm_num) (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h210
    have h0_mem : (0 : ℕ) ∈ Finset.range 210 := by simp
    let f210 : ℕ → ℝ := fun k => ‖muHat M ((k : ℝ) / 210 + 0 / 1)‖ ^ s
    have h1_le : (1 : ℝ) ≤ ∑ k ∈ Finset.range 210, f210 k := by
      calc (1 : ℝ) = f210 0 := by simp [f210, muHat_zero]
        _ ≤ ∑ k ∈ Finset.range 210, f210 k := Finset.single_le_sum (f := f210) (fun k _ => by positivity) h0_mem
    have hlt : (1 : ℝ) < (210 : ℝ) ^ (1 - γ) := lt_of_le_of_lt h1_le h210
    by_contra hge; push Not at hge
    have : (210 : ℝ) ^ (1 - γ) ≤ 1 := by
      calc (210 : ℝ) ^ (1 - γ) ≤ (210 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero _
    linarith
  refine ⟨hγ_lt, ?_⟩
  obtain ⟨triples, htriples⟩ : ∃ T : Finset (ℕ × ℕ × ℕ),
      ∀ Q R l, (Q, R, l) ∈ T ↔ Q * R = 210 ∧ 1 < Q ∧ l < R := by
    refine ⟨((Finset.range 211 ×ˢ Finset.range 211) ×ˢ Finset.range 211).image (fun x => (x.1.1, x.1.2, x.2)) |>.filter
      (fun t => t.1 * t.2.1 = 210 ∧ 1 < t.1 ∧ t.2.2 < t.2.1), ?_⟩
    intro Q R l
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨hQR, hQ, hl⟩
      have hQle : Q ≤ 210 := Nat.le_of_dvd (by norm_num) ⟨R, hQR.symm⟩
      have hRle : R ≤ 210 := Nat.le_of_dvd (by norm_num) ⟨Q, by linarith⟩
      refine ⟨⟨((Q, R), l), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩, hQR, hQ, hl⟩ <;> dsimp only <;> omega
  have hne : triples.Nonempty := ⟨(210, 1, 0), (htriples 210 1 0).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
  let ratio : ℕ × ℕ × ℕ → ℝ := fun t =>
    (∑ k ∈ Finset.range t.1, ‖muHat M ((k : ℝ) / t.1 + (t.2.2 : ℝ) / t.2.1)‖ ^ s) / (t.1 : ℝ) ^ (1 - γ)
  let α := max (1 / 2 : ℝ) (triples.sup' hne ratio)
  refine ⟨α, by positivity, ?_, ?_⟩
  · apply max_lt (by norm_num)
    rw [Finset.sup'_lt_iff]
    rintro ⟨Q, R, l⟩ ht
    obtain ⟨hQR, hQ, hl⟩ := (htriples Q R l).mp ht
    have hQpos : (0 : ℝ) < (Q : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < Q)) _
    exact (div_lt_one hQpos).mpr (hF' Q R l hQR hQ hl)
  · intro Q R l hQR hQ hl
    have ht_mem : (Q, R, l) ∈ triples := (htriples Q R l).mpr ⟨hQR, hQ, hl⟩
    have hle : ratio (Q, R, l) ≤ α := le_trans (Finset.le_sup' (f := ratio) ht_mem) (le_max_right _ _)
    have hQpos : (0 : ℝ) < (Q : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < Q)) _
    exact (div_le_iff₀ hQpos).mp hle

/- ### Algebraic polynomial residue `resDiv` on `(ZMod p)[X]` -/

noncomputable def resDiv {p : ℕ} [Fact p.Prime] (A D : (ZMod p)[X]) : ZMod p :=
  if D.natDegree = 0 then 0 else (A %ₘ D).coeff (D.natDegree - 1)

lemma resDiv_zero_left {p : ℕ} [Fact p.Prime] (D : (ZMod p)[X]) : resDiv 0 D = 0 := by
  simp [resDiv]

lemma resDiv_add {p : ℕ} [Fact p.Prime] (A B D : (ZMod p)[X]) (_hD : D.Monic) :
    resDiv (A + B) D = resDiv A D + resDiv B D := by
  unfold resDiv
  split_ifs
  · simp
  · rw [Polynomial.add_modByMonic, Polynomial.coeff_add]

lemma resDiv_C_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) (A D : (ZMod p)[X]) :
    resDiv (C c * A) D = c * resDiv A D := by
  unfold resDiv
  split_ifs
  · simp
  · rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]

lemma resDiv_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (S : Finset ι) (f : ι → (ZMod p)[X])
    (D : (ZMod p)[X]) (hD : D.Monic) :
    resDiv (∑ i ∈ S, f i) D = ∑ i ∈ S, resDiv (f i) D := by
  induction S using Finset.induction_on with
  | empty => simp [resDiv_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, resDiv_add _ _ _ hD, ih, Finset.sum_insert ha]

lemma resDiv_modByMonic {p : ℕ} [Fact p.Prime] (A D : (ZMod p)[X]) (hD : D.Monic) :
    resDiv (A %ₘ D) D = resDiv A D := by
  unfold resDiv
  split_ifs
  · rfl
  · rw [(Polynomial.modByMonic_eq_self_iff hD).mpr (Polynomial.degree_modByMonic_lt A hD)]

lemma resDiv_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] {A D : (ZMod p)[X]} (hD : D.Monic) (hdvd : D ∣ A) :
    resDiv A D = 0 := by
  unfold resDiv
  split_ifs
  · rfl
  · rw [(Polynomial.modByMonic_eq_zero_iff_dvd hD).mpr hdvd, Polynomial.coeff_zero]

lemma resDiv_mul_cancel_left {p : ℕ} [Fact p.Prime] {K A H : (ZMod p)[X]}
    (hK : K.Monic) (hH : H.Monic) :
    resDiv (K * A) (K * H) = resDiv A H := by
  have hKH : (K * H).Monic := hK.mul hH
  have hdegKH : (K * H).natDegree = K.natDegree + H.natDegree :=
    Polynomial.natDegree_mul hK.ne_zero hH.ne_zero
  -- Write A = Q * H + R with R = A %ₘ H
  set Q := A /ₘ H
  set R := A %ₘ H
  have hdiv : R + H * Q = A := Polynomial.modByMonic_add_div A H
  have hmod : (K * A) %ₘ (K * H) = K * R := by
    have heq : K * A = K * R + (K * H) * Q := by rw [← hdiv]; ring
    have hzero_mod : ((K * H) * Q) %ₘ (K * H) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hKH).mpr (dvd_mul_right _ _)
    rw [heq, Polynomial.add_modByMonic, hzero_mod, add_zero]
    rw [Polynomial.modByMonic_eq_self_iff hKH]
    by_cases hR0 : R = 0
    · rw [hR0, mul_zero, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hKH.ne_zero)
    · have hRlt : R.degree < H.degree := Polynomial.degree_modByMonic_lt A hH
      rw [Polynomial.degree_mul, Polynomial.degree_mul]
      exact WithBot.add_lt_add_left (Polynomial.degree_ne_bot.mpr hK.ne_zero) hRlt
  by_cases hH0 : H.natDegree = 0
  · have hH1 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hH hH0
    have hR0 : R = 0 := by
      rw [show R = A %ₘ H from rfl, hH1, Polynomial.modByMonic_one]
    simp only [resDiv, hH0, ↓reduceIte, hmod, hR0, mul_zero, Polynomial.coeff_zero, ite_self]
  · have hKH0 : K.natDegree + H.natDegree ≠ 0 := by omega
    simp only [resDiv, hH0, hdegKH, hKH0, ↓reduceIte, hmod]
    have hsub : K.natDegree + H.natDegree - 1 = K.natDegree + (H.natDegree - 1) := by omega
    rw [hsub, Polynomial.coeff_mul]
    have hRdeg : ∀ j, H.natDegree - 1 < j → R.coeff j = 0 := by
      intro j hj
      by_cases hR0 : R = 0
      · simp [hR0]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hlt : R.natDegree < H.natDegree := Polynomial.natDegree_modByMonic_lt A hH (by
          intro h1; rw [h1, Polynomial.natDegree_one] at hH0; exact hH0 rfl)
        omega
    rw [Finset.sum_eq_single (K.natDegree, H.natDegree - 1)]
    · rw [hK.coeff_natDegree, one_mul]
    · intro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases ha : K.natDegree < a
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
      · have hb : H.natDegree - 1 < b := by
          have : a ≠ K.natDegree ∨ b ≠ H.natDegree - 1 := by
            by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
          omega
        rw [hRdeg b hb, mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

lemma resDiv_X_pow_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] {A D : (ZMod p)[X]} (hD : D.Monic) :
    (∀ j < D.natDegree, resDiv (X ^ j * A) D = 0) ↔ D ∣ A := by
  constructor
  · intro h
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hD]
    by_contra hR0
    set R := A %ₘ D
    have hRlt : R.natDegree < D.natDegree := by
      have hdeg := Polynomial.degree_modByMonic_lt A hD
      exact Polynomial.natDegree_lt_natDegree hR0 hdeg
    have hD0 : D.natDegree ≠ 0 := by omega
    let j := D.natDegree - 1 - R.natDegree
    have hj : j < D.natDegree := by omega
    have h0 := h j hj
    have hmod_eq : (X ^ j * A) %ₘ D = X ^ j * R := by
      have hdiv : R + D * (A /ₘ D) = A := Polynomial.modByMonic_add_div A D
      have h1 : (X ^ j * A) %ₘ D = (X ^ j * R) %ₘ D := by
        have heq : X ^ j * A = X ^ j * R + D * (X ^ j * (A /ₘ D)) := by
          calc X ^ j * A = X ^ j * (R + D * (A /ₘ D)) := by rw [hdiv]
            _ = X ^ j * R + D * (X ^ j * (A /ₘ D)) := by ring
        have hzero : (D * (X ^ j * (A /ₘ D))) %ₘ D = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hD).mpr (dvd_mul_right _ _)
        rw [heq, Polynomial.add_modByMonic, hzero, add_zero]
      rw [h1, Polynomial.modByMonic_eq_self_iff hD]
      have hdeg_le : (X ^ j * R).natDegree = D.natDegree - 1 := by
        rw [Polynomial.natDegree_mul (pow_ne_zero j Polynomial.monic_X.ne_zero) hR0,
          Polynomial.natDegree_X_pow]
        omega
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero j Polynomial.monic_X.ne_zero) hR0),
        Polynomial.degree_eq_natDegree hD.ne_zero, hdeg_le]
      exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hD0) zero_lt_one)
    simp only [resDiv, hD0, ↓reduceIte, hmod_eq] at h0
    have hcoeff : (X ^ j * R).coeff (D.natDegree - 1) = R.leadingCoeff := by
      have h1 : D.natDegree - 1 = R.natDegree + j := by omega
      rw [h1, Polynomial.coeff_X_pow_mul]
      rfl
    rw [hcoeff] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hR0 h0
  · intro hdvd j _
    exact resDiv_eq_zero_of_dvd hD (dvd_mul_of_dvd_right hdvd _)

/- ### Finite polynomial spaces and character orthogonality (4.1) -/

noncomputable def PolyLt (p d : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (Finset.univ : Finset (Fin d → Fin p)).image fun c =>
    ∑ j : Fin d, C ((c j : ℕ) : ZMod p) * X ^ (j : ℕ)

noncomputable def MonicP (p d : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (PolyLt p d).image fun r => X ^ d + r

lemma mem_PolyLt_iff {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ PolyLt p d ↔ (f = 0 ∨ f.natDegree < d) ∧ (d = 0 → f = 0) := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    constructor
    · by_cases hd : d = 0
      · subst hd; left; simp
      · right
        have hle : (∑ j : Fin d, C ((c j : ℕ) : ZMod p) * X ^ (j : ℕ)).natDegree ≤ d - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => by
            have := Polynomial.natDegree_C_mul_X_pow_le ((c j : ℕ) : ZMod p) (j : ℕ)
            omega)
        omega
    · intro hd; subst hd; simp
  · rintro ⟨hdeg, h0⟩
    refine Finset.mem_image.mpr ⟨fun j : Fin d => ⟨(f.coeff j.1).val, ZMod.val_lt _⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < d
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
      · simp
      · intro j _ hj; simp [show k ≠ j.1 from fun h => hj (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun j _ => by simp [show k ≠ j.1 by omega])]
      rcases hdeg with rfl | hlt
      · simp
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma card_PolyLt {p d : ℕ} [Fact p.Prime] : (PolyLt p d).card = p ^ d := by
  rw [PolyLt, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    ext j
    have hcoeff := congr_arg (fun f => f.coeff j.1) h
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      have hval := congr_arg ZMod.val hcoeff
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (c₁ j).2, Nat.mod_eq_of_lt (c₂ j).2] at hval
      exact hval
    · intro i _ hi; simp [show j.1 ≠ i.1 from fun h => hi (Fin.ext h.symm)]
    · intro h'; exact absurd (Finset.mem_univ j) h'
    · intro i _ hi; simp [show j.1 ≠ i.1 from fun h => hi (Fin.ext h.symm)]
    · intro h'; exact absurd (Finset.mem_univ j) h'

lemma PolyLt_add_mem {p d : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f ∈ PolyLt p d) (hg : g ∈ PolyLt p d) : f + g ∈ PolyLt p d := by
  rw [mem_PolyLt_iff] at hf hg ⊢
  constructor
  · by_cases hd : d = 0
    · left; rw [hf.2 hd, hg.2 hd, add_zero]
    · right
      have hf' : f.natDegree < d := by rcases hf.1 with rfl | h; simp; omega; exact h
      have hg' : g.natDegree < d := by rcases hg.1 with rfl | h; simp; omega; exact h
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le f g) (max_lt hf' hg')
  · intro hd; rw [hf.2 hd, hg.2 hd, add_zero]

lemma modByMonic_mem_PolyLt {p : ℕ} [Fact p.Prime] (A D : (ZMod p)[X]) (hD : D.Monic) :
    A %ₘ D ∈ PolyLt p D.natDegree := by
  rw [mem_PolyLt_iff]
  constructor
  · by_cases h0 : A %ₘ D = 0
    · exact Or.inl h0
    · right
      exact Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt A hD)
  · intro hd
    have hD1 : D = 1 := Polynomial.eq_one_of_monic_natDegree_zero hD hd
    rw [hD1, Polynomial.modByMonic_one]

lemma sum_e_resDiv_eq_ite {p : ℕ} [Fact p.Prime] {A D : (ZMod p)[X]} (hD : D.Monic) :
    (∑ B ∈ PolyLt p D.natDegree, e (((resDiv (A * B) D).val : ℝ) / (p : ℝ))) =
      if D ∣ A then ((p ^ D.natDegree : ℕ) : ℂ) else 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  split_ifs with hdvd
  · calc ∑ B ∈ PolyLt p D.natDegree, e (((resDiv (A * B) D).val : ℝ) / (p : ℝ))
        = ∑ _B ∈ PolyLt p D.natDegree, (1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro B _
          rw [resDiv_eq_zero_of_dvd hD (dvd_mul_of_dvd_left hdvd B), ZMod.val_zero, Nat.cast_zero, zero_div, e_zero]
      _ = ((p ^ D.natDegree : ℕ) : ℂ) := by simp [card_PolyLt]
  · have hex : ∃ j < D.natDegree, resDiv (X ^ j * A) D ≠ 0 := by
      by_contra hall; push Not at hall
      exact hdvd ((resDiv_X_pow_eq_zero_iff_dvd hD).mp hall)
    obtain ⟨j, hj, hne⟩ := hex
    let B₀ : (ZMod p)[X] := X ^ j
    have hB₀_mem : B₀ ∈ PolyLt p D.natDegree := by
      rw [mem_PolyLt_iff]
      refine ⟨Or.inr (by simp [B₀, hj]), fun hd => by omega⟩
    have hres_ne : resDiv (A * B₀) D ≠ 0 := by rwa [mul_comm]
    have he_ne : e (((resDiv (A * B₀) D).val : ℝ) / (p : ℝ)) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).mp h1
      have hval_pos : 0 < (resDiv (A * B₀) D).val := Nat.pos_of_ne_zero (fun h => hres_ne ((ZMod.val_eq_zero _).mp h))
      have hval_lt : (resDiv (A * B₀) D).val < p := ZMod.val_lt _
      have h2 : ((resDiv (A * B₀) D).val : ℝ) = (k : ℝ) * (p : ℝ) := by
        have := (div_eq_iff hp_pos.ne').mp hk; linarith
      have h3 : ((resDiv (A * B₀) D).val : ℤ) = k * (p : ℤ) := by exact_mod_cast h2
      have h4 : (p : ℤ) ∣ ((resDiv (A * B₀) D).val : ℤ) := ⟨k, by linarith⟩
      have h5 : p ∣ (resDiv (A * B₀) D).val := Int.ofNat_dvd.mp h4
      exact absurd (Nat.le_of_dvd hval_pos h5) (not_le.mpr hval_lt)
    set S := ∑ B ∈ PolyLt p D.natDegree, e (((resDiv (A * B) D).val : ℝ) / (p : ℝ))
    have hshift : e (((resDiv (A * B₀) D).val : ℝ) / (p : ℝ)) * S = S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun B _ => B + B₀) ?_ ?_ ?_ ?_
      · intro B hB; exact PolyLt_add_mem hB hB₀_mem
      · intro B₁ _ B₂ _ h; exact add_right_cancel h
      · intro B hB
        refine ⟨B - B₀, ?_, sub_add_cancel B B₀⟩
        have hneg : -B₀ ∈ PolyLt p D.natDegree := by
          rw [mem_PolyLt_iff] at hB₀_mem ⊢
          refine ⟨?_, fun hd => by rw [hB₀_mem.2 hd, neg_zero]⟩
          rcases hB₀_mem.1 with h0 | hlt
          · left; simp [h0]
          · right; rwa [Polynomial.natDegree_neg]
        simpa [sub_eq_add_neg] using PolyLt_add_mem hB hneg
      · intro B _
        rw [mul_add, resDiv_add _ _ _ hD, mul_comm (e _), ← e_add]
        have hval : (((resDiv (A * B) D + resDiv (A * B₀) D).val : ℝ) / (p : ℝ)) =
            ((resDiv (A * B) D).val : ℝ) / (p : ℝ) + ((resDiv (A * B₀) D).val : ℝ) / (p : ℝ) -
            ((((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) / p : ℕ) : ℝ) := by
          have h1 : (resDiv (A * B) D + resDiv (A * B₀) D).val =
              ((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) % p := ZMod.val_add _ _
          have h2 : ((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) =
              ((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) % p +
              p * (((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) / p) := (Nat.mod_add_div _ _).symm
          have h3 : ((resDiv (A * B) D).val : ℝ) + ((resDiv (A * B₀) D).val : ℝ) =
              ((resDiv (A * B) D + resDiv (A * B₀) D).val : ℝ) +
              (p : ℝ) * ((((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) / p : ℕ) : ℝ) := by
            rw [h1]; exact_mod_cast h2
          field_simp; linarith
        rw [hval, sub_eq_add_neg]
        let q : ℕ := ((resDiv (A * B) D).val + (resDiv (A * B₀) D).val) / p
        have hneg_int : -(q : ℝ) = ((-(q : ℤ) : ℤ) : ℝ) := by simp
        rw [hneg_int, e_add_int]
    have hzero : (e (((resDiv (A * B₀) D).val : ℝ) / (p : ℝ)) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr he_ne)

/- ### Four-prime residue phase `psi4`, `sigma4`, and `delta4` -/

noncomputable def psi4 (v : (i : Fin 4) → ZMod (p4 i)) : ℝ :=
  ∑ i : Fin 4, ((v i).val : ℝ) / (p4 i : ℝ)

lemma e_psi4_add (v w : (i : Fin 4) → ZMod (p4 i)) :
    e (psi4 (fun i => v i + w i)) = e (psi4 v) * e (psi4 w) := by
  simp only [psi4]
  have hprod : ∀ u : (i : Fin 4) → ZMod (p4 i),
      e (∑ i : Fin 4, ((u i).val : ℝ) / (p4 i : ℝ)) = ∏ i : Fin 4, e (((u i).val : ℝ) / (p4 i : ℝ)) := by
    intro u
    rw [e, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    rfl
  rw [hprod, hprod, hprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← e_add]
  have hp_pos : (0 : ℝ) < p4 i := Nat.cast_pos.mpr (p4_pos i)
  have hval : (((v i + w i).val : ℝ) / (p4 i : ℝ)) =
      ((v i).val : ℝ) / (p4 i : ℝ) + ((w i).val : ℝ) / (p4 i : ℝ) -
      ((((v i).val + (w i).val) / p4 i : ℕ) : ℝ) := by
    have h1 : (v i + w i).val = ((v i).val + (w i).val) % p4 i := ZMod.val_add _ _
    have h2 : (v i).val + (w i).val = ((v i).val + (w i).val) % p4 i + p4 i * (((v i).val + (w i).val) / p4 i) :=
      (Nat.mod_add_div _ _).symm
    have h3 : ((v i).val : ℝ) + ((w i).val : ℝ) =
        ((v i + w i).val : ℝ) + (p4 i : ℝ) * ((((v i).val + (w i).val) / p4 i : ℕ) : ℝ) := by
      rw [h1]; exact_mod_cast h2
    field_simp; linarith
  rw [hval, sub_eq_add_neg]
  let q : ℕ := ((v i).val + (w i).val) / p4 i
  have hneg : -(q : ℝ) = ((-(q : ℤ) : ℤ) : ℝ) := by simp
  rw [hneg, e_add_int]

lemma e_psi4_sum {ι : Type*} (S : Finset ι) (f : ι → (i : Fin 4) → ZMod (p4 i)) :
    e (psi4 (fun i => ∑ a ∈ S, f a i)) = ∏ a ∈ S, e (psi4 (f a)) := by
  induction S using Finset.induction_on with
  | empty => simp [psi4, e_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [e_psi4_add, ih, Finset.prod_insert ha]

lemma e_psi4_nat_mul (k : ℕ) (v : (i : Fin 4) → ZMod (p4 i)) :
    e (psi4 (fun i => (k : ZMod (p4 i)) * v i)) = e ((k : ℝ) * psi4 v) := by
  induction k with
  | zero => simp [psi4, e_zero]
  | succ m ih =>
    have h1 : (fun i : Fin 4 => (((m + 1 : ℕ) : ZMod (p4 i)) * v i)) =
        fun i => ((m : ZMod (p4 i)) * v i) + v i := by
      ext i; push_cast; ring
    rw [h1, e_psi4_add, ih]
    have h2 : ((m + 1 : ℕ) : ℝ) * psi4 v = (m : ℝ) * psi4 v + psi4 v := by push_cast; ring
    rw [h2, e_add]

lemma e_psi4_neg (v : (i : Fin 4) → ZMod (p4 i)) :
    e (psi4 (fun i => -v i)) = (e (psi4 v))⁻¹ := by
  have h1 : e (psi4 (fun i => -v i)) * e (psi4 v) = 1 := by
    rw [← e_psi4_add]
    simp [psi4, e_zero]
  exact eq_inv_of_mul_eq_one_left h1

noncomputable def sigma4 (M n : ℕ) (G H : (i : Fin 4) → (ZMod (p4 i))[X]) : ℝ :=
  ∏ j ∈ Finset.range (n - 1), ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖

lemma sigma4_nonneg (M n : ℕ) (G H : (i : Fin 4) → (ZMod (p4 i))[X]) :
    0 ≤ sigma4 M n G H :=
  Finset.prod_nonneg (fun _ _ => norm_nonneg _)

lemma sigma4_mul_cancel_left (M n : ℕ) {K G H : (i : Fin 4) → (ZMod (p4 i))[X]}
    (hK : ∀ i, (K i).Monic) (hH : ∀ i, (H i).Monic) :
    sigma4 M n (fun i => K i * G i) (fun i => K i * H i) = sigma4 M n G H := by
  simp only [sigma4]
  apply Finset.prod_congr rfl
  intro j _
  congr 3
  ext i
  rw [← mul_assoc, mul_comm (X ^ (j + 1)) (K i), mul_assoc, resDiv_mul_cancel_left (hK i) (hH i)]

noncomputable def sampleSpace (M n : ℕ) : Finset (Fin n → Fin (M + 1)) :=
  Finset.univ.filter fun a => (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0

lemma coeff_zero_monicPoly {M n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 = (a ⟨0, hn⟩ : ℕ) := by
  unfold Green93.monicPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ n by omega, ↓reduceIte,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero, zero_add]
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro j _ hj
    have : (0 : ℕ) ≠ j.1 := fun h => hj (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sampleSpace_mem_iff {M n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1)) :
    a ∈ sampleSpace M n ↔ (a ⟨0, hn⟩ : ℕ) ≠ 0 := by
  simp [sampleSpace, coeff_zero_monicPoly hn]

lemma sum_sampleSpace_prod {M n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin (M + 1) → ℂ) :
    ∑ a ∈ sampleSpace M n, ∏ j : Fin n, f j (a j) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0), f ⟨0, hn⟩ y) *
        ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ∑ y : Fin (M + 1), f j y := by
  let S : Fin n → Finset (Fin (M + 1)) := fun j =>
    if j = ⟨0, hn⟩ then Finset.univ.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0) else Finset.univ
  have hsp : sampleSpace M n = Fintype.piFinset S := by
    ext a
    simp only [sampleSpace_mem_iff hn, Fintype.mem_piFinset, S]
    constructor
    · intro h j
      split_ifs with hj
      · subst hj; simpa using h
      · exact Finset.mem_univ _
    · intro h
      have h0 := h ⟨0, hn⟩
      simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h0
      exact h0
  have hprod : ∑ a ∈ Fintype.piFinset S, ∏ j : Fin n, f j (a j) = ∏ j : Fin n, ∑ y ∈ S j, f j y := by
    rw [Finset.prod_sum]
    refine (Finset.sum_bij (fun p _ j => p j (Finset.mem_univ j)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Fintype.mem_piFinset]
      intro j
      exact (Finset.mem_pi.mp hp) j (Finset.mem_univ j)
    · intro p₁ _ p₂ _ h
      funext j hj
      exact congr_fun h j
    · intro a ha
      refine ⟨fun j _ => a j, Finset.mem_pi.mpr (fun j _ => Fintype.mem_piFinset.mp ha j), rfl⟩
    · intro p _
      exact Finset.prod_attach Finset.univ (fun j => f j (p j (Finset.mem_univ j)))
  rw [hsp, hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  simp only [S, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hj).1
  simp [hne]

lemma card_filter_fin_ne_zero (M : ℕ) :
    (Finset.univ.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0)).card = M := by
  have h : Finset.univ.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0) =
      Finset.univ.erase (0 : Fin (M + 1)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, Fin.val_zero, and_true]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

lemma sum_fin_e_div_eq_muHat (M : ℕ) (x : ℝ) :
    (∑ y : Fin (M + 1), e (((y : ℕ) : ℝ) * x)) / ((M + 1 : ℕ) : ℂ) = muHat M x := by
  unfold muHat
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun y : ℕ => e ((y : ℝ) * x)) (M + 1)

/-- Lemma 4.1: Expected character value bounded by `sigma4`. -/
lemma norm_expectation_e_psi4_le_sigma4 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (B D : (i : Fin 4) → (ZMod (p4 i))[X]) (hD : ∀ i, (D i).Monic) :
    ‖(∑ a ∈ sampleSpace M n,
        e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * B i) (D i)))) /
      ((M * (M + 1) ^ (n - 1) : ℕ) : ℂ)‖ ≤ sigma4 M n B D := by
  have hterm : ∀ a : Fin n → Fin (M + 1),
      e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * B i) (D i))) =
      e (psi4 (fun i => resDiv (X ^ n * B i) (D i))) *
        ∏ j : Fin n, e (((a j : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (j : ℕ) * B i) (D i))) := by
    intro a
    have hmap : ∀ i : Fin 4,
        (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * B i =
        X ^ n * B i + ∑ j : Fin n, C (((a j : ℕ) : ZMod (p4 i))) * (X ^ (j : ℕ) * B i) := by
      intro i
      unfold Green93.monicPoly
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      simp [mul_assoc]
    have hres : (fun i : Fin 4 =>
        resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * B i) (D i)) =
        fun i => resDiv (X ^ n * B i) (D i) + ∑ j : Fin n, ((a j : ℕ) : ZMod (p4 i)) * resDiv (X ^ (j : ℕ) * B i) (D i) := by
      ext i
      rw [hmap i, resDiv_add _ _ _ (hD i), resDiv_sum _ _ _ (hD i)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact resDiv_C_mul _ _ _
    rw [hres, e_psi4_add, e_psi4_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact e_psi4_nat_mul (a j : ℕ) _
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hsp_sum := sum_sampleSpace_prod (M := M) hn (fun j y => e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (j : ℕ) * B i) (D i))))
  dsimp only at hsp_sum
  rw [hsp_sum]
  have hden : ((M * (M + 1) ^ (n - 1) : ℕ) : ℂ) =
      ((M : ℕ) : ℂ) * ∏ _j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ((M + 1 : ℕ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  rw [hden, mul_div_assoc, norm_mul, norm_e, one_mul, mul_div_mul_comm, norm_mul, ← Finset.prod_div_distrib, norm_prod]
  have h0_le : ‖(∑ y ∈ Finset.univ.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0),
      e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (0 : ℕ) * B i) (D i)))) / ((M : ℕ) : ℂ)‖ ≤ 1 := by
    rw [norm_div]
    have hMpos : (0 : ℝ) < ‖((M : ℕ) : ℂ)‖ := by simp; positivity
    rw [div_le_one hMpos]
    calc ‖∑ y ∈ Finset.univ.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0),
            e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (0 : ℕ) * B i) (D i)))‖
        ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0),
            ‖e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (0 : ℕ) * B i) (D i)))‖ := norm_sum_le _ _
      _ = ∑ _y ∈ Finset.univ.filter (fun y : Fin (M + 1) => (y : ℕ) ≠ 0), (1 : ℝ) :=
          Finset.sum_congr rfl (fun _ _ => norm_e _)
      _ = ((M : ℕ) : ℝ) := by rw [Finset.sum_const, card_filter_fin_ne_zero]; simp
      _ = ‖((M : ℕ) : ℂ)‖ := (Complex.norm_natCast M).symm
  have hprod_eq : (∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
      ‖(∑ y : Fin (M + 1), e (((y : ℕ) : ℝ) * psi4 (fun i => resDiv (X ^ (j : ℕ) * B i) (D i)))) / ((M + 1 : ℕ) : ℂ)‖) =
      sigma4 M n B D := by
    unfold sigma4
    refine Finset.prod_bij (fun j hj => (j : ℕ) - 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : (j : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : (j₁ : ℕ) ≠ 0 := fun h0 => (Finset.mem_erase.mp hj₁).1 (Fin.ext h0)
      have h2 : (j₂ : ℕ) ≠ 0 := fun h0 => (Finset.mem_erase.mp hj₂).1 (Fin.ext h0)
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k + 1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; simp [Fin.ext_iff] at h, Finset.mem_univ _⟩, rfl⟩
    · intro j hj
      have hne : (j : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hsucc : (j : ℕ) - 1 + 1 = (j : ℕ) := by omega
      rw [hsucc, sum_fin_e_div_eq_muHat]
  rw [hprod_eq]
  calc _ ≤ 1 * sigma4 M n B D := mul_le_mul_of_nonneg_right h0_le (sigma4_nonneg M n B D)
    _ = sigma4 M n B D := one_mul _

/-- Inequality (4.5): Discrepancy of `A ≡ C (mod D)` bounded by the sum of `sigma4` over `B ≠ 0`. -/
lemma abs_prob_sub_inv_norm_le_sum_sigma4 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (d : Fin 4 → ℕ) (D C : (i : Fin 4) → (ZMod (p4 i))[X])
    (hDm : ∀ i, (D i).Monic) (hDdeg : ∀ i, (D i).natDegree = d i) :
    |((((sampleSpace M n).filter fun a =>
        ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i).card : ℝ) /
        ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) -
      1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))| ≤
    (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))) *
      ∑ B ∈ (Fintype.piFinset (fun i : Fin 4 => PolyLt (p4 i) (d i))).filter (fun B => ∃ i, B i ≠ 0),
        sigma4 M n B D := by
  let Bset : Finset ((i : Fin 4) → (ZMod (p4 i))[X]) := Fintype.piFinset (fun i => PolyLt (p4 i) (d i))
  let N_tot : ℕ := M * (M + 1) ^ (n - 1)
  have hN_pos : (0 : ℝ) < (N_tot : ℝ) := by positivity
  let normD : ℝ := ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))
  have hnormD_pos : 0 < normD := Finset.prod_pos (fun i _ => pow_pos (Nat.cast_pos.mpr (p4_pos i)) _)
  -- Indicator identity (4.1) for A - C mod D
  have hind : ∀ a : Fin n → Fin (M + 1),
      (if ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i
       then (1 : ℂ) else 0) =
      (1 / (normD : ℂ)) * ∑ B ∈ Bset,
        e (psi4 (fun i => resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i) * B i) (D i))) := by
    intro a
    have hprod_sum : ∑ B ∈ Bset,
        e (psi4 (fun i => resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i) * B i) (D i))) =
        ∏ i : Fin 4, ∑ Bi ∈ PolyLt (p4 i) (d i),
          e (((resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i) * Bi) (D i)).val : ℝ) / (p4 i : ℝ)) := by
      have he_prod : ∀ B : (i : Fin 4) → (ZMod (p4 i))[X],
          e (psi4 (fun i => resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i) * B i) (D i))) =
          ∏ i : Fin 4, e (((resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i) * B i) (D i)).val : ℝ) / (p4 i : ℝ)) := by
        intro B
        simp only [psi4, e, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      simp_rw [he_prod]
      rw [Finset.prod_sum]
      refine (Finset.sum_bij (fun p _ i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_).symm
      · intro p hp; rw [Fintype.mem_piFinset]; intro i; exact (Finset.mem_pi.mp hp) i (Finset.mem_univ i)
      · intro p₁ _ p₂ _ h; funext i hi; exact congr_fun h i
      · intro B hB; refine ⟨fun i _ => B i, Finset.mem_pi.mpr (fun i _ => Fintype.mem_piFinset.mp hB i), rfl⟩
      · intro p _
        exact Finset.prod_attach Finset.univ (fun i => e (((resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i) * p i (Finset.mem_univ i)) (D i)).val : ℝ) / (p4 i : ℝ)))
    rw [hprod_sum]
    have hfac : ∀ i : Fin 4,
        (∑ Bi ∈ PolyLt (p4 i) (d i),
          e (((resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i) * Bi) (D i)).val : ℝ) / (p4 i : ℝ))) =
        if D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i
        then ((p4 i ^ d i : ℕ) : ℂ) else 0 := by
      intro i
      rw [← hDdeg i]
      exact sum_e_resDiv_eq_ite (hDm i)
    simp_rw [hfac]
    split_ifs with hall
    · have hprod_eq : (∏ i : Fin 4, if D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i
          then ((p4 i ^ d i : ℕ) : ℂ) else 0) = (normD : ℂ) := by
        simp only [hall, ↓reduceIte, normD, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast, Nat.cast_pow]
      rw [hprod_eq, one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hnormD_pos.ne')]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
  -- Average hind over sampleSpace M n
  have havg : ((((sampleSpace M n).filter fun a =>
      ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i).card : ℂ) / (N_tot : ℂ)) =
      (1 / (normD : ℂ)) * ∑ B ∈ Bset,
        (e (psi4 (fun i => -resDiv (C i * B i) (D i))) *
          ((∑ a ∈ sampleSpace M n,
            e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * B i) (D i)))) / (N_tot : ℂ))) := by
    have hcard_eq : ((((sampleSpace M n).filter fun a =>
        ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i).card : ℂ)) =
        ∑ a ∈ sampleSpace M n,
          (if ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i
           then (1 : ℂ) else 0) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    simp_rw [hind]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro B _
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have hsub_res : (fun i : Fin 4 =>
        resDiv (((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i) * B i) (D i)) =
        fun i => (-resDiv (C i * B i) (D i)) +
          resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * B i) (D i) := by
      ext i
      rw [sub_mul, sub_eq_add_neg, resDiv_add _ _ _ (hDm i), add_comm]
      congr 1
      have hneg : -(C i * B i) = Polynomial.C (-1 : ZMod (p4 i)) * (C i * B i) := by simp
      rw [hneg, resDiv_C_mul]; ring
    rw [hsub_res, e_psi4_add]
  -- Extract the B = 0 term, which equals 1 / normD (since (sampleSpace M n).card = N_tot)
  have hcard_sp : (sampleSpace M n).card = N_tot := by
    have h1 := sum_sampleSpace_prod (M := M) hn (fun _ _ => (1 : ℂ))
    simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_fin_ne_zero, Finset.card_univ, Fintype.card_fin,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)] at h1
    have h2 : ((sampleSpace M n).card : ℂ) = ((M * (M + 1) ^ (n - 1) : ℕ) : ℂ) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    exact_mod_cast h2
  let Bzero : (i : Fin 4) → (ZMod (p4 i))[X] := fun _ => 0
  have hBzero_mem : Bzero ∈ Bset := by
    rw [Fintype.mem_piFinset]
    intro i; rw [mem_PolyLt_iff]; exact ⟨Or.inl rfl, fun _ => rfl⟩
  have hBzero_term :
      e (psi4 (fun i => -resDiv (C i * Bzero i) (D i))) *
        ((∑ a ∈ sampleSpace M n,
          e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * Bzero i) (D i)))) / (N_tot : ℂ)) = 1 := by
    simp only [Bzero, mul_zero, resDiv_zero_left, neg_zero, psi4, ZMod.val_zero, Nat.cast_zero,
      zero_div, Finset.sum_const_zero, e_zero, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_sp]
    exact div_self (Complex.ofReal_ne_zero.mpr hN_pos.ne')
  have hBset_erase : Bset.erase Bzero = Bset.filter (fun B => ∃ i, B i ≠ 0) := by
    ext B
    simp only [Finset.mem_erase, Finset.mem_filter, Bzero]
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hmem, ?_⟩
      by_contra hall; push Not at hall
      exact hne (funext hall)
    · rintro ⟨hmem, ⟨i, hi⟩⟩
      exact ⟨fun h => hi (congr_fun h i), hmem⟩
  have hdiffC : ((((sampleSpace M n).filter fun a =>
      ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i).card : ℂ) / (N_tot : ℂ)) -
      (1 / (normD : ℂ)) =
      (1 / (normD : ℂ)) * ∑ B ∈ Bset.filter (fun B => ∃ i, B i ≠ 0),
        (e (psi4 (fun i => -resDiv (C i * B i) (D i))) *
          ((∑ a ∈ sampleSpace M n,
            e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * B i) (D i)))) / (N_tot : ℂ))) := by
    rw [havg, ← Finset.add_sum_erase _ _ hBzero_mem, hBzero_term, hBset_erase]
    ring
  have hnorm_lhs : ‖((((sampleSpace M n).filter fun a =>
      ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i).card : ℂ) / (N_tot : ℂ)) -
      (1 / (normD : ℂ))‖ =
      |((((sampleSpace M n).filter fun a =>
        ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i).card : ℝ) / (N_tot : ℝ)) -
        1 / normD| := by
    have hcast : ((((sampleSpace M n).filter fun a =>
        ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i).card : ℂ) / (N_tot : ℂ)) -
        (1 / (normD : ℂ)) =
        ((((((sampleSpace M n).filter fun a =>
          ∀ i : Fin 4, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) - C i).card : ℝ) / (N_tot : ℝ)) -
          1 / normD : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_lhs, hdiffC, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnormD_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖∑ B ∈ Bset.filter (fun B => ∃ i, B i ≠ 0), _‖
      ≤ ∑ B ∈ Bset.filter (fun B => ∃ i, B i ≠ 0),
          ‖e (psi4 (fun i => -resDiv (C i * B i) (D i))) *
            ((∑ a ∈ sampleSpace M n,
              e (psi4 (fun i => resDiv ((Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) * B i) (D i)))) / (N_tot : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ B ∈ Bset.filter (fun B => ∃ i, B i ≠ 0), sigma4 M n B D := by
        apply Finset.sum_le_sum
        intro B _
        rw [norm_mul, norm_e, one_mul]
        exact norm_expectation_e_psi4_le_sigma4 hM hn B D hDm

/- ### Reduction to coprime pairs (4.6) -/

noncomputable def MonicP0 (p d : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (MonicP p d).filter (fun D => D.coeff 0 ≠ 0)

noncomputable def CoprimeLt (p : ℕ) [Fact p.Prime] (H : (ZMod p)[X]) : Finset (ZMod p)[X] :=
  (PolyLt p H.natDegree).filter (fun G => IsCoprime G H)

lemma mem_MonicP_iff {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicP p d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨r, hr, rfl⟩
    rw [mem_PolyLt_iff] at hr
    have hdeg : r.degree < (d : WithBot ℕ) := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
      · rcases hr.1 with h0 | hlt
        · exact absurd h0 hr0
        · rw [Polynomial.degree_eq_natDegree hr0]
          exact WithBot.coe_lt_coe.mpr hlt
    have hdegX : r.degree < (X ^ d : (ZMod p)[X]).degree := by
      rwa [Polynomial.degree_X_pow]
    constructor
    · exact Polynomial.monic_X_pow_add hdeg
    · rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdegX, Polynomial.natDegree_X_pow]
  · rintro ⟨hm, hdeg⟩
    refine Finset.mem_image.mpr ⟨f - X ^ d, ?_, add_sub_cancel _ _⟩
    rw [mem_PolyLt_iff]
    constructor
    · by_cases h0 : f - X ^ d = 0
      · exact Or.inl h0
      · right
        have hlt : (f - X ^ d).natDegree < d := by
          apply lt_of_le_of_ne
          · exact le_trans (Polynomial.natDegree_sub_le f (X ^ d)) (by simp [hdeg])
          · intro heq
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
            rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, ← hdeg, hm.coeff_natDegree,
              hdeg, Polynomial.coeff_X_pow_self, sub_self] at hlc
            exact hlc rfl
        exact hlt
    · intro hd
      subst hd
      have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm hdeg
      simp [hf1]

lemma card_MonicP {p d : ℕ} [Fact p.Prime] : (MonicP p d).card = p ^ d := by
  rw [MonicP, Finset.card_image_of_injective _ (add_right_injective _), card_PolyLt]

/-- Normalized monic GCD of `B` and monic `D` in `(ZMod p)[X]`. -/
noncomputable def monicGcd {p : ℕ} [Fact p.Prime] (B D : (ZMod p)[X]) : (ZMod p)[X] :=
  C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcd B D

lemma monicGcd_monic {p : ℕ} [Fact p.Prime] (B : (ZMod p)[X]) {D : (ZMod p)[X]} (hD : D.Monic) :
    (monicGcd B D).Monic := by
  have hg_ne : EuclideanDomain.gcd B D ≠ 0 := by
    intro h0
    have hdvd : EuclideanDomain.gcd B D ∣ D := EuclideanDomain.gcd_dvd_right B D
    rw [h0, zero_dvd_iff] at hdvd
    exact hD.ne_zero hdvd
  have hlc_ne : (EuclideanDomain.gcd B D).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  unfold monicGcd
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]

lemma monicGcd_dvd_left {p : ℕ} [Fact p.Prime] (B D : (ZMod p)[X]) : monicGcd B D ∣ B := by
  have h1 : EuclideanDomain.gcd B D ∣ B := EuclideanDomain.gcd_dvd_left B D
  rcases h1 with ⟨q, hq⟩
  by_cases hg0 : EuclideanDomain.gcd B D = 0
  · simp [monicGcd, hg0] at hq ⊢; exact hq
  · have hlc : (EuclideanDomain.gcd B D).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff * q, ?_⟩
    unfold monicGcd
    calc B = EuclideanDomain.gcd B D * q := hq
      _ = (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcd B D) *
            (C (EuclideanDomain.gcd B D).leadingCoeff * q) := by
          rw [← mul_assoc, mul_assoc (C _), mul_comm (EuclideanDomain.gcd B D) (C _), ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hlc, map_one, one_mul]

lemma monicGcd_dvd_right {p : ℕ} [Fact p.Prime] (B D : (ZMod p)[X]) : monicGcd B D ∣ D := by
  have h1 : EuclideanDomain.gcd B D ∣ D := EuclideanDomain.gcd_dvd_right B D
  rcases h1 with ⟨q, hq⟩
  by_cases hg0 : EuclideanDomain.gcd B D = 0
  · simp [monicGcd, hg0] at hq ⊢; exact hq
  · have hlc : (EuclideanDomain.gcd B D).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff * q, ?_⟩
    unfold monicGcd
    calc D = EuclideanDomain.gcd B D * q := hq
      _ = (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcd B D) *
            (C (EuclideanDomain.gcd B D).leadingCoeff * q) := by
          rw [← mul_assoc, mul_assoc (C _), mul_comm (EuclideanDomain.gcd B D) (C _), ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hlc, map_one, one_mul]

lemma isCoprime_div_monicGcd {p : ℕ} [Fact p.Prime] (B : (ZMod p)[X]) {D : (ZMod p)[X]} (hD : D.Monic) :
    IsCoprime (B /ₘ monicGcd B D) (D /ₘ monicGcd B D) := by
  set K := monicGcd B D
  have hKm : K.Monic := monicGcd_monic B hD
  have hKB : K * (B /ₘ K) = B := by
    have hmod : B %ₘ K = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hKm).mpr (monicGcd_dvd_left B D)
    have h := Polynomial.modByMonic_add_div B K
    rwa [hmod, zero_add] at h
  have hKD : K * (D /ₘ K) = D := by
    have hmod : D %ₘ K = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hKm).mpr (monicGcd_dvd_right B D)
    have h := Polynomial.modByMonic_add_div D K
    rwa [hmod, zero_add] at h
  -- Use Bezout identity for EuclideanDomain.gcd
  have hg_ne : EuclideanDomain.gcd B D ≠ 0 := by
    intro h0; have := EuclideanDomain.gcd_dvd_right B D; rw [h0, zero_dvd_iff] at this; exact hD.ne_zero this
  have hlc : (EuclideanDomain.gcd B D).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hbez := EuclideanDomain.gcd_eq_gcd_ab B D
  refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdA B D,
    C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdB B D, ?_⟩
  apply mul_left_cancel₀ hKm.ne_zero
  rw [mul_one, mul_add]
  have h1 : K * (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdA B D * (B /ₘ K)) =
      C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * (B * EuclideanDomain.gcdA B D) := by
    calc K * (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdA B D * (B /ₘ K))
        = C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * ((K * (B /ₘ K)) * EuclideanDomain.gcdA B D) := by ring
      _ = C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * (B * EuclideanDomain.gcdA B D) := by rw [hKB]
  have h2 : K * (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdB B D * (D /ₘ K)) =
      C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * (D * EuclideanDomain.gcdB B D) := by
    calc K * (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * EuclideanDomain.gcdB B D * (D /ₘ K))
        = C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * ((K * (D /ₘ K)) * EuclideanDomain.gcdB B D) := by ring
      _ = C (EuclideanDomain.gcd B D).leadingCoeff⁻¹ * (D * EuclideanDomain.gcdB B D) := by rw [hKD]
  rw [h1, h2, ← mul_add, ← hbez]
  rfl

noncomputable def delta4 (M n : ℕ) (ℓ : Fin 4 → ℕ) : ℝ :=
  (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
    ∑ H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
      ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)),
        sigma4 M n G H

lemma delta4_nonneg (M n : ℕ) (ℓ : Fin 4 → ℕ) : 0 ≤ delta4 M n ℓ := by
  unfold delta4
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sigma4_nonneg M n _ _))

/-- Helper: `K * (A /ₘ K) = A` when `K` is monic and `K ∣ A`. -/
lemma mul_divByMonic_eq_of_dvd {p : ℕ} [Fact p.Prime] {K A : (ZMod p)[X]}
    (hK : K.Monic) (hdvd : K ∣ A) : K * (A /ₘ K) = A := by
  have hmod : A %ₘ K = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hK).mpr hdvd
  have h := Polynomial.modByMonic_add_div A K
  rwa [hmod, zero_add] at h

/-- Step 1 of (4.6): Bound each `D`-term via (4.5) and re-index over `MonicP0`. -/
private lemma deltaP4_step1 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (m : ℕ) :
    (∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
        (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
      if ∀ i, (D i).coeff 0 ≠ 0 then
        ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
          |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
              (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
              ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
                ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
            1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
      else 0) ≤
    ∑ d ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.range (m + 1)),
      (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))) *
        ∑ D ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (d i)),
          ∑ B ∈ (Fintype.piFinset (fun i : Fin 4 => PolyLt (p4 i) (d i))).filter (fun B => ∃ i, B i ≠ 0),
            sigma4 M n B D := by
  have hbij_d : ∀ f : (Fin 4 → ℕ) → ℝ,
      (∑ d : Fin 4 → Fin (m + 1), f (fun i => (d i : ℕ))) =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.range (m + 1)), f d := by
    intro f
    refine Finset.sum_bij (fun d _ i => (d i : ℕ)) ?_ ?_ ?_ ?_
    · intro d _; rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_range.mpr (d i).2
    · intro d₁ _ d₂ _ h; ext i; exact congr_fun h i
    · intro d hd
      refine ⟨fun i => ⟨d i, Finset.mem_range.mp (Fintype.mem_piFinset.mp hd i)⟩, Finset.mem_univ _, rfl⟩
    · intro d _; rfl
  rw [← hbij_d]
  apply Finset.sum_le_sum
  intro d _
  have hinner : ∀ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
        (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
      (if ∀ i, (D i).coeff 0 ≠ 0 then
        ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
          |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
              (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
              ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
                ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
            1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
      else 0) ≤
      if ∀ i, (D i).coeff 0 ≠ 0 then
        (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i : ℕ))) *
          ∑ B ∈ (Fintype.piFinset (fun i : Fin 4 => PolyLt (p4 i) (d i : ℕ))).filter (fun B => ∃ i, B i ≠ 0),
            sigma4 M n B D
      else 0 := by
    intro c
    dsimp only
    split_ifs with hc0
    · apply ciSup_le
      intro e
      have hD_mem : ∀ i : Fin 4,
          ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
            ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) ∈ MonicP (p4 i) (d i : ℕ) := by
        intro i
        refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨c i, Finset.mem_univ _, rfl⟩, rfl⟩
      have hDm : ∀ i, ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).Monic :=
        fun i => (mem_MonicP_iff.mp (hD_mem i)).1
      have hDdeg : ∀ i, ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).natDegree = (d i : ℕ) :=
        fun i => (mem_MonicP_iff.mp (hD_mem i)).2
      have hfilt : (Finset.univ.filter fun a : Fin n → Fin (M + 1) =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i : Fin 4, ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
              ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
              ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) =
          (sampleSpace M n).filter fun a =>
            ∀ i : Fin 4, ((X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
              ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
              ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ) := by
        ext a; simp [sampleSpace]
      rw [hfilt]
      exact abs_prob_sub_inv_norm_le_sum_sigma4 hM hn (fun i => (d i : ℕ)) _ _ hDm hDdeg
    · exact le_rfl
  calc _ ≤ ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
            let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
              (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
                ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
            if ∀ i, (D i).coeff 0 ≠ 0 then
              (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i : ℕ))) *
                ∑ B ∈ (Fintype.piFinset (fun i : Fin 4 => PolyLt (p4 i) (d i : ℕ))).filter (fun B => ∃ i, B i ≠ 0),
                  sigma4 M n B D
            else 0 := Finset.sum_le_sum (fun c _ => hinner c)
    _ = (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i : ℕ))) *
          ∑ D ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (d i : ℕ)),
            ∑ B ∈ (Fintype.piFinset (fun i : Fin 4 => PolyLt (p4 i) (d i : ℕ))).filter (fun B => ∃ i, B i ≠ 0),
              sigma4 M n B D := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun c _ i =>
            (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
              ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)) ?_ ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter] at hc
          rw [Fintype.mem_piFinset]
          intro i
          rw [MonicP0, Finset.mem_filter]
          exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨c i, Finset.mem_univ _, rfl⟩, rfl⟩, hc.2 i⟩
        · intro c₁ _ c₂ _ h
          ext i j
          have hi := congr_fun h i
          have hsub := add_left_cancel hi
          have hcoeff := congr_arg (fun f => f.coeff j.1) hsub
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
          rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at hcoeff
          · simp only [↓reduceIte] at hcoeff
            have hval := congr_arg ZMod.val hcoeff
            simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (c₁ i j).2, Nat.mod_eq_of_lt (c₂ i j).2] at hval
            exact hval
          · intro k _ hk; simp [show j.1 ≠ k.1 from fun h' => hk (Fin.ext h'.symm)]
          · intro h'; exact absurd (Finset.mem_univ j) h'
          · intro k _ hk; simp [show j.1 ≠ k.1 from fun h' => hk (Fin.ext h'.symm)]
          · intro h'; exact absurd (Finset.mem_univ j) h'
        · intro D hD
          rw [Fintype.mem_piFinset] at hD
          have hex : ∀ i : Fin 4, ∃ ci : Fin (d i : ℕ) → Fin (p4 i),
              (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
                ∑ j : Fin (d i : ℕ), C ((ci j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ) = D i := by
            intro i
            have hm := (Finset.mem_filter.mp (hD i)).1
            rcases Finset.mem_image.mp hm with ⟨r, hr, hreq⟩
            rcases Finset.mem_image.mp hr with ⟨ci, _, rfl⟩
            exact ⟨ci, hreq⟩
          choose c hc using hex
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, funext hc⟩
          dsimp only
          rw [hc i]
          exact (Finset.mem_filter.mp (hD i)).2
        · intro c _; rfl

/-- Flat index sets for Step 2 of (4.6). -/
private noncomputable def AllKSet (m : ℕ) : Finset ((i : Fin 4) → (ZMod (p4 i))[X]) :=
  Fintype.piFinset (fun i : Fin 4 => (Finset.range (m + 1)).biUnion (fun k => MonicP (p4 i) k))

private noncomputable def AllHSet (m : ℕ) : Finset ((i : Fin 4) → (ZMod (p4 i))[X]) :=
  (Fintype.piFinset (fun i : Fin 4 => (Finset.range (m + 1)).biUnion (fun ℓ => MonicP0 (p4 i) ℓ))).filter
    (fun H => ∃ i, 1 ≤ (H i).natDegree)

private noncomputable def LHSSet (m : ℕ) :
    Finset (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X])) :=
  ((Fintype.piFinset (fun i : Fin 4 => (Finset.range (m + 1)).biUnion (fun d => MonicP0 (p4 i) d))).sigma
    (fun D => (Fintype.piFinset (fun i : Fin 4 => PolyLt (p4 i) (D i).natDegree)).filter (fun B => ∃ i, B i ≠ 0))).image
    (fun p => (p.1, p.2))

private noncomputable def RHSSet (m : ℕ) :
    Finset (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X])) :=
  AllKSet m ×ˢ ((AllHSet m).sigma (fun H => Fintype.piFinset (fun i => CoprimeLt (p4 i) (H i)))).image (fun p => (p.1, p.2))

private lemma deltaP4_LHS_eq (M n m : ℕ) :
    (∑ d ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.range (m + 1)),
      (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (d i))) *
        ∑ D ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (d i)),
          ∑ B ∈ (Fintype.piFinset (fun i : Fin 4 => PolyLt (p4 i) (d i))).filter (fun B => ∃ i, B i ≠ 0),
            sigma4 M n B D) =
    ∑ p ∈ LHSSet m, (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (p.1 i).natDegree)) * sigma4 M n p.2 p.1 := by
  unfold LHSSet
  rw [Finset.sum_image (by intro a _ b _ h; exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))),
    Finset.sum_sigma]
  have hpart : Fintype.piFinset (fun i : Fin 4 => (Finset.range (m + 1)).biUnion (fun d => MonicP0 (p4 i) d)) =
      (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m + 1))).biUnion
        (fun d => Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (d i))) := by
    ext D
    simp only [Fintype.mem_piFinset, Finset.mem_biUnion]
    constructor
    · intro h
      refine ⟨fun i => (D i).natDegree, ?_, ?_⟩
      · intro i
        dsimp only
        obtain ⟨d, hd, hDd⟩ := h i
        have hdeg := (mem_MonicP_iff.mp (Finset.mem_filter.mp hDd).1).2
        rw [hdeg]; exact hd
      · intro i
        dsimp only
        obtain ⟨d, _, hDd⟩ := h i
        have hdeg := (mem_MonicP_iff.mp (Finset.mem_filter.mp hDd).1).2
        rw [hdeg]; exact hDd
    · rintro ⟨d, hd, hDd⟩ i
      exact ⟨d i, hd i, hDd i⟩
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    have hDdeg : ∀ i, (D i).natDegree = d i := fun i =>
      (mem_MonicP_iff.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hD i)).1).2
    rw [Finset.mul_sum]
    simp_rw [hDdeg]
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    apply hne; ext i
    have h1 := (mem_MonicP_iff.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hD₁ i)).1).2
    have h2 := (mem_MonicP_iff.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hD₂ i)).1).2
    exact h1.symm.trans h2

private lemma deltaP4_RHS_eq (M n m : ℕ) :
    ((m + 1 : ℝ) ^ 4) *
      ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m + 1))).filter (fun ℓ => ∃ i, 1 ≤ ℓ i),
        delta4 M n ℓ =
    ∑ t ∈ RHSSet m,
      (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (t.1 i).natDegree)) *
        ((1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (t.2.1 i).natDegree)) * sigma4 M n t.2.2 t.2.1) := by
  unfold RHSSet
  rw [Finset.sum_product]
  have hKsum : ∑ K ∈ AllKSet m, (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (K i).natDegree)) = ((m + 1 : ℝ) ^ 4) := by
    have hprod : ∑ K ∈ AllKSet m, (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (K i).natDegree)) =
        ∏ i : Fin 4, ∑ Ki ∈ (Finset.range (m + 1)).biUnion (fun k => MonicP (p4 i) k),
          (1 / ((p4 i : ℝ) ^ Ki.natDegree)) := by
      have h1 : ∀ K : (i : Fin 4) → (ZMod (p4 i))[X],
          (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (K i).natDegree)) =
          ∏ i : Fin 4, (1 / ((p4 i : ℝ) ^ (K i).natDegree)) := fun K => by
        rw [one_div, ← Finset.prod_inv_distrib]; simp only [one_div]
      simp_rw [h1]
      rw [Finset.prod_sum]
      refine (Finset.sum_bij (fun p _ i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_).symm
      · intro p hp; rw [AllKSet, Fintype.mem_piFinset]; intro i; exact (Finset.mem_pi.mp hp) i (Finset.mem_univ i)
      · intro p₁ _ p₂ _ h; funext i hi; exact congr_fun h i
      · intro K hK; refine ⟨fun i _ => K i, Finset.mem_pi.mpr (fun i _ => Fintype.mem_piFinset.mp hK i), rfl⟩
      · intro p _
        exact Finset.prod_attach Finset.univ (fun i => (1 / ((p4 i : ℝ) ^ (p i (Finset.mem_univ i)).natDegree)))
    rw [hprod]
    have hsingle : ∀ i : Fin 4,
        (∑ Ki ∈ (Finset.range (m + 1)).biUnion (fun k => MonicP (p4 i) k), (1 / ((p4 i : ℝ) ^ Ki.natDegree))) = (m + 1 : ℝ) := by
      intro i
      rw [Finset.sum_biUnion]
      · calc ∑ k ∈ Finset.range (m + 1), ∑ Ki ∈ MonicP (p4 i) k, (1 / ((p4 i : ℝ) ^ Ki.natDegree))
            = ∑ k ∈ Finset.range (m + 1), ∑ _Ki ∈ MonicP (p4 i) k, (1 / ((p4 i : ℝ) ^ k)) := by
              apply Finset.sum_congr rfl; intro k _
              apply Finset.sum_congr rfl; intro Ki hKi
              rw [(mem_MonicP_iff.mp hKi).2]
          _ = ∑ k ∈ Finset.range (m + 1), (1 : ℝ) := by
              apply Finset.sum_congr rfl; intro k _
              have hpne : ((p4 i : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (p4_pos i).ne')
              rw [Finset.sum_const, card_MonicP, nsmul_eq_mul, Nat.cast_pow, mul_one_div_cancel hpne]
          _ = (m + 1 : ℝ) := by simp
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        exact hne ((mem_MonicP_iff.mp hf₁).2.symm.trans (mem_MonicP_iff.mp hf₂).2)
    simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hHGsum : ∑ p ∈ ((AllHSet m).sigma (fun H => Fintype.piFinset (fun i => CoprimeLt (p4 i) (H i)))).image (fun p => (p.1, p.2)),
        ((1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (p.1 i).natDegree)) * sigma4 M n p.2 p.1) =
      ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m + 1))).filter (fun ℓ => ∃ i, 1 ≤ ℓ i),
        delta4 M n ℓ := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))),
      Finset.sum_sigma]
    have hpartH : AllHSet m =
        ((Fintype.piFinset (fun _ : Fin 4 => Finset.range (m + 1))).filter (fun ℓ => ∃ i, 1 ≤ ℓ i)).biUnion
          (fun ℓ => Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i))) := by
      ext H
      simp only [AllHSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion]
      constructor
      · rintro ⟨hH, hpos⟩
        refine ⟨fun i => (H i).natDegree, ⟨?_, hpos⟩, ?_⟩
        · intro i; dsimp only; obtain ⟨ℓ, hℓ, hHℓ⟩ := hH i; rw [(mem_MonicP_iff.mp (Finset.mem_filter.mp hHℓ).1).2]; exact hℓ
        · intro i; dsimp only; obtain ⟨ℓ, _, hHℓ⟩ := hH i; rw [(mem_MonicP_iff.mp (Finset.mem_filter.mp hHℓ).1).2]; exact hHℓ
      · rintro ⟨ℓ, ⟨hℓ, hpos⟩, hHℓ⟩
        refine ⟨fun i => ⟨ℓ i, hℓ i, hHℓ i⟩, ?_⟩
        obtain ⟨i, hi⟩ := hpos
        exact ⟨i, by rw [(mem_MonicP_iff.mp (Finset.mem_filter.mp (hHℓ i)).1).2]; exact hi⟩
    rw [hpartH, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro ℓ _
      unfold delta4
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H hH
      have hHdeg : ∀ i, (H i).natDegree = ℓ i := fun i =>
        (mem_MonicP_iff.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hH i)).1).2
      rw [Finset.mul_sum]
      simp_rw [hHdeg]
    · intro ℓ₁ _ ℓ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro H hH₁ hH₂
      apply hne; ext i
      have h1 := (mem_MonicP_iff.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hH₁ i)).1).2
      have h2 := (mem_MonicP_iff.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hH₂ i)).1).2
      exact h1.symm.trans h2
  simp_rw [← Finset.mul_sum]
  rw [hHGsum, ← Finset.sum_mul, hKsum]

private noncomputable def factorPhi
    (p : (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X]))) :
    (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X])) :=
  (fun i => monicGcd (p.2 i) (p.1 i),
   fun i => p.1 i /ₘ monicGcd (p.2 i) (p.1 i),
   fun i => p.2 i /ₘ monicGcd (p.2 i) (p.1 i))

private lemma factorPhi_mem (m : ℕ) : ∀ p ∈ LHSSet m, factorPhi p ∈ RHSSet m := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨⟨D, B⟩, hDB, rfl⟩
  dsimp only at *
  rw [Finset.mem_sigma] at hDB
  obtain ⟨hD, hB⟩ := hDB
  rw [Fintype.mem_piFinset] at hD
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hB
  obtain ⟨hB_lt, ⟨i₀, hi₀⟩⟩ := hB
  have hD_info : ∀ i, (D i).Monic ∧ (D i).natDegree ≤ m ∧ (D i).coeff 0 ≠ 0 := by
    intro i
    obtain ⟨d, hd, hDd⟩ := Finset.mem_biUnion.mp (hD i)
    rw [MonicP0, Finset.mem_filter] at hDd
    have hm := mem_MonicP_iff.mp hDd.1
    exact ⟨hm.1, by rw [hm.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd), hDd.2⟩
  have hK_m : ∀ i, (monicGcd (B i) (D i)).Monic := fun i => monicGcd_monic (B i) (hD_info i).1
  have hKH : ∀ i, monicGcd (B i) (D i) * (D i /ₘ monicGcd (B i) (D i)) = D i :=
    fun i => mul_divByMonic_eq_of_dvd (hK_m i) (monicGcd_dvd_right (B i) (D i))
  have hKG : ∀ i, monicGcd (B i) (D i) * (B i /ₘ monicGcd (B i) (D i)) = B i :=
    fun i => mul_divByMonic_eq_of_dvd (hK_m i) (monicGcd_dvd_left (B i) (D i))
  have hH_m : ∀ i, (D i /ₘ monicGcd (B i) (D i)).Monic := by
    intro i
    have hlc := (hD_info i).1.leadingCoeff
    rw [← hKH i, Polynomial.leadingCoeff_mul, (hK_m i).leadingCoeff, one_mul] at hlc
    exact hlc
  have hdeg_add : ∀ i, (monicGcd (B i) (D i)).natDegree + (D i /ₘ monicGcd (B i) (D i)).natDegree = (D i).natDegree := by
    intro i
    rw [← Polynomial.natDegree_mul (hK_m i).ne_zero (hH_m i).ne_zero, hKH i]
  rw [RHSSet, Finset.mem_product]
  refine ⟨?_, ?_⟩
  · rw [AllKSet, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_biUnion]
    refine ⟨(monicGcd (B i) (D i)).natDegree, Finset.mem_range.mpr (by have := hdeg_add i; have := (hD_info i).2.1; omega), ?_⟩
    exact mem_MonicP_iff.mpr ⟨hK_m i, rfl⟩
  · refine Finset.mem_image.mpr ⟨⟨fun i => D i /ₘ monicGcd (B i) (D i), fun i => B i /ₘ monicGcd (B i) (D i)⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [AllHSet, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, ?_⟩
      · rw [Finset.mem_biUnion]
        refine ⟨(D i /ₘ monicGcd (B i) (D i)).natDegree,
          Finset.mem_range.mpr (by have := hdeg_add i; have := (hD_info i).2.1; omega), ?_⟩
        rw [MonicP0, Finset.mem_filter]
        refine ⟨mem_MonicP_iff.mpr ⟨hH_m i, rfl⟩, ?_⟩
        intro hc0
        apply (hD_info i).2.2
        rw [← hKH i, Polynomial.mul_coeff_zero, hc0, mul_zero]
      · refine ⟨i₀, ?_⟩
        by_contra h0; push Not at h0
        have hdeg0 : (D i₀ /ₘ monicGcd (B i₀) (D i₀)).natDegree = 0 := by omega
        have hH1 : D i₀ /ₘ monicGcd (B i₀) (D i₀) = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero (hH_m i₀) hdeg0
        have hKD : monicGcd (B i₀) (D i₀) = D i₀ := by simpa [hH1] using hKH i₀
        have hDdvdB : D i₀ ∣ B i₀ := hKD ▸ monicGcd_dvd_left (B i₀) (D i₀)
        have hBlt : (B i₀).natDegree < (D i₀).natDegree := (mem_PolyLt_iff.mp (hB_lt i₀)).1.resolve_left hi₀
        have hDleB : (D i₀).natDegree ≤ (B i₀).natDegree := Polynomial.natDegree_le_of_dvd hDdvdB hi₀
        omega
    · rw [Fintype.mem_piFinset]
      intro i
      rw [CoprimeLt, Finset.mem_filter]
      refine ⟨?_, isCoprime_div_monicGcd (B i) (hD_info i).1⟩
      rw [mem_PolyLt_iff]
      have hBi := mem_PolyLt_iff.mp (hB_lt i)
      constructor
      · by_cases hG0 : B i /ₘ monicGcd (B i) (D i) = 0
        · exact Or.inl hG0
        · right
          have hBne : B i ≠ 0 := by intro h0; apply hG0; rw [h0, Polynomial.zero_divByMonic]
          have hBlt : (B i).natDegree < (D i).natDegree := hBi.1.resolve_left hBne
          have hdegB : (monicGcd (B i) (D i)).natDegree + (B i /ₘ monicGcd (B i) (D i)).natDegree = (B i).natDegree := by
            rw [← Polynomial.natDegree_mul (hK_m i).ne_zero hG0, hKG i]
          have hdegD := hdeg_add i
          omega
      · intro hH0
        have hH1 : D i /ₘ monicGcd (B i) (D i) = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hH_m i) hH0
        have hKD : monicGcd (B i) (D i) = D i := by simpa [hH1] using hKH i
        have hDdvdB : D i ∣ B i := hKD ▸ monicGcd_dvd_left (B i) (D i)
        by_cases hB0 : B i = 0
        · rw [hB0, Polynomial.zero_divByMonic]
        · exfalso
          have hBlt : (B i).natDegree < (D i).natDegree := hBi.1.resolve_left hB0
          have hDleB : (D i).natDegree ≤ (B i).natDegree := Polynomial.natDegree_le_of_dvd hDdvdB hB0
          omega
private lemma factorPhi_inj (m : ℕ) : Set.InjOn factorPhi (LHSSet m) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  have hrec : ∀ p ∈ LHSSet m, ∀ i, (factorPhi p).1 i * (factorPhi p).2.1 i = p.1 i ∧ (factorPhi p).1 i * (factorPhi p).2.2 i = p.2 i := by
    intro p hp i
    rcases Finset.mem_image.mp hp with ⟨⟨D, B⟩, hDB, rfl⟩
    rw [Finset.mem_sigma, Fintype.mem_piFinset] at hDB
    obtain ⟨d, _, hDd⟩ := Finset.mem_biUnion.mp (hDB.1 i)
    have hDm := (mem_MonicP_iff.mp (Finset.mem_filter.mp hDd).1).1
    have hKm := monicGcd_monic (B i) hDm
    exact ⟨mul_divByMonic_eq_of_dvd hKm (monicGcd_dvd_right (B i) (D i)),
           mul_divByMonic_eq_of_dvd hKm (monicGcd_dvd_left (B i) (D i))⟩
  ext i
  · rw [← (hrec p₁ hp₁ i).1, ← (hrec p₂ hp₂ i).1, hEq]
  · rw [← (hrec p₁ hp₁ i).2, ← (hrec p₂ hp₂ i).2, hEq]
private lemma factorPhi_val (M n m : ℕ) : ∀ p ∈ LHSSet m,
  (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (p.1 i).natDegree)) * sigma4 M n p.2 p.1 =
  (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ ((factorPhi p).1 i).natDegree)) *
    ((1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ ((factorPhi p).2.1 i).natDegree)) * sigma4 M n (factorPhi p).2.2 (factorPhi p).2.1) := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨⟨D, B⟩, hDB, rfl⟩
  rw [Finset.mem_sigma, Fintype.mem_piFinset] at hDB
  have hDm : ∀ i, (D i).Monic := fun i => by
    obtain ⟨d, _, hDd⟩ := Finset.mem_biUnion.mp (hDB.1 i)
    exact (mem_MonicP_iff.mp (Finset.mem_filter.mp hDd).1).1
  have hKm : ∀ i, (monicGcd (B i) (D i)).Monic := fun i => monicGcd_monic (B i) (hDm i)
  have hKH : ∀ i, monicGcd (B i) (D i) * (D i /ₘ monicGcd (B i) (D i)) = D i :=
    fun i => mul_divByMonic_eq_of_dvd (hKm i) (monicGcd_dvd_right (B i) (D i))
  have hKG : ∀ i, monicGcd (B i) (D i) * (B i /ₘ monicGcd (B i) (D i)) = B i :=
    fun i => mul_divByMonic_eq_of_dvd (hKm i) (monicGcd_dvd_left (B i) (D i))
  have hHm : ∀ i, (D i /ₘ monicGcd (B i) (D i)).Monic := fun i => by
    have hlc := (hDm i).leadingCoeff
    rw [← hKH i, Polynomial.leadingCoeff_mul, (hKm i).leadingCoeff, one_mul] at hlc
    exact hlc
  have hsig : sigma4 M n B D = sigma4 M n (fun i => B i /ₘ monicGcd (B i) (D i)) (fun i => D i /ₘ monicGcd (B i) (D i)) := by
    have h := sigma4_mul_cancel_left M n (K := fun i => monicGcd (B i) (D i))
      (G := fun i => B i /ₘ monicGcd (B i) (D i)) (H := fun i => D i /ₘ monicGcd (B i) (D i)) hKm hHm
    have h1 : (fun i => monicGcd (B i) (D i) * (B i /ₘ monicGcd (B i) (D i))) = B := funext hKG
    have h2 : (fun i => monicGcd (B i) (D i) * (D i /ₘ monicGcd (B i) (D i))) = D := funext hKH
    rwa [h1, h2] at h
  have hnorm : (∏ i : Fin 4, ((p4 i : ℝ) ^ (D i).natDegree)) =
      (∏ i : Fin 4, ((p4 i : ℝ) ^ (monicGcd (B i) (D i)).natDegree)) *
      (∏ i : Fin 4, ((p4 i : ℝ) ^ (D i /ₘ monicGcd (B i) (D i)).natDegree)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add, ← Polynomial.natDegree_mul (hKm i).ne_zero (hHm i).ne_zero, hKH i]
  simp only [factorPhi]
  rw [hsig, hnorm, ← one_div_mul_one_div, mul_assoc]

/-- Reduction (4.6): `Δ_𝒫(n; m)` is bounded by `(m + 1)^4 * ∑_{ℓ ≠ 0} δ_𝒫(n; ℓ)`. -/
lemma deltaP4_le_sum_delta4 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (m : ℕ) :
    (∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i =>
        (X : (ZMod (p4 i))[X]) ^ (d i : ℕ) +
          ∑ j : Fin (d i : ℕ), C ((c i j : ℕ) : ZMod (p4 i)) * (X : (ZMod (p4 i))[X]) ^ (j : ℕ)
      if ∀ i, (D i).coeff 0 ≠ 0 then
        ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
          |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
              (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
              ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
                ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
            1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
      else 0) ≤
    ((m + 1 : ℝ) ^ 4) *
      ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m + 1))).filter (fun ℓ => ∃ i, 1 ≤ ℓ i),
        delta4 M n ℓ := by
  refine (deltaP4_step1 hM hn m).trans ?_
  rw [deltaP4_LHS_eq M n m, deltaP4_RHS_eq M n m]
  let g : (((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X]) × ((i : Fin 4) → (ZMod (p4 i))[X])) → ℝ :=
    fun t => (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (t.1 i).natDegree)) *
      ((1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (t.2.1 i).natDegree)) * sigma4 M n t.2.2 t.2.1)
  have h1 : ∑ p ∈ LHSSet m, (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (p.1 i).natDegree)) * sigma4 M n p.2 p.1 =
      ∑ p ∈ LHSSet m, g (factorPhi p) :=
    Finset.sum_congr rfl (factorPhi_val M n m)
  have h2 : ∑ p ∈ LHSSet m, g (factorPhi p) = ∑ t ∈ (LHSSet m).image factorPhi, g t :=
    (Finset.sum_image (f := g) (factorPhi_inj m)).symm
  have h3 : ∑ t ∈ (LHSSet m).image factorPhi, g t ≤ ∑ t ∈ RHSSet m, g t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr (factorPhi_mem m))
      (fun t _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (sigma4_nonneg M n _ _)))
  exact h1.trans_le (h2.trans_le h3)

/- ### Helper: `X` is coprime to any polynomial with nonzero constant term -/

lemma isCoprime_X_of_coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {H : (ZMod p)[X]}
    (h0 : H.coeff 0 ≠ 0) : IsCoprime (X : (ZMod p)[X]) H := by
  have hdiv : H = C (H.coeff 0) + X * (H /ₘ X) := by
    have h1 := Polynomial.modByMonic_add_div H X
    have hmod : H %ₘ X = C (H.coeff 0) := by
      rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero]
    rw [hmod] at h1
    exact h1.symm
  refine ⟨-(C (H.coeff 0)⁻¹ * (H /ₘ X)), C (H.coeff 0)⁻¹, ?_⟩
  calc -(C (H.coeff 0)⁻¹ * (H /ₘ X)) * X + C (H.coeff 0)⁻¹ * H
      = -(C (H.coeff 0)⁻¹ * (H /ₘ X)) * X + C (H.coeff 0)⁻¹ * (C (H.coeff 0) + X * (H /ₘ X)) := by
          congr 2
    _ = C (H.coeff 0)⁻¹ * C (H.coeff 0) := by ring
    _ = C ((H.coeff 0)⁻¹ * H.coeff 0) := (map_mul C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ h0, map_one]

lemma coprime_X_pow_mul_not_dvd {p : ℕ} [Fact p.Prime] {H G : (ZMod p)[X]}
    (hH0 : H.coeff 0 ≠ 0) (hHdeg : 1 ≤ H.natDegree) (hcop : IsCoprime G H) (t : ℕ) :
    ¬ (H ∣ X ^ t * G) := by
  have hXcop : IsCoprime (X ^ t : (ZMod p)[X]) H := (isCoprime_X_of_coeff_zero_ne_zero hH0).pow_left
  have hcop' : IsCoprime (X ^ t * G) H := hXcop.mul_left hcop
  intro hdvd
  have hunit : IsUnit H := hcop'.isUnit_of_dvd' hdvd (dvd_refl H)
  have hdeg0 : H.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  omega

/- ### Phase `psi4` as an integer divided by 210 -/

lemma psi4_eq_int_div_210 (v : (i : Fin 4) → ZMod (p4 i)) :
    ∃ k : ℤ, psi4 v = (k : ℝ) / 210 ∧ ((210 : ℤ) ∣ k ↔ ∀ i, v i = 0) := by
  let k : ℤ := ∑ i : Fin 4, ((210 / p4 i : ℕ) : ℤ) * ((v i).val : ℤ)
  refine ⟨k, ?_, ?_⟩
  · unfold psi4
    have hdiv : ∀ i : Fin 4, (((210 / p4 i : ℕ) : ℤ) : ℝ) * ((v i).val : ℝ) / 210 = ((v i).val : ℝ) / (p4 i : ℝ) := by
      intro i
      have hmul : (210 / p4 i) * p4 i = 210 := Nat.div_mul_cancel (p4_dvd_210 i)
      have hmulR : ((210 / p4 i : ℕ) : ℝ) * (p4 i : ℝ) = 210 := by exact_mod_cast hmul
      have hqne : ((210 / p4 i : ℕ) : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hmulR; norm_num at hmulR
      simp only [Int.cast_natCast]
      rw [← hmulR, mul_div_mul_left _ _ hqne]
    calc ∑ i : Fin 4, ((v i).val : ℝ) / (p4 i : ℝ)
        = ∑ i : Fin 4, (((210 / p4 i : ℕ) : ℤ) : ℝ) * ((v i).val : ℝ) / 210 :=
          Finset.sum_congr rfl (fun i _ => (hdiv i).symm)
      _ = (∑ i : Fin 4, (((210 / p4 i : ℕ) : ℤ) : ℝ) * ((v i).val : ℝ)) / 210 := (Finset.sum_div _ _ _).symm
      _ = (k : ℝ) / 210 := by simp [k]
  · constructor
    · intro h210 i
      have hpi_dvd_k : (p4 i : ℤ) ∣ k := dvd_trans (Int.ofNat_dvd.mpr (p4_dvd_210 i)) h210
      have hother : ∀ j : Fin 4, j ≠ i → (p4 i : ℤ) ∣ ((210 / p4 j : ℕ) : ℤ) * ((v j).val : ℤ) := by
        intro j hji
        apply dvd_mul_of_dvd_left
        apply Int.ofNat_dvd.mpr
        have h1 : p4 i ∣ 210 / p4 j := by
          fin_cases i <;> fin_cases j <;> simp_all [p4]
        exact h1
      have hsum_erase : (p4 i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, ((210 / p4 j : ℕ) : ℤ) * ((v j).val : ℤ) :=
        Finset.dvd_sum (fun j hj => hother j (Finset.mem_erase.mp hj).1)
      have hsplit : k = ((210 / p4 i : ℕ) : ℤ) * ((v i).val : ℤ) +
          ∑ j ∈ Finset.univ.erase i, ((210 / p4 j : ℕ) : ℤ) * ((v j).val : ℤ) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hterm : (p4 i : ℤ) ∣ ((210 / p4 i : ℕ) : ℤ) * ((v i).val : ℤ) := by
        have := dvd_sub hpi_dvd_k hsum_erase
        rwa [hsplit, add_sub_cancel_right] at this
      have htermN : p4 i ∣ (210 / p4 i) * (v i).val := by
        exact Int.ofNat_dvd.mp (by simpa using hterm)
      have hcop : Nat.Coprime (p4 i) (210 / p4 i) := by fin_cases i <;> decide
      have hdvd_val : p4 i ∣ (v i).val := hcop.dvd_of_dvd_mul_left htermN
      have hval0 : (v i).val = 0 := by
        by_contra hne
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_val
        exact absurd hle (not_le.mpr (ZMod.val_lt (v i)))
      exact (ZMod.val_eq_zero (v i)).mp hval0
    · intro hall
      have hk0 : k = 0 := by
        simp only [k]
        apply Finset.sum_eq_zero
        intro i _
        simp [hall i]
      rw [hk0]; exact dvd_zero _

/- ### Lemma 5.1: L∞ bound for small `L = max_i ℓ_i` -/

lemma sigma4_le_beta_pow {M n L : ℕ} {β : ℝ} (_hβ0 : 0 ≤ β)
    (hβ : ∀ k : ℤ, ¬((210 : ℤ) ∣ k) → ‖muHat M ((k : ℝ) / 210)‖ ≤ β)
    {ℓ : Fin 4 → ℕ} (hL_ge : ∀ i, ℓ i ≤ L) (hL_pos : 1 ≤ L)
    {i₀ : Fin 4} (hi₀ : 1 ≤ ℓ i₀)
    {H G : (i : Fin 4) → (ZMod (p4 i))[X]}
    (hH : ∀ i, H i ∈ MonicP0 (p4 i) (ℓ i))
    (hG : ∀ i, G i ∈ CoprimeLt (p4 i) (H i)) :
    sigma4 M n G H ≤ β ^ ((n - 1) / L) := by
  have hHm : (H i₀).Monic := (mem_MonicP_iff.mp (Finset.mem_filter.mp (hH i₀)).1).1
  have hHdeg : (H i₀).natDegree = ℓ i₀ := (mem_MonicP_iff.mp (Finset.mem_filter.mp (hH i₀)).1).2
  have hH0 : (H i₀).coeff 0 ≠ 0 := (Finset.mem_filter.mp (hH i₀)).2
  have hGcop : IsCoprime (G i₀) (H i₀) := (Finset.mem_filter.mp (hG i₀)).2
  -- For every block b < (n - 1) / L, pick r < ℓ i₀ ≤ L where resDiv (X ^ (b * L + r + 1) * G i₀) (H i₀) ≠ 0
  have hex : ∀ b : ℕ, ∃ r < L, resDiv (X ^ (b * L + r + 1) * G i₀) (H i₀) ≠ 0 := by
    intro b
    have hndvd : ¬ (H i₀ ∣ X ^ (b * L + 1) * G i₀) :=
      coprime_X_pow_mul_not_dvd hH0 (by omega) hGcop (b * L + 1)
    have hnotall : ¬ (∀ r < (H i₀).natDegree, resDiv (X ^ r * (X ^ (b * L + 1) * G i₀)) (H i₀) = 0) :=
      fun hall => hndvd ((resDiv_X_pow_eq_zero_iff_dvd hHm).mp hall)
    push Not at hnotall
    obtain ⟨r, hr, hne⟩ := hnotall
    refine ⟨r, by have := hL_ge i₀; omega, ?_⟩
    have hexp : X ^ (b * L + r + 1) * G i₀ = X ^ r * (X ^ (b * L + 1) * G i₀) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rwa [hexp]
  choose r hr_lt hr_ne using hex
  let idx : ℕ → ℕ := fun b => b * L + r b
  let S : Finset ℕ := (Finset.range ((n - 1) / L)).image idx
  have hS_sub : S ⊆ Finset.range (n - 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
    rw [Finset.mem_range] at hb ⊢
    have h1 : (b + 1) * L ≤ ((n - 1) / L) * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hb)
    have h2 : ((n - 1) / L) * L ≤ n - 1 := Nat.div_mul_le_self (n - 1) L
    have h3 : r b < L := hr_lt b
    simp only [idx]
    nlinarith
  have hidx_inj : Set.InjOn idx (Finset.range ((n - 1) / L)) := by
    intro b₁ _ b₂ _ h
    simp only [idx] at h
    have h1 := hr_lt b₁
    have h2 := hr_lt b₂
    have hdiv1 : (b₁ * L + r b₁) / L = b₁ := by
      rw [mul_comm b₁ L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
    have hdiv2 : (b₂ * L + r b₂) / L = b₂ := by
      rw [mul_comm b₂ L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
    rw [← hdiv1, h, hdiv2]
  have hS_card : S.card = (n - 1) / L := by
    rw [Finset.card_image_of_injOn hidx_inj, Finset.card_range]
  have hS_le : ∀ j ∈ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖ ≤ β := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨b, _, rfl⟩
    obtain ⟨k, hk_eq, hk_dvd⟩ := psi4_eq_int_div_210 (fun i => resDiv (X ^ (idx b + 1) * G i) (H i))
    rw [hk_eq]
    apply hβ k
    intro hdvd
    exact hr_ne b (hk_dvd.mp hdvd i₀)
  unfold sigma4
  rw [← Finset.prod_sdiff hS_sub]
  have hrest : ∏ j ∈ Finset.range (n - 1) \ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_muHat_le_one M _)
  have hSprod : ∏ j ∈ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖ ≤ β ^ ((n - 1) / L) := by
    calc ∏ j ∈ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖
        ≤ ∏ _j ∈ S, β := Finset.prod_le_prod (fun _ _ => norm_nonneg _) hS_le
      _ = β ^ S.card := Finset.prod_const β
      _ = β ^ ((n - 1) / L) := by rw [hS_card]
  calc (∏ j ∈ Finset.range (n - 1) \ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖) *
        (∏ j ∈ S, ‖muHat M (psi4 (fun i => resDiv (X ^ (j + 1) * G i) (H i)))‖)
      ≤ 1 * β ^ ((n - 1) / L) :=
        mul_le_mul hrest hSprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    _ = β ^ ((n - 1) / L) := one_mul _

lemma delta4_le_small_L {M n L : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ k : ℤ, ¬((210 : ℤ) ∣ k) → ‖muHat M ((k : ℝ) / 210)‖ ≤ β)
    {ℓ : Fin 4 → ℕ} (hL_ge : ∀ i, ℓ i ≤ L) (hL_pos : 1 ≤ L) (hℓ_pos : ∃ i, 1 ≤ ℓ i) :
    delta4 M n ℓ ≤ (210 : ℝ) ^ L * β ^ ((n - 1) / L) := by
  obtain ⟨i₀, hi₀⟩ := hℓ_pos
  unfold delta4
  have hinner : ∀ H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
      ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), sigma4 M n G H ≤
        (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * β ^ ((n - 1) / L) := by
    intro H hH
    have hH' := Fintype.mem_piFinset.mp hH
    calc ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), sigma4 M n G H
        ≤ ∑ _G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), β ^ ((n - 1) / L) :=
          Finset.sum_le_sum (fun G hG => sigma4_le_beta_pow hβ0 hβ hL_ge hL_pos hi₀ hH' (Fintype.mem_piFinset.mp hG))
      _ = ((Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i))).card : ℝ) * β ^ ((n - 1) / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * β ^ ((n - 1) / L) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hβ0 _)
          rw [Fintype.card_piFinset, Nat.cast_prod]
          apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
          intro i _
          have hsub : CoprimeLt (p4 i) (H i) ⊆ PolyLt (p4 i) (H i).natDegree := Finset.filter_subset _ _
          have hdeg : (H i).natDegree = ℓ i := (mem_MonicP_iff.mp (Finset.mem_filter.mp (hH' i)).1).2
          have hcard : (CoprimeLt (p4 i) (H i)).card ≤ p4 i ^ ℓ i := by
            calc (CoprimeLt (p4 i) (H i)).card ≤ (PolyLt (p4 i) (H i).natDegree).card := Finset.card_le_card hsub
              _ = p4 i ^ (H i).natDegree := card_PolyLt
              _ = p4 i ^ ℓ i := by rw [hdeg]
          exact_mod_cast hcard
  have hHcard : ((Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i))).card : ℝ) ≤
      ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i)) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro i _
    have hcard : (MonicP0 (p4 i) (ℓ i)).card ≤ p4 i ^ ℓ i := by
      calc (MonicP0 (p4 i) (ℓ i)).card ≤ (MonicP (p4 i) (ℓ i)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = p4 i ^ ℓ i := card_MonicP
    exact_mod_cast hcard
  have hnorm_pos : (0 : ℝ) < ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i)) :=
    Finset.prod_pos (fun i _ => pow_pos (Nat.cast_pos.mpr (p4_pos i)) _)
  have hprod_le_210 : (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) ≤ (210 : ℝ) ^ L := by
    calc ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))
        ≤ ∏ i : Fin 4, ((p4 i : ℝ) ^ L) :=
          Finset.prod_le_prod (fun i _ => by positivity)
            (fun i _ => pow_le_pow_right₀ (by exact_mod_cast (p4_prime i).one_le) (hL_ge i))
      _ = (∏ i : Fin 4, (p4 i : ℝ)) ^ L := Finset.prod_pow _ _ _
      _ = (210 : ℝ) ^ L := by
          congr 1
          have : (∏ i : Fin 4, p4 i : ℕ) = 210 := prod_p4
          exact_mod_cast this
  calc (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
        ∑ H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
          ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), sigma4 M n G H
      ≤ (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
        ∑ _H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
          ((∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * β ^ ((n - 1) / L)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
    _ = ((Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i))).card : ℝ) * β ^ ((n - 1) / L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [hnorm_pos.ne']
    _ ≤ (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * β ^ ((n - 1) / L) :=
        mul_le_mul_of_nonneg_right hHcard (pow_nonneg hβ0 _)
    _ ≤ (210 : ℝ) ^ L * β ^ ((n - 1) / L) :=
        mul_le_mul_of_nonneg_right hprod_le_210 (pow_nonneg hβ0 _)

/- ### Lemma 6.2: Purely Discrete Large Sieve for a single prime -/

lemma large_sieve_single_prime {p : ℕ} [Fact p.Prime] {ℓ m : ℕ} (hm : m ≤ 2 * ℓ)
    (f : Fin m → ZMod p → ℝ) (hf : ∀ j ξ, 0 ≤ f j ξ) :
    ∑ H ∈ MonicP p ℓ, ∑ G ∈ CoprimeLt p H, ∏ j : Fin m, f j (resDiv (X ^ (j : ℕ) * G) H) ≤
      (p : ℝ) ^ (2 * ℓ - m) * ∏ j : Fin m, ∑ ξ : ZMod p, f j ξ := by
  let S : Finset ((H : (ZMod p)[X]) × (ZMod p)[X]) := (MonicP p ℓ).sigma (fun H => CoprimeLt p H)
  let Φ : ((H : (ZMod p)[X]) × (ZMod p)[X]) → (Fin (2 * ℓ) → ZMod p) :=
    fun x j => resDiv (X ^ (j : ℕ) * x.2) x.1
  have hΦ_inj : Set.InjOn Φ S := by
    rintro ⟨H₁, G₁⟩ h1 ⟨H₂, G₂⟩ h2 hEq
    rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
    dsimp only at h1 h2
    obtain ⟨hH₁m, hH₁d⟩ := mem_MonicP_iff.mp h1.1
    obtain ⟨hH₂m, hH₂d⟩ := mem_MonicP_iff.mp h2.1
    have hG₁_lt := mem_PolyLt_iff.mp (Finset.mem_filter.mp h1.2).1
    have hG₁_cop := (Finset.mem_filter.mp h1.2).2
    have hG₂_lt := mem_PolyLt_iff.mp (Finset.mem_filter.mp h2.2).1
    have hG₂_cop := (Finset.mem_filter.mp h2.2).2
    have hdeg12 : (H₁ * H₂).natDegree = 2 * ℓ := by
      rw [Polynomial.natDegree_mul hH₁m.ne_zero hH₂m.ne_zero, hH₁d, hH₂d]; omega
    have hres_zero : ∀ j < (H₁ * H₂).natDegree, resDiv (X ^ j * (G₁ * H₂ - G₂ * H₁)) (H₁ * H₂) = 0 := by
      intro j hj
      have hj' : j < 2 * ℓ := by omega
      have hΦj : resDiv (X ^ j * G₁) H₁ = resDiv (X ^ j * G₂) H₂ := congr_fun hEq ⟨j, hj'⟩
      have hsplit : X ^ j * (G₁ * H₂ - G₂ * H₁) = H₂ * (X ^ j * G₁) + C (-1 : ZMod p) * (H₁ * (X ^ j * G₂)) := by
        simp only [map_neg, map_one]; ring
      rw [hsplit, resDiv_add _ _ _ (hH₁m.mul hH₂m), resDiv_C_mul]
      have h1_res : resDiv (H₂ * (X ^ j * G₁)) (H₁ * H₂) = resDiv (X ^ j * G₁) H₁ := by
        rw [mul_comm H₁ H₂]; exact resDiv_mul_cancel_left hH₂m hH₁m
      have h2_res : resDiv (H₁ * (X ^ j * G₂)) (H₁ * H₂) = resDiv (X ^ j * G₂) H₂ :=
        resDiv_mul_cancel_left hH₁m hH₂m
      rw [h1_res, h2_res, hΦj]; ring
    have hdvd : H₁ * H₂ ∣ G₁ * H₂ - G₂ * H₁ :=
      (resDiv_X_pow_eq_zero_iff_dvd (hH₁m.mul hH₂m)).mp hres_zero
    have hdiff0 : G₁ * H₂ - G₂ * H₁ = 0 := by
      by_contra hne
      have hle : (H₁ * H₂).natDegree ≤ (G₁ * H₂ - G₂ * H₁).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt : (G₁ * H₂ - G₂ * H₁).natDegree < 2 * ℓ := by
        by_cases hℓ0 : ℓ = 0
        · exfalso
          have hG10 : G₁ = 0 := hG₁_lt.2 (by omega)
          have hG20 : G₂ = 0 := hG₂_lt.2 (by omega)
          exact hne (by simp [hG10, hG20])
        · have h1lt : (G₁ * H₂).natDegree < 2 * ℓ := by
            by_cases h0 : G₁ = 0
            · simp [h0]; omega
            · rw [Polynomial.natDegree_mul h0 hH₂m.ne_zero, hH₂d]
              have := hG₁_lt.1.resolve_left h0; omega
          have h2lt : (G₂ * H₁).natDegree < 2 * ℓ := by
            by_cases h0 : G₂ = 0
            · simp [h0]; omega
            · rw [Polynomial.natDegree_mul h0 hH₁m.ne_zero, hH₁d]
              have := hG₂_lt.1.resolve_left h0; omega
          exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1lt h2lt)
      omega
    have heq_mul : G₁ * H₂ = G₂ * H₁ := sub_eq_zero.mp hdiff0
    have hH1_dvd_H2 : H₁ ∣ H₂ := by
      have : H₁ ∣ G₁ * H₂ := ⟨G₂, by rw [heq_mul, mul_comm]⟩
      exact hG₁_cop.symm.dvd_of_dvd_mul_left this
    have hH2_dvd_H1 : H₂ ∣ H₁ := by
      have : H₂ ∣ G₂ * H₁ := ⟨G₁, by rw [← heq_mul, mul_comm]⟩
      exact hG₂_cop.symm.dvd_of_dvd_mul_left this
    have hH_eq : H₁ = H₂ := Polynomial.eq_of_monic_of_associated hH₁m hH₂m (associated_of_dvd_dvd hH1_dvd_H2 hH2_dvd_H1)
    subst hH_eq
    have hG_eq : G₁ = G₂ := mul_right_cancel₀ hH₁m.ne_zero heq_mul
    subst hG_eq
    rfl
  let F : (Fin (2 * ℓ) → ZMod p) → ℝ := fun v => ∏ j : Fin m, f j (v ⟨j.1, by omega⟩)
  have hF_nn : ∀ v, 0 ≤ F v := fun v => Finset.prod_nonneg (fun j _ => hf j _)
  have hsum_S : ∑ H ∈ MonicP p ℓ, ∑ G ∈ CoprimeLt p H, ∏ j : Fin m, f j (resDiv (X ^ (j : ℕ) * G) H) =
      ∑ x ∈ S, F (Φ x) :=
    (Finset.sum_sigma (MonicP p ℓ) (fun H => CoprimeLt p H) (fun x => F (Φ x))).symm
  have hsum_univ : ∑ v : Fin (2 * ℓ) → ZMod p, F v =
      (p : ℝ) ^ (2 * ℓ - m) * ∏ j : Fin m, ∑ ξ : ZMod p, f j ξ := by
    let g : Fin (2 * ℓ) → ZMod p → ℝ := fun k ξ => if hk : k.1 < m then f ⟨k.1, hk⟩ ξ else 1
    have hFg : ∀ v : Fin (2 * ℓ) → ZMod p, F v = ∏ k : Fin (2 * ℓ), g k (v k) := by
      intro v
      have hsplit : (∏ k : Fin (2 * ℓ), g k (v k)) =
          (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * ℓ) => k.1 < m), g k (v k)) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), g k (v k)) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin (2 * ℓ) => k.1 < m) _).symm
      rw [hsplit]
      have htail : (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), g k (v k)) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hnk : ¬ k.1 < m := (Finset.mem_filter.mp hk).2
        simp [g, hnk]
      rw [htail, mul_one]
      symm
      refine Finset.prod_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      · intro k hk; simp [g, (Finset.mem_filter.mp hk).2]
    simp_rw [hFg]
    rw [← Fintype.prod_sum]
    have hsplit2 : (∏ k : Fin (2 * ℓ), ∑ ξ : ZMod p, g k ξ) =
        (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * ℓ) => k.1 < m), ∑ ξ : ZMod p, g k ξ) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), ∑ ξ : ZMod p, g k ξ) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin (2 * ℓ) => k.1 < m) _).symm
    rw [hsplit2, mul_comm]
    congr 1
    · have hcard_not : (Finset.univ.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m)).card = 2 * ℓ - m := by
        have hcard_lt : (Finset.univ.filter (fun k : Fin (2 * ℓ) => k.1 < m)).card = m := by
          have hbij : (Finset.univ.filter (fun k : Fin (2 * ℓ) => k.1 < m)).card = (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
            · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
          simpa using hbij
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * ℓ))))
          (p := fun k : Fin (2 * ℓ) => k.1 < m)
        simp only [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
        omega
      calc ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), ∑ ξ : ZMod p, g k ξ
          = ∏ _k ∈ Finset.univ.filter (fun k : Fin (2 * ℓ) => ¬ k.1 < m), (p : ℝ) := by
            apply Finset.prod_congr rfl
            intro k hk
            simp [g, (Finset.mem_filter.mp hk).2, ZMod.card]
        _ = (p : ℝ) ^ (2 * ℓ - m) := by rw [Finset.prod_const, hcard_not]
    · refine Finset.prod_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      · intro k hk; simp [g, (Finset.mem_filter.mp hk).2]
  calc ∑ H ∈ MonicP p ℓ, ∑ G ∈ CoprimeLt p H, ∏ j : Fin m, f j (resDiv (X ^ (j : ℕ) * G) H)
      = ∑ x ∈ S, F (Φ x) := hsum_S
    _ = ∑ v ∈ S.image Φ, F v := (Finset.sum_image (f := F) hΦ_inj).symm
    _ ≤ ∑ v : Fin (2 * ℓ) → ZMod p, F v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hF_nn v)
    _ = (p : ℝ) ^ (2 * ℓ - m) * ∏ j : Fin m, ∑ ξ : ZMod p, f j ξ := hsum_univ

/- ### CRT Bound for partial sums over nonempty `I ⊆ Fin 4` -/

lemma sum_muHat_pow_s_over_subset {M s : ℕ} {γ α : ℝ}
    (hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s ≤ α * (Q : ℝ) ^ (1 - γ))
    (I : Finset (Fin 4)) (hI : I.Nonempty) (w : (i : Fin 4) → ZMod (p4 i)) :
    ∑ u : (i : I) → ZMod (p4 i.1),
      ‖muHat M (psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i))‖ ^ s ≤
      α * ((∏ i ∈ I, p4 i : ℕ) : ℝ) ^ (1 - γ) := by
  let Q : ℕ := ∏ i ∈ I, p4 i
  let R : ℕ := ∏ i ∈ Iᶜ, p4 i
  have hQR : Q * R = 210 := by
    rw [show Q * R = (∏ i ∈ I, p4 i) * (∏ i ∈ Iᶜ, p4 i) from rfl, Finset.prod_mul_prod_compl]
    exact prod_p4
  have hQ_pos : 0 < Q := Finset.prod_pos (fun i _ => p4_pos i)
  have hR_pos : 0 < R := Finset.prod_pos (fun i _ => p4_pos i)
  have hQ_gt1 : 1 < Q := by
    obtain ⟨i₀, hi₀⟩ := hI
    have hdvd : p4 i₀ ∣ Q := Finset.dvd_prod_of_mem p4 hi₀
    have hle : p4 i₀ ≤ Q := Nat.le_of_dvd hQ_pos hdvd
    have h2 : 2 ≤ p4 i₀ := (p4_prime i₀).two_le
    omega
  let l : ℕ := (∑ i ∈ Iᶜ, (R / p4 i) * (w i).val) % R
  have hl : l < R := Nat.mod_lt _ hR_pos
  let K : ((i : I) → ZMod (p4 i.1)) → ℕ := fun u => (∑ i : I, (Q / p4 i.1) * (u i).val) % Q
  have hK_lt : ∀ u, K u < Q := fun u => Nat.mod_lt _ hQ_pos
  have hK_inj : Function.Injective K := by
    intro u₁ u₂ hEq
    have hQ_dvd : (Q : ℤ) ∣ ∑ i : I, ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) := by
      have h1 : (∑ i : I, (Q / p4 i.1) * (u₁ i).val) % Q = (∑ i : I, (Q / p4 i.1) * (u₂ i).val) % Q := hEq
      have h2 : ((∑ i : I, (Q / p4 i.1) * (u₁ i).val : ℕ) : ℤ) % (Q : ℤ) =
          ((∑ i : I, (Q / p4 i.1) * (u₂ i).val : ℕ) : ℤ) % (Q : ℤ) := by exact_mod_cast h1
      have h3 : (Q : ℤ) ∣ ((∑ i : I, (Q / p4 i.1) * (u₁ i).val : ℕ) : ℤ) -
          ((∑ i : I, (Q / p4 i.1) * (u₂ i).val : ℕ) : ℤ) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2)
      convert h3 using 1
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    ext ⟨i₀, hi₀⟩
    have hp_dvd_Q : p4 i₀ ∣ Q := Finset.dvd_prod_of_mem p4 hi₀
    have hp_dvd_sum : (p4 i₀ : ℤ) ∣ ∑ i : I, ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) :=
      dvd_trans (Int.ofNat_dvd.mpr hp_dvd_Q) hQ_dvd
    have hother : ∀ i : I, i ≠ ⟨i₀, hi₀⟩ → (p4 i₀ : ℤ) ∣ ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) := by
      intro i hi
      apply dvd_mul_of_dvd_left
      apply Int.ofNat_dvd.mpr
      have hne : i₀ ≠ i.1 := fun h => hi (Subtype.ext h.symm)
      have hmul_dvd : p4 i₀ * p4 i.1 ∣ Q := by
        have hmem : i₀ ∈ I.erase i.1 := Finset.mem_erase.mpr ⟨hne, hi₀⟩
        have hprod : p4 i.1 * (∏ j ∈ I.erase i.1, p4 j) = Q := Finset.mul_prod_erase I p4 i.2
        rw [← hprod, mul_comm (p4 i₀)]
        exact mul_dvd_mul_left (p4 i.1) (Finset.dvd_prod_of_mem p4 hmem)
      exact (Nat.dvd_div_iff_mul_dvd (Finset.dvd_prod_of_mem p4 i.2)).mpr (by rwa [mul_comm])
    have hsum_er : (p4 i₀ : ℤ) ∣ ∑ i ∈ Finset.univ.erase (⟨i₀, hi₀⟩ : I),
        ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ)) :=
      Finset.dvd_sum (fun i hi => hother i (Finset.mem_erase.mp hi).1)
    have hterm : (p4 i₀ : ℤ) ∣ ((Q / p4 i₀ : ℕ) : ℤ) * (((u₁ ⟨i₀, hi₀⟩).val : ℤ) - ((u₂ ⟨i₀, hi₀⟩).val : ℤ)) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : I => ((Q / p4 i.1 : ℕ) : ℤ) * (((u₁ i).val : ℤ) - ((u₂ i).val : ℤ))) (Finset.mem_univ (⟨i₀, hi₀⟩ : I))
      have := dvd_sub hp_dvd_sum hsum_er
      rwa [← hsplit, add_sub_cancel_right] at this
    have hcop : Nat.Coprime (p4 i₀) (Q / p4 i₀) := by
      have hprod : Q / p4 i₀ = ∏ j ∈ I.erase i₀, p4 j := by
        have h1 := Finset.mul_prod_erase I p4 hi₀
        exact Nat.div_eq_of_eq_mul_left (p4_pos i₀) (by rw [mul_comm]; exact h1.symm)
      rw [hprod]
      exact Nat.Coprime.prod_right (fun j hj => p4_coprime (Finset.mem_erase.mp hj).1.symm)
    have hcopZ : IsCoprime (p4 i₀ : ℤ) ((Q / p4 i₀ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd_diff : (p4 i₀ : ℤ) ∣ ((u₁ ⟨i₀, hi₀⟩).val : ℤ) - ((u₂ ⟨i₀, hi₀⟩).val : ℤ) :=
      hcopZ.dvd_of_dvd_mul_left hterm
    have hlt1 : (u₁ ⟨i₀, hi₀⟩).val < p4 i₀ := ZMod.val_lt _
    have hlt2 : (u₂ ⟨i₀, hi₀⟩).val < p4 i₀ := ZMod.val_lt _
    obtain ⟨q, hq⟩ := hdvd_diff
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    have hval_eq : (u₁ ⟨i₀, hi₀⟩).val = (u₂ ⟨i₀, hi₀⟩).val := by omega
    exact (ZMod.val_injective (p4 i₀) hval_eq)
  have hphase : ∀ u : (i : I) → ZMod (p4 i.1),
      muHat M (psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i)) =
        muHat M ((K u : ℝ) / Q + (l : ℝ) / R) := by
    intro u
    have hsplit_psi : psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i) =
        (∑ i : I, ((u i).val : ℝ) / (p4 i.1 : ℝ)) + (∑ i ∈ Iᶜ, ((w i).val : ℝ) / (p4 i : ℝ)) := by
      unfold psi4
      rw [← Finset.sum_add_sum_compl I]
      congr 1
      · rw [← Finset.sum_coe_sort I]
        apply Finset.sum_congr rfl
        intro i _; simp [i.2]
      · apply Finset.sum_congr rfl
        intro i hi
        have hni : i ∉ I := Finset.mem_compl.mp hi
        simp [hni]
    have hQ_part : (∑ i : I, ((u i).val : ℝ) / (p4 i.1 : ℝ)) =
        (K u : ℝ) / Q + (((∑ i : I, (Q / p4 i.1) * (u i).val) / Q : ℕ) : ℝ) := by
      have h1 : ∀ i : I, ((u i).val : ℝ) / (p4 i.1 : ℝ) = ((Q / p4 i.1 : ℕ) : ℝ) * ((u i).val : ℝ) / (Q : ℝ) := by
        intro i
        have hmul : (Q / p4 i.1) * p4 i.1 = Q := Nat.div_mul_cancel (Finset.dvd_prod_of_mem p4 i.2)
        have hmulR : ((Q / p4 i.1 : ℕ) : ℝ) * (p4 i.1 : ℝ) = (Q : ℝ) := by exact_mod_cast hmul
        have hqne : ((Q / p4 i.1 : ℕ) : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmulR; exact (Nat.cast_ne_zero.mpr hQ_pos.ne') hmulR.symm
        rw [← hmulR, mul_div_mul_left _ _ hqne]
      simp_rw [h1]
      rw [← Finset.sum_div]
      set S_u := ∑ i : I, (Q / p4 i.1) * (u i).val
      have hmod : S_u = K u + Q * (S_u / Q) := (Nat.mod_add_div S_u Q).symm
      have hmodR : (S_u : ℝ) = (K u : ℝ) + (Q : ℝ) * ((S_u / Q : ℕ) : ℝ) := by exact_mod_cast hmod
      have hS_cast : (∑ i : I, ((Q / p4 i.1 : ℕ) : ℝ) * ((u i).val : ℝ)) = (S_u : ℝ) := by
        simp [S_u]
      have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
      rw [hS_cast, hmodR]; field_simp
    have hR_part : (∑ i ∈ Iᶜ, ((w i).val : ℝ) / (p4 i : ℝ)) =
        (l : ℝ) / R + (((∑ i ∈ Iᶜ, (R / p4 i) * (w i).val) / R : ℕ) : ℝ) := by
      have h1 : ∀ i ∈ Iᶜ, ((w i).val : ℝ) / (p4 i : ℝ) = ((R / p4 i : ℕ) : ℝ) * ((w i).val : ℝ) / (R : ℝ) := by
        intro i hi
        have hmul : (R / p4 i) * p4 i = R := Nat.div_mul_cancel (Finset.dvd_prod_of_mem p4 hi)
        have hmulR : ((R / p4 i : ℕ) : ℝ) * (p4 i : ℝ) = (R : ℝ) := by exact_mod_cast hmul
        have hrne : ((R / p4 i : ℕ) : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmulR; exact (Nat.cast_ne_zero.mpr hR_pos.ne') hmulR.symm
        rw [← hmulR, mul_div_mul_left _ _ hrne]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
      set S_w := ∑ i ∈ Iᶜ, (R / p4 i) * (w i).val
      have hmod : S_w = l + R * (S_w / R) := (Nat.mod_add_div S_w R).symm
      have hmodR : (S_w : ℝ) = (l : ℝ) + (R : ℝ) * ((S_w / R : ℕ) : ℝ) := by exact_mod_cast hmod
      have hS_cast : (∑ i ∈ Iᶜ, ((R / p4 i : ℕ) : ℝ) * ((w i).val : ℝ)) = (S_w : ℝ) := by
        simp [S_w]
      have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
      rw [hS_cast, hmodR]; field_simp
    rw [hsplit_psi, hQ_part, hR_part]
    let qint : ℤ := (((∑ i : I, (Q / p4 i.1) * (u i).val) / Q : ℕ) : ℤ) +
      (((∑ i ∈ Iᶜ, (R / p4 i) * (w i).val) / R : ℕ) : ℤ)
    have hshift : (K u : ℝ) / Q + (((∑ i : I, (Q / p4 i.1) * (u i).val) / Q : ℕ) : ℝ) +
        ((l : ℝ) / R + (((∑ i ∈ Iᶜ, (R / p4 i) * (w i).val) / R : ℕ) : ℝ)) =
        ((K u : ℝ) / Q + (l : ℝ) / R) + (qint : ℝ) := by
      simp only [qint, Int.cast_add, Int.cast_natCast]; ring
    rw [hshift, muHat_add_int]
  have hsum_eq : ∑ u : (i : I) → ZMod (p4 i.1),
      ‖muHat M (psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i))‖ ^ s =
      ∑ k ∈ Finset.range Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s := by
    simp_rw [hphase]
    have hcard_u : (Finset.univ : Finset ((i : I) → ZMod (p4 i.1))).card = Q := by
      rw [Finset.card_univ, Fintype.card_pi]
      simp only [ZMod.card, Q]
      exact Finset.prod_coe_sort I p4
    have hbij : Finset.univ.image K = Finset.range Q := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩
        exact Finset.mem_range.mpr (hK_lt u)
      · rw [Finset.card_image_of_injective _ hK_inj, hcard_u, Finset.card_range]
    rw [← hbij, Finset.sum_image (fun u₁ _ u₂ _ h => hK_inj h)]
  rw [hsum_eq]
  exact hα Q R l hQR hQ_gt1 hl

/- ### Step A of Lemma 6.3: AM-GM + Shift Bijection on `CoprimeLt` -/

lemma coprimeLt_mul_X_pow_bij {p : ℕ} [Fact p.Prime] {H : (ZMod p)[X]}
    (hHm : H.Monic) (hH0 : H.coeff 0 ≠ 0) (k : ℕ) :
    Set.BijOn (fun G => (X ^ k * G) %ₘ H) (CoprimeLt p H) (CoprimeLt p H) := by
  have hXcop : IsCoprime (X ^ k : (ZMod p)[X]) H := (isCoprime_X_of_coeff_zero_ne_zero hH0).pow_left
  have hmaps : Set.MapsTo (fun G => (X ^ k * G) %ₘ H) (CoprimeLt p H) (CoprimeLt p H) := by
    intro G hG
    rw [Finset.mem_coe, CoprimeLt, Finset.mem_filter] at hG ⊢
    refine ⟨modByMonic_mem_PolyLt (X ^ k * G) H hHm, ?_⟩
    have hcop_mul : IsCoprime (X ^ k * G) H := hXcop.mul_left hG.2
    have hdiv : (X ^ k * G) %ₘ H + H * ((X ^ k * G) /ₘ H) = X ^ k * G := Polynomial.modByMonic_add_div _ _
    rcases hcop_mul with ⟨a, b, hab⟩
    refine ⟨a, b + a * ((X ^ k * G) /ₘ H), ?_⟩
    calc a * ((X ^ k * G) %ₘ H) + (b + a * ((X ^ k * G) /ₘ H)) * H
        = a * ((X ^ k * G) %ₘ H + H * ((X ^ k * G) /ₘ H)) + b * H := by ring
      _ = a * (X ^ k * G) + b * H := by rw [hdiv]
      _ = 1 := hab
  have hinj : Set.InjOn (fun G => (X ^ k * G) %ₘ H) (CoprimeLt p H) := by
    intro G₁ hG₁ G₂ hG₂ hEq
    rw [Finset.mem_coe, CoprimeLt, Finset.mem_filter] at hG₁ hG₂
    have hdiv1 : (X ^ k * G₁) %ₘ H + H * ((X ^ k * G₁) /ₘ H) = X ^ k * G₁ := Polynomial.modByMonic_add_div _ _
    have hdiv2 : (X ^ k * G₂) %ₘ H + H * ((X ^ k * G₂) /ₘ H) = X ^ k * G₂ := Polynomial.modByMonic_add_div _ _
    have hdvd_mul : H ∣ X ^ k * (G₁ - G₂) := by
      refine ⟨(X ^ k * G₁) /ₘ H - (X ^ k * G₂) /ₘ H, ?_⟩
      calc X ^ k * (G₁ - G₂) = X ^ k * G₁ - X ^ k * G₂ := by ring
        _ = ((X ^ k * G₁) %ₘ H + H * ((X ^ k * G₁) /ₘ H)) -
            ((X ^ k * G₂) %ₘ H + H * ((X ^ k * G₂) /ₘ H)) := by rw [hdiv1, hdiv2]
        _ = H * ((X ^ k * G₁) /ₘ H - (X ^ k * G₂) /ₘ H) := by dsimp only at hEq; rw [hEq]; ring
    have hdvd : H ∣ G₁ - G₂ := hXcop.symm.dvd_of_dvd_mul_left hdvd_mul
    have hlt1 := mem_PolyLt_iff.mp hG₁.1
    have hlt2 := mem_PolyLt_iff.mp hG₂.1
    have hdiff0 : G₁ - G₂ = 0 := by
      by_contra hne
      have hle : H.natDegree ≤ (G₁ - G₂).natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
      by_cases hHdeg0 : H.natDegree = 0
      · exact hne (by rw [hlt1.2 hHdeg0, hlt2.2 hHdeg0, sub_self])
      · have h1 : G₁.natDegree < H.natDegree := by
          rcases hlt1.1 with rfl | h; simp; omega; exact h
        have h2 : G₂.natDegree < H.natDegree := by
          rcases hlt2.1 with rfl | h; simp; omega; exact h
        have hlt : (G₁ - G₂).natDegree < H.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_sub_le G₁ G₂) (max_lt h1 h2)
        omega
    exact sub_eq_zero.mp hdiff0
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le (fun G => (X ^ k * G) %ₘ H) hmaps hinj le_rfl⟩

lemma resDiv_X_pow_modByMonic {p : ℕ} [Fact p.Prime] {A H : (ZMod p)[X]} (hH : H.Monic) (j : ℕ) :
    resDiv (X ^ j * (A %ₘ H)) H = resDiv (X ^ j * A) H := by
  have hdiv : A %ₘ H + H * (A /ₘ H) = A := Polynomial.modByMonic_add_div A H
  have heq : X ^ j * A = X ^ j * (A %ₘ H) + H * (X ^ j * (A /ₘ H)) := by
    calc X ^ j * A = X ^ j * (A %ₘ H + H * (A /ₘ H)) := by rw [hdiv]
      _ = X ^ j * (A %ₘ H) + H * (X ^ j * (A /ₘ H)) := by ring
  rw [heq, resDiv_add _ _ _ hH, resDiv_eq_zero_of_dvd hH (dvd_mul_right _ _), add_zero]

private lemma sigma4_le_amgm {M n s : ℕ} (hs : 1 ≤ s) (H G : (i : Fin 4) → (ZMod (p4 i))[X]) :
    let m := (n - 1) / s
    sigma4 M n G H ≤ (1 / (s : ℝ)) * ∑ t : Fin s,
      ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (t.1 * m + j.1 + 1) * G i) (H i)))‖ ^ s := by
  intro m
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℝ := fun r => ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (r + 1) * G i) (H i)))‖
  have ha0 : ∀ r, 0 ≤ a r := fun r => norm_nonneg _
  have ha1 : ∀ r, a r ≤ 1 := fun r => norm_muHat_le_one M _
  have hsm : s * m ≤ n - 1 := by
    rw [mul_comm]; exact Nat.div_mul_le_self (n - 1) s
  have htrunc : sigma4 M n G H ≤ ∏ r ∈ Finset.range (s * m), a r := by
    unfold sigma4
    rw [← Finset.prod_sdiff (Finset.range_mono hsm)]
    have hrest : ∏ r ∈ Finset.range (n - 1) \ Finset.range (s * m), a r ≤ 1 :=
      Finset.prod_le_one (fun r _ => ha0 r) (fun r _ => ha1 r)
    calc (∏ r ∈ Finset.range (n - 1) \ Finset.range (s * m), a r) * (∏ r ∈ Finset.range (s * m), a r)
        ≤ 1 * (∏ r ∈ Finset.range (s * m), a r) :=
          mul_le_mul_of_nonneg_right hrest (Finset.prod_nonneg (fun r _ => ha0 r))
      _ = ∏ r ∈ Finset.range (s * m), a r := one_mul _
  have hfac : ∏ r ∈ Finset.range (s * m), a r = ∏ t : Fin s, ∏ j : Fin m, a (t.1 * m + j.1) := by
    rw [← Fintype.prod_prod_type']
    refine Finset.prod_bij (fun r hr => (⟨r / m, by
      rw [Finset.mem_range] at hr
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hr)⟩, ⟨r % m, Nat.mod_lt r (by
        rw [Finset.mem_range] at hr
        exact Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hr; exact Nat.not_lt_zero r hr))⟩)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h
      have hdiv : r₁ / m = r₂ / m := congr_arg (fun x => x.1.1) h
      have hmod : r₁ % m = r₂ % m := congr_arg (fun x => x.2.1) h
      rw [← Nat.div_add_mod r₁ m, ← Nat.div_add_mod r₂ m, hdiv, hmod]
    · intro ⟨t, j⟩ _
      have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
      refine ⟨t.1 * m + j.1, Finset.mem_range.mpr ?_, ?_⟩
      · have ht := t.2; have hj := j.2
        have : (t.1 + 1) * m ≤ s * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt ht)
        nlinarith
      · ext
        · dsimp only
          rw [mul_comm t.1 m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.2, add_zero]
        · dsimp only
          rw [mul_comm t.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    · intro r _
      dsimp only
      rw [mul_comm (r / m) m, Nat.div_add_mod]
  let y : Fin s → ℝ := fun t => ∏ j : Fin m, a (t.1 * m + j.1)
  have hy0 : ∀ t : Fin s, 0 ≤ y t := fun t => Finset.prod_nonneg (fun j _ => ha0 _)
  have hamgm : ∏ t : Fin s, y t ≤ (1 / (s : ℝ)) * ∑ t : Fin s, (y t) ^ s := by
    have hw_sum : ∑ _t : Fin s, (1 / (s : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hs_pos.ne']
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin s => (1 / (s : ℝ)))
      (fun t => (y t) ^ s) (fun _ _ => by positivity) hw_sum (fun t _ => pow_nonneg (hy0 t) s)
    have hlhs : ∏ t : Fin s, ((y t) ^ s) ^ (1 / (s : ℝ)) = ∏ t : Fin s, y t := by
      apply Finset.prod_congr rfl
      intro t _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hy0 t), mul_one_div_cancel hs_pos.ne', Real.rpow_one]
    rw [hlhs, ← Finset.mul_sum] at hgm
    exact hgm
  refine htrunc.trans (hfac.trans_le (hamgm.trans_eq ?_))
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact (Finset.prod_pow _ _ _).symm

lemma delta4_le_amgm {M n s : ℕ} (hs : 1 ≤ s) (ℓ : Fin 4 → ℕ) :
    let m := (n - 1) / s
    delta4 M n ℓ ≤
      (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
        ∑ H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
          ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)),
            ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (j : ℕ) * G i) (H i)))‖ ^ s := by
  intro m
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold delta4
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro H hH
  have hH' := Fintype.mem_piFinset.mp hH
  have hHm : ∀ i, (H i).Monic := fun i => (mem_MonicP_iff.mp (Finset.mem_filter.mp (hH' i)).1).1
  have hH0 : ∀ i, (H i).coeff 0 ≠ 0 := fun i => (Finset.mem_filter.mp (hH' i)).2
  let Gset := Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i))
  let term : ((i : Fin 4) → (ZMod (p4 i))[X]) → Fin s → ℝ := fun G t =>
    ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (t.1 * m + j.1 + 1) * G i) (H i)))‖ ^ s
  let term0 : ((i : Fin 4) → (ZMod (p4 i))[X]) → ℝ := fun G =>
    ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (j : ℕ) * G i) (H i)))‖ ^ s
  have hshift_eq : ∀ t : Fin s, ∑ G ∈ Gset, term G t = ∑ G ∈ Gset, term0 G := by
    intro t
    have hbij := fun i => coprimeLt_mul_X_pow_bij (hHm i) (hH0 i) (t.1 * m + 1)
    refine Finset.sum_bij (fun G _ i => (X ^ (t.1 * m + 1) * G i) %ₘ (H i)) ?_ ?_ ?_ ?_
    · intro G hG
      rw [Fintype.mem_piFinset] at hG ⊢
      intro i
      exact (hbij i).mapsTo (hG i)
    · intro G₁ hG₁ G₂ hG₂ hEq
      rw [Fintype.mem_piFinset] at hG₁ hG₂
      exact funext (fun i => (hbij i).injOn (hG₁ i) (hG₂ i) (congr_fun hEq i))
    · intro G' hG'
      rw [Fintype.mem_piFinset] at hG'
      have hex : ∀ i, ∃ Gi ∈ CoprimeLt (p4 i) (H i), (X ^ (t.1 * m + 1) * Gi) %ₘ (H i) = G' i :=
        fun i => (hbij i).surjOn (hG' i)
      choose G hGmem hGeq using hex
      exact ⟨G, Fintype.mem_piFinset.mpr hGmem, funext hGeq⟩
    · intro G _
      apply Finset.prod_congr rfl
      intro j _
      have hres : (fun i : Fin 4 => resDiv ((X : (ZMod (p4 i))[X]) ^ (t.1 * m + j.1 + 1) * G i) (H i)) =
          fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (j : ℕ) * ((X ^ (t.1 * m + 1) * G i) %ₘ (H i))) (H i) := by
        ext i
        rw [resDiv_X_pow_modByMonic (hHm i) j.1, ← mul_assoc, ← pow_add]
        have hexp : t.1 * m + j.1 + 1 = j.1 + (t.1 * m + 1) := by omega
        rw [hexp]
      rw [hres]
  calc ∑ G ∈ Gset, sigma4 M n G H
      ≤ ∑ G ∈ Gset, ((1 / (s : ℝ)) * ∑ t : Fin s, term G t) :=
        Finset.sum_le_sum (fun G _ => sigma4_le_amgm hs H G)
    _ = (1 / (s : ℝ)) * ∑ G ∈ Gset, ∑ t : Fin s, term G t := (Finset.mul_sum Gset _ _).symm
    _ = (1 / (s : ℝ)) * ∑ t : Fin s, ∑ G ∈ Gset, term G t := congrArg ((1 / (s : ℝ)) * ·) (Finset.sum_comm (f := term))
    _ = (1 / (s : ℝ)) * ∑ _t : Fin s, ∑ G ∈ Gset, term0 G :=
        congrArg ((1 / (s : ℝ)) * ·) (Finset.sum_congr rfl (fun t _ => hshift_eq t))
    _ = ∑ G ∈ Gset, term0 G := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hs_pos.ne', one_mul]

/- ### Step B of Lemma 6.3: Single Iterative Large Sieve Step & 4-Prime Assembly -/

/-- Helper: partial sum of `‖muHat M (psi4 _)‖^s` over coordinates in `I`, holding `w` fixed outside `I`. -/
noncomputable def partialMuSum (M s : ℕ) (I : Finset (Fin 4)) (w : (i : Fin 4) → ZMod (p4 i)) : ℝ :=
  ∑ u : (i : I) → ZMod (p4 i.1), ‖muHat M (psi4 (fun i => if hi : i ∈ I then u ⟨i, hi⟩ else w i))‖ ^ s

lemma partialMuSum_nonneg (M s : ℕ) (I : Finset (Fin 4)) (w : (i : Fin 4) → ZMod (p4 i)) :
    0 ≤ partialMuSum M s I w :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) s)

lemma partialMuSum_empty (M s : ℕ) (w : (i : Fin 4) → ZMod (p4 i)) :
    partialMuSum M s ∅ w = ‖muHat M (psi4 w)‖ ^ s := by
  unfold partialMuSum
  rw [Finset.sum_eq_single (fun i : (∅ : Finset (Fin 4)) => absurd i.2 (Finset.notMem_empty i.1))]
  · congr 3
  · intro u _ hu; exfalso; apply hu; ext ⟨i, hi⟩; exact absurd hi (Finset.notMem_empty i)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma partialMuSum_insert {M s : ℕ} {I : Finset (Fin 4)} {i₀ : Fin 4} (hi₀ : i₀ ∉ I)
    (w : (i : Fin 4) → ZMod (p4 i)) :
    ∑ ξ : ZMod (p4 i₀), partialMuSum M s I (Function.update w i₀ ξ) =
      partialMuSum M s (insert i₀ I) w := by
  unfold partialMuSum
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun (p : ZMod (p4 i₀) × ((i : I) → ZMod (p4 i.1))) _ (k : ↥(insert i₀ I)) =>
      if h : k.1 = i₀ then h.symm ▸ p.1 else p.2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨ξ₁, u₁⟩ _ ⟨ξ₂, u₂⟩ _ hEq
    have hξ : ξ₁ = ξ₂ := by
      have h := congr_fun hEq ⟨i₀, Finset.mem_insert_self i₀ I⟩
      simpa using h
    have hu : u₁ = u₂ := by
      ext ⟨i, hi⟩
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      have h := congr_fun hEq ⟨i, Finset.mem_insert_of_mem hi⟩
      simpa [hne] using h
    exact Prod.ext hξ hu
  · intro u _
    refine ⟨(u ⟨i₀, Finset.mem_insert_self i₀ I⟩, fun k => u ⟨k.1, Finset.mem_insert_of_mem k.2⟩),
      Finset.mem_univ _, ?_⟩
    ext ⟨k, hk⟩
    by_cases h : k = i₀
    · subst h; simp
    · simp [h]
  · rintro ⟨ξ, u⟩ _
    have harg : (fun i : Fin 4 => if hi : i ∈ I then u ⟨i, hi⟩ else Function.update w i₀ ξ i) =
        fun i : Fin 4 => if hi : i ∈ insert i₀ I then
          (if h : i = i₀ then h.symm ▸ ξ else u ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩)
        else w i := by
      ext i
      by_cases hi : i ∈ I
      · have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
        simp [hi, Finset.mem_insert_of_mem hi, hne]
      · by_cases h : i = i₀
        · subst h; simp [hi]
        · simp [hi, h, Function.update]
    simp only [harg]

/-- One step of the iterative Large Sieve: sum over `(H_{i₀}, G_{i₀})` for `i₀ ∉ I` on `Fin m_cur`,
    then bound the `j ∈ [m_next, m_cur)` tail by the CRT bound on `insert i₀ I`. -/
lemma large_sieve_iter_step {M s : ℕ} {γ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s ≤ α * (Q : ℝ) ^ (1 - γ))
    {I : Finset (Fin 4)} {i₀ : Fin 4} (hi₀ : i₀ ∉ I)
    {ℓ₀ m_cur m_next : ℕ} (hm_le : m_cur ≤ 2 * ℓ₀) (hmn : m_next ≤ m_cur)
    (w : Fin m_cur → (i : Fin 4) → ZMod (p4 i)) :
    ∑ H₀ ∈ MonicP0 (p4 i₀) ℓ₀, ∑ G₀ ∈ CoprimeLt (p4 i₀) H₀,
      ∏ j : Fin m_cur, partialMuSum M s I (Function.update (w j) i₀ (resDiv (X ^ (j : ℕ) * G₀) H₀)) ≤
      (p4 i₀ : ℝ) ^ (2 * ℓ₀ - m_cur) *
        (α * ((∏ i ∈ insert i₀ I, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (m_cur - m_next) *
        ∏ j : Fin m_next, partialMuSum M s (insert i₀ I) (w ⟨j.1, by omega⟩) := by
  let I' := insert i₀ I
  have hI'_ne : I'.Nonempty := ⟨i₀, Finset.mem_insert_self i₀ I⟩
  have hsub : MonicP0 (p4 i₀) ℓ₀ ⊆ MonicP (p4 i₀) ℓ₀ := Finset.filter_subset _ _
  have hstep1 :
      ∑ H₀ ∈ MonicP0 (p4 i₀) ℓ₀, ∑ G₀ ∈ CoprimeLt (p4 i₀) H₀,
        ∏ j : Fin m_cur, partialMuSum M s I (Function.update (w j) i₀ (resDiv (X ^ (j : ℕ) * G₀) H₀)) ≤
      (p4 i₀ : ℝ) ^ (2 * ℓ₀ - m_cur) *
        ∏ j : Fin m_cur, partialMuSum M s I' (w j) := by
    calc ∑ H₀ ∈ MonicP0 (p4 i₀) ℓ₀, ∑ G₀ ∈ CoprimeLt (p4 i₀) H₀,
            ∏ j : Fin m_cur, partialMuSum M s I (Function.update (w j) i₀ (resDiv (X ^ (j : ℕ) * G₀) H₀))
        ≤ ∑ H₀ ∈ MonicP (p4 i₀) ℓ₀, ∑ G₀ ∈ CoprimeLt (p4 i₀) H₀,
            ∏ j : Fin m_cur, partialMuSum M s I (Function.update (w j) i₀ (resDiv (X ^ (j : ℕ) * G₀) H₀)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => partialMuSum_nonneg M s I _)))
      _ ≤ (p4 i₀ : ℝ) ^ (2 * ℓ₀ - m_cur) *
            ∏ j : Fin m_cur, ∑ ξ : ZMod (p4 i₀), partialMuSum M s I (Function.update (w j) i₀ ξ) :=
          large_sieve_single_prime hm_le (fun j ξ => partialMuSum M s I (Function.update (w j) i₀ ξ))
            (fun j ξ => partialMuSum_nonneg M s I _)
      _ = (p4 i₀ : ℝ) ^ (2 * ℓ₀ - m_cur) * ∏ j : Fin m_cur, partialMuSum M s I' (w j) := by
          congr 1; exact Finset.prod_congr rfl (fun j _ => partialMuSum_insert hi₀ (w j))
  refine hstep1.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- Split ∏ j : Fin m_cur into j < m_next and m_next ≤ j < m_cur
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m_cur => j.1 < m_next)]
  rw [mul_comm]
  apply mul_le_mul
  · -- Tail: m_next ≤ j < m_cur
    have hcard_tail : (Finset.univ.filter (fun j : Fin m_cur => ¬ j.1 < m_next)).card = m_cur - m_next := by
      have hcard_lt : (Finset.univ.filter (fun j : Fin m_cur => j.1 < m_next)).card = m_next := by
        have hbij : (Finset.univ.filter (fun j : Fin m_cur => j.1 < m_next)).card = (Finset.univ : Finset (Fin m_next)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
          · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
        simpa using hbij
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m_cur)))
        (p := fun j : Fin m_cur => j.1 < m_next)
      simp only [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
      omega
    calc ∏ j ∈ Finset.univ.filter (fun j : Fin m_cur => ¬ j.1 < m_next), partialMuSum M s I' (w j)
        ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin m_cur => ¬ j.1 < m_next),
            (α * ((∏ i ∈ I', p4 i : ℕ) : ℝ) ^ (1 - γ)) :=
          Finset.prod_le_prod (fun j _ => partialMuSum_nonneg M s I' (w j))
            (fun j _ => sum_muHat_pow_s_over_subset hα I' hI'_ne (w j))
      _ = (α * ((∏ i ∈ I', p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (m_cur - m_next) := by
          rw [Finset.prod_const, hcard_tail]
  · -- Head: j < m_next
    apply le_of_eq
    refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
    · intro j _; rfl
  · exact Finset.prod_nonneg (fun j _ => partialMuSum_nonneg M s I' _)
  · exact pow_nonneg (mul_nonneg hα0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _

private lemma delta4_large_sieve_combine {L m : ℕ} {γ α : ℝ}
    (hγ : (1 : ℝ) / 2 ≤ γ) (hα0 : 0 ≤ α)
    (ℓ : Fin 4 → ℕ) (hL_ge : ∀ i, ℓ i ≤ L)
    (σ : Equiv.Perm (Fin 4)) (hℓ3_eq : ℓ (σ 3) = L)
    (M0 M1 M2 M3 : ℕ)
    (hM0 : M0 = min (2 * ℓ (σ 0)) m) (hM1 : M1 = min (2 * ℓ (σ 1)) m)
    (hM2 : M2 = min (2 * ℓ (σ 2)) m) (hM3 : M3 = min (2 * ℓ (σ 3)) m)
    (hM01 : M0 ≤ M1) (hM12 : M1 ≤ M2) (hM23 : M2 ≤ M3)
    (I3 I2 I1 I0 : Finset (Fin 4))
    (hI3 : I3 = {σ 3}) (hI2 : I2 = insert (σ 2) I3) (hI1 : I1 = insert (σ 1) I2)
    (hI0 : I0 = insert (σ 0) I1) (hI0_univ : I0 = Finset.univ)
    (hi2_not : σ 2 ∉ I3) (hi1_not : σ 1 ∉ I2) (hi0_not : σ 0 ∉ I1) :
    (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
      (((p4 (σ 3) : ℝ) ^ (2 * ℓ (σ 3) - M3) * (α * ((∏ i ∈ I3, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M3 - M2)) *
       ((p4 (σ 2) : ℝ) ^ (2 * ℓ (σ 2) - M2) * (α * ((∏ i ∈ I2, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M2 - M1)) *
       ((p4 (σ 1) : ℝ) ^ (2 * ℓ (σ 1) - M1) * (α * ((∏ i ∈ I1, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M1 - M0)) *
       ((p4 (σ 0) : ℝ) ^ (2 * ℓ (σ 0) - M0) * (α * ((∏ i ∈ I0, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ M0)) ≤
      (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) := by
  let E : ℝ := max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))
  have hM3_eq : M3 = min (2 * L) m := by rw [hM3, hℓ3_eq]
  have hprime_exp : ∀ (r : Fin 4) (Mr : ℕ), Mr = min (2 * ℓ (σ r)) m →
      ((p4 (σ r) : ℝ) ^ (2 * ℓ (σ r) - Mr) * ((p4 (σ r) : ℝ) ^ (1 - γ)) ^ Mr) / ((p4 (σ r) : ℝ) ^ (ℓ (σ r))) ≤
        (p4 (σ r) : ℝ) ^ E := by
    intro r Mr hMr
    have hp_pos : (0 : ℝ) < (p4 (σ r) : ℝ) := Nat.cast_pos.mpr (p4_pos (σ r))
    have hp_ge1 : (1 : ℝ) ≤ (p4 (σ r) : ℝ) := by exact_mod_cast (p4_prime (σ r)).one_le
    have hMr_le : Mr ≤ 2 * ℓ (σ r) := by rw [hMr]; exact min_le_left _ _
    have hlhs : ((p4 (σ r) : ℝ) ^ (2 * ℓ (σ r) - Mr) * ((p4 (σ r) : ℝ) ^ (1 - γ)) ^ Mr) / ((p4 (σ r) : ℝ) ^ (ℓ (σ r))) =
        (p4 (σ r) : ℝ) ^ ((ℓ (σ r) : ℝ) - γ * (Mr : ℝ)) := by
      rw [← Real.rpow_natCast _ (2 * ℓ (σ r) - Mr), ← Real.rpow_natCast _ (ℓ (σ r)),
        ← Real.rpow_natCast _ Mr, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos,
        ← Real.rpow_sub hp_pos]
      congr 1
      have hsub : ((2 * ℓ (σ r) - Mr : ℕ) : ℝ) = 2 * (ℓ (σ r) : ℝ) - (Mr : ℝ) := by
        rw [Nat.cast_sub hMr_le, Nat.cast_mul, Nat.cast_ofNat]
      rw [hsub]; ring
    rw [hlhs]
    apply Real.rpow_le_rpow_of_exponent_le hp_ge1
    have hL_r : (ℓ (σ r) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge (σ r)
    by_cases hcase : 2 * ℓ (σ r) ≤ m
    · have hMr_eq : Mr = 2 * ℓ (σ r) := by rw [hMr, min_eq_left hcase]
      rw [hMr_eq, Nat.cast_mul, Nat.cast_ofNat]
      have : (ℓ (σ r) : ℝ) - γ * (2 * (ℓ (σ r) : ℝ)) ≤ 0 := by nlinarith
      exact le_trans this (le_max_left _ _)
    · have hMr_eq : Mr = m := by rw [hMr, min_eq_right (by omega)]
      rw [hMr_eq]
      exact le_trans (by linarith) (le_max_right _ _)
  have hprod_I3 : ((∏ i ∈ I3, p4 i : ℕ) : ℝ) = (p4 (σ 3) : ℝ) := by simp [hI3]
  have hprod_I2 : ((∏ i ∈ I2, p4 i : ℕ) : ℝ) = (p4 (σ 2) : ℝ) * (p4 (σ 3) : ℝ) := by
    rw [hI2, Finset.prod_insert hi2_not]; simp [hI3]
  have hprod_I1 : ((∏ i ∈ I1, p4 i : ℕ) : ℝ) = (p4 (σ 1) : ℝ) * (p4 (σ 2) : ℝ) * (p4 (σ 3) : ℝ) := by
    rw [hI1, Finset.prod_insert hi1_not, hI2, Finset.prod_insert hi2_not]; simp [hI3, mul_assoc]
  have hprod_I0 : ((∏ i ∈ I0, p4 i : ℕ) : ℝ) = (p4 (σ 0) : ℝ) * (p4 (σ 1) : ℝ) * (p4 (σ 2) : ℝ) * (p4 (σ 3) : ℝ) := by
    rw [hI0, Finset.prod_insert hi0_not, hI1, Finset.prod_insert hi1_not, hI2, Finset.prod_insert hi2_not]; simp [hI3, mul_assoc]
  have hprod_ℓ : (∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) =
      (p4 (σ 0) : ℝ) ^ (ℓ (σ 0)) * (p4 (σ 1) : ℝ) ^ (ℓ (σ 1)) * (p4 (σ 2) : ℝ) ^ (ℓ (σ 2)) * (p4 (σ 3) : ℝ) ^ (ℓ (σ 3)) := by
    rw [← hI0_univ, hI0, Finset.prod_insert hi0_not, hI1, Finset.prod_insert hi1_not, hI2, Finset.prod_insert hi2_not,
      hI3, Finset.prod_singleton]
    ring
  have hα_pow : α ^ (M3 - M2) * α ^ (M2 - M1) * α ^ (M1 - M0) * α ^ M0 = α ^ (min (2 * L) m) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← hM3_eq]
    congr 1; omega
  have hpow_p3 : ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ (M3 - M2) * ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ (M2 - M1) *
      ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ (M1 - M0) * ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ M0 = ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ M3 := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hpow_p2 : ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ (M2 - M1) * ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ (M1 - M0) *
      ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ M0 = ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ M2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow_p1 : ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ (M1 - M0) * ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ M0 = ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ M1 := by
    rw [← pow_add]; congr 1; omega
  have hrew : (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
      (((p4 (σ 3) : ℝ) ^ (2 * ℓ (σ 3) - M3) * (α * ((∏ i ∈ I3, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M3 - M2)) *
       ((p4 (σ 2) : ℝ) ^ (2 * ℓ (σ 2) - M2) * (α * ((∏ i ∈ I2, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M2 - M1)) *
       ((p4 (σ 1) : ℝ) ^ (2 * ℓ (σ 1) - M1) * (α * ((∏ i ∈ I1, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M1 - M0)) *
       ((p4 (σ 0) : ℝ) ^ (2 * ℓ (σ 0) - M0) * (α * ((∏ i ∈ I0, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ M0)) =
      (((p4 (σ 0) : ℝ) ^ (2 * ℓ (σ 0) - M0) * ((p4 (σ 0) : ℝ) ^ (1 - γ)) ^ M0) / ((p4 (σ 0) : ℝ) ^ (ℓ (σ 0)))) *
      (((p4 (σ 1) : ℝ) ^ (2 * ℓ (σ 1) - M1) * ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ M1) / ((p4 (σ 1) : ℝ) ^ (ℓ (σ 1)))) *
      (((p4 (σ 2) : ℝ) ^ (2 * ℓ (σ 2) - M2) * ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ M2) / ((p4 (σ 2) : ℝ) ^ (ℓ (σ 2)))) *
      (((p4 (σ 3) : ℝ) ^ (2 * ℓ (σ 3) - M3) * ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ M3) / ((p4 (σ 3) : ℝ) ^ (ℓ (σ 3)))) *
      α ^ (min (2 * L) m) := by
    simp only [hprod_I3, hprod_I2, hprod_I1, hprod_I0, hprod_ℓ]
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.mul_rpow (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
      Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    simp only [mul_pow]
    rw [← hα_pow, ← hpow_p3, ← hpow_p2, ← hpow_p1]
    ring
  rw [hrew]
  have h210E : (p4 (σ 0) : ℝ) ^ E * (p4 (σ 1) : ℝ) ^ E * (p4 (σ 2) : ℝ) ^ E * (p4 (σ 3) : ℝ) ^ E = (210 : ℝ) ^ E := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ← Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
      ← Real.mul_rpow (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)]
    congr 1
    have : (p4 (σ 0) : ℝ) * (p4 (σ 1) : ℝ) * (p4 (σ 2) : ℝ) * (p4 (σ 3) : ℝ) = ((∏ i ∈ I0, p4 i : ℕ) : ℝ) := hprod_I0.symm
    rw [this, hI0_univ, prod_p4]; norm_num
  rw [← h210E]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hα0 _)
  have hp0 := hprime_exp 0 M0 hM0
  have hp1 := hprime_exp 1 M1 hM1
  have hp2 := hprime_exp 2 M2 hM2
  have hp3 := hprime_exp 3 M3 hM3
  have hnn0 : 0 ≤ ((p4 (σ 0) : ℝ) ^ (2 * ℓ (σ 0) - M0) * ((p4 (σ 0) : ℝ) ^ (1 - γ)) ^ M0) / ((p4 (σ 0) : ℝ) ^ (ℓ (σ 0))) := by positivity
  have hnn1 : 0 ≤ ((p4 (σ 1) : ℝ) ^ (2 * ℓ (σ 1) - M1) * ((p4 (σ 1) : ℝ) ^ (1 - γ)) ^ M1) / ((p4 (σ 1) : ℝ) ^ (ℓ (σ 1))) := by positivity
  have hnn2 : 0 ≤ ((p4 (σ 2) : ℝ) ^ (2 * ℓ (σ 2) - M2) * ((p4 (σ 2) : ℝ) ^ (1 - γ)) ^ M2) / ((p4 (σ 2) : ℝ) ^ (ℓ (σ 2))) := by positivity
  have hnn3 : 0 ≤ ((p4 (σ 3) : ℝ) ^ (2 * ℓ (σ 3) - M3) * ((p4 (σ 3) : ℝ) ^ (1 - γ)) ^ M3) / ((p4 (σ 3) : ℝ) ^ (ℓ (σ 3))) := by positivity
  exact mul_le_mul (mul_le_mul (mul_le_mul hp0 hp1 hnn1 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    hp2 hnn2 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    hp3 hnn3 (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Lemma 6.3: Iterative Large Sieve bound on `delta4 M n ℓ`. -/
lemma delta4_le_large_sieve {M n s L : ℕ} {γ α : ℝ}
    (hs : 1 ≤ s) (hγ : (1 : ℝ) / 2 ≤ γ) (hα0 : 0 ≤ α)
    (hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s ≤ α * (Q : ℝ) ^ (1 - γ))
    {ℓ : Fin 4 → ℕ} (hL_ge : ∀ i, ℓ i ≤ L) (hL_eq : ∃ i, ℓ i = L) :
    let m := (n - 1) / s
    delta4 M n ℓ ≤ (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) := by
  intro m
  -- Sort Fin 4 by ℓ(σ 0) ≤ ℓ(σ 1) ≤ ℓ(σ 2) ≤ ℓ(σ 3)
  let σ : Equiv.Perm (Fin 4) := Tuple.sort ℓ
  have hmono : Monotone (ℓ ∘ σ) := Tuple.monotone_sort ℓ
  let i0 : Fin 4 := σ 0
  let i1 : Fin 4 := σ 1
  let i2 : Fin 4 := σ 2
  let i3 : Fin 4 := σ 3
  have hℓ01 : ℓ i0 ≤ ℓ i1 := hmono (by decide : (0 : Fin 4) ≤ 1)
  have hℓ12 : ℓ i1 ≤ ℓ i2 := hmono (by decide : (1 : Fin 4) ≤ 2)
  have hℓ23 : ℓ i2 ≤ ℓ i3 := hmono (by decide : (2 : Fin 4) ≤ 3)
  have hℓ3_eq : ℓ i3 = L := by
    obtain ⟨i, hi⟩ := hL_eq
    have hle1 : ℓ i3 ≤ L := hL_ge i3
    have hle2 : L ≤ ℓ i3 := by
      have : σ.symm i ≤ 3 := Fin.le_last _
      have := hmono this
      simpa [i3, Function.comp, hi] using this
    omega
  let M0 : ℕ := min (2 * ℓ i0) m
  let M1 : ℕ := min (2 * ℓ i1) m
  let M2 : ℕ := min (2 * ℓ i2) m
  let M3 : ℕ := min (2 * ℓ i3) m
  have hM01 : M0 ≤ M1 := min_le_min (by omega) le_rfl
  have hM12 : M1 ≤ M2 := min_le_min (by omega) le_rfl
  have hM23 : M2 ≤ M3 := min_le_min (by omega) le_rfl
  have hM3m : M3 ≤ m := min_le_right _ _
  have hM3_eq : M3 = min (2 * L) m := by simp [M3, hℓ3_eq]
  -- Distinctness of i0, i1, i2, i3
  have hne01 : i0 ≠ i1 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne02 : i0 ≠ i2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne03 : i0 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne12 : i1 ≠ i2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne13 : i1 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne23 : i2 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  -- Sets I3 = {i3}, I2 = {i2, i3}, I1 = {i1, i2, i3}, I0 = univ
  let I3 : Finset (Fin 4) := {i3}
  let I2 : Finset (Fin 4) := insert i2 I3
  let I1 : Finset (Fin 4) := insert i1 I2
  let I0 : Finset (Fin 4) := insert i0 I1
  have hi3_not : i3 ∉ (∅ : Finset (Fin 4)) := Finset.notMem_empty i3
  have hi2_not : i2 ∉ I3 := by simp [I3, hne23]
  have hi1_not : i1 ∉ I2 := by simp [I2, I3, hne12, hne13]
  have hi0_not : i0 ∉ I1 := by simp [I1, I2, I3, hne01, hne02, hne03]
  have hI0_univ : I0 = Finset.univ := by
    apply Finset.eq_univ_of_card
    have h1 : I3.card = 1 := Finset.card_singleton i3
    have h2 : I2.card = 2 := by rw [Finset.card_insert_of_notMem hi2_not, h1]
    have h3 : I1.card = 3 := by rw [Finset.card_insert_of_notMem hi1_not, h2]
    rw [Finset.card_insert_of_notMem hi0_not, h3]; rfl
  -- Start from delta4_le_amgm and truncate Fin m to Fin M3
  refine (delta4_le_amgm hs ℓ).trans ?_
  -- Re-index the 4-fold sum over (H, G) as nested sums over (i0, i1, i2, i3)
  let F : ((i : Fin 4) → (ZMod (p4 i))[X]) → ((i : Fin 4) → (ZMod (p4 i))[X]) → ℝ :=
    fun H G => ∏ j : Fin M3, ‖muHat M (psi4 (fun i => resDiv (X ^ (j : ℕ) * G i) (H i)))‖ ^ s
  have htrunc :
      ∑ H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
        ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)),
          ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv (X ^ (j : ℕ) * G i) (H i)))‖ ^ s ≤
      ∑ H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
        ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), F H G := by
    apply Finset.sum_le_sum; intro H _
    apply Finset.sum_le_sum; intro G _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => j.1 < M3)]
    have htail : ∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.1 < M3),
        ‖muHat M (psi4 (fun i => resDiv (X ^ (j : ℕ) * G i) (H i)))‖ ^ s ≤ 1 :=
      Finset.prod_le_one (fun _ _ => pow_nonneg (norm_nonneg _) s)
        (fun _ _ => pow_le_one₀ (norm_nonneg _) (norm_muHat_le_one M _))
    have hhead : ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < M3),
        ‖muHat M (psi4 (fun i => resDiv (X ^ (j : ℕ) * G i) (H i)))‖ ^ s = F H G := by
      refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      · intro j _; rfl
    calc (∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < M3), _) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.1 < M3), _)
        ≤ F H G * 1 := by
          rw [hhead]
          exact mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) s))
      _ = F H G := mul_one _
  -- Rewrite the 4-fold piFinset sum as 4 nested sums in order i0, i1, i2, i3
  let mk4 {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3) : (i : Fin 4) → α i :=
    fun i =>
      if h0 : i = i0 then h0.symm ▸ x0
      else if h1 : i = i1 then h1.symm ▸ x1
      else if h2 : i = i2 then h2.symm ▸ x2
      else (show i3 = i by
        have hmem : i ∈ I0 := by rw [hI0_univ]; exact Finset.mem_univ i
        simp only [I0, I1, I2, I3, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · contradiction
        · contradiction
        · contradiction
        · rfl) ▸ x3
  have hmk4_0 : ∀ {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3),
      mk4 x0 x1 x2 x3 i0 = x0 := fun _ _ _ _ => by simp [mk4]
  have hmk4_1 : ∀ {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3),
      mk4 x0 x1 x2 x3 i1 = x1 := fun _ _ _ _ => by simp [mk4, hne01.symm]
  have hmk4_2 : ∀ {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3),
      mk4 x0 x1 x2 x3 i2 = x2 := fun _ _ _ _ => by simp [mk4, hne02.symm, hne12.symm]
  have hmk4_3 : ∀ {α : Fin 4 → Type} (x0 : α i0) (x1 : α i1) (x2 : α i2) (x3 : α i3),
      mk4 x0 x1 x2 x3 i3 = x3 := fun _ _ _ _ => by simp [mk4, hne03.symm, hne13.symm, hne23.symm]
  have hpi4_sum : ∀ {α : Fin 4 → Type} (S : ∀ i, Finset (α i)) (g : ((i : Fin 4) → α i) → ℝ),
      ∑ x ∈ Fintype.piFinset S, g x =
        ∑ x0 ∈ S i0, ∑ x1 ∈ S i1, ∑ x2 ∈ S i2, ∑ x3 ∈ S i3, g (mk4 x0 x1 x2 x3) := by
    intro α S g
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => (((x i0, x i1), x i2), x i3)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      simp [Finset.mem_product, hx i0, hx i1, hx i2, hx i3]
    · intro x₁ _ x₂ _ hEq
      ext i
      have hmem : i ∈ I0 := by rw [hI0_univ]; exact Finset.mem_univ i
      simp only [I0, I1, I2, I3, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact congr_arg (fun t => t.1.1.1) hEq
      · exact congr_arg (fun t => t.1.1.2) hEq
      · exact congr_arg (fun t => t.1.2) hEq
      · exact congr_arg (fun t => t.2) hEq
    · rintro ⟨⟨⟨x0, x1⟩, x2⟩, x3⟩ hmem
      simp only [Finset.mem_product] at hmem
      refine ⟨mk4 x0 x1 x2 x3, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact Finset.mem_univ i
        simp only [I0, I1, I2, I3, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [hmk4_0]; exact hmem.1.1.1
        · rw [hmk4_1]; exact hmem.1.1.2
        · rw [hmk4_2]; exact hmem.1.2
        · rw [hmk4_3]; exact hmem.2
      · simp [hmk4_0, hmk4_1, hmk4_2, hmk4_3]
    · intro x _
      congr 1
      ext i
      have hi : i ∈ I0 := by rw [hI0_univ]; exact Finset.mem_univ i
      simp only [I0, I1, I2, I3, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hmk4_0 _ _ _ _).symm
      · exact (hmk4_1 _ _ _ _).symm
      · exact (hmk4_2 _ _ _ _).symm
      · exact (hmk4_3 _ _ _ _).symm
  -- Rewrite the double piFinset sum as 4 nested (H_r, G_r) sums
  have hnest :
      ∑ H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
        ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)), F H G =
      ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
      ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
      ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
      ∑ H3 ∈ MonicP0 (p4 i3) (ℓ i3), ∑ G3 ∈ CoprimeLt (p4 i3) H3,
        F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3) := by
    rw [hpi4_sum]
    apply Finset.sum_congr rfl; intro H0 _
    simp_rw [hpi4_sum, hmk4_0, hmk4_1, hmk4_2, hmk4_3]
    -- Currently: ∑ H1, ∑ H2, ∑ H3, ∑ G0, ∑ G1, ∑ G2, ∑ G3
    -- Pull G0 past H3, then H2, then H1
    simp_rw [Finset.sum_comm (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i0) H0)]
    simp_rw [Finset.sum_comm (s := MonicP0 (p4 i2) (ℓ i2)) (t := CoprimeLt (p4 i0) H0)]
    rw [Finset.sum_comm (s := MonicP0 (p4 i1) (ℓ i1)) (t := CoprimeLt (p4 i0) H0)]
    apply Finset.sum_congr rfl; intro G0 _
    apply Finset.sum_congr rfl; intro H1 _
    -- Currently: ∑ H2, ∑ H3, ∑ G1, ∑ G2, ∑ G3; pull G1 past H3, then H2
    simp_rw [Finset.sum_comm (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i1) H1)]
    rw [Finset.sum_comm (s := MonicP0 (p4 i2) (ℓ i2)) (t := CoprimeLt (p4 i1) H1)]
    apply Finset.sum_congr rfl; intro G1 _
    apply Finset.sum_congr rfl; intro H2 _
    -- Currently: ∑ H3, ∑ G2, ∑ G3; pull G2 past H3
    rw [Finset.sum_comm (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i2) H2)]
  -- Now apply large_sieve_iter_step 4 times from inside out!
  let C3 : ℝ := (p4 i3 : ℝ) ^ (2 * ℓ i3 - M3) * (α * ((∏ i ∈ I3, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M3 - M2)
  let C2 : ℝ := (p4 i2 : ℝ) ^ (2 * ℓ i2 - M2) * (α * ((∏ i ∈ I2, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M2 - M1)
  let C1 : ℝ := (p4 i1 : ℝ) ^ (2 * ℓ i1 - M1) * (α * ((∏ i ∈ I1, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ (M1 - M0)
  let C0 : ℝ := (p4 i0 : ℝ) ^ (2 * ℓ i0 - M0) * (α * ((∏ i ∈ I0, p4 i : ℕ) : ℝ) ^ (1 - γ)) ^ M0
  have hC3_nn : 0 ≤ C3 := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hα0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _)
  have hC2_nn : 0 ≤ C2 := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hα0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _)
  have hC1_nn : 0 ≤ C1 := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hα0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _)
  have hC0_nn : 0 ≤ C0 := mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hα0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _)
  have hiter :
      (∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
       ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
       ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
       ∑ H3 ∈ MonicP0 (p4 i3) (ℓ i3), ∑ G3 ∈ CoprimeLt (p4 i3) H3,
         F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3)) ≤ C3 * C2 * C1 * C0 := by
    -- Step 3 (innermost): sum over H3, G3
    have hs3 : ∀ H0 G0 H1 G1 H2 G2,
        ∑ H3 ∈ MonicP0 (p4 i3) (ℓ i3), ∑ G3 ∈ CoprimeLt (p4 i3) H3,
          F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3) ≤
        C3 * ∏ j : Fin M2, partialMuSum M s I3 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0) := by
      intro H0 G0 H1 G1 H2 G2
      let w : Fin M3 → (i : Fin 4) → ZMod (p4 i) := fun j =>
        mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0
      have hEqF : ∀ H3 G3, F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3) =
          ∏ j : Fin M3, partialMuSum M s ∅ (Function.update (w j) i3 (resDiv (X ^ j.1 * G3) H3)) := by
        intro H3 G3
        apply Finset.prod_congr rfl; intro j _
        rw [partialMuSum_empty]
        congr 4; ext i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact Finset.mem_univ i
        simp only [I0, I1, I2, I3, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w, hmk4_0, hne03]
        · simp [w, hmk4_1, hne13]
        · simp [w, hmk4_2, hne23]
        · simp [w, hmk4_3]
      simp_rw [hEqF]
      exact large_sieve_iter_step hα0 hα hi3_not (min_le_left _ _) hM23 w
    -- Step 2: sum over H2, G2
    have hs2 : ∀ H0 G0 H1 G1,
        ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
          ∏ j : Fin M2, partialMuSum M s I3 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0) ≤
        C2 * ∏ j : Fin M1, partialMuSum M s I2 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0) := by
      intro H0 G0 H1 G1
      let w : Fin M2 → (i : Fin 4) → ZMod (p4 i) := fun j =>
        mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0
      have hEq : ∀ H2 G2,
          (∏ j : Fin M2, partialMuSum M s I3 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0)) =
          ∏ j : Fin M2, partialMuSum M s I3 (Function.update (w j) i2 (resDiv (X ^ j.1 * G2) H2)) := by
        intro H2 G2
        apply Finset.prod_congr rfl; intro j _
        congr 1; ext i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact Finset.mem_univ i
        simp only [I0, I1, I2, I3, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w, hmk4_0, hne02]
        · simp [w, hmk4_1, hne12]
        · simp [w, hmk4_2]
        · simp [w, hmk4_3, hne23.symm]
      simp_rw [hEq]
      exact large_sieve_iter_step hα0 hα hi2_not (min_le_left _ _) hM12 w
    -- Step 1: sum over H1, G1
    have hs1 : ∀ H0 G0,
        ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
          ∏ j : Fin M1, partialMuSum M s I2 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0) ≤
        C1 * ∏ j : Fin M0, partialMuSum M s I1 (mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0) := by
      intro H0 G0
      let w : Fin M1 → (i : Fin 4) → ZMod (p4 i) := fun j =>
        mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0
      have hEq : ∀ H1 G1,
          (∏ j : Fin M1, partialMuSum M s I2 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0)) =
          ∏ j : Fin M1, partialMuSum M s I2 (Function.update (w j) i1 (resDiv (X ^ j.1 * G1) H1)) := by
        intro H1 G1
        apply Finset.prod_congr rfl; intro j _
        congr 1; ext i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact Finset.mem_univ i
        simp only [I0, I1, I2, I3, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w, hmk4_0, hne01]
        · simp [w, hmk4_1]
        · simp [w, hmk4_2, hne12.symm]
        · simp [w, hmk4_3, hne13.symm]
      simp_rw [hEq]
      exact large_sieve_iter_step hα0 hα hi1_not (min_le_left _ _) hM01 w
    -- Step 0: sum over H0, G0
    have hs0 :
        ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
          ∏ j : Fin M0, partialMuSum M s I1 (mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0) ≤ C0 := by
      let w : Fin M0 → (i : Fin 4) → ZMod (p4 i) := fun _ => mk4 0 0 0 0
      have hEq : ∀ H0 G0,
          (∏ j : Fin M0, partialMuSum M s I1 (mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0)) =
          ∏ j : Fin M0, partialMuSum M s I1 (Function.update (w j) i0 (resDiv (X ^ j.1 * G0) H0)) := by
        intro H0 G0
        apply Finset.prod_congr rfl; intro j _
        congr 1; ext i
        have hi : i ∈ I0 := by rw [hI0_univ]; exact Finset.mem_univ i
        simp only [I0, I1, I2, I3, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w, hmk4_0]
        · simp [w, hmk4_1, hne01.symm]
        · simp [w, hmk4_2, hne02.symm]
        · simp [w, hmk4_3, hne03.symm]
      simp_rw [hEq]
      have h := large_sieve_iter_step hα0 hα hi0_not (min_le_left _ _) (Nat.zero_le M0) w
      simpa [C0] using h
    -- Chain hs3, hs2, hs1, hs0
    calc ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
         ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
         ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
         ∑ H3 ∈ MonicP0 (p4 i3) (ℓ i3), ∑ G3 ∈ CoprimeLt (p4 i3) H3,
           F (mk4 H0 H1 H2 H3) (mk4 G0 G1 G2 G3)
        ≤ C3 * ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
          ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
          ∑ H2 ∈ MonicP0 (p4 i2) (ℓ i2), ∑ G2 ∈ CoprimeLt (p4 i2) H2,
            ∏ j : Fin M2, partialMuSum M s I3 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) (resDiv (X ^ j.1 * G2) H2) 0) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun H0 _ => Finset.sum_le_sum (fun G0 _ =>
            Finset.sum_le_sum (fun H1 _ => Finset.sum_le_sum (fun G1 _ =>
            Finset.sum_le_sum (fun H2 _ => Finset.sum_le_sum (fun G2 _ => hs3 H0 G0 H1 G1 H2 G2))))))
      _ ≤ C3 * (C2 * ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
          ∑ H1 ∈ MonicP0 (p4 i1) (ℓ i1), ∑ G1 ∈ CoprimeLt (p4 i1) H1,
            ∏ j : Fin M1, partialMuSum M s I2 (mk4 (resDiv (X ^ j.1 * G0) H0) (resDiv (X ^ j.1 * G1) H1) 0 0)) := by
          apply mul_le_mul_of_nonneg_left _ hC3_nn
          simp_rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun H0 _ => Finset.sum_le_sum (fun G0 _ =>
            Finset.sum_le_sum (fun H1 _ => Finset.sum_le_sum (fun G1 _ => hs2 H0 G0 H1 G1))))
      _ ≤ C3 * (C2 * (C1 * ∑ H0 ∈ MonicP0 (p4 i0) (ℓ i0), ∑ G0 ∈ CoprimeLt (p4 i0) H0,
            ∏ j : Fin M0, partialMuSum M s I1 (mk4 (resDiv (X ^ j.1 * G0) H0) 0 0 0))) := by
          apply mul_le_mul_of_nonneg_left _ hC3_nn
          apply mul_le_mul_of_nonneg_left _ hC2_nn
          simp_rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun H0 _ => Finset.sum_le_sum (fun G0 _ => hs1 H0 G0))
      _ ≤ C3 * (C2 * (C1 * C0)) := by
          apply mul_le_mul_of_nonneg_left _ hC3_nn
          apply mul_le_mul_of_nonneg_left _ hC2_nn
          exact mul_le_mul_of_nonneg_left hs0 hC1_nn
      _ = C3 * C2 * C1 * C0 := by ring
  have hfinal : (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * (C3 * C2 * C1 * C0) ≤
      (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) :=
    delta4_large_sieve_combine hγ hα0 ℓ hL_ge σ hℓ3_eq M0 M1 M2 M3 rfl rfl rfl rfl hM01 hM12 hM23
      I3 I2 I1 I0 rfl rfl rfl rfl hI0_univ hi2_not hi1_not hi0_not
  calc (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) *
        ∑ H ∈ Fintype.piFinset (fun i : Fin 4 => MonicP0 (p4 i) (ℓ i)),
          ∑ G ∈ Fintype.piFinset (fun i : Fin 4 => CoprimeLt (p4 i) (H i)),
            ∏ j : Fin m, ‖muHat M (psi4 (fun i => resDiv ((X : (ZMod (p4 i))[X]) ^ (j : ℕ) * G i) (H i)))‖ ^ s
      ≤ (1 / ∏ i : Fin 4, ((p4 i : ℝ) ^ (ℓ i))) * (C3 * C2 * C1 * C0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact htrunc.trans (hnest.trans_le hiter)
    _ ≤ (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) := hfinal

private lemma rpow_ge_of_ge {r K x : ℝ} (hr : 0 < r) (hx : max 1 ((max 1 K) ^ (1 / r)) ≤ x) :
    K ≤ x ^ r := by
  have hK1 : 1 ≤ max 1 K := le_max_left 1 K
  have hK0 : 0 ≤ max 1 K := by linarith
  have hpow_le : (max 1 K) ^ (1 / r) ≤ x := le_trans (le_max_right _ _) hx
  have h1 : max 1 K ≤ x ^ r := by
    calc max 1 K = (max 1 K) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (max 1 K) ^ ((1 / r) * r) := by rw [one_div_mul_cancel hr.ne']
      _ = ((max 1 K) ^ (1 / r)) ^ r := Real.rpow_mul hK0 (1 / r) r
      _ ≤ x ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hK0 _) hpow_le hr.le
  exact le_trans (le_max_right 1 K) h1

private lemma eventually_rpow_log_le_rpow {a b A B C D : ℝ}
    (_ha : 0 < a) (hab : a < b) (hB : 0 < B) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      A * (n : ℝ) ^ a + C * Real.log (n : ℝ) + D ≤ B * (n : ℝ) ^ b := by
  have hb : 0 < b := lt_trans _ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb2 : 0 < b / 2 := by linarith
  let X1 : ℝ := max 1 ((max 1 (3 * |A| / B)) ^ (1 / (b - a)))
  let X2 : ℝ := max 1 ((max 1 (3 * (|C| * (2 / b)) / B)) ^ (1 / (b / 2)))
  let X3 : ℝ := max 1 ((max 1 (3 * D / B)) ^ (1 / b))
  refine ⟨⌈max (max X1 X2) X3⌉₊ + 1, fun n hn => ?_⟩
  have hnx : max (max X1 X2) X3 ≤ (n : ℝ) := by
    have h1 : (⌈max (max X1 X2) X3⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show ⌈max (max X1 X2) X3⌉₊ ≤ n by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hX1 : X1 ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnx
  have hX2 : X2 ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnx
  have hX3 : X3 ≤ (n : ℝ) := le_trans (le_max_right _ _) hnx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hX1
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hterm1 : A * (n : ℝ) ^ a ≤ (B / 3) * (n : ℝ) ^ b := by
    have hr := rpow_ge_of_ge hba hX1
    have hA : |A| ≤ (B / 3) * (n : ℝ) ^ (b - a) := by
      have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ B / 3 by linarith)
      have hsimp : (B / 3) * (3 * |A| / B) = |A| := by field_simp [hB.ne']
      linarith
    calc A * (n : ℝ) ^ a ≤ |A| * (n : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (Real.rpow_nonneg hn0.le _)
      _ ≤ ((B / 3) * (n : ℝ) ^ (b - a)) * (n : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hn0.le _)
      _ = (B / 3) * ((n : ℝ) ^ (b - a) * (n : ℝ) ^ a) := mul_assoc _ _ _
      _ = (B / 3) * (n : ℝ) ^ b := by
          rw [← Real.rpow_add hn0, sub_add_cancel]
  have hterm2 : C * Real.log (n : ℝ) ≤ (B / 3) * (n : ℝ) ^ b := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog_le : Real.log (n : ℝ) ≤ (2 / b) * (n : ℝ) ^ (b / 2) := by
      have h1 : Real.log ((n : ℝ) ^ (b / 2)) ≤ (n : ℝ) ^ (b / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 _)
      rw [Real.log_rpow hn0] at h1
      have h2 : (b / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (b / 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / b by positivity)
      have hsimp : (2 / b) * ((b / 2) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        field_simp [hb.ne']
      linarith
    have hr := rpow_ge_of_ge hb2 hX2
    have hC : |C| * (2 / b) ≤ (B / 3) * (n : ℝ) ^ (b / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ B / 3 by linarith)
      have hsimp : (B / 3) * (3 * (|C| * (2 / b)) / B) = |C| * (2 / b) := by
        field_simp [hB.ne']
      linarith
    calc C * Real.log (n : ℝ) ≤ |C| * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hlog_nn
      _ ≤ |C| * ((2 / b) * (n : ℝ) ^ (b / 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (abs_nonneg C)
      _ = (|C| * (2 / b)) * (n : ℝ) ^ (b / 2) := (mul_assoc _ _ _).symm
      _ ≤ ((B / 3) * (n : ℝ) ^ (b / 2)) * (n : ℝ) ^ (b / 2) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hn0.le _)
      _ = (B / 3) * ((n : ℝ) ^ (b / 2) * (n : ℝ) ^ (b / 2)) := mul_assoc _ _ _
      _ = (B / 3) * (n : ℝ) ^ b := by
          rw [← Real.rpow_add hn0]; congr 2; ring
  have hterm3 : D ≤ (B / 3) * (n : ℝ) ^ b := by
    have hr := rpow_ge_of_ge hb hX3
    have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ B / 3 by linarith)
    have hsimp : (B / 3) * (3 * D / B) = D := by field_simp [hB.ne']
    linarith
  linarith

private lemma nat_div_ge_sub_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h1 : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  have h2 : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]
  linarith

theorem bskk_H2 : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H2 := by
  intro M hM s hs γ hγ hF
  obtain ⟨β₀, _hβ₀0, hβ₀1, hβ₀⟩ := exists_beta_lt_one hM
  let β : ℝ := max (1 / 2) β₀
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hβ_lt1 : β < 1 := max_lt (by norm_num) hβ₀1
  have hβ : ∀ k : ℤ, ¬((210 : ℤ) ∣ k) → ‖muHat M ((k : ℝ) / 210)‖ ≤ β :=
    fun k hk => le_trans (hβ₀ k hk) (le_max_right _ _)
  obtain ⟨hγ1, α, hα_pos, hα_lt1, hα⟩ := gamma_lt_one_and_exists_alpha hF
  let cβ : ℝ := -Real.log β
  let cα : ℝ := -Real.log α
  let C210 : ℝ := Real.log 210
  have hcβ : 0 < cβ := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt1)
  have hcα : 0 < cα := neg_pos.mpr (Real.log_neg hα_pos hα_lt1)
  have hC210 : 0 < C210 := Real.log_pos (by norm_num)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨n₁, hn₁⟩ := eventually_rpow_log_le_rpow
    (a := (1 : ℝ) / 3) (b := (2 : ℝ) / 3) (A := C210) (B := cβ) (C := 40) (D := 2 * cβ)
    (by norm_num) (by norm_num) hcβ
  obtain ⟨n₂, hn₂⟩ := eventually_rpow_log_le_rpow
    (a := (1 : ℝ) / 6) (b := (1 : ℝ) / 3) (A := 0) (B := cα) (C := 40) (D := 0)
    (by norm_num) (by norm_num) hcα
  obtain ⟨n₃, hn₃⟩ := eventually_rpow_log_le_rpow
    (a := (88 : ℝ) / 100) (b := 1) (A := C210) (B := cα / (s : ℝ)) (C := 40)
    (D := 2 * C210 + 2 * cα)
    (by norm_num) (by norm_num) (div_pos hcα hs_pos)
  refine ⟨max 81 (max n₁ (max n₂ n₃)), fun n hn => ?_⟩
  have hn81 : 81 ≤ n := le_trans (le_max_left _ _) hn
  have hnn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnn3 : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  dsimp only
  set m_deg : ℕ := ⌊(γ / (s : ℝ)) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100)⌋₊
  let m_blk : ℕ := (n - 1) / s
  let L₀ : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  -- Step 1: Apply deltaP4_le_sum_delta4
  have hstep1 := deltaP4_le_sum_delta4 hM hn1 m_deg
  -- Step 2: Uniform bound delta4 M n ℓ ≤ (n : ℝ) ^ (-40 : ℝ) for all nonzero ℓ ≤ m_deg
  have hdelta_unif : ∀ ℓ ∈ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).filter
      (fun ℓ => ∃ i, 1 ≤ ℓ i), delta4 M n ℓ ≤ (n : ℝ) ^ (-40 : ℝ) := by
    intro ℓ hℓ
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hℓ
    obtain ⟨hℓ_lt, hℓ_pos⟩ := hℓ
    let L : ℕ := max (ℓ 0) (max (ℓ 1) (max (ℓ 2) (ℓ 3)))
    have hL_ge : ∀ i : Fin 4, ℓ i ≤ L := by
      intro i; fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hL_eq : ∃ i : Fin 4, ℓ i = L := by
      rcases le_total (ℓ 2) (ℓ 3) with h23 | h32
      · have hmax23 : max (ℓ 2) (ℓ 3) = ℓ 3 := max_eq_right h23
        rcases le_total (ℓ 1) (ℓ 3) with h13 | h31
        · have hmax123 : max (ℓ 1) (max (ℓ 2) (ℓ 3)) = ℓ 3 := by rw [hmax23, max_eq_right h13]
          rcases le_total (ℓ 0) (ℓ 3) with h03 | h30
          · exact ⟨3, by simp [L, hmax123, max_eq_right h03]⟩
          · exact ⟨0, by simp [L, hmax123, max_eq_left h30]⟩
        · have hmax123 : max (ℓ 1) (max (ℓ 2) (ℓ 3)) = ℓ 1 := by rw [hmax23, max_eq_left h31]
          rcases le_total (ℓ 0) (ℓ 1) with h01 | h10
          · exact ⟨1, by simp [L, hmax123, max_eq_right h01]⟩
          · exact ⟨0, by simp [L, hmax123, max_eq_left h10]⟩
      · have hmax23 : max (ℓ 2) (ℓ 3) = ℓ 2 := max_eq_left h32
        rcases le_total (ℓ 1) (ℓ 2) with h12 | h21
        · have hmax123 : max (ℓ 1) (max (ℓ 2) (ℓ 3)) = ℓ 2 := by rw [hmax23, max_eq_right h12]
          rcases le_total (ℓ 0) (ℓ 2) with h02 | h20
          · exact ⟨2, by simp [L, hmax123, max_eq_right h02]⟩
          · exact ⟨0, by simp [L, hmax123, max_eq_left h20]⟩
        · have hmax123 : max (ℓ 1) (max (ℓ 2) (ℓ 3)) = ℓ 1 := by rw [hmax23, max_eq_left h21]
          rcases le_total (ℓ 0) (ℓ 1) with h01 | h10
          · exact ⟨1, by simp [L, hmax123, max_eq_right h01]⟩
          · exact ⟨0, by simp [L, hmax123, max_eq_left h10]⟩
    have hL_pos : 1 ≤ L := by
      obtain ⟨i, hi⟩ := hℓ_pos
      exact le_trans hi (hL_ge i)
    have hL_le_mdeg : L ≤ m_deg := by
      obtain ⟨i, hi⟩ := hL_eq
      have := Finset.mem_range.mp (hℓ_lt i)
      omega
    have htarget : (n : ℝ) ^ (-40 : ℝ) = Real.exp (-40 * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    rw [htarget]
    -- Split into the 3 regimes
    by_cases hR1 : L ≤ L₀
    · -- Regime 1: 1 ≤ L ≤ L₀
      have hbd := delta4_le_small_L (n := n) hβ_pos.le hβ hL_ge hL_pos hℓ_pos
      have hpow210 : (210 : ℝ) ^ L = Real.exp ((L : ℝ) * C210) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 210), ← Real.exp_nat_mul]
      have hpowβ : β ^ ((n - 1) / L) = Real.exp (-((((n - 1) / L : ℕ) : ℝ) * cβ)) := by
        rw [← Real.exp_log hβ_pos, ← Real.exp_nat_mul]
        congr 1; simp only [cβ]; ring
      refine hbd.trans ?_
      rw [hpow210, hpowβ, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hL_le_r : (L : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hR1
        exact le_trans h1 (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
      have hdiv_ge : (n : ℝ) ^ ((2 : ℝ) / 3) - 2 ≤ (((n - 1) / L : ℕ) : ℝ) := by
        have h1 : ((n - 1 : ℕ) : ℝ) / (L : ℝ) - 1 ≤ (((n - 1) / L : ℕ) : ℝ) :=
          nat_div_ge_sub_one (n - 1) L (by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
        rw [hcast] at h1
        have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnr13_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
        have h2 : ((n : ℝ) - 1) / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((n : ℝ) - 1) / (L : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hL_pos_r hL_le_r
        have h3 : (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [le_div_iff₀ hnr13_pos]
          have hmul : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            norm_num
          have h1le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.one_le_rpow hn_ge1 (by norm_num)
          nlinarith
        linarith
      have hasymp := hn₁ n hnn1
      have hmul1 : (L : ℝ) * C210 ≤ C210 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [mul_comm C210]; exact mul_le_mul_of_nonneg_right hL_le_r hC210.le
      have hmul2 : cβ * (n : ℝ) ^ ((2 : ℝ) / 3) - 2 * cβ ≤ (((n - 1) / L : ℕ) : ℝ) * cβ := by
        have h := mul_le_mul_of_nonneg_right hdiv_ge hcβ.le
        linarith [show ((n : ℝ) ^ ((2 : ℝ) / 3) - 2) * cβ = cβ * (n : ℝ) ^ ((2 : ℝ) / 3) - 2 * cβ by ring]
      linarith
    · -- L > L₀
      push Not at hR1
      have hL_gt_r : (n : ℝ) ^ ((1 : ℝ) / 3) < (L : ℝ) := by
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) < (L₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (L₀ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hR1
        linarith
      have hls := delta4_le_large_sieve (n := n) hs hγ hα_pos.le hα hL_ge hL_eq
      dsimp only at hls
      by_cases hR2 : (L : ℝ) ≤ γ * (m_blk : ℝ)
      · -- Regime 2: L₀ < L ≤ γ * m_blk
        have hmax0 : max (0 : ℝ) ((L : ℝ) - γ * (m_blk : ℝ)) = 0 := max_eq_left (by linarith)
        have hL_le_mblk : L ≤ m_blk := by
          have : (L : ℝ) ≤ (m_blk : ℝ) := by
            calc (L : ℝ) ≤ γ * (m_blk : ℝ) := hR2
              _ ≤ 1 * (m_blk : ℝ) := mul_le_mul_of_nonneg_right hγ1.le (Nat.cast_nonneg _)
              _ = (m_blk : ℝ) := one_mul _
          exact_mod_cast this
        have hmin_ge : L ≤ min (2 * L) m_blk := le_min (by omega) hL_le_mblk
        have hα_le : α ^ (min (2 * L) m_blk) ≤ α ^ L :=
          pow_le_pow_of_le_one hα_pos.le hα_lt1.le hmin_ge
        refine hls.trans ?_
        rw [hmax0, Real.rpow_zero, one_mul]
        refine hα_le.trans ?_
        have hpowα : α ^ L = Real.exp (-((L : ℝ) * cα)) := by
          rw [← Real.exp_log hα_pos, ← Real.exp_nat_mul]
          congr 1; simp only [cα]; ring
        rw [hpowα]
        apply Real.exp_le_exp.mpr
        have hasymp := hn₂ n hnn2
        have hmul : cα * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (L : ℝ) * cα := by
          rw [mul_comm cα]; exact mul_le_mul_of_nonneg_right hL_gt_r.le hcα.le
        linarith
      · -- Regime 3: γ * m_blk < L ≤ m_deg
        push Not at hR2
        have hmax_pos : max (0 : ℝ) ((L : ℝ) - γ * (m_blk : ℝ)) = (L : ℝ) - γ * (m_blk : ℝ) :=
          max_eq_right (by linarith)
        have hmblk_le_2L : m_blk ≤ 2 * L := by
          have : (m_blk : ℝ) < 2 * (L : ℝ) := by
            have h1 : (1 / 2 : ℝ) * (m_blk : ℝ) ≤ γ * (m_blk : ℝ) :=
              mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
            linarith
          have : (m_blk : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hmin_eq : min (2 * L) m_blk = m_blk := min_eq_right hmblk_le_2L
        refine hls.trans ?_
        rw [hmax_pos, hmin_eq]
        have hpow210 : (210 : ℝ) ^ ((L : ℝ) - γ * (m_blk : ℝ)) =
            Real.exp (((L : ℝ) - γ * (m_blk : ℝ)) * C210) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 210)]
          congr 1; simp only [C210]; ring
        have hpowα : α ^ m_blk = Real.exp (-((m_blk : ℝ) * cα)) := by
          rw [← Real.exp_log hα_pos, ← Real.exp_nat_mul]
          congr 1; simp only [cα]; ring
        rw [hpow210, hpowα, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmblk_ge : (n : ℝ) / (s : ℝ) - 2 ≤ (m_blk : ℝ) := by
          have h1 : ((n - 1 : ℕ) : ℝ) / (s : ℝ) - 1 ≤ (m_blk : ℝ) :=
            nat_div_ge_sub_one (n - 1) s (by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
          have h1s : (1 : ℝ) / (s : ℝ) ≤ 1 := by
            rw [div_le_one hs_pos]; exact_mod_cast hs
          rw [hcast, sub_div] at h1
          linarith
        have hL_le_r : (L : ℝ) ≤ (γ / (s : ℝ)) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100) := by
          have h1 : (L : ℝ) ≤ (m_deg : ℝ) := by exact_mod_cast hL_le_mdeg
          have hnonneg : 0 ≤ (γ / (s : ℝ)) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100) := by
            positivity
          exact le_trans h1 (Nat.floor_le hnonneg)
        have hdiff_le : (L : ℝ) - γ * (m_blk : ℝ) ≤ (n : ℝ) ^ ((88 : ℝ) / 100) + 2 := by
          have hγm : γ * ((n : ℝ) / (s : ℝ) - 2) ≤ γ * (m_blk : ℝ) :=
            mul_le_mul_of_nonneg_left hmblk_ge (by linarith)
          have hmul_eq : γ * ((n : ℝ) / (s : ℝ) - 2) = (γ / (s : ℝ)) * (n : ℝ) - 2 * γ := by ring
          linarith
        have hmul1 : ((L : ℝ) - γ * (m_blk : ℝ)) * C210 ≤
            C210 * (n : ℝ) ^ ((88 : ℝ) / 100) + 2 * C210 := by
          have h := mul_le_mul_of_nonneg_right hdiff_le hC210.le
          linarith [show ((n : ℝ) ^ ((88 : ℝ) / 100) + 2) * C210 =
            C210 * (n : ℝ) ^ ((88 : ℝ) / 100) + 2 * C210 by ring]
        have hmul2 : (cα / (s : ℝ)) * (n : ℝ) - 2 * cα ≤ (m_blk : ℝ) * cα := by
          have h := mul_le_mul_of_nonneg_right hmblk_ge hcα.le
          linarith [show ((n : ℝ) / (s : ℝ) - 2) * cα = (cα / (s : ℝ)) * (n : ℝ) - 2 * cα by ring]
        have hasymp := hn₃ n hnn3
        rw [Real.rpow_one] at hasymp
        linarith
  -- Step 3: Combine prefactor ((m_deg + 1)^4 * (m_deg + 1)^4) with n^(-40)
  refine hstep1.trans ?_
  have hsum_le : ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).filter
      (fun ℓ => ∃ i, 1 ≤ ℓ i), delta4 M n ℓ ≤
      ((m_deg + 1 : ℝ) ^ 4) * (n : ℝ) ^ (-40 : ℝ) := by
    calc ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).filter
          (fun ℓ => ∃ i, 1 ≤ ℓ i), delta4 M n ℓ
        ≤ ∑ _ℓ ∈ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).filter
          (fun ℓ => ∃ i, 1 ≤ ℓ i), (n : ℝ) ^ (-40 : ℝ) :=
          Finset.sum_le_sum hdelta_unif
      _ = (((Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).filter
            (fun ℓ => ∃ i, 1 ≤ ℓ i)).card : ℝ) * (n : ℝ) ^ (-40 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m_deg + 1 : ℝ) ^ 4) * (n : ℝ) ^ (-40 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn_pos.le _)
          have hcard : ((Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).filter
              (fun ℓ => ∃ i, 1 ≤ ℓ i)).card ≤ (m_deg + 1) ^ 4 := by
            calc ((Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).filter _).card
                ≤ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).card :=
                  Finset.card_filter_le _ _
              _ = (m_deg + 1) ^ 4 := by
                  rw [Fintype.card_piFinset]
                  simp [Finset.card_range]
          exact_mod_cast hcard
  have hmdeg_le : (m_deg + 1 : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : (m_deg : ℝ) ≤ (γ / (s : ℝ)) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100) :=
      Nat.floor_le (by positivity)
    have hγs : γ / (s : ℝ) ≤ 1 := by
      rw [div_le_one hs_pos]
      exact le_trans hγ1.le (by exact_mod_cast hs)
    have h2 : (γ / (s : ℝ)) * (n : ℝ) ≤ (n : ℝ) := by
      calc (γ / (s : ℝ)) * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hγs hn_pos.le
        _ = (n : ℝ) := one_mul _
    have h3 : (n : ℝ) ^ ((88 : ℝ) / 100) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ ((88 : ℝ) / 100) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    linarith
  calc ((m_deg + 1 : ℝ) ^ 4) *
        ∑ ℓ ∈ (Fintype.piFinset (fun _ : Fin 4 => Finset.range (m_deg + 1))).filter
          (fun ℓ => ∃ i, 1 ≤ ℓ i), delta4 M n ℓ
      ≤ ((m_deg + 1 : ℝ) ^ 4) * (((m_deg + 1 : ℝ) ^ 4) * (n : ℝ) ^ (-40 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((m_deg + 1 : ℝ) ^ 8) * (n : ℝ) ^ (-40 : ℝ) := by ring
    _ ≤ ((3 * (n : ℝ)) ^ 8) * (n : ℝ) ^ (-40 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn_pos.le _)
        exact pow_le_pow_left₀ (by positivity) hmdeg_le 8
    _ = 6561 * ((n : ℝ) ^ (8 : ℝ) * (n : ℝ) ^ (-40 : ℝ)) := by
        rw [mul_pow, show (3 : ℝ) ^ 8 = 6561 by norm_num, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
    _ = 6561 * (n : ℝ) ^ (-32 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
    _ ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-32 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn_pos.le _)
        have hn81_r : (81 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn81
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith
    _ = (n : ℝ) ^ (-30 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num

end BSKKH2

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H2 :=
  BSKKH2.bskk_H2
