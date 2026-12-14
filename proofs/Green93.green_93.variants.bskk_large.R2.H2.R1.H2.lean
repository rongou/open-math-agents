import OMAReductions.R_Green93_green_93_variants_bskk_large_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Finite.Extension

/-! Proof of `Green93.green_93.variants.bskk_large.R2.H2.R1.H2`. -/

open scoped BigOperators Classical
open Polynomial

namespace BSKKH2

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

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_nat_mul (k : ℕ) (x : ℝ) : e (k * x) = (e x) ^ k := by
  simp only [e, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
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

lemma mul_divByMonic_eq_of_dvd {p : ℕ} [Fact p.Prime] {K A : (ZMod p)[X]}
    (hK : K.Monic) (hdvd : K ∣ A) : K * (A /ₘ K) = A := by
  have hmod : A %ₘ K = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hK).mpr hdvd
  have h := Polynomial.modByMonic_add_div A K
  rwa [hmod, zero_add] at h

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

lemma delta4_le_large_sieve {M n s L : ℕ} {γ α : ℝ}
    (hs : 1 ≤ s) (hγ : (1 : ℝ) / 2 ≤ γ) (hα0 : 0 ≤ α)
    (hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ s ≤ α * (Q : ℝ) ^ (1 - γ))
    {ℓ : Fin 4 → ℕ} (hL_ge : ∀ i, ℓ i ≤ L) (hL_eq : ∃ i, ℓ i = L) :
    let m := (n - 1) / s
    delta4 M n ℓ ≤ (210 : ℝ) ^ (max (0 : ℝ) ((L : ℝ) - γ * (m : ℝ))) * α ^ (min (2 * L) m) := by
  intro m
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
  have hne01 : i0 ≠ i1 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne02 : i0 ≠ i2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne03 : i0 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne12 : i1 ≠ i2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne13 : i1 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne23 : i2 ≠ i3 := fun h => by have := σ.injective h; exact absurd this (by decide)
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
  refine (delta4_le_amgm hs ℓ).trans ?_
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
    simp_rw [Finset.sum_comm (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i0) H0)]
    simp_rw [Finset.sum_comm (s := MonicP0 (p4 i2) (ℓ i2)) (t := CoprimeLt (p4 i0) H0)]
    rw [Finset.sum_comm (s := MonicP0 (p4 i1) (ℓ i1)) (t := CoprimeLt (p4 i0) H0)]
    apply Finset.sum_congr rfl; intro G0 _
    apply Finset.sum_congr rfl; intro H1 _
    simp_rw [Finset.sum_comm (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i1) H1)]
    rw [Finset.sum_comm (s := MonicP0 (p4 i2) (ℓ i2)) (t := CoprimeLt (p4 i1) H1)]
    apply Finset.sum_congr rfl; intro G1 _
    apply Finset.sum_congr rfl; intro H2 _
    rw [Finset.sum_comm (s := MonicP0 (p4 i3) (ℓ i3)) (t := CoprimeLt (p4 i2) H2)]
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

lemma exists_beta_lt_one_uniform :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ M : ℕ, 1 ≤ M → ∀ k : ℤ, ¬((210 : ℤ) ∣ k) → ‖muHat M ((k : ℝ) / 210)‖ ≤ β := by
  obtain ⟨S, hS_eq⟩ : ∃ S : Finset ℕ, S = Finset.Ico 1 210 := ⟨_, rfl⟩
  have hS : S.Nonempty := ⟨1, by simp [hS_eq]⟩
  let δ : ℝ := S.inf' hS (fun r => ‖e ((r : ℝ) / 210) - 1‖)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro r hr
    rw [hS_eq, Finset.mem_Ico] at hr
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    rw [e_eq_one_iff] at heq
    obtain ⟨q, hq⟩ := heq
    have h1 : (r : ℝ) = (q : ℝ) * 210 := by linarith
    have h2 : (r : ℤ) = q * 210 := by exact_mod_cast h1
    omega
  let M₀ : ℕ := ⌈4 / δ⌉₊ + 1
  have hM₀_gt1 : 1 < M₀ := by
    have h1 : 1 ≤ ⌈4 / δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (fun h => by
      have hle : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil _
      rw [h, Nat.cast_zero] at hle
      have : (0 : ℝ) < 4 / δ := by positivity
      linarith)
    omega
  let P : Finset (ℕ × ℕ) := Finset.Ico 1 M₀ ×ˢ S
  have hP : P.Nonempty := ⟨(1, 1), Finset.mem_product.mpr ⟨by simp [Finset.mem_Ico]; omega, by simp [hS_eq]⟩⟩
  let β : ℝ := max (1 / 2) (P.sup' hP (fun q => ‖muHat q.1 ((q.2 : ℝ) / 210)‖))
  refine ⟨β, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, ?_⟩
  · apply max_lt (by norm_num)
    rw [Finset.sup'_lt_iff]
    intro q hq
    rw [Finset.mem_product, Finset.mem_Ico, hS_eq, Finset.mem_Ico] at hq
    apply norm_muHat_lt_one_of_not_int hq.1.1
    rintro ⟨m, hm⟩
    have h1 : (q.2 : ℝ) = (m : ℝ) * 210 := by linarith
    have h2 : (q.2 : ℤ) = m * 210 := by exact_mod_cast h1
    omega
  · intro M hM k hk
    let r : ℕ := (k % 210).toNat
    have hmod_nn : 0 ≤ k % 210 := Int.emod_nonneg k (by norm_num)
    have hmod_lt : k % 210 < 210 := Int.emod_lt_of_pos k (by norm_num)
    have hmod_ne : k % 210 ≠ 0 := fun h => hk (Int.dvd_iff_emod_eq_zero.mpr h)
    have hr_mem : r ∈ S := by rw [hS_eq, Finset.mem_Ico]; omega
    have hdiv : (k : ℝ) / 210 = (r : ℝ) / 210 + ((k / 210 : ℤ) : ℝ) := by
      have h1 : (k : ℤ) = (r : ℤ) + (k / 210) * 210 := by
        have h2 : (r : ℤ) = k % 210 := Int.toNat_of_nonneg hmod_nn
        rw [h2]; linarith [Int.emod_add_mul_ediv k 210]
      have h2 : (k : ℝ) = (r : ℝ) + ((k / 210 : ℤ) : ℝ) * 210 := by exact_mod_cast h1
      linarith
    rw [hdiv, muHat_add_int]
    by_cases hlt : M < M₀
    · have hmem : (M, r) ∈ P := Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hM, hlt⟩, hr_mem⟩
      exact le_trans (Finset.le_sup' (fun q : ℕ × ℕ => ‖muHat q.1 ((q.2 : ℝ) / 210)‖) hmem) (le_max_right _ _)
    · push Not at hlt
      refine le_trans ?_ (le_max_left _ _)
      unfold muHat
      rw [norm_div, Complex.norm_natCast]
      let z : ℂ := e ((r : ℝ) / 210)
      have hgeom : (∑ j ∈ Finset.range (M + 1), z ^ j) * (z - 1) = z ^ (M + 1) - 1 :=
        geom_sum_mul z (M + 1)
      have hsum_eq : (∑ j ∈ Finset.range (M + 1), e ((j : ℝ) * ((r : ℝ) / 210))) =
          ∑ j ∈ Finset.range (M + 1), z ^ j :=
        Finset.sum_congr rfl (fun j _ => e_nat_mul j _)
      rw [hsum_eq]
      have hnorm_mul : ‖∑ j ∈ Finset.range (M + 1), z ^ j‖ * ‖z - 1‖ ≤ 2 := by
        rw [← norm_mul, hgeom]
        calc ‖z ^ (M + 1) - 1‖ ≤ ‖z ^ (M + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, norm_e, one_pow, norm_one]
          _ = 2 := by norm_num
      have hδ_le : δ ≤ ‖z - 1‖ := by
        dsimp only [δ, z]
        exact Finset.inf'_le (s := S) (f := fun r => ‖e ((r : ℝ) / 210) - 1‖) hr_mem
      have hsum_le : ‖∑ j ∈ Finset.range (M + 1), z ^ j‖ ≤ 2 / δ := by
        rw [le_div_iff₀ hδ_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hδ_le (norm_nonneg _)) hnorm_mul
      have hM_ge : 4 / δ ≤ ((M + 1 : ℕ) : ℝ) := by
        have h1 : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈4 / δ⌉₊ : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show ⌈4 / δ⌉₊ ≤ M + 1 by omega)
        linarith
      rw [div_le_iff₀ (by positivity)]
      have hmul : (1 / 2 : ℝ) * (4 / δ) ≤ (1 / 2 : ℝ) * ((M + 1 : ℕ) : ℝ) := by linarith
      have h2eq : (1 / 2 : ℝ) * (4 / δ) = 2 / δ := by ring
      linarith

theorem deltaP4_uniform_bound :
    ∃ N₀ : ℕ, ∀ M n : ℕ, 1 ≤ M → N₀ ≤ n →
      (∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
        (∑ k ∈ Finset.range Q, ‖(∑ j ∈ Finset.range (M + 1),
          (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) /
            ((M + 1 : ℕ) : ℂ)‖) / Real.sqrt Q ≤ 1 - (n : ℝ) ^ (-(1 / 10 : ℝ))) →
      let m : ℕ := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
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
        else 0) ≤ (n : ℝ) ^ (-30 : ℝ) := by
  obtain ⟨β, hβ_pos, hβ_lt1, hβ_unif⟩ := exists_beta_lt_one_uniform
  let cβ : ℝ := -Real.log β
  let C210 : ℝ := Real.log 210
  have hcβ : 0 < cβ := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt1)
  have hC210 : 0 < C210 := Real.log_pos (by norm_num)
  obtain ⟨n₁, hn₁⟩ := eventually_rpow_log_le_rpow
    (a := (1 : ℝ) / 3) (b := (2 : ℝ) / 3) (A := C210) (B := cβ) (C := 40) (D := 2 * cβ)
    (by norm_num) (by norm_num) hcβ
  obtain ⟨n₂, hn₂⟩ := eventually_rpow_log_le_rpow
    (a := (1 : ℝ) / 10) (b := (7 : ℝ) / 30) (A := 0) (B := 1) (C := 40) (D := 0)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₃, hn₃⟩ := eventually_rpow_log_le_rpow
    (a := (88 : ℝ) / 100) (b := (9 : ℝ) / 10) (A := C210) (B := 1) (C := 40) (D := C210 + 1)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max 81 (max n₁ (max n₂ n₃)), fun M n hM hn hF => ?_⟩
  have hn81 : 81 ≤ n := le_trans (le_max_left _ _) hn
  have hnn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnn3 : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hβ := hβ_unif M hM
  let α : ℝ := 1 - (n : ℝ) ^ (-(1 / 10 : ℝ))
  have hn_m10_lt1 : (n : ℝ) ^ (-(1 / 10 : ℝ)) < 1 := by
    rw [Real.rpow_neg hn_pos.le]
    have hgt1 : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by norm_num)
    exact inv_lt_one_of_one_lt₀ hgt1
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by
    dsimp only [α]
    have : 0 < (n : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    linarith
  let cα : ℝ := -Real.log α
  have hcα_ge : (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ cα := by
    have hlog := Real.log_le_sub_one_of_pos hα_pos
    dsimp only [cα, α] at hlog ⊢; linarith
  have hcα_pos : 0 < cα := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hcα_ge
  have hα : ∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
      ∑ k ∈ Finset.range Q, ‖muHat M ((k : ℝ) / Q + (l : ℝ) / R)‖ ^ 1 ≤
        α * (Q : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    intro Q R l hQR hQ hl
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQpos
    have h := hF Q R l hQR hQ hl
    rw [div_le_iff₀ hsqrt_pos] at h
    have hsqrt_eq : Real.sqrt (Q : ℝ) = (Q : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [hsqrt_eq] at h
    refine le_trans ?_ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_one]
    congr 1
    simp only [muHat]
    apply congrArg (· / ((M + 1 : ℕ) : ℂ))
    apply Finset.sum_congr rfl
    intro j _
    rw [phase_pow_eq_e hQR, ← e_nat_mul]
  dsimp only
  set m_deg : ℕ := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100)⌋₊
  let m_blk : ℕ := (n - 1) / 1
  have hmblk_eq : m_blk = n - 1 := Nat.div_one _
  let L₀ : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hstep1 := deltaP4_le_sum_delta4 hM hn1 m_deg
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
      obtain ⟨i, hi⟩ := hℓ_pos; exact le_trans hi (hL_ge i)
    have hL_le_mdeg : L ≤ m_deg := by
      obtain ⟨i, hi⟩ := hL_eq; have := Finset.mem_range.mp (hℓ_lt i); omega
    have htarget : (n : ℝ) ^ (-40 : ℝ) = Real.exp (-40 * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    rw [htarget]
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
            rw [← Real.rpow_add hn_pos]; norm_num
          have h1le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn_ge1 (by norm_num)
          nlinarith
        linarith
      have hasymp := hn₁ n hnn1
      have hmul1 : (L : ℝ) * C210 ≤ C210 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [mul_comm C210]; exact mul_le_mul_of_nonneg_right hL_le_r hC210.le
      have hmul2 : cβ * (n : ℝ) ^ ((2 : ℝ) / 3) - 2 * cβ ≤ (((n - 1) / L : ℕ) : ℝ) * cβ := by
        have h := mul_le_mul_of_nonneg_right hdiv_ge hcβ.le
        linarith [show ((n : ℝ) ^ ((2 : ℝ) / 3) - 2) * cβ = cβ * (n : ℝ) ^ ((2 : ℝ) / 3) - 2 * cβ by ring]
      linarith
    · push Not at hR1
      have hL_gt_r : (n : ℝ) ^ ((1 : ℝ) / 3) < (L : ℝ) := by
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) < (L₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (L₀ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hR1
        linarith
      have hls := delta4_le_large_sieve (n := n) (s := 1) (γ := (1 : ℝ) / 2)
        (le_refl 1) (le_refl _) hα_pos.le hα hL_ge hL_eq
      dsimp only at hls
      by_cases hR2 : (L : ℝ) ≤ ((1 : ℝ) / 2) * (m_blk : ℝ)
      · -- Regime 2: L₀ < L ≤ (1/2) * (n - 1)
        have hmax0 : max (0 : ℝ) ((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) = 0 := max_eq_left (by linarith)
        have hL_le_mblk : L ≤ m_blk := by
          have : (L : ℝ) ≤ (m_blk : ℝ) := by linarith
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
        have hmul : (n : ℝ) ^ ((7 : ℝ) / 30) ≤ (L : ℝ) * cα := by
          calc (n : ℝ) ^ ((7 : ℝ) / 30)
              = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
                rw [← Real.rpow_add hn_pos]; norm_num
            _ ≤ (L : ℝ) * cα :=
                mul_le_mul hL_gt_r.le hcα_ge (Real.rpow_nonneg hn_pos.le _) (Nat.cast_nonneg _)
        have hasymp := hn₂ n hnn2
        linarith
      · -- Regime 3: (1/2) * (n - 1) < L ≤ m_deg
        push Not at hR2
        have hmax_pos : max (0 : ℝ) ((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) =
            (L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ) := max_eq_right (by linarith)
        have hmblk_le_2L : m_blk ≤ 2 * L := by
          have : (m_blk : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hmin_eq : min (2 * L) m_blk = m_blk := min_eq_right hmblk_le_2L
        refine hls.trans ?_
        rw [hmax_pos, hmin_eq]
        have hpow210 : (210 : ℝ) ^ ((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) =
            Real.exp (((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) * C210) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 210)]
          congr 1; simp only [C210]; ring
        have hpowα : α ^ m_blk = Real.exp (-((m_blk : ℝ) * cα)) := by
          rw [← Real.exp_log hα_pos, ← Real.exp_nat_mul]
          congr 1; simp only [cα]; ring
        rw [hpow210, hpowα, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmblk_cast : (m_blk : ℝ) = (n : ℝ) - 1 := by rw [hmblk_eq]; simp [Nat.cast_sub hn1]
        have hL_le_r : (L : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100) := by
          have h1 : (L : ℝ) ≤ (m_deg : ℝ) := by exact_mod_cast hL_le_mdeg
          exact le_trans h1 (Nat.floor_le (by positivity))
        have hdiff_le : (L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ) ≤ (n : ℝ) ^ ((88 : ℝ) / 100) + 1 := by
          rw [hmblk_cast]; linarith
        have hmul1 : ((L : ℝ) - ((1 : ℝ) / 2) * (m_blk : ℝ)) * C210 ≤
            C210 * (n : ℝ) ^ ((88 : ℝ) / 100) + C210 := by
          have h := mul_le_mul_of_nonneg_right hdiff_le hC210.le
          linarith [show ((n : ℝ) ^ ((88 : ℝ) / 100) + 1) * C210 =
            C210 * (n : ℝ) ^ ((88 : ℝ) / 100) + C210 by ring]
        have hmul2 : (n : ℝ) ^ ((9 : ℝ) / 10) - 1 ≤ (m_blk : ℝ) * cα := by
          have h1 : ((n : ℝ) - 1) * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (m_blk : ℝ) * cα := by
            rw [hmblk_cast]
            exact mul_le_mul_of_nonneg_left hcα_ge (by linarith)
          have h2 : (n : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) = (n : ℝ) ^ ((9 : ℝ) / 10) := by
            calc (n : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((9 : ℝ) / 10) := by rw [← Real.rpow_add hn_pos]; norm_num
          have h3 : ((n : ℝ) - 1) * (n : ℝ) ^ (-(1 / 10 : ℝ)) =
              (n : ℝ) ^ ((9 : ℝ) / 10) - (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
            rw [sub_mul, one_mul, h2]
          linarith
        have hasymp := hn₃ n hnn3
        linarith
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
                  rw [Fintype.card_piFinset]; simp [Finset.card_range]
          exact_mod_cast hcard
  have hmdeg_le : (m_deg + 1 : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : (m_deg : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ ((88 : ℝ) / 100) :=
      Nat.floor_le (by positivity)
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
        rw [mul_pow, show (3 : ℝ) ^ 8 = 6561 by norm_num,
          show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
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

open scoped BigOperators Classical
open Polynomial

namespace BSKK

noncomputable def polyOf (p d : ℕ) (c : Fin d → Fin p) : (ZMod p)[X] :=
  X ^ d + ∑ j : Fin d, C ((c j : ℕ) : ZMod p) * X ^ (j : ℕ)

lemma polyOf_coeff_lt {p d : ℕ} (c : Fin d → Fin p) {k : ℕ} (hk : k < d) :
    (polyOf p d c).coeff k = ((c ⟨k, hk⟩ : ℕ) : ZMod p) := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma polyOf_coeff_eq {p d : ℕ} (c : Fin d → Fin p) :
    (polyOf p d c).coeff d = 1 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_pos rfl, finsetSum_coeff]
  have h0 : ∑ x : Fin d, (C ((c x : ℕ) : ZMod p) * X ^ (x : ℕ)).coeff d = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt x.isLt), mul_zero]
  rw [h0, add_zero]

lemma polyOf_coeff_gt {p d : ℕ} (c : Fin d → Fin p) {k : ℕ} (hk : d < k) :
    (polyOf p d c).coeff k = 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_gt hk), zero_add, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro x _
  rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt (lt_trans x.isLt hk)), mul_zero]

lemma polyOf_natDegree {p d : ℕ} [NeZero p] [Nontrivial (ZMod p)] (c : Fin d → Fin p) :
    (polyOf p d c).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact polyOf_coeff_gt c hk
  · apply le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]; exact one_ne_zero

lemma polyOf_monic {p d : ℕ} [NeZero p] [Nontrivial (ZMod p)] (c : Fin d → Fin p) :
    (polyOf p d c).Monic := by
  rw [Monic, leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

lemma polyOf_injective {p d : ℕ} [NeZero p] : Function.Injective (polyOf p d) := by
  intro c₁ c₂ h
  funext k
  have hk := congr_arg (fun f => f.coeff (k : ℕ)) h
  rw [polyOf_coeff_lt c₁ k.isLt, polyOf_coeff_lt c₂ k.isLt] at hk
  have hv : ((c₁ k : ℕ) : ZMod p).val = ((c₂ k : ℕ) : ZMod p).val := congr_arg ZMod.val hk
  rw [ZMod.val_natCast_of_lt (c₁ k).isLt, ZMod.val_natCast_of_lt (c₂ k).isLt] at hv
  exact Fin.ext hv

lemma exists_polyOf {p d : ℕ} [NeZero p] (f : (ZMod p)[X]) (hf : f.Monic) (hd : f.natDegree = d) :
    ∃ c : Fin d → Fin p, polyOf p d c = f := by
  refine ⟨fun j => ⟨(f.coeff (j : ℕ)).val, ZMod.val_lt _⟩, ?_⟩
  ext k
  by_cases hlt : k < d
  · rw [polyOf_coeff_lt _ hlt]; simp
  · by_cases heq : k = d
    · subst heq
      rw [polyOf_coeff_eq, ← hd, ← leadingCoeff, hf.leadingCoeff]
    · have hgt : d < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [polyOf_coeff_gt _ hgt]
      exact (coeff_eq_zero_of_natDegree_lt (hd ▸ hgt)).symm

noncomputable def MonicPoly (p d : ℕ) : Finset (ZMod p)[X] :=
  Finset.univ.image (polyOf p d)

lemma mem_MonicPoly {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicPoly p d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · rintro hf
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    exact ⟨polyOf_monic c, polyOf_natDegree c⟩
  · rintro ⟨hm, hd⟩
    rcases exists_polyOf f hm hd with ⟨c, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ c)

lemma card_MonicPoly (p d : ℕ) [NeZero p] : (MonicPoly p d).card = p ^ d := by
  rw [MonicPoly, Finset.card_image_of_injective _ polyOf_injective]
  simp [Fintype.card_pi]

noncomputable def MonicPolyLe (p m : ℕ) : Finset (ZMod p)[X] :=
  (Finset.range (m + 1)).biUnion (MonicPoly p)

lemma mem_MonicPolyLe {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicPolyLe p m ↔ f.Monic ∧ f.natDegree ≤ m := by
  simp only [MonicPolyLe, Finset.mem_biUnion, Finset.mem_range, mem_MonicPoly]
  constructor
  · rintro ⟨d, hd, hm, rfl⟩; exact ⟨hm, Nat.lt_succ_iff.mp hd⟩
  · rintro ⟨hm, hle⟩; exact ⟨f.natDegree, Nat.lt_succ_iff.mpr hle, hm, rfl⟩

noncomputable def normP (p : ℕ) (f : (ZMod p)[X]) : ℝ := (p : ℝ) ^ f.natDegree

lemma normP_pos {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : 0 < normP p f :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

lemma normP_nonneg {p : ℕ} (f : (ZMod p)[X]) : 0 ≤ normP p f := by
  unfold normP; positivity

lemma normP_one {p : ℕ} : normP p 1 = 1 := by
  simp [normP]

lemma normP_mul {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    normP p (f * g) = normP p f * normP p g := by
  simp only [normP, natDegree_mul hf hg, pow_add]

lemma normP_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → (ZMod p)[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    normP p (∏ i ∈ s, f i) = ∏ i ∈ s, normP p (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [normP_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, normP_mul (hf a (Finset.mem_cons_self a s))]
    · rw [ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]
    · exact Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_cons_of_mem hi))

lemma two_le_normP_of_pos_deg {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hd : 1 ≤ f.natDegree) :
    (2 : ℝ) ≤ normP p f := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (p : ℝ) ^ 1 := by gcongr
    _ ≤ (p : ℝ) ^ f.natDegree := pow_le_pow_right₀ (by linarith) hd

noncomputable def IrredPoly (p d : ℕ) : Finset (ZMod p)[X] :=
  (MonicPoly p d).filter Irreducible

noncomputable def IrredLeAll (p m : ℕ) : Finset (ZMod p)[X] :=
  (Finset.Icc 1 m).biUnion (IrredPoly p)

noncomputable def IrredLe (p m : ℕ) : Finset (ZMod p)[X] :=
  (IrredLeAll p m).filter (fun f => f.coeff 0 ≠ 0)

lemma mem_IrredPoly {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredPoly p d ↔ f.Monic ∧ f.natDegree = d ∧ Irreducible f := by
  simp [IrredPoly, mem_MonicPoly, and_assoc]

lemma mem_IrredLeAll {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredLeAll p m ↔ f.Monic ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ m ∧ Irreducible f := by
  simp only [IrredLeAll, Finset.mem_biUnion, Finset.mem_Icc, mem_IrredPoly]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, hm, rfl, hi⟩; exact ⟨hm, h1, h2, hi⟩
  · rintro ⟨hm, h1, h2, hi⟩; exact ⟨f.natDegree, ⟨h1, h2⟩, hm, rfl, hi⟩

lemma mem_IrredLe {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredLe p m ↔ f.Monic ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ m ∧ Irreducible f ∧ f.coeff 0 ≠ 0 := by
  simp [IrredLe, mem_IrredLeAll, and_assoc]

lemma irred_ne_X_iff_coeff_zero_ne {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hm : f.Monic) (hi : Irreducible f) : f ≠ X ↔ f.coeff 0 ≠ 0 := by
  constructor
  · intro hne h0
    have hdvd : X ∣ f := Polynomial.X_dvd_iff.mpr h0
    have hassoc : Associated f X := (hi.dvd_iff.mp hdvd).resolve_left Polynomial.not_isUnit_X
    exact hne (Polynomial.eq_of_monic_of_associated hm monic_X hassoc)
  · intro h0 hEq
    subst hEq; simp at h0

lemma card_IrredPoly_mul_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    d * (IrredPoly p d).card ≤ p ^ d := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hne : (X ^ p ^ d - X : (ZMod p)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (Nat.pos_iff_ne_zero.mp hd) hp
  have hdvd_each : ∀ f ∈ IrredPoly p d, f ∣ (X ^ p ^ d - X : (ZMod p)[X]) := by
    intro f hf
    rcases mem_IrredPoly.mp hf with ⟨_, hdeg, hi⟩
    have h1 := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)
    have hcard : Nat.card (ZMod p) = p := by simp [ZMod.card]
    rw [hcard] at h1
    exact h1.mp (hdeg ▸ dvd_refl d)
  have hcop : Set.Pairwise (IrredPoly p d : Set (ZMod p)[X]) IsCoprime := by
    intro f hf g hg hne'
    rcases mem_IrredPoly.mp hf with ⟨hmf, _, hif⟩
    rcases mem_IrredPoly.mp hg with ⟨hmg, _, hig⟩
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hif).coprime_iff_not_dvd.mpr fun hdvd =>
      hne' (Polynomial.eq_of_monic_of_associated hmf hmg
        ((hig.dvd_iff.mp hdvd).resolve_left hif.not_isUnit).symm)
  have hprod_dvd : (∏ f ∈ IrredPoly p d, f) ∣ (X ^ p ^ d - X : (ZMod p)[X]) :=
    Finset.prod_dvd_of_coprime hcop hdvd_each
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hne
  have hdeg_rhs : (X ^ p ^ d - X : (ZMod p)[X]).natDegree = p ^ d :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq (ZMod p) (Nat.pos_iff_ne_zero.mp hd) hp
  have hdeg_lhs : (∏ f ∈ IrredPoly p d, f).natDegree = d * (IrredPoly p d).card := by
    rw [Polynomial.natDegree_prod _ _ (fun f hf => (mem_IrredPoly.mp hf).1.ne_zero)]
    calc ∑ f ∈ IrredPoly p d, f.natDegree
        = ∑ _f ∈ IrredPoly p d, d := Finset.sum_congr rfl (fun f hf => (mem_IrredPoly.mp hf).2.1)
      _ = (IrredPoly p d).card * d := by simp
      _ = d * (IrredPoly p d).card := mul_comm _ _
  omega

lemma card_IrredPoly_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ((IrredPoly p d).card : ℝ) ≤ (p : ℝ) ^ d / (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdpos, mul_comm]
  exact_mod_cast card_IrredPoly_mul_le p d hd

lemma sum_inv_normP_IrredPoly_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∑ I ∈ IrredPoly p d, 1 / normP p I ≤ 1 / (d : ℝ) := by
  have h1 : ∑ I ∈ IrredPoly p d, 1 / normP p I = ((IrredPoly p d).card : ℝ) / (p : ℝ) ^ d := by
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro I hI
    rw [one_div, normP, (mem_IrredPoly.mp hI).2.1]
  rw [h1]
  have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) d
  rw [div_le_iff₀ hpd, one_div_mul_eq_div]
  exact card_IrredPoly_le p d hd

lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / d ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hlog : (1 : ℝ) / (k + 1 : ℕ) ≤ Real.log (k + 1 : ℕ) - Real.log k := by
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have hstep : (1 : ℝ) - (k : ℝ) / (k + 1 : ℕ) = 1 / (k + 1 : ℕ) := by
          push_cast; field_simp; ring
        have hle := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
        have hneg : -Real.log ((k : ℝ) / (k + 1 : ℕ)) = Real.log ((k + 1 : ℕ) / (k : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        linarith
      linarith

lemma sum_inv_normP_IrredLe_le (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    ∑ I ∈ IrredLe p m, 1 / normP p I ≤ 1 + Real.log m := by
  have hsub : IrredLe p m ⊆ IrredLeAll p m := Finset.filter_subset _ _
  calc ∑ I ∈ IrredLe p m, 1 / normP p I
      ≤ ∑ I ∈ IrredLeAll p m, 1 / normP p I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => div_nonneg zero_le_one (normP_nonneg I))
    _ = ∑ d ∈ Finset.Icc 1 m, ∑ I ∈ IrredPoly p d, 1 / normP p I := by
        rw [IrredLeAll, Finset.sum_biUnion]
        intro d₁ _ d₂ _ hne
        change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        exact hne ((mem_IrredPoly.mp hf₁).2.1.symm.trans (mem_IrredPoly.mp hf₂).2.1)
    _ ≤ ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / d :=
        Finset.sum_le_sum (fun d hd => sum_inv_normP_IrredPoly_le p d (Finset.mem_Icc.mp hd).1)
    _ ≤ 1 + Real.log m := harmonic_le_one_add_log m hm

lemma sum_inv_normP_sq_IrredLe_le (p m : ℕ) [Fact p.Prime] :
    ∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2 ≤ 1 := by
  have hsub : IrredLe p m ⊆ IrredLeAll p m := Finset.filter_subset _ _
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc ∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2
      ≤ ∑ I ∈ IrredLeAll p m, 1 / (normP p I) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => by positivity)
    _ = ∑ d ∈ Finset.Icc 1 m, ∑ I ∈ IrredPoly p d, 1 / (normP p I) ^ 2 := by
        rw [IrredLeAll, Finset.sum_biUnion]
        intro d₁ _ d₂ _ hne
        change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        exact hne ((mem_IrredPoly.mp hf₁).2.1.symm.trans (mem_IrredPoly.mp hf₂).2.1)
    _ ≤ ∑ d ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ d := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by linarith) d
        have h1 : ∑ I ∈ IrredPoly p d, 1 / (normP p I) ^ 2 =
            ((IrredPoly p d).card : ℝ) / ((p : ℝ) ^ d) ^ 2 := by
          rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl
          intro I hI
          rw [one_div, normP, (mem_IrredPoly.mp hI).2.1]
        rw [h1]
        have hc := card_IrredPoly_le p d hd1
        have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        calc ((IrredPoly p d).card : ℝ) / ((p : ℝ) ^ d) ^ 2
            ≤ ((p : ℝ) ^ d / (d : ℝ)) / ((p : ℝ) ^ d) ^ 2 := by gcongr
          _ = 1 / ((d : ℝ) * (p : ℝ) ^ d) := by field_simp
          _ ≤ 1 / (1 * (2 : ℝ) ^ d) := by gcongr
          _ = (1 / 2 : ℝ) ^ d := by rw [one_mul, one_div_pow]
    _ ≤ 1 := by
        have hgeom : ∀ k : ℕ, ∑ d ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ d = 1 - (1 / 2 : ℝ) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ih]
            ring
        rw [hgeom m]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

lemma monic_of_mem_normalizedFactors {p : ℕ} [Fact p.Prime] {f I : (ZMod p)[X]}
    (hI : I ∈ UniqueFactorizationMonoid.normalizedFactors f) : I.Monic := by
  have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor I hI
  have hne := (UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI).ne_zero
  exact (Polynomial.normalize_eq_self_iff_monic hne).mp hnorm

lemma normalizedFactors_prod_of_monic {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
  rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

noncomputable def omegaP {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card

noncomputable def tauP {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : ℕ :=
  ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
    ((UniqueFactorizationMonoid.normalizedFactors f).count I + 1)

noncomputable def smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : (ZMod p)[X] :=
  ((UniqueFactorizationMonoid.normalizedFactors f).filter
    (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)).prod

noncomputable def roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : (ZMod p)[X] :=
  ((UniqueFactorizationMonoid.normalizedFactors f).filter
    (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m))).prod

def IsSmooth {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : Prop :=
  f.Monic ∧ ∀ I ∈ UniqueFactorizationMonoid.normalizedFactors f, I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m

def IsRough {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : Prop :=
  f.Monic ∧ ∀ I ∈ UniqueFactorizationMonoid.normalizedFactors f, ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)

lemma smoothPart_monic {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    (smoothPart m f).Monic := by
  unfold smoothPart
  have h := monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m))
    id (fun I hI => monic_of_mem_normalizedFactors (Multiset.mem_of_mem_filter hI))
  simpa using h

lemma roughPart_monic {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    (roughPart m f).Monic := by
  unfold roughPart
  have h := monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)))
    id (fun I hI => monic_of_mem_normalizedFactors (Multiset.mem_of_mem_filter hI))
  simpa using h

lemma smoothPart_mul_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) {f : (ZMod p)[X]} (hf : f.Monic) :
    smoothPart m f * roughPart m f = f := by
  unfold smoothPart roughPart
  rw [← Multiset.prod_add, Multiset.filter_add_not, normalizedFactors_prod_of_monic hf]

lemma normalizedFactors_of_monic_prod {p : ℕ} [Fact p.Prime] (s : Multiset (ZMod p)[X])
    (hs : ∀ I ∈ s, I.Monic ∧ Irreducible I) :
    UniqueFactorizationMonoid.normalizedFactors s.prod = s := by
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s (fun I hI => (hs I hI).2)]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl (fun I hI => (hs I hI).1.normalize_eq_self)

lemma normalizedFactors_smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    UniqueFactorizationMonoid.normalizedFactors (smoothPart m f) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m) := by
  apply normalizedFactors_of_monic_prod
  intro I hI
  have hI' := Multiset.mem_of_mem_filter hI
  exact ⟨monic_of_mem_normalizedFactors hI',
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI'⟩

lemma normalizedFactors_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    UniqueFactorizationMonoid.normalizedFactors (roughPart m f) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)) := by
  apply normalizedFactors_of_monic_prod
  intro I hI
  have hI' := Multiset.mem_of_mem_filter hI
  exact ⟨monic_of_mem_normalizedFactors hI',
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI'⟩

lemma isSmooth_smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    IsSmooth m (smoothPart m f) := by
  refine ⟨smoothPart_monic m f, fun I hI => ?_⟩
  rw [normalizedFactors_smoothPart] at hI
  exact (Multiset.mem_filter.mp hI).2

lemma isRough_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    IsRough m (roughPart m f) := by
  refine ⟨roughPart_monic m f, fun I hI => ?_⟩
  rw [normalizedFactors_roughPart] at hI
  exact (Multiset.mem_filter.mp hI).2

lemma coeff_zero_ne_of_isSmooth {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsSmooth m f) : f.coeff 0 ≠ 0 := by
  rw [← normalizedFactors_prod_of_monic hf.1]
  have hprod : ((UniqueFactorizationMonoid.normalizedFactors f).prod).coeff 0 =
      ((UniqueFactorizationMonoid.normalizedFactors f).map (fun I => I.coeff 0)).prod := by
    induction (UniqueFactorizationMonoid.normalizedFactors f) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [Polynomial.mul_coeff_zero, ih]
  rw [hprod]
  exact Multiset.prod_ne_zero (fun h0 => by
    rcases Multiset.mem_map.mp h0 with ⟨I, hI, hI0⟩
    exact (hf.2 I hI).1 hI0)

lemma isRough_iff_not_dvd_IrredLe {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]} (hf : f.Monic) :
    IsRough m f ↔ ∀ I ∈ IrredLe p m, ¬ (I ∣ f) := by
  constructor
  · intro hr I hI hdvd
    rcases mem_IrredLe.mp hI with ⟨hmI, _, hle, hiI, hc0⟩
    have hmem : I ∈ UniqueFactorizationMonoid.normalizedFactors f := by
      have hnorm : normalize I = I := hmI.normalize_eq_self
      rw [← hnorm]
      have hle' := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hiI.ne_zero hf.ne_zero).mp hdvd
      have hself : normalize I ∈ UniqueFactorizationMonoid.normalizedFactors I := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hiI]; simp
      exact Multiset.mem_of_le hle' hself
    exact hr.2 I hmem ⟨hc0, hle⟩
  · intro hnot
    refine ⟨hf, fun I hI ⟨hc0, hle⟩ => ?_⟩
    have hmI := monic_of_mem_normalizedFactors hI
    have hiI := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
    have hd1 : 1 ≤ I.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hunit : IsUnit I := by
        rw [Polynomial.isUnit_iff_degree_eq_zero]
        exact (Polynomial.degree_eq_natDegree hiI.ne_zero).trans (by simp [h0])
      exact hiI.not_isUnit hunit
    exact hnot I (mem_IrredLe.mpr ⟨hmI, hd1, hle, hiI, hc0⟩)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)

lemma normalizedFactors_mul_of_monic {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    UniqueFactorizationMonoid.normalizedFactors (f * g) =
      UniqueFactorizationMonoid.normalizedFactors f +
      UniqueFactorizationMonoid.normalizedFactors g :=
  UniqueFactorizationMonoid.normalizedFactors_mul hf.ne_zero hg.ne_zero

lemma smoothPart_eq_self_of_isSmooth {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsSmooth m f) : smoothPart m f = f := by
  unfold smoothPart
  rw [Multiset.filter_eq_self.mpr hf.2, normalizedFactors_prod_of_monic hf.1]

lemma roughPart_eq_self_of_isRough {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsRough m f) : roughPart m f = f := by
  unfold roughPart
  rw [Multiset.filter_eq_self.mpr hf.2, normalizedFactors_prod_of_monic hf.1]

lemma smoothPart_dvd_smoothPart {p : ℕ} [Fact p.Prime] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (f : (ZMod p)[X]) : smoothPart m₁ f ∣ smoothPart m₂ f := by
  unfold smoothPart
  apply Multiset.prod_dvd_prod_of_le
  rw [Multiset.le_iff_count]
  intro I
  by_cases h1 : I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m₁
  · have h2 : I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m₂ := ⟨h1.1, le_trans h1.2 hm⟩
    simp [h1, h2]
  · simp [h1]

lemma omegaP_mul_le {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f.Monic) (hg : g.Monic) :
    omegaP (f * g) ≤ omegaP f + omegaP g := by
  unfold omegaP
  rw [normalizedFactors_mul_of_monic hf hg, Multiset.toFinset_add]
  exact Finset.card_union_le _ _

noncomputable def monicDivisors {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : Finset (ZMod p)[X] :=
  (MonicPolyLe p f.natDegree).filter (fun d => d ∣ f)

lemma mem_monicDivisors {p : ℕ} [Fact p.Prime] {f d : (ZMod p)[X]} (hf : f.Monic) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  simp only [monicDivisors, Finset.mem_filter, mem_MonicPolyLe]
  constructor
  · rintro ⟨⟨hm, _⟩, hdvd⟩; exact ⟨hm, hdvd⟩
  · rintro ⟨hm, hdvd⟩; exact ⟨⟨hm, Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero⟩, hdvd⟩

lemma card_monicDivisors_eq_tauP {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) :
    (monicDivisors f).card = tauP f := by
  set sf := UniqueFactorizationMonoid.normalizedFactors f
  set S := sf.toFinset
  let box : Finset ((I : S) → ℕ) := Fintype.piFinset (fun I : S => Finset.range (sf.count I.1 + 1))
  have hcard_box : box.card = tauP f := by
    rw [Fintype.card_piFinset]
    simp only [Finset.card_range, tauP]
    exact Finset.prod_coe_sort S (fun I => sf.count I + 1)
  have hnf_exp : ∀ e : (I : S) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (∏ I : S, I.1 ^ (e I)) =
        ∑ I : S, Multiset.replicate (e I) I.1 := by
    intro e
    have h1 : ∏ I : S, I.1 ^ (e I) = (∑ I : S, Multiset.replicate (e I) I.1).prod := by
      rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun I _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases Multiset.mem_sum.mp hJ with ⟨I, _, hJI⟩
    rw [Multiset.eq_of_mem_replicate hJI]
    have hI := Multiset.mem_toFinset.mp I.2
    exact ⟨monic_of_mem_normalizedFactors hI,
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hI⟩
  rw [← hcard_box]
  symm
  refine Finset.card_bij (fun (e : (I : S) → ℕ) _ => ∏ I : S, I.1 ^ (e I)) ?_ ?_ ?_
  · intro e he
    rw [mem_monicDivisors hf]
    have hmon : (∏ I : S, I.1 ^ (e I)).Monic :=
      monic_prod_of_monic _ _ (fun I _ => (monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp I.2)).pow _)
    refine ⟨hmon, ?_⟩
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmon.ne_zero hf.ne_zero]
    rw [hnf_exp e, Multiset.le_iff_count]
    intro J
    rw [Multiset.count_sum']
    by_cases hJ : J ∈ S
    · rw [Finset.sum_eq_single ⟨J, hJ⟩]
      · simp only [Multiset.count_replicate_self]
        have := (Fintype.mem_piFinset.mp he) ⟨J, hJ⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
      · intro I _ hne
        rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : ∑ I : S, Multiset.count J (Multiset.replicate (e I) I.1) = 0 := by
        apply Finset.sum_eq_zero
        intro I _
        rw [Multiset.count_replicate, if_neg (fun (h : I.1 = J) => hJ (h ▸ I.2))]
      rw [h0]; exact Nat.zero_le _
  · intro e₁ _ e₂ _ hEq
    have hms := congr_arg UniqueFactorizationMonoid.normalizedFactors hEq
    rw [hnf_exp e₁, hnf_exp e₂] at hms
    funext I
    have hc := congr_arg (Multiset.count I.1) hms
    simp only [Multiset.count_sum'] at hc
    rw [Finset.sum_eq_single I (fun J _ hne => by rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single I (fun J _ hne => by rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (Finset.mem_univ _) h)] at hc
    simpa using hc
  · intro d hd
    rcases (mem_monicDivisors hf).mp hd with ⟨hmd, hdvd⟩
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hmd.ne_zero hf.ne_zero).mp hdvd
    refine ⟨fun I => (UniqueFactorizationMonoid.normalizedFactors d).count I.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro I
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Multiset.le_iff_count.mp hle I.1))
    · have h1 : ∏ I : S, I.1 ^ ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) =
          (∑ I : S, Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1).prod := by
        rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun I _ => by simp)
      rw [h1]
      have hms : ∑ I : S, Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1 =
          UniqueFactorizationMonoid.normalizedFactors d := by
        ext J
        rw [Multiset.count_sum']
        by_cases hJ : J ∈ S
        · rw [Finset.sum_eq_single ⟨J, hJ⟩]
          · simp
          · intro I _ hne
            rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors d).count J = 0 :=
            Nat.eq_zero_of_le_zero ((Multiset.le_iff_count.mp hle J).trans
              (le_of_eq (Multiset.count_eq_zero.mpr (by simpa [S] using hJ))))
          rw [h0]
          apply Finset.sum_eq_zero
          intro I _
          rw [Multiset.count_replicate, if_neg (fun (h : I.1 = J) => hJ (h ▸ I.2))]
      rw [hms, normalizedFactors_prod_of_monic hmd]

def p4 : Fin 4 → ℕ := ![2, 3, 5, 7]

instance p4_prime (i : Fin 4) : Fact (p4 i).Prime := by
  fin_cases i <;> exact ⟨by decide⟩

noncomputable def sampleSpace (M n : ℕ) : Finset (Fin n → Fin (M + 1)) :=
  Finset.univ.filter fun a => (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0

lemma monicPoly_coeff_zero {M n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 = ((a ⟨0, hn⟩ : ℕ) : ℤ) := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt hn), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : (0 : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma card_sampleSpace {M n : ℕ} (hn : 1 ≤ n) :
    (sampleSpace M n).card = M * (M + 1) ^ (n - 1) := by
  have h1 : sampleSpace M n =
      Finset.univ.filter (fun a : Fin n → Fin (M + 1) => (a ⟨0, hn⟩ : ℕ) ≠ 0) := by
    ext a
    simp [sampleSpace, monicPoly_coeff_zero hn]
  rw [h1]
  have hpi : (Finset.univ.filter (fun a : Fin n → Fin (M + 1) => (a ⟨0, hn⟩ : ℕ) ≠ 0)) =
      Fintype.piFinset (fun j : Fin n =>
        if j = ⟨0, hn⟩ then Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)
        else Finset.univ) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro ha j
      split_ifs with hj
      · subst hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      · exact Finset.mem_univ _
    · intro h
      have h0 := h ⟨0, hn⟩
      rw [if_pos rfl] at h0
      exact (Finset.mem_filter.mp h0).2
  rw [hpi, Fintype.card_piFinset]
  have hrewrite : (∏ j : Fin n,
      (if j = ⟨0, hn⟩ then Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0) else Finset.univ).card) =
      ∏ j : Fin n,
        if j = ⟨0, hn⟩ then (Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)).card
        else (Finset.univ : Finset (Fin (M + 1))).card := by
    apply Finset.prod_congr rfl; intro j _; split_ifs <;> rfl
  rw [hrewrite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard_eq : (Finset.univ.filter (fun x : Fin n => x = ⟨0, hn⟩)).card = 1 := by
    have : Finset.univ.filter (fun x : Fin n => x = ⟨0, hn⟩) = {⟨0, hn⟩} := by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [this]; simp
  rw [hcard_eq, pow_one, Finset.card_univ, Fintype.card_fin]
  have hcard0 : (Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)).card = M := by
    have : (Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)) =
        Finset.univ.erase (0 : Fin (M + 1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq, Fin.ext_iff, Fin.val_zero]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard1 : (Finset.univ.filter (fun x : Fin n => x ≠ ⟨0, hn⟩)).card = n - 1 := by
    have : (Finset.univ.filter (fun x : Fin n => x ≠ ⟨0, hn⟩)) =
        Finset.univ.erase ⟨0, hn⟩ := by
      ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hcard0, hcard1]

noncomputable def prob (M n : ℕ) (P : (Fin n → Fin (M + 1)) → Prop) : ℝ :=
  (((sampleSpace M n).filter P).card : ℝ) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)

lemma prob_mono (M n : ℕ) {P Q : (Fin n → Fin (M + 1)) → Prop}
    (h : ∀ a ∈ sampleSpace M n, P a → Q a) : prob M n P ≤ prob M n Q := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun a ha =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, h a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2⟩)

lemma prob_union_le (M n : ℕ) (P Q : (Fin n → Fin (M + 1)) → Prop) :
    prob M n (fun a => P a ∨ Q a) ≤ prob M n P + prob M n Q := by
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]
  apply (Nat.cast_le (α := ℝ)).mpr
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_union] at ha ⊢
  rcases ha.2 with hp | hq
  · left; exact ⟨ha.1, hp⟩
  · right; exact ⟨ha.1, hq⟩

lemma prob_bUnion_le {ι : Type*} (M n : ℕ) (s : Finset ι)
    (P : ι → (Fin n → Fin (M + 1)) → Prop) :
    prob M n (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, prob M n (P i) := by
  unfold prob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  apply (Nat.cast_le (α := ℝ)).mpr
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_biUnion] at ha ⊢
  rcases ha.2 with ⟨i, hi, hP⟩
  exact ⟨i, hi, ha.1, hP⟩

noncomputable def A_mod (p : ℕ) {M n : ℕ} (a : Fin n → Fin (M + 1)) : (ZMod p)[X] :=
  (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod p))

lemma monicPoly_monic {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).Monic := by
  unfold Green93.monicPoly
  have hdeg : (∑ j : Fin n, C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree < (X ^ n : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ =>
      calc (C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((a j : ℕ) : ℤ)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_X_pow]
        _ = (j : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr j.isLt
  exact (monic_X_pow n).add_of_left hdeg

lemma A_mod_monic (p : ℕ) [Fact p.Prime] {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (A_mod p a).Monic :=
  (monicPoly_monic a).map (Int.castRingHom (ZMod p))

lemma A_mod_coeff_lt (p : ℕ) {M n : ℕ} (a : Fin n → Fin (M + 1)) {k : ℕ} (hk : k < n) :
    (A_mod p a).coeff k = ((a ⟨k, hk⟩ : ℕ) : ZMod p) := by
  unfold A_mod Green93.monicPoly
  rw [Polynomial.coeff_map, coeff_add, coeff_X_pow, if_neg (ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma A_mod_natDegree (p : ℕ) [Fact p.Prime] {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (A_mod p a).natDegree = n := by
  rw [A_mod, (monicPoly_monic a).natDegree_map]
  unfold Green93.monicPoly
  have hdeg : (∑ j : Fin n, C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree < (X ^ n : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ =>
      calc (C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((a j : ℕ) : ℤ)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_X_pow]
        _ = (j : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr j.isLt
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]

lemma prob_X_pow_dvd_le {M n p ν : ℕ} [Fact p.Prime] (hM : 1 ≤ M) (hn : 1 ≤ n) (hν : 1 ≤ ν) :
    prob M n (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) ≤ (2 / 3 : ℝ) ^ (ν - 1) := by
  by_cases hνn : n < ν
  · have hemp : (sampleSpace M n).filter (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd (A_mod_monic p a).ne_zero
      rw [Polynomial.natDegree_X_pow, A_mod_natDegree] at hle
      omega
    unfold prob
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hνn' : ν ≤ n := not_lt.mp hνn
    have hdiv_iff : ∀ a : Fin n → Fin (M + 1),
        ((X : (ZMod p)[X]) ^ ν ∣ A_mod p a) ↔ ∀ j : Fin n, (j : ℕ) < ν → p ∣ (a j : ℕ) := by
      intro a
      rw [Polynomial.X_pow_dvd_iff]
      constructor
      · intro h j hj
        have h0 := h (j : ℕ) hj
        rw [A_mod_coeff_lt p a j.isLt] at h0
        exact (ZMod.natCast_eq_zero_iff (a j : ℕ) p).mp h0
      · intro h k hk
        have hkn : k < n := lt_of_lt_of_le hk hνn'
        rw [A_mod_coeff_lt p a hkn]
        exact (ZMod.natCast_eq_zero_iff _ p).mpr (h ⟨k, hkn⟩ hk)
    have hfilt : (sampleSpace M n).filter (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) =
        Fintype.piFinset (fun j : Fin n =>
          if (j : ℕ) = 0 then Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))
          else if (j : ℕ) < ν then Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))
          else Finset.univ) := by
      ext a
      simp only [Finset.mem_filter, sampleSpace, Finset.mem_univ, true_and,
        monicPoly_coeff_zero hn, hdiv_iff, Fintype.mem_piFinset]
      constructor
      · rintro ⟨ha0, hdiv⟩ j
        have ha0' : (a ⟨0, hn⟩ : ℕ) ≠ 0 := by exact_mod_cast ha0
        split_ifs with hj0 hjν
        · have hj' : j = ⟨0, hn⟩ := Fin.ext hj0
          subst hj'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0', hdiv ⟨0, hn⟩ (by omega)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv j hjν⟩
        · exact Finset.mem_univ _
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := h ⟨0, hn⟩
          rw [if_pos rfl] at h0
          exact_mod_cast (Finset.mem_filter.mp h0).2.1
        · intro j hj
          have hj_mem := h j
          by_cases hj0 : (j : ℕ) = 0
          · rw [if_pos hj0] at hj_mem
            exact (Finset.mem_filter.mp hj_mem).2.2
          · rw [if_neg hj0, if_pos hj] at hj_mem
            exact (Finset.mem_filter.mp hj_mem).2
    have hcard_mult : (Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card ≤
        M / p + 1 := by
      have hmap : (Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card ≤
          ((Finset.range (M / p + 1)).image (fun k => k * p)).card := by
        have hsub : (Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).image (fun x : Fin (M + 1) => (x : ℕ)) ⊆
            (Finset.range (M / p + 1)).image (fun k => k * p) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk⟩
          refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, by rw [mul_comm]; exact hk.symm⟩
          have hp0 : 0 < p := (Fact.out : p.Prime).pos
          have hxle : (x : ℕ) ≤ M := Nat.lt_succ_iff.mp x.isLt
          have hkp : k * p ≤ M := by rw [mul_comm]; linarith
          exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hp0).mpr hkp)
        calc (Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card
            = ((Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).image (fun x : Fin (M + 1) => (x : ℕ))).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ ((Finset.range (M / p + 1)).image (fun k => k * p)).card := Finset.card_le_card hsub
      exact hmap.trans (Finset.card_image_le.trans (by simp))
    have hratio : ((M / p + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 / 3 := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hdiv2 : M / p ≤ M / 2 := Nat.div_le_div_left hp2 (by norm_num)
      have h3 : (M / p + 1) * 3 ≤ 2 * (M + 1) := by omega
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast h3
    have hcard0_le : (Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))).card ≤ M := by
      have hsub : Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ)) ⊆
          Finset.univ.erase (0 : Fin (M + 1)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
        intro h0; exact hx.2.1 (by simp [h0])
      calc _ ≤ (Finset.univ.erase (0 : Fin (M + 1))).card := Finset.card_le_card hsub
        _ = M := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    unfold prob
    rw [hfilt, Fintype.card_piFinset]
    have hden : ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) =
        ∏ j : Fin n, if (j : ℕ) = 0 then (M : ℝ) else ((M + 1 : ℕ) : ℝ) := by
      rw [Finset.prod_ite]
      have hc0 : (Finset.univ.filter (fun j : Fin n => (j : ℕ) = 0)).card = 1 := by
        have : Finset.univ.filter (fun j : Fin n => (j : ℕ) = 0) = {⟨0, hn⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [this]; simp
      have hc1 : (Finset.univ.filter (fun j : Fin n => ¬(j : ℕ) = 0)).card = n - 1 := by
        have : Finset.univ.filter (fun j : Fin n => ¬(j : ℕ) = 0) = Finset.univ.erase ⟨0, hn⟩ := by
          ext j; simp [Fin.ext_iff]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp [Finset.prod_const, hc0, hc1]
    rw [Nat.cast_prod, hden, ← Finset.prod_div_distrib]
    have hbound : ∏ j : Fin n,
        (((if (j : ℕ) = 0 then Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))
          else if (j : ℕ) < ν then Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))
          else Finset.univ).card : ℝ) /
          (if (j : ℕ) = 0 then (M : ℝ) else ((M + 1 : ℕ) : ℝ))) ≤
        ∏ j : Fin n, if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) < ν then (2 / 3 : ℝ) else 1 := by
      apply Finset.prod_le_prod
      · intro j _; positivity
      · intro j _
        split_ifs with hj0 hjν
        · rw [div_le_one (by positivity)]; exact_mod_cast hcard0_le
        · calc ((Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card : ℝ) / ((M + 1 : ℕ) : ℝ)
              ≤ ((M / p + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by gcongr
            _ ≤ 2 / 3 := hratio
        · rw [Finset.card_univ, Fintype.card_fin, div_self (by positivity)]
    refine hbound.trans (le_of_eq ?_)
    have hcount : (Finset.univ.filter (fun j : Fin n => (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν)).card = ν - 1 := by
      have himg : Finset.univ.filter (fun j : Fin n => (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν) =
          (Finset.Ico 1 ν).attach.image (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hνn'⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
        constructor
        · rintro ⟨h0, hlt⟩
          exact ⟨⟨j.1, Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, hlt⟩⟩, rfl⟩
        · rintro ⟨⟨k, hk⟩, hEq⟩
          have hjk : (j : ℕ) = k := congr_arg Fin.val hEq.symm
          rw [hjk]
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congr_arg Fin.val hab)
    calc ∏ j : Fin n, (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) < ν then (2 / 3 : ℝ) else 1)
        = ∏ j : Fin n, (if (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν then (2 / 3 : ℝ) else 1) := by
          apply Finset.prod_congr rfl
          intro j _; split_ifs <;> simp_all
      _ = (2 / 3 : ℝ) ^ (ν - 1) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcount]

noncomputable def deltaP4Term (M n m : ℕ) (d : Fin 4 → Fin (m + 1))
    (c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) : ℝ :=
  let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i => polyOf (p4 i) (d i : ℕ) (c i)
  if ∀ i, (D i).coeff 0 ≠ 0 then
    ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
  else 0

noncomputable def deltaP4 (M n m : ℕ) : ℝ :=
  ∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m d c

lemma deltaP4Term_nonneg (M n m : ℕ) (d : Fin 4 → Fin (m + 1))
    (c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) : 0 ≤ deltaP4Term M n m d c := by
  unfold deltaP4Term
  dsimp only
  split_ifs
  · let f : ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) → ℝ := fun e =>
      |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
    let e0 : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i) := fun i _ => ⟨0, (p4_prime i).out.pos⟩
    exact le_trans (abs_nonneg _) (le_ciSup (f := f) (Set.finite_range f).bddAbove e0)
  · exact le_rfl

lemma sum_abs_prob_sub_inv_norm_le_deltaP4 (M n m : ℕ)
    (S : Finset ((i : Fin 4) → (ZMod (p4 i))[X]))
    (hS : ∀ D ∈ S, ∀ i, (D i).Monic ∧ (D i).natDegree ≤ m ∧ (D i).coeff 0 ≠ 0) :
    ∑ D ∈ S, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| ≤
      deltaP4 M n m := by
  let toTuple : ((d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i))) →
      ((i : Fin 4) → (ZMod (p4 i))[X]) :=
    fun ⟨d, c⟩ i => polyOf (p4 i) (d i : ℕ) (c i)
  have hinj : Function.Injective toTuple := by
    rintro ⟨d₁, c₁⟩ ⟨d₂, c₂⟩ h
    have hd : d₁ = d₂ := by
      funext i
      have hi := congr_fun h i
      have hdeg := congr_arg Polynomial.natDegree hi
      dsimp only [toTuple] at hdeg
      rw [polyOf_natDegree, polyOf_natDegree] at hdeg
      exact Fin.ext hdeg
    subst hd
    congr 1
    funext i
    exact polyOf_injective (congr_fun h i)
  have hsurj : ∀ D ∈ S, ∃ x, toTuple x = D := by
    intro D hD
    let d : Fin 4 → Fin (m + 1) := fun i => ⟨(D i).natDegree, Nat.lt_succ_iff.mpr (hS D hD i).2.1⟩
    have hc : ∀ i, ∃ ci : Fin (d i : ℕ) → Fin (p4 i), polyOf (p4 i) (d i : ℕ) ci = D i :=
      fun i => exists_polyOf (D i) (hS D hD i).1 rfl
    choose c hc using hc
    exact ⟨⟨d, c⟩, funext hc⟩
  let T : Finset ((d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i))) :=
    Finset.univ.filter (fun x => toTuple x ∈ S)
  have hbij : ∑ D ∈ S, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| =
      ∑ x ∈ T, |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)| := by
    symm
    apply Finset.sum_bij (fun x _ => toTuple x)
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact hinj h
    · intro D hD
      rcases hsurj D hD with ⟨x, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hle_each : ∀ x ∈ T,
      |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)| ≤
        deltaP4Term M n m x.1 x.2 := by
    rintro ⟨d, c⟩ hx
    have hD := hS _ (Finset.mem_filter.mp hx).2
    unfold deltaP4Term
    dsimp only
    rw [if_pos (fun i => (hD i).2.2)]
    let e0 : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i) := fun i _ => ⟨0, (p4_prime i).out.pos⟩
    have hprob_eq : prob M n (fun a => ∀ i, toTuple ⟨d, c⟩ i ∣ A_mod (p4 i) a) =
        (((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
            (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
            ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
              (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
              ∑ j : Fin (d i : ℕ), C ((e0 i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
      unfold prob sampleSpace A_mod
      congr 3
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toTuple, e0]
      simp
    have hnorm_eq : ∏ i, normP (p4 i) (toTuple ⟨d, c⟩ i) = ∏ i, ((p4 i : ℝ) ^ (d i : ℕ)) := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [toTuple]
      rw [normP, polyOf_natDegree]
    rw [hprob_eq, hnorm_eq]
    let f : ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) → ℝ := fun e =>
      |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
    exact le_ciSup (f := f) (Set.finite_range f).bddAbove e0
  calc ∑ x ∈ T, |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)|
      ≤ ∑ x ∈ T, deltaP4Term M n m x.1 x.2 := Finset.sum_le_sum hle_each
    _ ≤ ∑ x : (d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)),
          deltaP4Term M n m x.1 x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => deltaP4Term_nonneg M n m x.1 x.2)
    _ = deltaP4 M n m := by
        rw [Fintype.sum_sigma, deltaP4]

lemma sum_abs_prob_sub_inv_norm_single_le_deltaP4 (M n m : ℕ) (i₀ : Fin 4)
    (S : Finset (ZMod (p4 i₀))[X])
    (hS : ∀ D ∈ S, D.Monic ∧ D.natDegree ≤ m ∧ D.coeff 0 ≠ 0) :
    ∑ D ∈ S, |prob M n (fun a => D ∣ A_mod (p4 i₀) a) - 1 / normP (p4 i₀) D| ≤ deltaP4 M n m := by
  let embed : (ZMod (p4 i₀))[X] → ((i : Fin 4) → (ZMod (p4 i))[X]) :=
    fun D i => if h : i = i₀ then h ▸ D else 1
  have hinj : Function.Injective embed := by
    intro D₁ D₂ h
    have hi := congr_fun h i₀
    simpa [embed] using hi
  have hS' : ∀ E ∈ S.image embed, ∀ i, (E i).Monic ∧ (E i).natDegree ≤ m ∧ (E i).coeff 0 ≠ 0 := by
    intro E hE i
    rcases Finset.mem_image.mp hE with ⟨D, hD, rfl⟩
    dsimp only [embed]
    split_ifs with h
    · subst h; exact hS D hD
    · exact ⟨monic_one, by simp, by simp⟩
  have hbound := sum_abs_prob_sub_inv_norm_le_deltaP4 M n m (S.image embed) hS'
  rw [Finset.sum_image (fun x _ y _ h => hinj h)] at hbound
  refine le_trans (le_of_eq ?_) hbound
  apply Finset.sum_congr rfl
  intro D _
  have h1 : prob M n (fun a => D ∣ A_mod (p4 i₀) a) =
      prob M n (fun a => ∀ i, embed D i ∣ A_mod (p4 i) a) := by
    unfold prob
    congr 3
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hd⟩
      refine ⟨ha, fun i => ?_⟩
      dsimp only [embed]
      split_ifs with h
      · subst h; exact hd
      · exact one_dvd _
    · rintro ⟨ha, hall⟩
      refine ⟨ha, ?_⟩
      have := hall i₀
      simpa [embed] using this
  have h2 : normP (p4 i₀) D = ∏ i, normP (p4 i) (embed D i) := by
    symm
    rw [Finset.prod_eq_single i₀]
    · simp [embed]
    · intro i _ hne
      simp [embed, hne, normP_one]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

lemma deltaP4_mono (M n : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    deltaP4 M n m₁ ≤ deltaP4 M n m₂ := by
  unfold deltaP4
  let emb : (Fin 4 → Fin (m₁ + 1)) → (Fin 4 → Fin (m₂ + 1)) :=
    fun d i => ⟨(d i : ℕ), lt_of_lt_of_le (d i).isLt (Nat.add_le_add_right hm 1)⟩
  have hinj : Function.Injective emb := by
    intro d₁ d₂ h
    funext i
    have hi : (emb d₁ i : ℕ) = (emb d₂ i : ℕ) := congr_arg Fin.val (congr_fun h i)
    exact Fin.ext hi
  have hterm_eq : ∀ d : Fin 4 → Fin (m₁ + 1),
      ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₁ d c =
      ∑ c : (i : Fin 4) → Fin (emb d i : ℕ) → Fin (p4 i), deltaP4Term M n m₂ (emb d) c := by
    intro d; rfl
  have h1 : ∑ d : Fin 4 → Fin (m₁ + 1),
      ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₁ d c =
      ∑ d ∈ Finset.univ.image emb,
        ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₂ d c := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    exact Finset.sum_congr rfl (fun d _ => hterm_eq d)
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun d _ _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n m₂ d c))

lemma alt_sum_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (m.choose (k + 1) : ℝ) = ((m - 1).choose k : ℝ) + ((m - 1).choose (k + 1) : ℝ) := by
      have hm' : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm']
      exact_mod_cast Nat.choose_succ_succ (m - 1) k
    rw [hpascal]
    ring

lemma sum_powerset_filter_le {α : Type*} (T : Finset α) (k : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by
  have hpart : T.powerset.filter (fun S => S.card ≤ k) =
      (Finset.range (k + 1)).biUnion (fun j => T.powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hle⟩; exact ⟨S.card, Nat.lt_succ_iff.mpr hle, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, Nat.lt_succ_iff.mp hj⟩
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    calc ∑ S ∈ T.powersetCard j, (-1 : ℝ) ^ S.card
        = ∑ _S ∈ T.powersetCard j, (-1 : ℝ) ^ j :=
          Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])
      _ = ((T.powersetCard j).card : ℝ) * (-1 : ℝ) ^ j := by simp
      _ = (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by rw [Finset.card_powersetCard, mul_comm]
  · intro j₁ _ j₂ _ hne
    change Disjoint (T.powersetCard j₁) (T.powersetCard j₂)
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

lemma bonferroni_upper {α : Type*} [DecidableEq α] (T : Finset α) (v : ℕ) :
    (if T = ∅ then (1 : ℝ) else 0) ≤
      ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
  by_cases hT : T = ∅
  · subst hT; simp [Finset.filter_singleton]
  · rw [if_neg hT, sum_powerset_filter_le, alt_sum_choose (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))]
    have h1 : (-1 : ℝ) ^ (2 * v) = 1 := by rw [pow_mul]; norm_num
    rw [h1, one_mul]
    exact Nat.cast_nonneg _

lemma bonferroni_lower {α : Type*} [DecidableEq α] (T : Finset α) (v : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card ≤
      (if T = ∅ then (1 : ℝ) else 0) := by
  by_cases hT : T = ∅
  · subst hT; simp [Finset.filter_singleton]
  · rw [if_neg hT, sum_powerset_filter_le, alt_sum_choose (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))]
    have h1 : (-1 : ℝ) ^ (2 * v + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1, neg_one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) ((T.card - 1).choose (2 * v + 1))]

lemma sum_powersetCard_prod_le {α : Type*} (I : Finset α) (x : α → ℝ) (hx : ∀ i ∈ I, 0 ≤ x i) (k : ℕ) :
    ∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i ≤ (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i ≤
        (∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i) * (∑ i ∈ I, x i) := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i =
          ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, ∏ i ∈ S, x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
      rw [hlhs]
      have hrewrite : ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, ∏ i ∈ S, x i =
          ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, (∏ i ∈ S.erase a, x i) * x a := by
        apply Finset.sum_congr rfl; intro S _
        apply Finset.sum_congr rfl; intro a ha
        rw [Finset.prod_erase_mul S x ha]
      rw [hrewrite, Finset.sum_mul]
      have hrhs : ∑ S' ∈ I.powersetCard k, (∏ i ∈ S', x i) * ∑ a ∈ I, x a =
          ∑ S' ∈ I.powersetCard k, ∑ a ∈ I, (∏ i ∈ S', x i) * x a := by
        apply Finset.sum_congr rfl; intro S' _; rw [Finset.mul_sum]
      rw [hrhs]
      have hlhs_sig : ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, (∏ i ∈ S.erase a, x i) * x a =
          ∑ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S), (∏ i ∈ p.1.erase p.2, x i) * x p.2 :=
        Finset.sum_sigma' (I.powersetCard (k + 1)) (fun S => S) (fun S a => (∏ i ∈ S.erase a, x i) * x a)
      have hrhs_sig : ∑ S' ∈ I.powersetCard k, ∑ a ∈ I, (∏ i ∈ S', x i) * x a =
          ∑ q ∈ (I.powersetCard k).sigma (fun _ => I), (∏ i ∈ q.1, x i) * x q.2 :=
        Finset.sum_sigma' (I.powersetCard k) (fun _ => I) (fun S' a => (∏ i ∈ S', x i) * x a)
      rw [hlhs_sig, hrhs_sig]
      let f : ((S : Finset α) × α) → ((S' : Finset α) × α) := fun p => ⟨p.1.erase p.2, p.2⟩
      have hinj : ∀ p₁ ∈ (I.powersetCard (k + 1)).sigma (fun S => S),
          ∀ p₂ ∈ (I.powersetCard (k + 1)).sigma (fun S => S), f p₁ = f p₂ → p₁ = p₂ := by
        rintro ⟨S₁, a₁⟩ h1 ⟨S₂, a₂⟩ h2 hEq
        simp only [Finset.mem_sigma] at h1 h2
        have ha : a₁ = a₂ := congr_arg Sigma.snd hEq
        subst ha
        have hS : S₁.erase a₁ = S₂.erase a₁ := congr_arg Sigma.fst hEq
        have hS' : S₁ = S₂ := by
          rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hS]
        subst hS'; rfl
      have hmaps : ∀ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S),
          f p ∈ (I.powersetCard k).sigma (fun _ => I) := by
        rintro ⟨S, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
        refine ⟨⟨Finset.Subset.trans (Finset.erase_subset a S) hp.1.1, ?_⟩, hp.1.1 hp.2⟩
        rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega
      calc ∑ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S), (∏ i ∈ p.1.erase p.2, x i) * x p.2
          = ∑ q ∈ ((I.powersetCard (k + 1)).sigma (fun S => S)).image f,
              (∏ i ∈ q.1, x i) * x q.2 := by
            rw [Finset.sum_image hinj]
        _ ≤ ∑ q ∈ (I.powersetCard k).sigma (fun _ => I), (∏ i ∈ q.1, x i) * x q.2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              exact hmaps p hp
            · rintro ⟨S', a⟩ hq _
              simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
              exact mul_nonneg (Finset.prod_nonneg (fun i hi => hx i (hq.1.1 hi))) (hx a hq.2)
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [hfac, le_div_iff₀ (by positivity)]
    calc (∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
        = (((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i) * (k.factorial : ℝ) := by ring
      _ ≤ ((∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i) * (∑ i ∈ I, x i)) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ (((∑ i ∈ I, x i) ^ k / (k.factorial : ℝ)) * (∑ i ∈ I, x i)) * (k.factorial : ℝ) := by
          have hsum_nn : 0 ≤ ∑ i ∈ I, x i := Finset.sum_nonneg hx
          have := mul_le_mul_of_nonneg_right ih hsum_nn
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (∑ i ∈ I, x i) ^ (k + 1) := by
          have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
          rw [pow_succ]; field_simp

lemma pow_div_factorial_le_exp_div (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hexp
  have he : Real.exp 1 ^ k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [he, mul_comm]
  exact hexp

lemma rpow_exp_div_four_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (Real.exp 1 / 4) ^ (4 * x) ≤ 1 - x := by
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase_pos : 0 < Real.exp 1 / 4 := by positivity
  have hsq : (Real.exp 1 / 4) ^ 2 ≤ 1 / 2 := by nlinarith [Real.exp_pos 1]
  have hrew : (Real.exp 1 / 4) ^ (4 * x) = ((Real.exp 1 / 4) ^ 2) ^ (2 * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]; congr 1; push_cast; ring
  rw [hrew]
  have h1 : ((Real.exp 1 / 4) ^ 2) ^ (2 * x) ≤ (1 / 2 : ℝ) ^ (2 * x) :=
    Real.rpow_le_rpow (by positivity) hsq (by linarith)
  have h2 : (1 / 2 : ℝ) ^ (2 * x) ≤ 1 - x := by
    have hconv_exp := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 / 2)))
      (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hconv_exp
    have hr : (1 / 2 : ℝ) ^ (2 * x) = Real.exp (2 * x * Real.log (1 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hr]
    linarith
  exact h1.trans h2

lemma brun_main_term_bounds {α : Type*} (I : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i ≤ 1 / 2)
    (v : ℕ) (hv : 4 * ∑ i ∈ I, x i ≤ (2 * v + 1 : ℝ)) :
    0 ≤ ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ∧
    ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ≤
      2 * ∏ i ∈ I, (1 - x i) := by
  let w : Finset α → ℝ := fun T => (∏ i ∈ T, x i) * (∏ i ∈ I \ T, (1 - x i))
  have hw_nn : ∀ T ∈ I.powerset, 0 ≤ w T := by
    intro T hT
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi => hx0 i (Finset.mem_powerset.mp hT hi))
    · exact Finset.prod_nonneg (fun i hi => by linarith [hx1 i (Finset.mem_sdiff.mp hi).1])
  have hexp_subset : ∀ S ∈ I.powerset,
      ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T = ∏ i ∈ S, x i := by
    intro S hS
    have hSI : S ⊆ I := Finset.mem_powerset.mp hS
    have hbij : ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T =
        ∑ U ∈ (I \ S).powerset, (∏ i ∈ S, x i) * ((∏ i ∈ U, x i) * (∏ i ∈ (I \ S) \ U, (1 - x i))) := by
      symm
      apply Finset.sum_bij (fun U _ => S ∪ U)
      · intro U hU
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hSI ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset),
          Finset.subset_union_left⟩
      · intro U₁ hU₁ U₂ hU₂ hEq
        have hd1 : Disjoint S U₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
        have hd2 : Disjoint S U₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
        ext a
        have hmem := Finset.ext_iff.mp hEq a
        simp only [Finset.mem_union] at hmem
        constructor
        · intro ha
          have haS : a ∉ S := fun h => Finset.disjoint_left.mp hd1 h ha
          exact (hmem.mp (Or.inr ha)).resolve_left haS
        · intro ha
          have haS : a ∉ S := fun h => Finset.disjoint_left.mp hd2 h ha
          exact (hmem.mpr (Or.inr ha)).resolve_left haS
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        refine ⟨T \ S, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 le_rfl), ?_⟩
        exact Finset.union_sdiff_of_subset hT.2
      · intro U hU
        have hUI : U ⊆ I \ S := Finset.mem_powerset.mp hU
        have hdisj : Disjoint S U := Finset.disjoint_sdiff.mono_right hUI
        have hsdiff : I \ (S ∪ U) = (I \ S) \ U := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
        dsimp only [w]
        rw [Finset.prod_union hdisj, hsdiff, mul_assoc]
    rw [hbij, ← Finset.mul_sum]
    have hprod_one : ∑ U ∈ (I \ S).powerset, (∏ i ∈ U, x i) * (∏ i ∈ (I \ S) \ U, (1 - x i)) = 1 := by
      have := Finset.prod_add (fun i => x i) (fun i => 1 - x i) (I \ S)
      simp only [add_sub_cancel, Finset.prod_const_one] at this
      exact this.symm
    rw [hprod_one, mul_one]
  have hswap : ∀ k : ℕ,
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
      ∑ T ∈ I.powerset, w T * ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card := by
    intro k
    calc ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i
        = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T * (-1 : ℝ) ^ S.card := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [← Finset.sum_mul, hexp_subset S (Finset.mem_filter.mp hS).1, mul_comm]
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            ∑ T ∈ I.powerset, if S ⊆ T then w T * (-1 : ℝ) ^ S.card else 0 := by
          apply Finset.sum_congr rfl
          intro S _; rw [Finset.sum_filter]
      _ = ∑ T ∈ I.powerset, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            if S ⊆ T then w T * (-1 : ℝ) ^ S.card else 0 := Finset.sum_comm
      _ = ∑ T ∈ I.powerset, w T * ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
          · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (Finset.mem_powerset.mp hT), hcard⟩, hST⟩
  have hprod_eq : ∑ T ∈ I.powerset, w T * (if T = ∅ then (1 : ℝ) else 0) = ∏ i ∈ I, (1 - x i) := by
    rw [Finset.sum_eq_single ∅]
    · simp [w]
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (Finset.empty_mem_powerset I) h
  have hge_prod : ∏ i ∈ I, (1 - x i) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i := by
    rw [← hprod_eq, hswap (2 * v)]
    exact Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (bonferroni_upper T v) (hw_nn T hT))
  have hle_prod_odd :
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ≤
      ∏ i ∈ I, (1 - x i) := by
    rw [← hprod_eq, hswap (2 * v + 1)]
    exact Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (bonferroni_lower T v) (hw_nn T hT))
  have hdiff :
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i -
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
      ∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i := by
    have hsplit : I.powerset.filter (fun S => S.card ≤ 2 * v + 1) =
        I.powerset.filter (fun S => S.card ≤ 2 * v) ∪ I.powersetCard (2 * v + 1) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSI, hle⟩
        by_cases h2v : S.card ≤ 2 * v
        · exact Or.inl ⟨hSI, h2v⟩
        · exact Or.inr ⟨hSI, by omega⟩
      · rintro (⟨hSI, hle⟩ | ⟨hSI, heq⟩)
        · exact ⟨hSI, by omega⟩
        · exact ⟨hSI, by omega⟩
    have hdisj : Disjoint (I.powerset.filter (fun S => S.card ≤ 2 * v)) (I.powersetCard (2 * v + 1)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_powersetCard.mp h2).2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hodd : ∑ S ∈ I.powersetCard (2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
        -(∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2, pow_succ, pow_mul]
      norm_num
    rw [hodd]; ring
  have hrem : ∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i ≤ ∏ i ∈ I, (1 - x i) := by
    set k := 2 * v + 1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hS_nn : 0 ≤ ∑ i ∈ I, x i := Finset.sum_nonneg hx0
    have h1 := sum_powersetCard_prod_le I x hx0 k
    have h2 : (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 / 4) ^ k := by
      have hfac := pow_div_factorial_le_exp_div k
      calc (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ)
          ≤ (∑ i ∈ I, x i) ^ k / ((k : ℝ) / Real.exp 1) ^ k := by
            apply div_le_div_of_nonneg_left (pow_nonneg hS_nn k) (by positivity) hfac
        _ = (Real.exp 1 * (∑ i ∈ I, x i) / (k : ℝ)) ^ k := by
            rw [← div_pow]; congr 1; field_simp
        _ ≤ (Real.exp 1 / 4) ^ k := by
            apply pow_le_pow_left₀ (by positivity)
            rw [div_le_div_iff₀ hk_pos (by norm_num)]
            have : 4 * ∑ i ∈ I, x i ≤ (k : ℝ) := by exact_mod_cast hv
            nlinarith [Real.exp_pos 1]
    have h3 : (Real.exp 1 / 4) ^ k ≤ ∏ i ∈ I, (1 - x i) := by
      have hbase_le : Real.exp 1 / 4 ≤ 1 := by
        linarith [Real.exp_one_lt_d9]
      have hbase_pos : 0 < Real.exp 1 / 4 := by positivity
      calc (Real.exp 1 / 4) ^ k
          = (Real.exp 1 / 4) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
        _ ≤ (Real.exp 1 / 4) ^ (4 * ∑ i ∈ I, x i) :=
            Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le (by exact_mod_cast hv)
        _ = (Real.exp 1 / 4) ^ (∑ i ∈ I, 4 * x i) := by rw [Finset.mul_sum]
        _ = ∏ i ∈ I, (Real.exp 1 / 4) ^ (4 * x i) := Real.rpow_sum_of_pos hbase_pos _ _
        _ ≤ ∏ i ∈ I, (1 - x i) :=
            Finset.prod_le_prod (fun i _ => Real.rpow_nonneg hbase_pos.le _)
              (fun i hi => rpow_exp_div_four_le_one_sub (hx0 i hi) (hx1 i hi))
    exact h1.trans (h2.trans h3)
  refine ⟨le_trans (Finset.prod_nonneg (fun i hi => by linarith [hx1 i hi])) hge_prod, ?_⟩
  linarith

lemma prod_irred_dvd_iff {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) {Q : (ZMod p)[X]} :
    (∏ f ∈ S, f) ∣ Q ↔ ∀ f ∈ S, f ∣ Q := by
  constructor
  · intro h f hf
    exact (Finset.dvd_prod_of_mem _ hf).trans h
  · intro h
    apply Finset.prod_dvd_of_coprime _ h
    intro f hf g hg hne
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hS f hf).2).coprime_iff_not_dvd.mpr fun hdvd =>
      hne (Polynomial.eq_of_monic_of_associated (hS f hf).1 (hS g hg).1
        (((hS g hg).2.dvd_iff.mp hdvd).resolve_left (hS f hf).2.not_isUnit).symm)

lemma brun_sieve_single {M n p m v : ℕ} [Fact p.Prime] (hM : 1 ≤ M) (_hn : 1 ≤ n)
    {B : (ZMod p)[X]} (hB : B.Monic) (I : Finset (ZMod p)[X]) (hI : I ⊆ IrredLe p m)
    (hv : 4 * ∑ f ∈ I, 1 / normP p f ≤ (2 * v + 1 : ℝ)) :
    prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ≤
      (2 / normP p B) * (∏ f ∈ I, (1 - 1 / normP p f)) +
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
  have hI_irred : ∀ f ∈ I, f.Monic ∧ Irreducible f := fun f hf =>
    ⟨(mem_IrredLe.mp (hI hf)).1, (mem_IrredLe.mp (hI hf)).2.2.2.1⟩
  have hI_x0 : ∀ f ∈ I, 0 ≤ 1 / normP p f := fun f _ => div_nonneg zero_le_one (normP_nonneg f)
  have hI_x1 : ∀ f ∈ I, 1 / normP p f ≤ 1 / 2 := fun f hf => by
    have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI hf)).2.1
    rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  have hpt : ∀ a ∈ sampleSpace M n,
      (if B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a) then (1 : ℝ) else 0) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) := by
    intro a _
    by_cases hBA : B ∣ A_mod p a
    · rcases hBA with ⟨Q, hQ⟩
      let T := I.filter (fun f => f ∣ Q)
      have hiff_empty : (B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ↔ T = ∅ := by
        simp only [T, Finset.filter_eq_empty_iff, hQ, mul_dvd_mul_iff_left hB.ne_zero, dvd_mul_right, true_and]
      have hiff_S : ∀ S ∈ I.powerset, (B * (∏ f ∈ S, f) ∣ A_mod p a) ↔ S ⊆ T := by
        intro S hS
        rw [hQ, mul_dvd_mul_iff_left hB.ne_zero,
          prod_irred_dvd_iff (fun f hf => hI_irred f (Finset.mem_powerset.mp hS hf))]
        simp only [T, Finset.subset_iff, Finset.mem_filter]
        exact ⟨fun h f hf => ⟨Finset.mem_powerset.mp hS hf, h f hf⟩, fun h f hf => (h hf).2⟩
      have hlhs : (if B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a) then (1 : ℝ) else 0) =
          (if T = ∅ then (1 : ℝ) else 0) := if_congr hiff_empty rfl rfl
      rw [hlhs]
      have hrhs : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
          ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
        have h1 : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
            ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              if S ⊆ T then (-1 : ℝ) ^ S.card else 0 := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [if_congr (hiff_S S (Finset.mem_filter.mp hS).1) rfl rfl]
          split_ifs <;> ring
        rw [h1, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
        · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (Finset.filter_subset _ _), hcard⟩, hST⟩
      rw [hrhs]
      exact bonferroni_upper T v
    · have hnot : ∀ S, ¬ (B * (∏ f ∈ S, f) ∣ A_mod p a) := fun S h => hBA ((dvd_mul_right B _).trans h)
      simp [hBA, hnot]
  have hprob_sum : ∀ Q : (Fin n → Fin (M + 1)) → Prop,
      prob M n Q = (∑ a ∈ sampleSpace M n, if Q a then (1 : ℝ) else 0) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro Q
    unfold prob
    rw [Finset.sum_boole]
  have havg : prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) := by
    rw [hprob_sum]
    have hsum_le := Finset.sum_le_sum hpt
    have hswap_sum : ∑ a ∈ sampleSpace M n, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
        ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * ∑ a ∈ sampleSpace M n, (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _; rw [Finset.mul_sum]
    calc _ ≤ (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              (-1 : ℝ) ^ S.card * ∑ a ∈ sampleSpace M n, (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0)) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
            rw [← hswap_sum]
            apply div_le_div_of_nonneg_right _ hden_pos.le
            convert hsum_le
      _ = _ := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro S _; rw [mul_div_assoc, ← hprob_sum]
  have hsplit : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) ≤
      (1 / normP p B) * (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) +
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hnorm : 1 / normP p (B * ∏ f ∈ S, f) = (1 / normP p B) * ∏ f ∈ S, (1 / normP p f) := by
      have hprod_ne : (∏ f ∈ S, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf =>
        (hI_irred f (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hf)).1.ne_zero)
      rw [normP_mul hB.ne_zero hprod_ne,
        normP_prod S (fun f => f) (fun f hf => (hI_irred f (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hf)).1.ne_zero)]
      simp only [one_div, mul_inv, Finset.prod_inv_distrib]
    have htri : (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) -
        (-1 : ℝ) ^ S.card * (1 / normP p (B * ∏ f ∈ S, f)) ≤
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
      calc _ = (-1 : ℝ) ^ S.card * (prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)) := by ring
        _ ≤ |(-1 : ℝ) ^ S.card * (prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f))| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hrew_prod : (1 / normP p B) * ((-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) =
        (-1 : ℝ) ^ S.card * (1 / normP p B * ∏ f ∈ S, (1 / normP p f)) := by ring
    rw [hrew_prod, hnorm]
    rw [hnorm] at htri
    linarith
  have hmain := (brun_main_term_bounds I (fun f => 1 / normP p f) hI_x0 hI_x1 v hv).2
  have hmain_mul : (1 / normP p B) * (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) ≤
      (2 / normP p B) * ∏ f ∈ I, (1 - 1 / normP p f) := by
    have h1 := mul_le_mul_of_nonneg_left hmain (div_nonneg zero_le_one (normP_nonneg B))
    have h2 : (1 / normP p B) * (2 * ∏ f ∈ I, (1 - 1 / normP p f)) =
        (2 / normP p B) * ∏ f ∈ I, (1 - 1 / normP p f) := by ring
    linarith
  linarith

lemma brun_sieve_p4 {M n m v : ℕ} (hM : 1 ≤ M) (_hn : 1 ≤ n)
    {B : (i : Fin 4) → (ZMod (p4 i))[X]} (hB : ∀ i, (B i).Monic)
    (I : (i : Fin 4) → Finset (ZMod (p4 i))[X]) (hI : ∀ i, I i ⊆ IrredLe (p4 i) m)
    (hv : ∀ i, 4 * ∑ f ∈ I i, 1 / normP (p4 i) f ≤ (2 * v + 1 : ℝ)) :
    prob M n (fun a => ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ≤
      (16 / ∏ i, normP (p4 i) (B i)) * (∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f)) +
      ∑ S ∈ Fintype.piFinset (fun i : Fin 4 => (I i).powerset.filter (fun s => s.card ≤ 2 * v)),
        |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
  let Pset : Finset ((i : Fin 4) → Finset (ZMod (p4 i))[X]) :=
    Fintype.piFinset (fun i : Fin 4 => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  have hpt : ∀ a ∈ sampleSpace M n,
      (if ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) ≤
      ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
    intro a _
    have hprod_ind :
        (if ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) =
        ∏ i : Fin 4, (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) := by
      by_cases h : ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)
      · rw [if_pos h]; symm; exact Finset.prod_eq_one (fun i _ => if_pos (h i))
      · rw [if_neg h]
        have ⟨i, hi⟩ : ∃ i, ¬ (B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) :=
          not_forall.mp h
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    have hprod_each : ∀ i : Fin 4,
        (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) ≤
        ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
      intro i
      by_cases hBA : B i ∣ A_mod (p4 i) a
      · rcases hBA with ⟨Q, hQ⟩
        let T := (I i).filter (fun f => f ∣ Q)
        have hiff_empty : (B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ↔ T = ∅ := by
          simp only [T, Finset.filter_eq_empty_iff, hQ, mul_dvd_mul_iff_left (hB i).ne_zero, dvd_mul_right, true_and]
        have hI_irred : ∀ f ∈ I i, f.Monic ∧ Irreducible f := fun f hf =>
          ⟨(mem_IrredLe.mp (hI i hf)).1, (mem_IrredLe.mp (hI i hf)).2.2.2.1⟩
        have hiff_S : ∀ s ∈ (I i).powerset, (B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a) ↔ s ⊆ T := by
          intro s hs
          rw [hQ, mul_dvd_mul_iff_left (hB i).ne_zero,
            prod_irred_dvd_iff (fun f hf => hI_irred f (Finset.mem_powerset.mp hs hf))]
          simp only [T, Finset.subset_iff, Finset.mem_filter]
          exact ⟨fun h f hf => ⟨Finset.mem_powerset.mp hs hf, h f hf⟩, fun h f hf => (h hf).2⟩
        rw [if_congr hiff_empty rfl rfl]
        have hrhs : ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
              (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
            ∑ s ∈ T.powerset.filter (fun s => s.card ≤ 2 * v), (-1 : ℝ) ^ s.card := by
          have h1 : ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
                (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
              ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
                if s ⊆ T then (-1 : ℝ) ^ s.card else 0 := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [if_congr (hiff_S s (Finset.mem_filter.mp hs).1) rfl rfl]
            split_ifs <;> ring
          rw [h1, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
          · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (Finset.filter_subset _ _), hcard⟩, hST⟩
        rw [hrhs]
        exact bonferroni_upper T v
      · have hnot : ∀ s, ¬ (B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a) := fun s h => hBA ((dvd_mul_right (B i) _).trans h)
        simp [hBA, hnot]
    rw [hprod_ind]
    calc ∏ i : Fin 4, (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0)
        ≤ ∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
            (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) :=
          Finset.prod_le_prod (fun i _ => by split_ifs <;> norm_num) (fun i _ => hprod_each i)
      _ = ∑ S ∈ Pset, ∏ i : Fin 4,
            ((-1 : ℝ) ^ (S i).card * (if B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0)) :=
          Finset.prod_univ_sum (fun i => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
            (fun i s => (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0))
      _ = ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
            (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.prod_mul_distrib]
          congr 1
          by_cases h : ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a
          · rw [if_pos h]; exact Finset.prod_eq_one (fun i _ => if_pos (h i))
          · rw [if_neg h]
            rcases not_forall.mp h with ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hprob_sum : ∀ Q : (Fin n → Fin (M + 1)) → Prop,
      prob M n Q = (∑ a ∈ sampleSpace M n, if Q a then (1 : ℝ) else 0) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro Q; unfold prob; rw [Finset.sum_boole]
  have havg : prob M n (fun a => ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ≤
      ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) := by
    rw [hprob_sum]
    have hsum_le := Finset.sum_le_sum hpt
    have hswap : ∑ a ∈ sampleSpace M n, ∑ S ∈ Pset,
          (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) * (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
        ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ∑ a ∈ sampleSpace M n, (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun S _ => (Finset.mul_sum _ _ _).symm)
    calc _ ≤ (∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
              ∑ a ∈ sampleSpace M n, (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0)) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
            rw [← hswap]; apply div_le_div_of_nonneg_right _ hden_pos.le; convert hsum_le
      _ = _ := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun S _ => by
              rw [mul_div_assoc, hprob_sum]
              congr 2
              apply Finset.sum_congr rfl; intro a _; split_ifs <;> rfl)
  have hsplit : ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) ≤
      (1 / ∏ i, normP (p4 i) (B i)) *
        (∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)) +
      ∑ S ∈ Pset, |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
        1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
    rw [Finset.prod_univ_sum (fun i => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
        (fun i s => (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hnorm : 1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f) =
        (1 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ S i, (1 / normP (p4 i) f) := by
      have hfactor : ∀ i : Fin 4,
          normP (p4 i) (B i * ∏ f ∈ S i, f) = normP (p4 i) (B i) * ∏ f ∈ S i, normP (p4 i) f := by
        intro i
        have hSi : S i ⊆ I i := Finset.mem_powerset.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hS) i)).1
        have hne : ∀ f ∈ S i, f ≠ 0 := fun f hf => (mem_IrredLe.mp (hI i (hSi hf))).1.ne_zero
        rw [normP_mul (hB i).ne_zero (Finset.prod_ne_zero_iff.mpr hne), normP_prod (S i) (fun f => f) hne]
      simp only [hfactor, Finset.prod_mul_distrib, one_div, mul_inv, Finset.prod_inv_distrib]
    have hsign : |∏ i : Fin 4, (-1 : ℝ) ^ (S i).card| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun i _ => by rw [abs_pow, abs_neg, abs_one, one_pow])
    have htri : (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          (prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
            1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)) ≤
        |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
      calc _ ≤ |(∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
              (prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
                1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f))| := le_abs_self _
        _ = _ := by rw [abs_mul, hsign, one_mul]
    rw [Finset.prod_mul_distrib]
    have hrew : (1 / ∏ i, normP (p4 i) (B i)) * ((∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ∏ i : Fin 4, ∏ f ∈ S i, (1 / normP (p4 i) f)) =
        (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ((1 / ∏ i, normP (p4 i) (B i)) * ∏ i : Fin 4, ∏ f ∈ S i, (1 / normP (p4 i) f)) := by ring
    rw [hrew, ← hnorm]
    linarith
  have hmain_prod : ∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
        (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f) ≤
      16 * ∏ i : Fin 4, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by
    have h16 : (16 : ℝ) = ∏ _i : Fin 4, (2 : ℝ) := by norm_num
    rw [h16, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro i _
      exact (brun_main_term_bounds (I i) (fun f => 1 / normP (p4 i) f)
        (fun f _ => div_nonneg zero_le_one (normP_nonneg f))
        (fun f hf => by
          have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI i hf)).2.1
          rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith)
        v (hv i)).1
    · intro i _
      exact (brun_main_term_bounds (I i) (fun f => 1 / normP (p4 i) f)
        (fun f _ => div_nonneg zero_le_one (normP_nonneg f))
        (fun f hf => by
          have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI i hf)).2.1
          rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith)
        v (hv i)).2
  have hmain_mul : (1 / ∏ i, normP (p4 i) (B i)) *
        (∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)) ≤
      (16 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by
    have hnn : 0 ≤ 1 / ∏ i, normP (p4 i) (B i) :=
      div_nonneg zero_le_one (Finset.prod_nonneg (fun i _ => normP_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hmain_prod hnn
    have h2 : (1 / ∏ i, normP (p4 i) (B i)) * (16 * ∏ i : Fin 4, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f)) =
        (16 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by ring
    linarith
  linarith

lemma card_MonicPoly_dvd {p j : ℕ} [Fact p.Prime] {G : (ZMod p)[X]} (hG : G.Monic) (hdeg : G.natDegree ≤ j) :
    ((MonicPoly p j).filter (fun F => G ∣ F)).card = p ^ (j - G.natDegree) := by
  rw [← card_MonicPoly p (j - G.natDegree)]
  symm
  refine Finset.card_bij (fun Q _ => G * Q) ?_ ?_ ?_
  · intro Q hQ
    rcases mem_MonicPoly.mp hQ with ⟨hQm, hQd⟩
    rw [Finset.mem_filter, mem_MonicPoly]
    refine ⟨⟨hG.mul hQm, ?_⟩, dvd_mul_right G Q⟩
    rw [Polynomial.natDegree_mul hG.ne_zero hQm.ne_zero, hQd]
    omega
  · intro Q₁ _ Q₂ _ hEq
    exact mul_left_cancel₀ hG.ne_zero hEq
  · intro F hF
    rw [Finset.mem_filter, mem_MonicPoly] at hF
    rcases hF with ⟨⟨hFm, hFd⟩, ⟨Q, rfl⟩⟩
    have hQne : Q ≠ 0 := right_ne_zero_of_mul hFm.ne_zero
    have hQm : Q.Monic := by
      have hlc := hFm.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hG.leadingCoeff, one_mul] at hlc
      exact hlc
    have hQd : Q.natDegree = j - G.natDegree := by
      rw [Polynomial.natDegree_mul hG.ne_zero hQne] at hFd
      omega
    exact ⟨Q, mem_MonicPoly.mpr ⟨hQm, hQd⟩, rfl⟩

lemma card_rough_MonicPoly_le {p j m v : ℕ} [Fact p.Prime]
    (hv : 4 * ∑ f ∈ IrredLe p m, 1 / normP p f ≤ (2 * v + 1 : ℝ))
    (hj : 2 * v * m ≤ j) :
    (((MonicPoly p j).filter (IsRough m)).card : ℝ) / (p : ℝ) ^ j ≤
      2 * ∏ f ∈ IrredLe p m, (1 - 1 / normP p f) := by
  set I := IrredLe p m
  have hI_irred : ∀ f ∈ I, f.Monic ∧ Irreducible f := fun f hf =>
    ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1⟩
  have hI_x0 : ∀ f ∈ I, 0 ≤ 1 / normP p f := fun f _ => div_nonneg zero_le_one (normP_nonneg f)
  have hI_x1 : ∀ f ∈ I, 1 / normP p f ≤ 1 / 2 := fun f hf => by
    have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
    rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
  have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) j
  have hpt : ∀ F ∈ MonicPoly p j,
      (if IsRough m F then (1 : ℝ) else 0) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) := by
    intro F hF
    have hFm : F.Monic := (mem_MonicPoly.mp hF).1
    let T := I.filter (fun f => f ∣ F)
    have hiff_empty : IsRough m F ↔ T = ∅ := by
      rw [isRough_iff_not_dvd_IrredLe hFm]
      simp only [T, Finset.filter_eq_empty_iff]; rfl
    have hiff_S : ∀ S ∈ I.powerset, ((∏ f ∈ S, f) ∣ F) ↔ S ⊆ T := by
      intro S hS
      rw [prod_irred_dvd_iff (fun f hf => hI_irred f (Finset.mem_powerset.mp hS hf))]
      simp only [T, Finset.subset_iff, Finset.mem_filter]
      exact ⟨fun h f hf => ⟨Finset.mem_powerset.mp hS hf, h f hf⟩, fun h f hf => (h hf).2⟩
    rw [if_congr hiff_empty rfl rfl]
    have hrhs : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
        ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
      have h1 : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
          ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            if S ⊆ T then (-1 : ℝ) ^ S.card else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [if_congr (hiff_S S (Finset.mem_filter.mp hS).1) rfl rfl]
        split_ifs <;> ring
      rw [h1, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
      · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (Finset.filter_subset _ _), hcard⟩, hST⟩
    rw [hrhs]
    exact bonferroni_upper T v
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_boole] at hsum_le
  have hswap : ∑ F ∈ MonicPoly p j, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (((MonicPoly p j).filter (fun F => (∏ f ∈ S, f) ∣ F)).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _; rw [← Finset.mul_sum, Finset.sum_boole]
  rw [hswap] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le hpj_pos.le
  rw [Finset.sum_div] at hdiv
  have heq_main : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (((MonicPoly p j).filter (fun F => (∏ f ∈ S, f) ∣ F)).card : ℝ) / (p : ℝ) ^ j =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f) := by
    apply Finset.sum_congr rfl
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSI, hScard⟩
    have hSI' : S ⊆ I := Finset.mem_powerset.mp hSI
    have hmon : (∏ f ∈ S, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hI_irred f (hSI' hf)).1)
    have hdeg_le : (∏ f ∈ S, f).natDegree ≤ j := by
      rw [Polynomial.natDegree_prod _ _ (fun f hf => (hI_irred f (hSI' hf)).1.ne_zero)]
      calc ∑ f ∈ S, f.natDegree
          ≤ ∑ _f ∈ S, m := Finset.sum_le_sum (fun f hf => (mem_IrredLe.mp (hSI' hf)).2.2.1)
        _ = S.card * m := by simp
        _ ≤ 2 * v * m := Nat.mul_le_mul_right m hScard
        _ ≤ j := hj
    rw [card_MonicPoly_dvd hmon hdeg_le, mul_div_assoc]
    congr 1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hpow : ((p ^ (j - (∏ f ∈ S, f).natDegree) : ℕ) : ℝ) / (p : ℝ) ^ j =
        1 / normP p (∏ f ∈ S, f) := by
      rw [Nat.cast_pow, normP, div_eq_div_iff hpj_pos.ne' (pow_pos hp_pos _).ne', one_mul, ← pow_add,
        Nat.sub_add_cancel hdeg_le]
    rw [hpow, normP_prod S (fun f => f) (fun f hf => (hI_irred f (hSI' hf)).1.ne_zero)]
    simp only [one_div, Finset.prod_inv_distrib]
  rw [heq_main] at hdiv
  exact hdiv.trans (brun_main_term_bounds I (fun f => 1 / normP p f) hI_x0 hI_x1 v hv).2

lemma sum_inv_normP_le_euler_prod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p)[X])
    (hI : ∀ f ∈ I, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree)
    (S : Finset (ZMod p)[X])
    (hS : ∀ B ∈ S, B.Monic ∧ ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ I) :
    ∑ B ∈ S, 1 / normP p B ≤ (∏ f ∈ I, (1 - 1 / normP p f))⁻¹ := by
  let N := S.sup Polynomial.natDegree
  have hgeom : ∀ f ∈ I,
      ∑ k ∈ Finset.range (N + 1), (1 / normP p f) ^ k ≤ (1 - 1 / normP p f)⁻¹ := by
    intro f hf
    have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
    have hx1 : 1 / normP p f < 1 := by
      have h2 := two_le_normP_of_pos_deg (hI f hf).2.2
      rw [div_lt_one (normP_pos f)]; linarith
    rw [geom_sum_eq hx1.ne, inv_eq_one_div]
    have hsub_pos : 0 < 1 - 1 / normP p f := by linarith
    have hpow_nn : 0 ≤ (1 / normP p f) ^ (N + 1) := pow_nonneg hx0 _
    have hrew : ((1 / normP p f) ^ (N + 1) - 1) / (1 / normP p f - 1) =
        (1 - (1 / normP p f) ^ (N + 1)) / (1 - 1 / normP p f) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
  have hprod_le : ∏ f ∈ I, ∑ k ∈ Finset.range (N + 1), (1 / normP p f) ^ k ≤
      (∏ f ∈ I, (1 - 1 / normP p f))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod (fun f _ => Finset.sum_nonneg (fun k _ => pow_nonneg (div_nonneg zero_le_one (normP_nonneg f)) k)) hgeom
  refine le_trans ?_ hprod_le
  rw [← Finset.prod_coe_sort I, Finset.prod_univ_sum (fun _ : I => Finset.range (N + 1)) (fun f k => (1 / normP p f.1) ^ k)]
  let box : Finset ((f : I) → ℕ) := Fintype.piFinset (fun _ : I => Finset.range (N + 1))
  let toPoly : ((f : I) → ℕ) → (ZMod p)[X] := fun e => ∏ f : I, f.1 ^ (e f)
  have hnf_exp : ∀ e : (f : I) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e) =
        ∑ f : I, Multiset.replicate (e f) f.1 := by
    intro e
    have h1 : toPoly e = (∑ f : I, Multiset.replicate (e f) f.1).prod := by
      rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases Multiset.mem_sum.mp hJ with ⟨f, _, hJf⟩
    rw [Multiset.eq_of_mem_replicate hJf]
    exact ⟨(hI f.1 f.2).1, (hI f.1 f.2).2.1⟩
  have hinj : Function.Injective toPoly := by
    intro e₁ e₂ hEq
    have hms := congr_arg UniqueFactorizationMonoid.normalizedFactors hEq
    rw [hnf_exp e₁, hnf_exp e₂] at hms
    funext f
    have hc := congr_arg (Multiset.count f.1) hms
    simp only [Multiset.count_sum'] at hc
    rw [Finset.sum_eq_single f (fun g _ hne => by rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single f (fun g _ hne => by rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (Finset.mem_univ _) h)] at hc
    simpa using hc
  have hterm : ∀ e : (f : I) → ℕ, ∏ f : I, (1 / normP p f.1) ^ (e f) = 1 / normP p (toPoly e) := by
    intro e
    dsimp only [toPoly]
    rw [normP_prod Finset.univ (fun f : I => f.1 ^ (e f)) (fun f _ => pow_ne_zero _ (hI f.1 f.2).1.ne_zero)]
    simp only [one_div, Finset.prod_inv_distrib, normP, Polynomial.natDegree_pow, inv_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro f _
    rw [← pow_mul, mul_comm]
  have hsub : S ⊆ box.image toPoly := by
    intro B hB
    rcases hS B hB with ⟨hBm, hBfac⟩
    let e : (f : I) → ℕ := fun f => (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro f
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hcnt_le : e f ≤ B.natDegree := by
        have hpow_dvd : f.1 ^ (e f) ∣ B := by
          rw [← normalizedFactors_prod_of_monic hBm]
          have hrep : Multiset.replicate (e f) f.1 ≤ UniqueFactorizationMonoid.normalizedFactors B :=
            Multiset.le_iff_count.mpr (fun J => by
              by_cases hJ : J = f.1
              · subst hJ; simp [e]
              · rw [Multiset.count_replicate, if_neg (Ne.symm hJ)]; exact Nat.zero_le _)
          simpa using Multiset.prod_dvd_prod_of_le hrep
        have hdeg := Polynomial.natDegree_le_of_dvd hpow_dvd hBm.ne_zero
        rw [Polynomial.natDegree_pow] at hdeg
        have hfd1 := (hI f.1 f.2).2.2
        nlinarith
      exact hcnt_le.trans (Finset.le_sup (f := Polynomial.natDegree) hB)
    · have h1 : toPoly e = (∑ f : I, Multiset.replicate (e f) f.1).prod := by
        rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
      rw [h1]
      have hms : ∑ f : I, Multiset.replicate (e f) f.1 = UniqueFactorizationMonoid.normalizedFactors B := by
        ext J
        rw [Multiset.count_sum']
        by_cases hJ : J ∈ I
        · rw [Finset.sum_eq_single ⟨J, hJ⟩]
          · simp [e]
          · intro f _ hne
            rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
            Multiset.count_eq_zero.mpr (fun hmem => hJ (hBfac J hmem))
          rw [h0]
          apply Finset.sum_eq_zero
          intro f _
          rw [Multiset.count_replicate, if_neg (fun (h : f.1 = J) => hJ (h ▸ f.2))]
      rw [hms, normalizedFactors_prod_of_monic hBm]
  calc ∑ B ∈ S, 1 / normP p B
      ≤ ∑ B ∈ box.image toPoly, 1 / normP p B :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => div_nonneg zero_le_one (normP_nonneg B))
    _ = ∑ e ∈ box, 1 / normP p (toPoly e) :=
        Finset.sum_image (fun e₁ _ e₂ _ h => hinj h)
    _ = ∑ e ∈ box, ∏ f : I, (1 / normP p f.1) ^ (e f) :=
        Finset.sum_congr rfl (fun e _ => (hterm e).symm)

lemma prod_one_sub_inv_normP_le (p m : ℕ) [Fact p.Prime] :
    ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) ≤ 2 / (m + 1 : ℝ) := by
  have hI_all : ∀ f ∈ IrredLeAll p m, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree := fun f hf =>
    ⟨(mem_IrredLeAll.mp hf).1, (mem_IrredLeAll.mp hf).2.2.2, (mem_IrredLeAll.mp hf).2.1⟩
  have hS_monic : ∀ B ∈ MonicPolyLe p m, B.Monic ∧
      ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ IrredLeAll p m := by
    intro B hB
    rcases mem_MonicPolyLe.mp hB with ⟨hBm, hBdeg⟩
    refine ⟨hBm, fun f hf => mem_IrredLeAll.mpr ?_⟩
    have hfm := monic_of_mem_normalizedFactors hf
    have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
    have hfd1 : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hunit : IsUnit f := by
        rw [Polynomial.isUnit_iff_degree_eq_zero]
        exact (Polynomial.degree_eq_natDegree hfi.ne_zero).trans (by simp [h0])
      exact hfi.not_isUnit hunit
    have hfd_le : f.natDegree ≤ m :=
      (Polynomial.natDegree_le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf) hBm.ne_zero).trans hBdeg
    exact ⟨hfm, hfd1, hfd_le, hfi⟩
  have heuler := sum_inv_normP_le_euler_prod (IrredLeAll p m) hI_all (MonicPolyLe p m) hS_monic
  have hsum_monic : ∑ B ∈ MonicPolyLe p m, 1 / normP p B = (m + 1 : ℝ) := by
    rw [MonicPolyLe, Finset.sum_biUnion]
    · calc ∑ d ∈ Finset.range (m + 1), ∑ B ∈ MonicPoly p d, 1 / normP p B
          = ∑ d ∈ Finset.range (m + 1), (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro d _
            have h1 : ∑ B ∈ MonicPoly p d, 1 / normP p B = ((MonicPoly p d).card : ℝ) / (p : ℝ) ^ d := by
              rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_congr rfl (fun B hB => by rw [one_div, normP, (mem_MonicPoly.mp hB).2])
            rw [h1, card_MonicPoly, Nat.cast_pow, div_self (pow_ne_zero d (Nat.cast_pos.mpr (Fact.out : p.Prime).pos).ne')]
        _ = (m + 1 : ℝ) := by simp
    · intro d₁ _ d₂ _ hne
      change Disjoint (MonicPoly p d₁) (MonicPoly p d₂)
      rw [Finset.disjoint_left]
      intro f h1 h2
      exact hne ((mem_MonicPoly.mp h1).2.symm.trans (mem_MonicPoly.mp h2).2)
  rw [hsum_monic] at heuler
  have hprod_all_pos : 0 < ∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I) := by
    apply Finset.prod_pos
    intro I hI
    have h2 := two_le_normP_of_pos_deg (mem_IrredLeAll.mp hI).2.1
    have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
    linarith
  have hinv_all : ∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I) ≤ 1 / (m + 1 : ℝ) := by
    rw [one_div, ← inv_inv (∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I))]
    exact inv_anti₀ (show (0 : ℝ) < (m : ℝ) + 1 by positivity) heuler
  by_cases hm : m = 0
  · subst hm
    have : IrredLe p 0 = ∅ := by
      ext f; simp only [mem_IrredLe, Finset.notMem_empty, iff_false]; omega
    rw [this]; norm_num
  · have hX_mem : (X : (ZMod p)[X]) ∈ IrredLeAll p m := by
      rw [mem_IrredLeAll]
      exact ⟨monic_X, by simp, by rw [Polynomial.natDegree_X]; exact Nat.one_le_iff_ne_zero.mpr hm, irreducible_X⟩
    have hX_not : (X : (ZMod p)[X]) ∉ IrredLe p m := by
      rw [mem_IrredLe]; simp
    have hins : IrredLeAll p m = insert (X : (ZMod p)[X]) (IrredLe p m) := by
      ext f
      simp only [Finset.mem_insert, mem_IrredLe]
      constructor
      · intro hf
        by_cases hc0 : f.coeff 0 = 0
        · left
          rcases mem_IrredLeAll.mp hf with ⟨hfm, _, _, hfi⟩
          by_contra hne
          exact (irred_ne_X_iff_coeff_zero_ne hfm hfi).mp hne hc0
        · right
          rcases mem_IrredLeAll.mp hf with ⟨hfm, h1, h2, hfi⟩
          exact ⟨hfm, h1, h2, hfi, hc0⟩
      · rintro (rfl | ⟨hfm, h1, h2, hfi, _⟩)
        · exact hX_mem
        · exact mem_IrredLeAll.mpr ⟨hfm, h1, h2, hfi⟩
    rw [hins, Finset.prod_insert hX_not] at hinv_all
    have hX_factor : (1 / 2 : ℝ) ≤ 1 - 1 / normP p (X : (ZMod p)[X]) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hnormX : normP p (X : (ZMod p)[X]) = p := by simp [normP]
      rw [hnormX]
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hprod_nn : 0 ≤ ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) := by
      apply Finset.prod_nonneg
      intro I hI
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
      have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
      linarith
    have hmul : (1 / 2 : ℝ) * ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) ≤ 1 / (m + 1 : ℝ) :=
      (mul_le_mul_of_nonneg_right hX_factor hprod_nn).trans hinv_all
    have h2 : 2 / (m + 1 : ℝ) = 2 * (1 / (m + 1 : ℝ)) := by ring
    linarith

lemma sum_weighted_smooth_le_euler_prod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p)[X])
    (hI : ∀ f ∈ I, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree)
    (S : Finset (ZMod p)[X])
    (hS : ∀ B ∈ S, B.Monic ∧ ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ I)
    (w_pp : (ZMod p)[X] → ℕ → ℝ)
    (_hw0 : ∀ f ∈ I, w_pp f 0 = 1)
    (hw_nn : ∀ f ∈ I, ∀ k : ℕ, 0 ≤ w_pp f k)
    (U : (ZMod p)[X] → ℝ)
    (hU : ∀ f ∈ I, ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), w_pp f k ≤ U f) :
    ∑ B ∈ S, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) ≤
      ∏ f ∈ I, U f := by
  let N := S.sup Polynomial.natDegree
  have hprod_le : ∏ f ∈ I, ∑ k ∈ Finset.range (N + 1), w_pp f k ≤ ∏ f ∈ I, U f :=
    Finset.prod_le_prod
      (fun f hf => Finset.sum_nonneg (fun k _ => hw_nn f hf k))
      (fun f hf => hU f hf N)
  refine le_trans ?_ hprod_le
  rw [← Finset.prod_coe_sort I,
    Finset.prod_univ_sum (fun _ : I => Finset.range (N + 1)) (fun f k => w_pp f.1 k)]
  let box : Finset ((f : I) → ℕ) := Fintype.piFinset (fun _ : I => Finset.range (N + 1))
  let toPoly : ((f : I) → ℕ) → (ZMod p)[X] := fun e => ∏ f : I, f.1 ^ (e f)
  have hnf_exp : ∀ e : (f : I) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e) =
        ∑ f : I, Multiset.replicate (e f) f.1 := by
    intro e
    have h1 : toPoly e = (∑ f : I, Multiset.replicate (e f) f.1).prod := by
      rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases Multiset.mem_sum.mp hJ with ⟨f, _, hJf⟩
    rw [Multiset.eq_of_mem_replicate hJf]
    exact ⟨(hI f.1 f.2).1, (hI f.1 f.2).2.1⟩
  have hcnt_exp : ∀ (e : (f : I) → ℕ) (f : I),
      (UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f.1 = e f := by
    intro e f
    rw [hnf_exp e, Multiset.count_sum']
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hne
      rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinj : Function.Injective toPoly := by
    intro e₁ e₂ hEq
    funext f
    have := congr_arg (fun g => (UniqueFactorizationMonoid.normalizedFactors g).count f.1) hEq
    rwa [hcnt_exp e₁ f, hcnt_exp e₂ f] at this
  have hsub : S ⊆ box.image toPoly := by
    intro B hB
    rcases hS B hB with ⟨hBm, hBfac⟩
    let e : (f : I) → ℕ := fun f => (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro f
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hcnt_le : e f ≤ B.natDegree := by
        have hpow_dvd : f.1 ^ (e f) ∣ B := by
          rw [← normalizedFactors_prod_of_monic hBm]
          have hrep : Multiset.replicate (e f) f.1 ≤ UniqueFactorizationMonoid.normalizedFactors B :=
            Multiset.le_iff_count.mpr (fun J => by
              by_cases hJ : J = f.1
              · subst hJ; simp [e]
              · rw [Multiset.count_replicate, if_neg (Ne.symm hJ)]; exact Nat.zero_le _)
          simpa using Multiset.prod_dvd_prod_of_le hrep
        have hdeg := Polynomial.natDegree_le_of_dvd hpow_dvd hBm.ne_zero
        rw [Polynomial.natDegree_pow] at hdeg
        have hfd1 := (hI f.1 f.2).2.2
        nlinarith
      exact hcnt_le.trans (Finset.le_sup (f := Polynomial.natDegree) hB)
    · have h1 : toPoly e = (∑ f : I, Multiset.replicate (e f) f.1).prod := by
        rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
      rw [h1]
      have hms : ∑ f : I, Multiset.replicate (e f) f.1 = UniqueFactorizationMonoid.normalizedFactors B := by
        ext J
        rw [Multiset.count_sum']
        by_cases hJ : J ∈ I
        · rw [Finset.sum_eq_single ⟨J, hJ⟩]
          · simp [e]
          · intro f _ hne
            rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
            Multiset.count_eq_zero.mpr (fun hmem => hJ (hBfac J hmem))
          rw [h0]
          apply Finset.sum_eq_zero
          intro f _
          rw [Multiset.count_replicate, if_neg (fun (h : f.1 = J) => hJ (h ▸ f.2))]
      rw [hms, normalizedFactors_prod_of_monic hBm]
  have hwt_nn : ∀ B : (ZMod p)[X],
      0 ≤ ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := fun B =>
    Finset.prod_nonneg (fun f hf => hw_nn f hf _)
  calc ∑ B ∈ S, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f)
      ≤ ∑ B ∈ box.image toPoly, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => hwt_nn B)
    _ = ∑ e ∈ box, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f) :=
        Finset.sum_image (fun e₁ _ e₂ _ h => hinj h)
    _ = ∑ e ∈ box, ∏ f : I, w_pp f.1 (e f) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.prod_coe_sort I]
        exact Finset.prod_congr rfl (fun f _ => by rw [hcnt_exp e f])

lemma mem_IrredLe_of_isSmooth {p m : ℕ} [Fact p.Prime] {B f : (ZMod p)[X]}
    (hB : IsSmooth m B) (hf : f ∈ UniqueFactorizationMonoid.normalizedFactors B) :
    f ∈ IrredLe p m := by
  have hfm := monic_of_mem_normalizedFactors hf
  have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
  have hfd1 : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have hunit : IsUnit f := by
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact (Polynomial.degree_eq_natDegree hfi.ne_zero).trans (by simp [h0])
    exact hfi.not_isUnit hunit
  exact mem_IrredLe.mpr ⟨hfm, hfd1, (hB.2 f hf).2, hfi, (hB.2 f hf).1⟩

lemma natDegree_eq_sum_count_of_isSmooth {p m : ℕ} [Fact p.Prime] {B : (ZMod p)[X]}
    (hB : IsSmooth m B) :
    B.natDegree = ∑ f ∈ IrredLe p m,
      (UniqueFactorizationMonoid.normalizedFactors B).count f * f.natDegree := by
  have hprod : B = ∏ f ∈ IrredLe p m, f ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
    conv_lhs => rw [← normalizedFactors_prod_of_monic hB.1]
    have h1 : ∏ f ∈ IrredLe p m, f ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) =
        (∑ f ∈ IrredLe p m, Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors B).count f) f).prod := by
      rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
    rw [h1]
    congr 1
    ext J
    rw [Multiset.count_sum']
    by_cases hJ : J ∈ IrredLe p m
    · rw [Finset.sum_eq_single J]
      · simp
      · intro f _ hne; rw [Multiset.count_replicate, if_neg hne]
      · intro h; exact absurd hJ h
    · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
        Multiset.count_eq_zero.mpr (fun hmem => hJ (mem_IrredLe_of_isSmooth hB hmem))
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro f hf
      rw [Multiset.count_replicate, if_neg (fun (h : f = J) => hJ (h ▸ hf))]
  conv_lhs => rw [hprod]
  rw [Polynomial.natDegree_prod _ _ (fun f hf => pow_ne_zero _ (mem_IrredLe.mp hf).1.ne_zero)]
  apply Finset.sum_congr rfl
  intro f _
  rw [Polynomial.natDegree_pow]

lemma exists_smooth_divisor_near {p m K : ℕ} [Fact p.Prime] {S : (ZMod p)[X]}
    (hS : IsSmooth m S) (hdeg : K < S.natDegree) :
    ∃ D : (ZMod p)[X], IsSmooth m D ∧ D ∣ S ∧ K < D.natDegree + m ∧ D.natDegree ≤ K := by
  let cands := (monicDivisors S).filter (fun D => D.natDegree ≤ K)
  have h1_mem : (1 : (ZMod p)[X]) ∈ cands := by
    rw [Finset.mem_filter, mem_monicDivisors hS.1]
    exact ⟨⟨monic_one, one_dvd S⟩, by simp⟩
  have hne : cands.Nonempty := ⟨1, h1_mem⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image cands Polynomial.natDegree hne
  rcases Finset.mem_filter.mp hDmem with ⟨hDdiv, hDle⟩
  rcases (mem_monicDivisors hS.1).mp hDdiv with ⟨hDm, ⟨Q, hQ⟩⟩
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hS.1.ne_zero)
  have hQm : Q.Monic := by
    have hlc := hS.1.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hDm.leadingCoeff, one_mul] at hlc
    exact hlc
  have hQdeg_pos : 0 < Q.natDegree := by
    have hSdeg : S.natDegree = D.natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hDm.ne_zero hQne]
    omega
  have hQ_nf_ne : UniqueFactorizationMonoid.normalizedFactors Q ≠ 0 := by
    intro h0
    have hQ1 : Q = 1 := by
      have := normalizedFactors_prod_of_monic hQm
      rw [h0, Multiset.prod_zero] at this
      exact this.symm
    rw [hQ1] at hQdeg_pos; simp at hQdeg_pos
  obtain ⟨I, hI⟩ := Multiset.exists_mem_of_ne_zero hQ_nf_ne
  have hI_S : I ∈ UniqueFactorizationMonoid.normalizedFactors S := by
    rw [hQ, normalizedFactors_mul_of_monic hDm hQm]
    exact Multiset.mem_add.mpr (Or.inr hI)
  have hIm := monic_of_mem_normalizedFactors hI
  have hIdeg_le : I.natDegree ≤ m := (hS.2 I hI_S).2
  have hID_dvd : D * I ∣ S := by
    rw [hQ]
    exact mul_dvd_mul_left D (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)
  have hID_gt : K < (D * I).natDegree := by
    by_contra hle
    push Not at hle
    have hID_mem : D * I ∈ cands := by
      rw [Finset.mem_filter, mem_monicDivisors hS.1]
      exact ⟨⟨hDm.mul hIm, hID_dvd⟩, hle⟩
    have hmax := hDmax (D * I) hID_mem
    rw [Polynomial.natDegree_mul hDm.ne_zero hIm.ne_zero] at hmax
    have hIdeg_pos : 1 ≤ I.natDegree := (mem_IrredLe.mp (mem_IrredLe_of_isSmooth hS hI_S)).2.1
    omega
  have hD_smooth : IsSmooth m D := by
    refine ⟨hDm, fun f hf => hS.2 f ?_⟩
    rw [hQ, normalizedFactors_mul_of_monic hDm hQm]
    exact Multiset.mem_add.mpr (Or.inl hf)
  rw [Polynomial.natDegree_mul hDm.ne_zero hIm.ne_zero] at hID_gt
  exact ⟨D, hD_smooth, ⟨Q, hQ⟩, by omega, hDle⟩

lemma prob_deg_smoothPart_gt_le {M n m : ℕ} (i₀ : Fin 4) {C u : ℝ}
    (hC : 1 ≤ C) (hmC : 4 * C ≤ (m : ℝ)) (hu : 2 ≤ u) :
    prob M n (fun a => u * (m : ℝ) < ((smoothPart m (A_mod (p4 i₀) a)).natDegree : ℝ)) ≤
      Real.exp (Real.exp C + C + 23) * (m : ℝ) * Real.exp (-C * u) +
        deltaP4 M n ⌊u * (m : ℝ)⌋₊ := by
  set p := p4 i₀
  set K := ⌊u * (m : ℝ)⌋₊
  have hm_pos : 1 ≤ m := by
    have : (4 : ℝ) ≤ m := by linarith
    exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set S := (MonicPolyLe p K).filter (fun D => IsSmooth m D ∧ (u - 1) * (m : ℝ) < (D.natDegree : ℝ))
  have hsub_ev : ∀ a ∈ sampleSpace M n,
      u * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ) →
      ∃ D ∈ S, D ∣ A_mod p a := by
    intro a _ hgt
    have hKlt : K < (smoothPart m (A_mod p a)).natDegree := by
      have hKle : (K : ℝ) ≤ u * (m : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast lt_of_le_of_lt hKle hgt
    obtain ⟨D, hDs, hDdvd, hDnear, hDle⟩ :=
      exists_smooth_divisor_near (isSmooth_smoothPart m (A_mod p a)) hKlt
    have hD_dvd_A : D ∣ A_mod p a := by
      calc D ∣ smoothPart m (A_mod p a) := hDdvd
        _ ∣ A_mod p a := by
            have hmul := smoothPart_mul_roughPart m (A_mod_monic p a)
            exact ⟨roughPart m (A_mod p a), hmul.symm⟩
    have hDgt : (u - 1) * (m : ℝ) < (D.natDegree : ℝ) := by
      have h1 : u * (m : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (K : ℝ) + 1 ≤ (D.natDegree : ℝ) + (m : ℝ) := by exact_mod_cast hDnear
      linarith
    exact ⟨D, Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨hDs.1, hDle⟩, hDs, hDgt⟩, hD_dvd_A⟩
  have hunion : prob M n (fun a => u * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)) ≤
      ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) :=
    (prob_mono M n hsub_ev).trans (prob_bUnion_le M n S (fun D a => D ∣ A_mod p a))
  have herr_split : ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) ≤
      (∑ D ∈ S, 1 / normP p D) + deltaP4 M n K := by
    have htri : ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) ≤
        (∑ D ∈ S, 1 / normP p D) +
        ∑ D ∈ S, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro D _
      linarith [le_abs_self (prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D)]
    have hS_ok : ∀ D ∈ S, D.Monic ∧ D.natDegree ≤ K ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hDM, hDs, _⟩
      exact ⟨hDs.1, (mem_MonicPolyLe.mp hDM).2, coeff_zero_ne_of_isSmooth hDs⟩
    linarith [sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K i₀ S hS_ok]
  have hrankin : ∑ D ∈ S, 1 / normP p D ≤
      Real.exp (-C * (u - 1)) * ∑ D ∈ S, Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro D hD
    have hDgt : (u - 1) * (m : ℝ) < (D.natDegree : ℝ) := (Finset.mem_filter.mp hD).2.2
    have hexp_ge : 1 ≤ Real.exp (-C * (u - 1)) * Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hdiv : u - 1 < (D.natDegree : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_rpos).mpr hDgt
      have hmul_div : C * (D.natDegree : ℝ) / (m : ℝ) = C * ((D.natDegree : ℝ) / (m : ℝ)) := mul_div_assoc _ _ _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (div_nonneg zero_le_one (normP_nonneg D))
    have hrew : Real.exp (-C * (u - 1)) * Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) * (1 / normP p D) =
        Real.exp (-C * (u - 1)) * (Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D) := by ring
    linarith
  let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k =>
    (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ k
  have hratio_lt : ∀ f ∈ IrredLe p m,
      Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f ≤ (3 / 4 : ℝ) := by
    intro f hf
    have hd1 : 1 ≤ f.natDegree := (mem_IrredLe.mp hf).2.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hbase : Real.exp (C / (m : ℝ)) / (p : ℝ) ≤ 3 / 4 := by
      have hcm : C / (m : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hm_rpos]; linarith
      have hexp14 : Real.exp (C / (m : ℝ)) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr hcm
      have hexp_lt : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
        have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg ((Real.exp (1 / 4 : ℝ)) ^ 2 - 9 / 4)]
      calc Real.exp (C / (m : ℝ)) / (p : ℝ)
          ≤ (3 / 2) / 2 := div_le_div₀ (by norm_num) (hexp14.trans hexp_lt) (by norm_num) hp2
        _ = 3 / 4 := by norm_num
    have hpow_eq : Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f =
        (Real.exp (C / (m : ℝ)) / (p : ℝ)) ^ f.natDegree := by
      rw [div_pow, ← Real.exp_nat_mul, normP]; congr 2; ring
    rw [hpow_eq]
    calc (Real.exp (C / (m : ℝ)) / (p : ℝ)) ^ f.natDegree
        ≤ (3 / 4 : ℝ) ^ f.natDegree := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (3 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
      _ = 3 / 4 := pow_one _
  let U : (ZMod p)[X] → ℝ := fun f => (1 - Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f)⁻¹
  have heuler := sum_weighted_smooth_le_euler_prod (IrredLe p m)
    (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
    S (fun D hD => ⟨(Finset.mem_filter.mp hD).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (Finset.mem_filter.mp hD).2.1 hf⟩)
    w_pp (fun _ _ => pow_zero _) (fun f _ k => pow_nonneg (div_nonneg (Real.exp_pos _).le (normP_nonneg f)) k)
    U (fun f hf N => by
      have hx1 : Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f < 1 :=
        lt_of_le_of_lt (hratio_lt f hf) (by norm_num)
      dsimp only [w_pp, U]
      rw [geom_sum_eq hx1.ne, inv_eq_one_div]
      have hsub_pos : 0 < 1 - Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f := by linarith
      have hrew : ((Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1) - 1) /
          (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f - 1) =
          (1 - (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1)) /
          (1 - Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew]
      have hpow_nn : 0 ≤ (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1) :=
        pow_nonneg (div_nonneg (Real.exp_pos _).le (normP_nonneg f)) (N + 1)
      exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le)
  have hwt_eq : ∑ D ∈ S, Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D =
      ∑ D ∈ S, ∏ f ∈ IrredLe p m, w_pp f ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
    apply Finset.sum_congr rfl
    intro D hD
    have hDs : IsSmooth m D := (Finset.mem_filter.mp hD).2.1
    have hdeg_eq := natDegree_eq_sum_count_of_isSmooth hDs
    have hnum : Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) =
        ∏ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ))) ^
          ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
      rw [hdeg_eq, Nat.cast_sum, Finset.mul_sum, Finset.sum_div, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro f _
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hden : normP p D =
        ∏ f ∈ IrredLe p m, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
      rw [normP, hdeg_eq, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro f _
      rw [normP, ← pow_mul, mul_comm]
    rw [hnum, hden, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun f _ => (div_pow _ _ _).symm)
  have hU_bound : ∏ f ∈ IrredLe p m, U f ≤ Real.exp (Real.exp C + 23) * (m : ℝ) := by
    have hU_exp : ∀ f ∈ IrredLe p m,
        U f ≤ Real.exp (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
          4 * (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := by
      intro f hf
      set x := Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f
      have hx0 : 0 ≤ x := div_nonneg (Real.exp_pos _).le (normP_nonneg f)
      have hx34 : x ≤ 3 / 4 := hratio_lt f hf
      have h1x : 0 < 1 - x := by linarith
      have hinv : U f = 1 / (1 - x) := by simp [U, x, one_div]
      rw [hinv, ← Real.exp_log (div_pos one_pos h1x)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1x)
      have halg : 1 / (1 - x) - 1 ≤ x + 4 * x ^ 2 := by
        have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
        rw [h1, div_le_iff₀ h1x]
        nlinarith
      linarith
    have hprod_exp : ∏ f ∈ IrredLe p m, U f ≤
        Real.exp (∑ f ∈ IrredLe p m, Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
          4 * ∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := by
      calc ∏ f ∈ IrredLe p m, U f
          ≤ ∏ f ∈ IrredLe p m, Real.exp (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
              4 * (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) :=
            Finset.prod_le_prod (fun f hf => inv_nonneg.mpr (by linarith [hratio_lt f hf])) hU_exp
        _ = Real.exp (∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
              4 * (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2)) := (Real.exp_sum _ _).symm
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hsum1 : ∑ f ∈ IrredLe p m, Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f ≤
        Real.log m + Real.exp C := by
      have hsub : IrredLe p m ⊆ IrredLeAll p m := Finset.filter_subset _ _
      calc ∑ f ∈ IrredLe p m, Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f
          ≤ ∑ f ∈ IrredLeAll p m, Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => div_nonneg (Real.exp_pos _).le (normP_nonneg f))
        _ = ∑ d ∈ Finset.Icc 1 m, ∑ f ∈ IrredPoly p d, Real.exp (C * (d : ℝ) / (m : ℝ)) / normP p f := by
            rw [IrredLeAll, Finset.sum_biUnion]
            · apply Finset.sum_congr rfl; intro d _
              exact Finset.sum_congr rfl (fun f hf => by rw [(mem_IrredPoly.mp hf).2.1])
            · intro d₁ _ d₂ _ hne
              change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
              rw [Finset.disjoint_left]
              intro f h1 h2; exact hne ((mem_IrredPoly.mp h1).2.1.symm.trans (mem_IrredPoly.mp h2).2.1)
        _ ≤ ∑ d ∈ Finset.Icc 1 m, Real.exp (C * (d : ℝ) / (m : ℝ)) / (d : ℝ) := by
            apply Finset.sum_le_sum; intro d hd
            have h1 : ∑ f ∈ IrredPoly p d, Real.exp (C * (d : ℝ) / (m : ℝ)) / normP p f =
                Real.exp (C * (d : ℝ) / (m : ℝ)) * ∑ f ∈ IrredPoly p d, 1 / normP p f := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun f _ => by ring)
            rw [h1]
            have hmul := mul_le_mul_of_nonneg_left (sum_inv_normP_IrredPoly_le p d (Finset.mem_Icc.mp hd).1)
              (Real.exp_pos (C * (d : ℝ) / (m : ℝ))).le
            rwa [mul_one_div] at hmul
        _ ≤ ∑ d ∈ Finset.Icc 1 m, ((1 : ℝ) / (d : ℝ) + (Real.exp C - 1) / (m : ℝ)) := by
            apply Finset.sum_le_sum; intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
            have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
            have ht0 : 0 ≤ (d : ℝ) / (m : ℝ) := by positivity
            have ht1 : (d : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_rpos).mpr (by exact_mod_cast hdm)
            have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ C)
              (show 0 ≤ 1 - (d : ℝ) / (m : ℝ) by linarith) ht0 (by ring)
            simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
            have harg : (d : ℝ) / (m : ℝ) * C = C * (d : ℝ) / (m : ℝ) := by ring
            rw [harg] at hconv
            have hdiv := div_le_div_of_nonneg_right hconv hd_pos.le
            have hrhs_eq : (1 - (d : ℝ) / (m : ℝ) + (d : ℝ) / (m : ℝ) * Real.exp C) / (d : ℝ) =
                1 / (d : ℝ) + (Real.exp C - 1) / (m : ℝ) := by field_simp; ring
            linarith
        _ = (∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ)) + (Real.exp C - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            field_simp
        _ ≤ (1 + Real.log m) + (Real.exp C - 1) := by linarith [harmonic_le_one_add_log m hm_pos]
        _ = Real.log m + Real.exp C := by ring
    have hsum2 : 4 * ∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 ≤ 23 := by
      have hsub : IrredLe p m ⊆ IrredLeAll p m := Finset.filter_subset _ _
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hbase2 : Real.exp (2 * C / (m : ℝ)) / (p : ℝ) ≤ 17 / 20 := by
        have hcm : 2 * C / (m : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hm_rpos]; linarith
        have hexp12 : Real.exp (2 * C / (m : ℝ)) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hcm
        have hexp_lt : Real.exp (1 / 2 : ℝ) ≤ 17 / 10 := by
          have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc Real.exp (2 * C / (m : ℝ)) / (p : ℝ)
            ≤ (17 / 10) / 2 := div_le_div₀ (by norm_num) (hexp12.trans hexp_lt) (by norm_num) hp2
          _ = 17 / 20 := by norm_num
      have hsum_le : ∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 ≤
          ∑ d ∈ Finset.Icc 1 m, (17 / 20 : ℝ) ^ d := by
        calc ∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2
            ≤ ∑ f ∈ IrredLeAll p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => sq_nonneg _)
          _ = ∑ d ∈ Finset.Icc 1 m, ∑ f ∈ IrredPoly p d, (Real.exp (C * (d : ℝ) / (m : ℝ)) / normP p f) ^ 2 := by
              rw [IrredLeAll, Finset.sum_biUnion]
              · apply Finset.sum_congr rfl; intro d _
                exact Finset.sum_congr rfl (fun f hf => by rw [(mem_IrredPoly.mp hf).2.1])
              · intro d₁ _ d₂ _ hne
                change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
                rw [Finset.disjoint_left]
                intro f h1 h2; exact hne ((mem_IrredPoly.mp h1).2.1.symm.trans (mem_IrredPoly.mp h2).2.1)
          _ ≤ ∑ d ∈ Finset.Icc 1 m, (17 / 20 : ℝ) ^ d := by
              apply Finset.sum_le_sum; intro d hd
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by linarith) d
              have h1 : ∑ f ∈ IrredPoly p d, (Real.exp (C * (d : ℝ) / (m : ℝ)) / normP p f) ^ 2 =
                  ((IrredPoly p d).card : ℝ) * ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                apply Finset.sum_congr rfl; intro f hf
                rw [div_pow, normP, (mem_IrredPoly.mp hf).2.1]
              rw [h1]
              have hc := card_IrredPoly_le p d hd1
              have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
              have hpow2 : (Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d =
                  (Real.exp (2 * C / (m : ℝ)) / (p : ℝ)) ^ d := by
                rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring
              calc ((IrredPoly p d).card : ℝ) * ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2)
                  ≤ ((p : ℝ) ^ d / (d : ℝ)) * ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2) := by gcongr
                _ = ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d) / (d : ℝ) := by field_simp
                _ ≤ ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d) / 1 := by gcongr
                _ = (Real.exp (2 * C / (m : ℝ)) / (p : ℝ)) ^ d := by rw [div_one, hpow2]
                _ ≤ (17 / 20 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase2 d
      have hgeom : ∑ d ∈ Finset.Icc 1 m, (17 / 20 : ℝ) ^ d ≤ 17 / 3 := by
        have hstep : ∀ k : ℕ, ∑ d ∈ Finset.Icc 1 k, (17 / 20 : ℝ) ^ d =
            (17 / 3 : ℝ) * (1 - (17 / 20 : ℝ) ^ k) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ih]; ring
        rw [hstep m]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) m]
      linarith
    calc ∏ f ∈ IrredLe p m, U f
        ≤ Real.exp (Real.log m + Real.exp C + 23) :=
          hprod_exp.trans (Real.exp_le_exp.mpr (by linarith))
      _ = Real.exp (Real.exp C + 23) * Real.exp (Real.log m) := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (Real.exp C + 23) * (m : ℝ) := by rw [Real.exp_log hm_rpos]
  have hmain : ∑ D ∈ S, 1 / normP p D ≤ Real.exp (Real.exp C + C + 23) * (m : ℝ) * Real.exp (-C * u) := by
    calc ∑ D ∈ S, 1 / normP p D
        ≤ Real.exp (-C * (u - 1)) * (Real.exp (Real.exp C + 23) * (m : ℝ)) := by
          rw [hwt_eq] at hrankin
          exact hrankin.trans (mul_le_mul_of_nonneg_left (heuler.trans hU_bound) (Real.exp_pos _).le)
      _ = Real.exp (Real.exp C + C + 23) * (m : ℝ) * Real.exp (-C * u) := by
          calc Real.exp (-C * (u - 1)) * (Real.exp (Real.exp C + 23) * (m : ℝ))
              = (Real.exp (-C * (u - 1)) * Real.exp (Real.exp C + 23)) * (m : ℝ) := by ring
            _ = (Real.exp (Real.exp C + C + 23) * Real.exp (-C * u)) * (m : ℝ) := by
                congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ = Real.exp (Real.exp C + C + 23) * (m : ℝ) * Real.exp (-C * u) := by ring
  linarith

lemma mem_normalizedFactors_of_monic_dvd {p : ℕ} [Fact p.Prime] {f D : (ZMod p)[X]}
    (hfm : f.Monic) (hfi : Irreducible f) (hDm : D.Monic) (hdvd : f ∣ D) :
    f ∈ UniqueFactorizationMonoid.normalizedFactors D := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hDm.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hfm.leadingCoeff, one_mul] at hlc
    exact hlc
  rw [hQ, normalizedFactors_mul_of_monic hfm hQm,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hfi, hfm.normalize_eq_self]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self f))

lemma card_factorizations_squarefree_le {p : ℕ} [Fact p.Prime] (D : (ZMod p)[X]) (hD : D.Monic)
    (T : Finset ((ZMod p)[X] × Finset (ZMod p)[X]))
    (hT : ∀ x ∈ T, x.1.Monic ∧ (∀ f ∈ x.2, f.Monic ∧ Irreducible f) ∧ x.1 * (∏ f ∈ x.2, f) = D) :
    T.card ≤ 2 ^ omegaP D := by
  let S := (UniqueFactorizationMonoid.normalizedFactors D).toFinset
  have hmaps : ∀ x ∈ T, x.2 ∈ S.powerset := by
    intro x hx
    rcases hT x hx with ⟨hBm, hIr, hEq⟩
    rw [Finset.mem_powerset]
    intro f hf
    rw [Multiset.mem_toFinset]
    have hdvd : f ∣ D := by
      rw [← hEq]
      exact (Finset.dvd_prod_of_mem (fun g => g) hf).trans (dvd_mul_left _ _)
    exact mem_normalizedFactors_of_monic_dvd (hIr f hf).1 (hIr f hf).2 hD hdvd
  have hinj : ∀ x₁ ∈ T, ∀ x₂ ∈ T, x₁.2 = x₂.2 → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hEq2
    rcases hT x₁ hx₁ with ⟨_, hIr1, hEq1⟩
    rcases hT x₂ hx₂ with ⟨_, _, hEq2'⟩
    have hne : (∏ f ∈ x₁.2, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (hIr1 f hf).1.ne_zero)
    have hB : x₁.1 = x₂.1 := mul_right_cancel₀ hne (hEq1.trans (hEq2 ▸ hEq2').symm)
    exact Prod.ext hB hEq2
  calc T.card ≤ S.powerset.card := Finset.card_le_card_of_injOn Prod.snd hmaps (fun x₁ hx₁ x₂ hx₂ h => hinj x₁ hx₁ x₂ hx₂ h)
    _ = 2 ^ omegaP D := by rw [Finset.card_powerset, omegaP]

lemma omega_rem_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    let p := p4 i₀
    let K := ⌈3 * (1 + Real.log m)⌉₊
    let cands (j : ℕ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
      ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product
        ((IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0))
      |>.filter (fun BJ => (BJ.1 * BJ.2).natDegree ≤ K_deg)
    let v (j : ℕ) : ℕ := ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ)⌉₊
    ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
          |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  intro p K cands v
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ Real.log m := by
    have h200 : Real.exp 5 ≤ (m : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 5) h200
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h => by
    have hle : 3 * (1 + Real.log m) ≤ (K : ℝ) := Nat.le_ceil _
    rw [h, Nat.cast_zero] at hle; linarith
  have hRem_j : ∀ j ∈ Finset.Icc 1 m,
      ∑ BJ ∈ cands j, ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
        |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
    intro j hj
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    let Pj := (cands j).product ((IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j))
    let toD : ((ZMod p)[X] × (ZMod p)[X]) × Finset (ZMod p)[X] → (ZMod p)[X] :=
      fun x => x.1.1 * x.1.2 * ∏ f ∈ x.2, f
    rw [← Finset.sum_product']
    have hfiber' : ∑ x ∈ Pj, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| =
        ∑ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) *
          |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := toD) (fun x hx => Finset.mem_image_of_mem toD hx)]
      apply Finset.sum_congr rfl; intro D _
      calc ∑ x ∈ Pj.filter (fun x => toD x = D), |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)|
          = ∑ _x ∈ Pj.filter (fun x => toD x = D), |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
            Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    change ∑ x ∈ Pj, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| ≤ _
    rw [hfiber']
    have hcard_fiber : ∀ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) ≤ (2 * m : ℝ) ^ 7 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x0, hx0, rfl⟩
      have hx0_p := Finset.mem_product.mp hx0
      have hx0_BJ := Finset.mem_product.mp (Finset.mem_filter.mp hx0_p.1).1
      have hB0_m : x0.1.1.Monic := (Finset.mem_filter.mp hx0_BJ.1).2.1.1
      have hB0_om : omegaP x0.1.1 = K - 1 := (Finset.mem_filter.mp hx0_BJ.1).2.2
      have hJ0_m : x0.1.2.Monic := (mem_IrredPoly.mp (Finset.mem_filter.mp hx0_BJ.2).1).1
      have hJ0_i : Irreducible x0.1.2 := (mem_IrredPoly.mp (Finset.mem_filter.mp hx0_BJ.2).1).2.2
      have hS0_p := Finset.mem_filter.mp hx0_p.2
      have hS0_ir : ∀ f ∈ x0.2, f.Monic ∧ Irreducible f := fun f hf =>
        ⟨(mem_IrredLe.mp (Finset.mem_powerset.mp hS0_p.1 hf)).1,
         (mem_IrredLe.mp (Finset.mem_powerset.mp hS0_p.1 hf)).2.2.2.1⟩
      have hG0_m : (∏ f ∈ x0.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hS0_ir f hf).1)
      have hD_m : (toD x0).Monic := (hB0_m.mul hJ0_m).mul hG0_m
      have hom_J0 : omegaP x0.1.2 = 1 := by
        unfold omegaP
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hJ0_i, hJ0_m.normalize_eq_self]
        simp
      have hom_G0 : omegaP (∏ f ∈ x0.2, f) ≤ x0.2.card := by
        unfold omegaP
        have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ x0.2, f) = x0.2.val := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
          exact normalizedFactors_of_monic_prod x0.2.val (fun f hf => hS0_ir f hf)
        rw [hnf]
        exact Multiset.toFinset_card_le x0.2.val
      have hom_D_le : omegaP (toD x0) ≤ K + 2 * v j := by
        change omegaP (x0.1.1 * x0.1.2 * ∏ f ∈ x0.2, f) ≤ K + 2 * v j
        have h1 := omegaP_mul_le (hB0_m.mul hJ0_m) hG0_m
        have h2 := omegaP_mul_le hB0_m hJ0_m
        omega
      have hfib_le : (Pj.filter (fun x => toD x = toD x0)).card ≤ omegaP (toD x0) * 2 ^ omegaP (toD x0) := by
        let nfD := (UniqueFactorizationMonoid.normalizedFactors (toD x0)).toFinset
        let mapJS : (((ZMod p)[X] × (ZMod p)[X]) × Finset (ZMod p)[X]) → (ZMod p)[X] × Finset (ZMod p)[X] :=
          fun x => (x.1.2, x.2)
        have hinj : Set.InjOn mapJS (Pj.filter (fun x => toD x = toD x0)) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := (Finset.mem_filter.mp hx₁).1
          have h2 := (Finset.mem_filter.mp hx₂).1
          have heq1 := (Finset.mem_filter.mp hx₁).2
          have heq2 := (Finset.mem_filter.mp hx₂).2
          change (x₁.1.2, x₁.2) = (x₂.1.2, x₂.2) at hEq
          rcases Prod.mk.inj hEq with ⟨hJeq, hSeq⟩
          have hJ1m : x₁.1.2.Monic := (mem_IrredPoly.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1).2).1).1
          have hG1m : (∏ f ∈ x₁.2, f).Monic := monic_prod_of_monic _ _ (fun f hf =>
            (mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).1 hf)).1)
          have hne : (x₁.1.2 * ∏ f ∈ x₁.2, f) ≠ 0 := (hJ1m.mul hG1m).ne_zero
          have hBeq : x₁.1.1 = x₂.1.1 := mul_right_cancel₀ hne (by
            calc x₁.1.1 * (x₁.1.2 * ∏ f ∈ x₁.2, f) = toD x₁ := (mul_assoc _ _ _).symm
              _ = toD x₂ := heq1.trans heq2.symm
              _ = x₂.1.1 * (x₁.1.2 * ∏ f ∈ x₁.2, f) := by change x₂.1.1 * x₂.1.2 * ∏ f ∈ x₂.2, f = _; rw [← hJeq, ← hSeq]; exact mul_assoc _ _ _)
          exact Prod.ext (Prod.ext hBeq hJeq) hSeq
        have hmaps : ∀ x ∈ Pj.filter (fun x => toD x = toD x0), mapJS x ∈ nfD.product nfD.powerset := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxP, hxEq⟩
          have hxp := Finset.mem_product.mp hxP
          have hxBJ := Finset.mem_product.mp (Finset.mem_filter.mp hxp.1).1
          have hJm : x.1.2.Monic := (mem_IrredPoly.mp (Finset.mem_filter.mp hxBJ.2).1).1
          have hJi : Irreducible x.1.2 := (mem_IrredPoly.mp (Finset.mem_filter.mp hxBJ.2).1).2.2
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · rw [Multiset.mem_toFinset]
            have hdvd : x.1.2 ∣ toD x0 := by rw [← hxEq]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
            exact mem_normalizedFactors_of_monic_dvd hJm hJi hD_m hdvd
          · rw [Finset.mem_powerset]
            intro f hf
            rw [Multiset.mem_toFinset]
            have hfm := (mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hxp.2).1 hf)).1
            have hfi := (mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hxp.2).1 hf)).2.2.2.1
            have hdvd : f ∣ toD x0 := by rw [← hxEq]; exact (Finset.dvd_prod_of_mem (fun g => g) hf).trans (dvd_mul_left _ _)
            exact mem_normalizedFactors_of_monic_dvd hfm hfi hD_m hdvd
        calc (Pj.filter (fun x => toD x = toD x0)).card
            ≤ (nfD.product nfD.powerset).card := Finset.card_le_card_of_injOn mapJS hmaps hinj
          _ = omegaP (toD x0) * 2 ^ omegaP (toD x0) := by change (nfD ×ˢ nfD.powerset).card = _; rw [Finset.card_product, Finset.card_powerset, omegaP]
      have hom_real : (omegaP (toD x0) : ℝ) ≤ 7 * Real.log m + 9 := by
        have hK_lt : (K : ℝ) < 3 * (1 + Real.log m) + 1 := Nat.ceil_lt_add_one (by linarith)
        have hlog_max_nn : 0 ≤ Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (le_max_left 11 ((j - 1) / 24) |> le_trans (by omega : 1 ≤ 11)))
        have hv_lt : (v j : ℝ) < 3 / 2 + 2 * Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        have hlog_max : Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ Real.log m :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega) : max 11 ((j - 1) / 24) ≤ m))
        have hom_le' : (omegaP (toD x0) : ℝ) ≤ (K : ℝ) + 2 * (v j : ℝ) := by exact_mod_cast hom_D_le
        linarith
      have h2pow : (2 : ℝ) ^ omegaP (toD x0) ≤ 2 ^ 9 * (m : ℝ) ^ 5 := by
        have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hrew : (2 : ℝ) ^ omegaP (toD x0) = Real.exp ((omegaP (toD x0) : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        have hrhs : (2 : ℝ) ^ 9 * (m : ℝ) ^ 5 = Real.exp (9 * Real.log 2 + 5 * Real.log m) := by
          rw [Real.exp_add, show (9 : ℝ) * Real.log 2 = ((9 : ℕ) : ℝ) * Real.log 2 by norm_num,
            show (5 : ℝ) * Real.log m = ((5 : ℕ) : ℝ) * Real.log m by norm_num,
            Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hm_rpos]
        rw [hrew, hrhs]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hom_le_m : (omegaP (toD x0) : ℝ) ≤ (m : ℝ) / 2 := by
        have hlog_ub : Real.log m ≤ 6 + (m : ℝ) / 200 := by
          have h1 : Real.log ((m : ℝ) / 200) ≤ (m : ℝ) / 200 - 1 := Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_div hm_rpos.ne' (by norm_num)] at h1
          have h200 : Real.log 200 ≤ 6 := by
            have hlt : (200 : ℝ) ≤ Real.exp 6 := by
              have hgt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
              have hpow : (2.71 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
              have hnum : (200 : ℝ) < (2.71 : ℝ) ^ 6 := by norm_num
              linarith
            calc Real.log 200 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) hlt
              _ = 6 := Real.log_exp 6
          linarith
        have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hfib_r : ((Pj.filter (fun x => toD x = toD x0)).card : ℝ) ≤
          (omegaP (toD x0) : ℝ) * (2 : ℝ) ^ omegaP (toD x0) := by exact_mod_cast hfib_le
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      calc ((Pj.filter (fun x => toD x = toD x0)).card : ℝ)
          ≤ (omegaP (toD x0) : ℝ) * (2 : ℝ) ^ omegaP (toD x0) := hfib_r
        _ ≤ ((m : ℝ) / 2) * (2 ^ 9 * (m : ℝ) ^ 5) :=
            mul_le_mul hom_le_m h2pow (by positivity) (by positivity)
        _ = 256 * (m : ℝ) ^ 6 := by ring
        _ ≤ (128 * (m : ℝ)) * (m : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hm_rpos.le 6)
        _ = (2 * m : ℝ) ^ 7 := by ring
    have hImg_ok : ∀ D ∈ Pj.image toD, D.Monic ∧ D.natDegree ≤ K_tot ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x, hx, rfl⟩
      have hxp := Finset.mem_product.mp hx
      have hxBJ := Finset.mem_product.mp (Finset.mem_filter.mp hxp.1).1
      have hB_s : IsSmooth j x.1.1 := (Finset.mem_filter.mp hxBJ.1).2.1
      have hJ_m : x.1.2.Monic := (mem_IrredPoly.mp (Finset.mem_filter.mp hxBJ.2).1).1
      have hJ_c0 : x.1.2.coeff 0 ≠ 0 := (Finset.mem_filter.mp hxBJ.2).2
      have hBJ_deg : (x.1.1 * x.1.2).natDegree ≤ K_deg := (Finset.mem_filter.mp hxp.1).2
      have hS_p := Finset.mem_filter.mp hxp.2
      have hS_sub : x.2 ⊆ IrredLe p ((j - 1) / 24) := Finset.mem_powerset.mp hS_p.1
      have hG_m : (∏ f ∈ x.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1)
      have hG_c0 : (∏ f ∈ x.2, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ x.2, f).coeff 0 = ∏ f ∈ x.2, f.coeff 0 := by
          induction x.2 using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.mul_coeff_zero, ih]
        rw [hprod_c0]
        exact Finset.prod_ne_zero_iff.mpr (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.2.2)
      have hG_deg : (∏ f ∈ x.2, f).natDegree ≤ 2 * v j * ((j - 1) / 24) := by
        rw [Polynomial.natDegree_prod _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1.ne_zero)]
        calc ∑ f ∈ x.2, f.natDegree
            ≤ ∑ _f ∈ x.2, ((j - 1) / 24) := Finset.sum_le_sum (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.1)
          _ = x.2.card * ((j - 1) / 24) := by simp
          _ ≤ 2 * v j * ((j - 1) / 24) := Nat.mul_le_mul_right _ hS_p.2
      have hv_le : v j ≤ ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ := by
        apply Nat.ceil_mono
        have h1 : max 11 ((j - 1) / 24) ≤ max 11 (m / 24) := max_le_max le_rfl (Nat.div_le_div_right (by omega))
        have hlog : Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ Real.log ((max 11 (m / 24) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast h1)
        linarith
      refine ⟨(hB_s.1.mul hJ_m).mul hG_m, ?_, ?_⟩
      · rw [Polynomial.natDegree_mul (hB_s.1.mul hJ_m).ne_zero hG_m.ne_zero]
        have hdiv_le : (j - 1) / 24 ≤ m / 24 := Nat.div_le_div_right (by omega)
        have hmul_le : 2 * v j * ((j - 1) / 24) ≤ 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hv_le) hdiv_le
        omega
      · rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
        exact mul_ne_zero (mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hJ_c0) hG_c0
    calc ∑ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) *
            |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D|
        ≤ ∑ D ∈ Pj.image toD, ((2 * m : ℝ) ^ 7) * |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          Finset.sum_le_sum (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = ((2 * m : ℝ) ^ 7) * ∑ D ∈ Pj.image toD, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K_tot i₀ (Pj.image toD) hImg_ok) (by positivity)
  calc ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
          ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
            |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)|
      ≤ ∑ _j ∈ Finset.Icc 1 m, ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := Finset.sum_le_sum hRem_j
    _ = (m : ℝ) * (((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
        have hnn : 0 ≤ deltaP4 M n K_tot := Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n K_tot d c))
        have hpow : (m : ℝ) * (2 * m : ℝ) ^ 7 ≤ (2 * m : ℝ) ^ 8 := by
          have : (2 * m : ℝ) ^ 8 = (2 * m : ℝ) * (2 * m : ℝ) ^ 7 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc (m : ℝ) * (((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot)
            = ((m : ℝ) * (2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by ring
          _ ≤ ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := mul_le_mul_of_nonneg_right hpow hnn

lemma prob_omega_smoothPart_ge_three_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => (smoothPart m (A_mod (p4 i₀) a)).natDegree ≤ K_deg ∧
        ⌈3 * (1 + Real.log m)⌉₊ ≤ omegaP (smoothPart m (A_mod (p4 i₀) a))) ≤
      Real.exp 20 / (m : ℝ) + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  set p := p4 i₀
  set K := ⌈3 * (1 + Real.log m)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ Real.log m := by
    have h200 : Real.exp 5 ≤ (m : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 5) h200
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h => by
    have hle : 3 * (1 + Real.log m) ≤ (K : ℝ) := Nat.le_ceil _
    rw [h, Nat.cast_zero] at hle; linarith
  let cands (j : ℕ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
    ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product
      ((IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0))
    |>.filter (fun BJ => (BJ.1 * BJ.2).natDegree ≤ K_deg)
  have hcover : ∀ a ∈ sampleSpace M n,
      ((smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ K ≤ omegaP (smoothPart m (A_mod p a))) →
      ∃ j ∈ Finset.Icc 1 m, ∃ BJ ∈ cands j,
        BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a) := by
    intro a _ ⟨hdeg_le, hom_ge⟩
    let A := A_mod p a
    have hAm : A.Monic := A_mod_monic p a
    let js := (Finset.Icc 1 m).filter (fun j => K ≤ omegaP (smoothPart j A))
    have hjs_ne : js.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩, hom_ge⟩⟩
    let j := js.min' hjs_ne
    have hj_mem : j ∈ js := Finset.min'_mem js hjs_ne
    have hj_Icc : j ∈ Finset.Icc 1 m := (Finset.mem_filter.mp hj_mem).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj_Icc).2
    have hj_om : K ≤ omegaP (smoothPart j A) := (Finset.mem_filter.mp hj_mem).2
    have hprev_lt : omegaP (smoothPart (j - 1) A) < K := by
      by_cases hj1' : j = 1
      · rw [hj1', Nat.sub_self]
        have h0 : smoothPart 0 A = 1 := by
          unfold smoothPart
          have hemp : (UniqueFactorizationMonoid.normalizedFactors A).filter
              (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ 0) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro I hI ⟨_, hle0⟩
            have hIi := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
            have hunit : IsUnit I := by
              rw [Polynomial.isUnit_iff_degree_eq_zero]
              exact (Polynomial.degree_eq_natDegree hIi.ne_zero).trans (by simp [Nat.eq_zero_of_le_zero hle0])
            exact hIi.not_isUnit hunit
          rw [hemp, Multiset.prod_zero]
        have : omegaP (smoothPart 0 A) = 0 := by rw [h0, omegaP, UniqueFactorizationMonoid.normalizedFactors_one]; simp
        omega
      · have hj1_mem : j - 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        by_contra hge
        push Not at hge
        have hmin := Finset.min'_le js (j - 1) (Finset.mem_filter.mpr ⟨hj1_mem, hge⟩)
        omega
    set S_prev := (UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A)).toFinset
    set S_cur := (UniqueFactorizationMonoid.normalizedFactors (smoothPart j A)).toFinset
    set F_j := S_cur \ S_prev
    have hsub_S : S_prev ⊆ S_cur := by
      intro f hf
      rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hf ⊢
      exact ⟨hf.1, hf.2.1, by omega⟩
    have hprev_card : S_prev.card < K := hprev_lt
    have hcur_card : K ≤ S_cur.card := hj_om
    have hcard_Fj : K - S_prev.card ≤ F_j.card := by
      have hsd : F_j.card = S_cur.card - S_prev.card := Finset.card_sdiff_of_subset hsub_S
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_Fj
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨J, hJT⟩ := hTne
    let T' := T.erase J
    let nfA := UniqueFactorizationMonoid.normalizedFactors A
    let B := smoothPart (j - 1) A * ∏ f ∈ T', f ^ (nfA.count f)
    have hJ_in_Fj : J ∈ F_j := hTsub hJT
    have hJ_cur : J ∈ S_cur := (Finset.mem_sdiff.mp hJ_in_Fj).1
    have hJ_not_prev : J ∉ S_prev := (Finset.mem_sdiff.mp hJ_in_Fj).2
    have hJ_nf : J ∈ nfA ∧ J.coeff 0 ≠ 0 ∧ J.natDegree ≤ j := by
      rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hJ_cur
      exact ⟨hJ_cur.1, hJ_cur.2.1, hJ_cur.2.2⟩
    have hJ_deg : J.natDegree = j := by
      by_contra hne
      have hle : J.natDegree ≤ j - 1 := by omega
      apply hJ_not_prev
      rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter]
      exact ⟨hJ_nf.1, hJ_nf.2.1, hle⟩
    have hJ_mem_irred : J ∈ (IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0) := by
      rw [Finset.mem_filter, mem_IrredPoly]
      exact ⟨⟨monic_of_mem_normalizedFactors hJ_nf.1, hJ_deg,
        UniqueFactorizationMonoid.irreducible_of_normalized_factor J hJ_nf.1⟩, hJ_nf.2.1⟩
    have hT'_sub_Fj : T' ⊆ F_j := (Finset.erase_subset J T).trans hTsub
    have hB_monic : B.Monic :=
      (smoothPart_monic (j - 1) A).mul (monic_prod_of_monic _ _ (fun f hf => by
        have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
        rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
        exact (monic_of_mem_normalizedFactors hfc.1).pow _))
    have hnf_prod_T' : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ T', f ^ (nfA.count f)) =
        ∑ f ∈ T', Multiset.replicate (nfA.count f) f := by
      have h1 : ∏ f ∈ T', f ^ (nfA.count f) = (∑ f ∈ T', Multiset.replicate (nfA.count f) f).prod := by
        rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
      rw [h1]
      apply normalizedFactors_of_monic_prod
      intro I hI
      rcases Multiset.mem_sum.mp hI with ⟨f, hf, hIf⟩
      rw [Multiset.eq_of_mem_replicate hIf]
      have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
      rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
      exact ⟨monic_of_mem_normalizedFactors hfc.1, UniqueFactorizationMonoid.irreducible_of_normalized_factor f hfc.1⟩
    have hB_nf : UniqueFactorizationMonoid.normalizedFactors B =
        UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A) +
        ∑ f ∈ T', Multiset.replicate (nfA.count f) f := by
      rw [normalizedFactors_mul_of_monic (smoothPart_monic (j - 1) A)
        (monic_prod_of_monic _ _ (fun f hf => by
          have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
          rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
          exact (monic_of_mem_normalizedFactors hfc.1).pow _)), hnf_prod_T']
    have hB_smooth : IsSmooth j B := by
      refine ⟨hB_monic, fun I hI => ?_⟩
      rw [hB_nf, Multiset.mem_add] at hI
      rcases hI with hI1 | hI2
      · rw [normalizedFactors_smoothPart, Multiset.mem_filter] at hI1
        exact ⟨hI1.2.1, by omega⟩
      · rcases Multiset.mem_sum.mp hI2 with ⟨f, hf, hIf⟩
        rw [Multiset.eq_of_mem_replicate hIf]
        have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
        rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
        exact hfc.2
    have hB_om : omegaP B = K - 1 := by
      unfold omegaP
      rw [hB_nf, Multiset.toFinset_add]
      have htoF : (∑ f ∈ T', Multiset.replicate (nfA.count f) f).toFinset = T' := by
        ext f
        simp only [Multiset.mem_toFinset, Multiset.mem_sum, Multiset.mem_replicate]
        constructor
        · rintro ⟨g, hg, _, rfl⟩; exact hg
        · intro hf
          have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
          rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
          exact ⟨f, hf, Multiset.count_ne_zero.mpr hfc.1, rfl⟩
      rw [htoF, Finset.card_union_of_disjoint]
      · rw [Finset.card_erase_of_mem hJT, hTcard]
        have : S_prev.card = (UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A)).toFinset.card := rfl
        omega
      · rw [Finset.disjoint_right]
        intro f hf; exact (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).2
    have hBJ_dvd_smoothj : B * J ∣ smoothPart j A := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (hB_monic.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1).ne_zero
        (smoothPart_monic j A).ne_zero]
      rw [normalizedFactors_mul_of_monic hB_monic (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1,
        hB_nf, UniqueFactorizationMonoid.normalizedFactors_irreducible
          (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).2.2,
        (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1.normalize_eq_self,
        Multiset.le_iff_count]
      intro f
      simp only [Multiset.count_add, Multiset.count_sum', Multiset.count_singleton, normalizedFactors_smoothPart]
      by_cases hf_prev : f ∈ S_prev
      · have hf_notT' : f ∉ T' := fun h => (Finset.mem_sdiff.mp (hT'_sub_Fj h)).2 hf_prev
        have hf_neJ : f ≠ J := fun h => hJ_not_prev (h ▸ hf_prev)
        have hsum0 : ∑ g ∈ T', Multiset.count f (Multiset.replicate (nfA.count g) g) = 0 :=
          Finset.sum_eq_zero (fun g hg => by rw [Multiset.count_replicate, if_neg (fun (h : g = f) => hf_notT' (h ▸ hg))])
        rw [hsum0, if_neg hf_neJ, add_zero, add_zero]
        rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hf_prev
        rw [Multiset.count_filter_of_pos ⟨hf_prev.2.1, hf_prev.2.2⟩,
          Multiset.count_filter_of_pos ⟨hf_prev.2.1, by omega⟩]
      · have hprev0 : (Multiset.filter (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ j - 1)
            (UniqueFactorizationMonoid.normalizedFactors A)).count f = 0 :=
          Multiset.count_eq_zero.mpr (fun hmem => hf_prev (Multiset.mem_toFinset.mpr (by rw [normalizedFactors_smoothPart]; exact hmem)))
        rw [hprev0, zero_add]
        by_cases hfT' : f ∈ T'
        · have hf_neJ : f ≠ J := (Finset.mem_erase.mp hfT').1
          rw [Finset.sum_eq_single f (fun g _ hne => by rw [Multiset.count_replicate, if_neg hne])
            (fun h => absurd hfT' h), Multiset.count_replicate_self, if_neg hf_neJ, add_zero]
          have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hfT')).1
          rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
          rw [Multiset.count_filter_of_pos ⟨hfc.2.1, hfc.2.2⟩]
        · have hsum0 : ∑ g ∈ T', Multiset.count f (Multiset.replicate (nfA.count g) g) = 0 :=
            Finset.sum_eq_zero (fun g hg => by rw [Multiset.count_replicate, if_neg (fun (h : g = f) => hfT' (h ▸ hg))])
          rw [hsum0, zero_add]
          by_cases hfJ : f = J
          · subst hfJ
            rw [if_pos rfl, Multiset.count_filter_of_pos ⟨hJ_nf.2.1, hJ_nf.2.2⟩]
            exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hJ_nf.1)
          · rw [if_neg hfJ]; exact Nat.zero_le _
    have hBJ_dvd_smoothm : B * J ∣ smoothPart m A :=
      hBJ_dvd_smoothj.trans (smoothPart_dvd_smoothPart hjm A)
    have hBJ_deg : (B * J).natDegree ≤ K_deg :=
      (Polynomial.natDegree_le_of_dvd hBJ_dvd_smoothm (smoothPart_monic m A).ne_zero).trans hdeg_le
    have hB_deg : B.natDegree ≤ K_deg :=
      (Polynomial.natDegree_le_of_dvd (dvd_mul_right B J) (hB_monic.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1).ne_zero).trans hBJ_deg
    have hBJ_dvd_A : B * J ∣ A := by
      calc B * J ∣ smoothPart m A := hBJ_dvd_smoothm
        _ ∣ A := ⟨roughPart m A, (smoothPart_mul_roughPart m hAm).symm⟩
    have hnot_dvd : ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (B * J * f ∣ A) := by
      intro f hf hdvd
      have hf_deg_lt : f.natDegree ≤ j - 1 := (mem_IrredLe.mp hf).2.2.1.trans (Nat.div_le_self _ _)
      have hfc0 : f.coeff 0 ≠ 0 := (mem_IrredLe.mp hf).2.2.2.2
      have hfm : f.Monic := (mem_IrredLe.mp hf).1
      have hfi : Irreducible f := (mem_IrredLe.mp hf).2.2.2.1
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        ((hB_monic.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1).mul hfm).ne_zero hAm.ne_zero).mp hdvd
      have hcnt := Multiset.le_iff_count.mp hle f
      rw [normalizedFactors_mul_of_monic (hB_monic.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1) hfm,
        normalizedFactors_mul_of_monic hB_monic (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1,
        hB_nf, UniqueFactorizationMonoid.normalizedFactors_irreducible hfi, hfm.normalize_eq_self] at hcnt
      simp only [Multiset.count_add, Multiset.count_singleton_self, normalizedFactors_smoothPart] at hcnt
      rw [Multiset.count_filter_of_pos ⟨hfc0, hf_deg_lt⟩] at hcnt
      omega
    exact ⟨j, hj_Icc, (B, J),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨hB_monic, hB_deg⟩, hB_smooth, hB_om⟩, hJ_mem_irred⟩, hBJ_deg⟩,
      hBJ_dvd_A, hnot_dvd⟩
  let v (j : ℕ) : ℕ := ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ)⌉₊
  have hv_ok : ∀ j : ℕ, 4 * ∑ f ∈ IrredLe p ((j - 1) / 24), 1 / normP p f ≤ (2 * v j + 1 : ℝ) := by
    intro j
    by_cases hj : (j - 1) / 24 = 0
    · have hemp : IrredLe p ((j - 1) / 24) = ∅ := by
        rw [hj]; ext f; simp only [mem_IrredLe, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, mul_zero]; positivity
    · have hsum := sum_inv_normP_IrredLe_le p ((j - 1) / 24) (Nat.one_le_iff_ne_zero.mpr hj)
      have hlog_le : Real.log (((j - 1) / 24 : ℕ) : ℝ) ≤ Real.log (max (11 : ℝ) (((j - 1) / 24 : ℕ) : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hj)) (le_max_right _ _)
      have hv_ge : (3 : ℝ) / 2 + 2 * Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ (v j : ℝ) := Nat.le_ceil _
      have hcast : max (11 : ℝ) (((j - 1) / 24 : ℕ) : ℝ) = ((max 11 ((j - 1) / 24) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast] at hlog_le
      linarith
  have hstep1 : prob M n (fun a => (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ K ≤ omegaP (smoothPart m (A_mod p a))) ≤
      ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        prob M n (fun a => BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) := by
    calc _ ≤ prob M n (fun a => ∃ j ∈ Finset.Icc 1 m, ∃ BJ ∈ cands j,
              BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) :=
            prob_mono M n hcover
      _ ≤ ∑ j ∈ Finset.Icc 1 m, prob M n (fun a => ∃ BJ ∈ cands j,
              BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) :=
            prob_bUnion_le M n _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => prob_bUnion_le M n (cands j) _)
  have hsieve_all : ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        prob M n (fun a => BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) ≤
      (∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)) +
      (∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
          |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro BJ hBJ
    have hBJm : (BJ.1 * BJ.2).Monic := by
      have hp := Finset.mem_product.mp (Finset.mem_filter.mp hBJ).1
      exact (Finset.mem_filter.mp hp.1).2.1.1.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hp.2).1).1
    exact brun_sieve_single hM hn hBJm (IrredLe p ((j - 1) / 24)) Finset.Subset.rfl (hv_ok j)
  have hMain : ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤
      Real.exp 20 / (m : ℝ) := by
    have hprod_j : ∀ j ∈ Finset.Icc 1 m,
        ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤ 48 / (j : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 := prod_one_sub_inv_normP_le p ((j - 1) / 24)
      have h2 : (j : ℝ) ≤ 24 * (((j - 1) / 24 : ℕ) + 1 : ℝ) := by
        have : j ≤ 24 * ((j - 1) / 24 + 1) := by omega
        exact_mod_cast this
      have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      have hdpos : (0 : ℝ) < (((j - 1) / 24 : ℕ) + 1 : ℝ) := by positivity
      calc _ ≤ 2 / (((j - 1) / 24 : ℕ) + 1 : ℝ) := h1
        _ ≤ 48 / (j : ℝ) := by rw [div_le_div_iff₀ hdpos hjpos]; linarith
    have hsumB_j : ∀ j ∈ Finset.Icc 1 m,
        ∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B ≤
          Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      set SB := (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)
      have hrank : ∑ B ∈ SB, 1 / normP p B ≤
          (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) * ∑ B ∈ SB, (3 : ℝ) ^ omegaP B / normP p B := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro B hB
        have hom : omegaP B = K - 1 := (Finset.mem_filter.mp hB).2.2
        rw [hom, zpow_neg, zpow_natCast]
        have h3ne : ((3 : ℝ) ^ (K - 1)) ≠ 0 := by positivity
        field_simp; rfl
      let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k => if k = 0 then 1 else 3 / (normP p f) ^ k
      let U : (ZMod p)[X] → ℝ := fun f => 1 + 3 / normP p f + 6 / (normP p f) ^ 2
      have heul := sum_weighted_smooth_le_euler_prod (IrredLe p j)
        (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
        SB (fun B hB => ⟨(Finset.mem_filter.mp hB).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (Finset.mem_filter.mp hB).2.1 hf⟩)
        w_pp (fun _ _ => by simp [w_pp])
        (fun f _ k => by dsimp only [w_pp]; split_ifs <;> [norm_num; exact div_nonneg (by norm_num) (pow_nonneg (normP_nonneg f) k)])
        U (fun f hf N => by
          have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
          have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
          have hx1 : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
          have hsplit : ∑ k ∈ Finset.range (N + 1), w_pp f k =
              1 + 3 * ∑ k ∈ Finset.Ico 1 (N + 1), (1 / normP p f) ^ k := by
            rw [Finset.sum_range_succ']
            simp only [w_pp, ↓reduceIte, add_comm (1 : ℝ)]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Ico]; rw [Finset.mem_range] at hk; omega
            · intro a _ b _ h; omega
            · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; simp [div_eq_mul_inv]
          rw [hsplit]
          have hgeom : ∑ k ∈ Finset.Ico 1 (N + 1), (1 / normP p f) ^ k ≤
              1 / normP p f + 2 * (1 / normP p f) ^ 2 := by
            have h1 : ∑ k ∈ Finset.Ico 1 (N + 1), (1 / normP p f) ^ k =
                (∑ k ∈ Finset.range (N + 1), (1 / normP p f) ^ k) - 1 := by
              rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]; simp
            rw [h1, geom_sum_eq (by linarith)]
            have hsub : 0 < 1 - 1 / normP p f := by linarith
            have hrew : ((1 / normP p f) ^ (N + 1) - 1) / (1 / normP p f - 1) - 1 =
                ((1 / normP p f) - (1 / normP p f) ^ (N + 1)) / (1 - 1 / normP p f) := by
              set x := 1 / normP p f
              have hne1 : x - 1 ≠ 0 := by linarith
              have hne2 : 1 - x ≠ 0 := by linarith
              field_simp; ring
            rw [hrew, div_le_iff₀ hsub]
            have hpow_nn : 0 ≤ (1 / normP p f) ^ (N + 1) := pow_nonneg hx0 _
            nlinarith
          have hsq : (1 / normP p f) ^ 2 = 1 / (normP p f) ^ 2 := by simp
          dsimp only [U]
          have hmul3 : 3 * (1 / normP p f + 2 * (1 / normP p f) ^ 2) = 3 / normP p f + 6 / (normP p f) ^ 2 := by rw [hsq]; ring
          linarith)
      have hwt_eq : ∑ B ∈ SB, (3 : ℝ) ^ omegaP B / normP p B =
          ∑ B ∈ SB, ∏ f ∈ IrredLe p j, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
        apply Finset.sum_congr rfl; intro B hB
        have hBs : IsSmooth j B := (Finset.mem_filter.mp hB).2.1
        have hnum : (3 : ℝ) ^ omegaP B =
            ∏ f ∈ IrredLe p j, if (UniqueFactorizationMonoid.normalizedFactors B).count f = 0 then (1 : ℝ) else 3 := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
          congr 1
          unfold omegaP
          congr 1
          ext f
          simp only [Finset.mem_filter, Multiset.mem_toFinset]
          constructor
          · intro hf; exact ⟨mem_IrredLe_of_isSmooth hBs hf, Multiset.count_ne_zero.mpr hf⟩
          · rintro ⟨_, hne⟩; exact Multiset.count_ne_zero.mp hne
        have hden : normP p B =
            ∏ f ∈ IrredLe p j, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
          rw [normP, natDegree_eq_sum_count_of_isSmooth hBs, ← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl (fun f _ => by rw [normP, ← pow_mul, mul_comm])
        rw [hnum, hden, ← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl; intro f _
        dsimp only [w_pp]
        split_ifs with h0
        · simp [h0]
        · rfl
      have hU_le : ∏ f ∈ IrredLe p j, U f ≤ Real.exp (3 * (1 + Real.log j) + 6) := by
        calc ∏ f ∈ IrredLe p j, U f
            ≤ ∏ f ∈ IrredLe p j, Real.exp (3 / normP p f + 6 / (normP p f) ^ 2) :=
              Finset.prod_le_prod (fun f _ => by
                dsimp only [U]
                have h1 : 0 ≤ 3 / normP p f := div_nonneg (by norm_num) (normP_nonneg f)
                have h2 : 0 ≤ 6 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
                linarith)
                (fun f _ => by dsimp only [U]; linarith [Real.add_one_le_exp (3 / normP p f + 6 / (normP p f) ^ 2)])
          _ = Real.exp (3 * ∑ f ∈ IrredLe p j, 1 / normP p f + 6 * ∑ f ∈ IrredLe p j, 1 / (normP p f) ^ 2) := by
              rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              congr 1; apply Finset.sum_congr rfl; intro f _; ring
          _ ≤ Real.exp (3 * (1 + Real.log j) + 6) := by
              apply Real.exp_le_exp.mpr
              linarith [sum_inv_normP_IrredLe_le p j hj1, sum_inv_normP_sq_IrredLe_le p j]
      have h3pow : (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) ≤ Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 2) := by
        have hKge : 3 * (1 + Real.log m) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
          have h1 : 3 * (1 + Real.log m) ≤ (K : ℝ) := Nat.le_ceil _
          rw [Nat.cast_sub hK_ge1, Nat.cast_one]; linarith
        have hrew : (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) = Real.exp (-((K - 1 : ℕ) : ℝ) * Real.log 3) := by
          rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hrew]
        apply Real.exp_le_exp.mpr
        have hlog3 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) ≤ Real.exp 2 := by
            have h1 := Real.add_one_le_exp (2 : ℝ); linarith
          calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        nlinarith
      calc ∑ B ∈ SB, 1 / normP p B
          ≤ (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) * Real.exp (3 * (1 + Real.log j) + 6) := by
            rw [hwt_eq] at hrank
            exact hrank.trans (mul_le_mul_of_nonneg_left (heul.trans hU_le) (by positivity))
        _ ≤ Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 2) * Real.exp (3 * (1 + Real.log j) + 6) :=
            mul_le_mul_of_nonneg_right h3pow (Real.exp_pos _).le
        _ = Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) := by
            rw [← Real.exp_add]; congr 1; ring
    have hlog3_gt : (1.09 : ℝ) < Real.log 3 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h12 : Real.exp 12 < (3 : ℝ) ^ 11 := by
        have hpow : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : (Real.exp 1) ^ 12 < (2.72 : ℝ) ^ 12 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        have hnum : (2.72 : ℝ) ^ 12 < (3 : ℝ) ^ 11 := by norm_num
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos 12) h12
      rw [Real.log_exp, Real.log_pow] at hlog
      push_cast at hlog; linarith
    calc ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
            (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)
        ≤ ∑ j ∈ Finset.Icc 1 m, (96 / (j : ℝ)) *
            ((∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
             (∑ J ∈ IrredPoly p j, 1 / normP p J)) := by
          apply Finset.sum_le_sum; intro j hj
          have hsub_cands : cands j ⊆
              ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product (IrredPoly p j) := by
            intro BJ hBJ
            have hp := Finset.mem_product.mp (Finset.mem_filter.mp hBJ).1
            exact Finset.mem_product.mpr ⟨hp.1, (Finset.mem_filter.mp hp.2).1⟩
          have h1 : ∑ BJ ∈ cands j, (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤
              (96 / (j : ℝ)) * ∑ BJ ∈ cands j, (1 / normP p BJ.1) * (1 / normP p BJ.2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro BJ hBJ
            have hp := Finset.mem_product.mp (Finset.mem_filter.mp hBJ).1
            have hBne : BJ.1 ≠ 0 := (Finset.mem_filter.mp hp.1).2.1.1.ne_zero
            have hJne : BJ.2 ≠ 0 := (mem_IrredPoly.mp (Finset.mem_filter.mp hp.2).1).1.ne_zero
            rw [normP_mul hBne hJne]
            have hprod_le := hprod_j j hj
            have hrew : (2 / (normP p BJ.1 * normP p BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) =
                (2 * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)) * ((1 / normP p BJ.1) * (1 / normP p BJ.2)) := by ring
            rw [hrew]
            have h248 : 2 * (48 / (j : ℝ)) = 96 / (j : ℝ) := by ring
            exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (div_nonneg zero_le_one (normP_nonneg _)) (div_nonneg zero_le_one (normP_nonneg _)))
          have h2 : ∑ BJ ∈ cands j, (1 / normP p BJ.1) * (1 / normP p BJ.2) ≤
              (∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
              (∑ J ∈ IrredPoly p j, 1 / normP p J) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_cands
              (fun BJ _ _ => mul_nonneg (div_nonneg zero_le_one (normP_nonneg _)) (div_nonneg zero_le_one (normP_nonneg _)))
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (96 / ((j : ℝ) ^ 2)) *
            Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) := by
          apply Finset.sum_le_sum; intro j hj
          have hJ_le := sum_inv_normP_IrredPoly_le p j (Finset.mem_Icc.mp hj).1
          have hB_le := hsumB_j j hj
          have hB_nn : 0 ≤ ∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B :=
            Finset.sum_nonneg (fun B _ => div_nonneg zero_le_one (normP_nonneg B))
          have hJ_nn : 0 ≤ ∑ J ∈ IrredPoly p j, 1 / normP p J :=
            Finset.sum_nonneg (fun J _ => div_nonneg zero_le_one (normP_nonneg J))
          have hmul : (∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
              (∑ J ∈ IrredPoly p j, 1 / normP p J) ≤
              Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) * (1 / (j : ℝ)) :=
            mul_le_mul hB_le hJ_le hJ_nn (Real.exp_pos _).le
          have hrew : (96 / (j : ℝ)) * (Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) * (1 / (j : ℝ))) =
              (96 / ((j : ℝ) ^ 2)) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) := by ring
          linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 96 / (j : ℝ) by positivity)]
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (96 * (m : ℝ)) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) := by
          apply Finset.sum_le_sum; intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
          have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
          have hexp_j : Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) =
              ((j : ℝ) ^ 3) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) := by
            have h1 : Real.exp (3 * Real.log j) = (j : ℝ) ^ 3 := by
              rw [show (3 : ℝ) * Real.log j = ((3 : ℕ) : ℝ) * Real.log j by norm_num,
                Real.exp_nat_mul, Real.exp_log hjpos]
            rw [← h1, ← Real.exp_add]; congr 1; ring
          rw [hexp_j]
          have hsimp : (96 / (j : ℝ) ^ 2) * ((j : ℝ) ^ 3 * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11)) =
              (96 * (j : ℝ)) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) := by field_simp
          rw [hsimp]
          have hjm_r : (j : ℝ) ≤ m := by exact_mod_cast hjm
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (96 * (m : ℝ) ^ 2) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ ≤ Real.exp 20 / (m : ℝ) := by
          rw [le_div_iff₀ hm_rpos]
          have hm3 : (m : ℝ) ^ 3 = Real.exp (3 * Real.log m) := by
            rw [show (3 : ℝ) * Real.log m = ((3 : ℕ) : ℝ) * Real.log m by norm_num,
              Real.exp_nat_mul, Real.exp_log hm_rpos]
          have h96 : (96 : ℝ) ≤ Real.exp 5 := by
            have h2 := Real.add_one_le_exp (1 : ℝ)
            have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
            have hgt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have hpow : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            have hnum : (96 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
            linarith
          calc 96 * (m : ℝ) ^ 2 * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) * (m : ℝ)
              = 96 * ((m : ℝ) ^ 3 * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11)) := by ring
            _ ≤ Real.exp 5 * (Real.exp (3 * Real.log m) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11)) := by
                rw [← hm3]; exact mul_le_mul_of_nonneg_right h96 (by positivity)
            _ = Real.exp (5 + 3 * Real.log m - 3 * Real.log 3 * (1 + Real.log m) + 11) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp 20 := Real.exp_le_exp.mpr (by nlinarith)
  have hRem := omega_rem_le (M := M) (n := n) (m := m) (K_deg := K_deg) (K_tot := K_tot) i₀ hm hK
  linarith

lemma sum_succ_mul_pow_telescope (x : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (1 - x) * (∑ k ∈ Finset.Ico 2 (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k) + ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) =
      3 * x ^ 2 + ∑ k ∈ Finset.Ico 3 (N + 1), x ^ k := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : Finset.Ico 2 3 = {2} := by ext k; simp
    have h3 : Finset.Ico 3 3 = ∅ := by simp
    rw [h2, h3]; simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]; ring
  | succ k hk ih =>
    have hsp2 : Finset.Ico 2 (k + 1 + 1) = insert (k + 1) (Finset.Ico 2 (k + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsp3 : Finset.Ico 3 (k + 1 + 1) = insert (k + 1) (Finset.Ico 3 (k + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp2, Finset.sum_insert (by simp), hsp3, Finset.sum_insert (by simp)]
    have hpow : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by rw [pow_succ']
    rw [hpow]; push_cast at ih ⊢; linarith

lemma sum_succ_mul_pow_tail_le' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.Ico 2 (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k ≤ 8 * x ^ 2 := by
  by_cases hN : N < 2
  · have hemp : Finset.Ico 2 (N + 1) = ∅ := by ext k; simp; omega
    rw [hemp, Finset.sum_empty]; positivity
  · have hN2 : 2 ≤ N := not_lt.mp hN
    have htel := sum_succ_mul_pow_telescope x hN2
    have htail_geom : ∑ k ∈ Finset.Ico 3 (N + 1), x ^ k ≤ x ^ 2 := by
      have hsub : ∑ k ∈ Finset.Ico 3 (N + 1), x ^ k =
          x ^ 3 * ∑ j ∈ Finset.range (N - 2), x ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 3) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 3, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [← pow_add, show 3 + (k - 3) = k by omega]
      rw [hsub]
      have hgeom : ∑ j ∈ Finset.range (N - 2), x ^ j ≤ 2 := by
        rw [geom_sum_eq (by linarith)]
        have hrew : (x ^ (N - 2) - 1) / (x - 1) = (1 - x ^ (N - 2)) / (1 - x) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [hrew, div_le_iff₀ (by linarith)]
        have hpow_nn : 0 ≤ x ^ (N - 2) := pow_nonneg hx0 _
        nlinarith
      calc x ^ 3 * ∑ j ∈ Finset.range (N - 2), x ^ j
          ≤ x ^ 3 * 2 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hx0 3)
        _ = (2 * x) * x ^ 2 := by ring
        _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
        _ = x ^ 2 := one_mul _
    have h1x : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have hrem_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) := by positivity
    nlinarith

lemma prob_tau_smoothPart_gt_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a =>
        (smoothPart m (A_mod (p4 i₀) a)).natDegree ≤ K_deg ∧
        omegaP (smoothPart m (A_mod (p4 i₀) a)) < ⌈3 * (1 + Real.log m)⌉₊ ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod (p4 i₀) a)) : ℝ)) ≤
      Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
  set p := p4 i₀
  set K := ⌈3 * (1 + Real.log m)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ Real.log m := by
    have h200 : Real.exp 5 ≤ (m : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 5) h200
  let SB := (MonicPolyLe p K_deg).filter (fun B =>
    IsSmooth m B ∧ omegaP B < K ∧ (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP B : ℝ))
  let v : ℕ := ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊
  have hv_ok : 4 * ∑ f ∈ IrredLe p (m / 24), 1 / normP p f ≤ (2 * v + 1 : ℝ) := by
    have hm24 : 1 ≤ m / 24 := by omega
    have hsum := sum_inv_normP_IrredLe_le p (m / 24) hm24
    have hlog_le : Real.log ((m / 24 : ℕ) : ℝ) ≤ Real.log (max (11 : ℝ) ((m / 24 : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hm24) (le_max_right _ _)
    have hv_ge : (3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ) ≤ (v : ℝ) := Nat.le_ceil _
    have hcast : max (11 : ℝ) ((m / 24 : ℕ) : ℝ) = ((max 11 (m / 24) : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast] at hlog_le
    linarith
  have hcover : ∀ a ∈ sampleSpace M n,
      ((smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ omegaP (smoothPart m (A_mod p a)) < K ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)) →
      ∃ B ∈ SB, B ∣ A_mod p a ∧ ∀ f ∈ IrredLe p (m / 24), ¬ (B * f ∣ A_mod p a) := by
    intro a _ ⟨hdeg, hom, htau⟩
    let A := A_mod p a
    have hAm := A_mod_monic p a
    refine ⟨smoothPart m A, Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨smoothPart_monic m A, hdeg⟩,
      isSmooth_smoothPart m A, hom, htau⟩, ?_, ?_⟩
    · exact ⟨roughPart m A, (smoothPart_mul_roughPart m hAm).symm⟩
    · intro f hf hdvd
      rw [← smoothPart_mul_roughPart m hAm, mul_dvd_mul_iff_left (smoothPart_monic m A).ne_zero] at hdvd
      have hf_m : f ∈ IrredLe p m := by
        rcases mem_IrredLe.mp hf with ⟨h1, h2, h3, h4, h5⟩
        exact mem_IrredLe.mpr ⟨h1, h2, h3.trans (Nat.div_le_self m 24), h4, h5⟩
      exact (isRough_iff_not_dvd_IrredLe (roughPart_monic m A)).mp (isRough_roughPart m A) f hf_m hdvd
  have hstep1 : prob M n (fun a =>
        (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ omegaP (smoothPart m (A_mod p a)) < K ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)) ≤
      (∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) +
      (∑ B ∈ SB, ∑ S ∈ (IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v),
          |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)|) := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ B ∈ SB, prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ IrredLe p (m / 24), ¬ (B * f ∣ A_mod p a)) :=
            (prob_mono M n hcover).trans (prob_bUnion_le M n SB _)
      _ ≤ _ := Finset.sum_le_sum (fun B hB =>
            brun_sieve_single hM hn (Finset.mem_filter.mp hB).2.1.1 (IrredLe p (m / 24)) Finset.Subset.rfl hv_ok)
  have hMain : ∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤
      Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
    set t : ℝ := 401 / 400
    set s : ℝ := Real.log t
    set α : ℝ := s / Real.log 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hs_pos : 0 < s := Real.log_pos (by norm_num)
    have hs_ge : (1 / 401 : ℝ) ≤ s := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 400 / 401 by norm_num)
      have hneg : -Real.log (400 / 401 : ℝ) = Real.log (401 / 400 : ℝ) := by rw [← Real.log_inv, inv_div]
      linarith
    have hα_pos : 0 < α := div_pos hs_pos hlog2_pos
    have hα_le1 : α ≤ 1 := by
      rw [div_le_one hlog2_pos]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hprod_le : ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 48 / (m : ℝ) := by
      have h1 := prod_one_sub_inv_normP_le p (m / 24)
      have h2 : (m : ℝ) ≤ 24 * ((m / 24 : ℕ) + 1 : ℝ) := by
        have : m ≤ 24 * (m / 24 + 1) := by omega
        exact_mod_cast this
      calc _ ≤ 2 / ((m / 24 : ℕ) + 1 : ℝ) := h1
        _ ≤ 48 / (m : ℝ) := by rw [div_le_div_iff₀ (by positivity) hm_rpos]; linarith
    have hrank : ∑ B ∈ SB, 1 / normP p B ≤
        (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * ∑ B ∈ SB, ((tauP B : ℝ) ^ α) / normP p B := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro B hB
      have htau := (Finset.mem_filter.mp hB).2.2.2
      have hpow : (m : ℝ) ^ ((201 / 200 : ℝ) * s) ≤ (tauP B : ℝ) ^ α := by
        have h1 : (m : ℝ) ^ ((201 / 200 : ℝ) * s) = ((m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)) ^ α := by
          rw [← Real.rpow_mul hm_rpos.le]; congr 1; simp only [α]; field_simp
        rw [h1]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hm_rpos.le _) htau.le hα_pos.le
      have hge1 : 1 ≤ (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (tauP B : ℝ) ^ α := by
        rw [Real.rpow_neg hm_rpos.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hm_rpos _)]
        exact hpow
      have hmul := mul_le_mul_of_nonneg_right hge1 (div_nonneg zero_le_one (normP_nonneg B))
      have hrew : (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (tauP B : ℝ) ^ α * (1 / normP p B) =
          (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * ((tauP B : ℝ) ^ α / normP p B) := by ring
      linarith
    let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k => ((k + 1 : ℕ) : ℝ) ^ α / (normP p f) ^ k
    let U : (ZMod p)[X] → ℝ := fun f => 1 + t / normP p f + 8 / (normP p f) ^ 2
    have heul := sum_weighted_smooth_le_euler_prod (IrredLe p m)
      (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
      SB (fun B hB => ⟨(Finset.mem_filter.mp hB).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (Finset.mem_filter.mp hB).2.1 hf⟩)
      w_pp (fun _ _ => by simp [w_pp])
      (fun f _ k => div_nonneg (Real.rpow_nonneg (by positivity) α) (pow_nonneg (normP_nonneg f) k))
      U (fun f hf N => by
        have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
        have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
        have hx1 : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
        have h2pow : ((2 : ℕ) : ℝ) ^ α = t := by
          rw [Nat.cast_ofNat, Real.rpow_def_of_pos (by norm_num)]
          have : Real.log 2 * α = s := by simp only [α]; field_simp
          rw [this, Real.exp_log (by norm_num)]
        by_cases hN0 : N = 0
        · subst hN0
          simp only [Finset.sum_range_one, w_pp, U, zero_add, Nat.cast_one, Real.one_rpow, pow_zero, div_one]
          have h1 : 0 ≤ t / normP p f := div_nonneg (by positivity) (normP_nonneg f)
          have h2' : 0 ≤ 8 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
          linarith
        · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
          have hsp : ∑ k ∈ Finset.range (N + 1), w_pp f k =
              w_pp f 0 + w_pp f 1 + ∑ k ∈ Finset.Ico 2 (N + 1), w_pp f k := by
            rw [← Finset.sum_range_add_sum_Ico (w_pp f) (by omega : 2 ≤ N + 1)]
            rw [Finset.sum_range_succ, Finset.sum_range_one]
          rw [hsp]
          have hw0 : w_pp f 0 = 1 := by simp [w_pp]
          have hw1 : w_pp f 1 = t / normP p f := by
            dsimp only [w_pp]; rw [pow_one]; norm_num; rw [show (2 : ℝ) ^ α = t by exact_mod_cast h2pow]
          have htail_le : ∑ k ∈ Finset.Ico 2 (N + 1), w_pp f k ≤ 8 / (normP p f) ^ 2 := by
            calc ∑ k ∈ Finset.Ico 2 (N + 1), w_pp f k
                ≤ ∑ k ∈ Finset.Ico 2 (N + 1), ((k + 1 : ℕ) : ℝ) * (1 / normP p f) ^ k := by
                  apply Finset.sum_le_sum; intro k _
                  dsimp only [w_pp]
                  rw [one_div_pow, div_eq_mul_inv, div_eq_mul_inv, one_mul]
                  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg (normP_nonneg f) k))
                  have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                  calc ((k + 1 : ℕ) : ℝ) ^ α ≤ ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le hge1 hα_le1
                    _ = ((k + 1 : ℕ) : ℝ) := Real.rpow_one _
              _ ≤ 8 * (1 / normP p f) ^ 2 := sum_succ_mul_pow_tail_le' hx0 hx1 N
              _ = 8 / (normP p f) ^ 2 := by ring
          dsimp only [U]
          linarith)
    have hwt_eq : ∑ B ∈ SB, ((tauP B : ℝ) ^ α) / normP p B =
        ∑ B ∈ SB, ∏ f ∈ IrredLe p m, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
      apply Finset.sum_congr rfl; intro B hB
      have hBs : IsSmooth m B := (Finset.mem_filter.mp hB).2.1
      have htau_prod : (tauP B : ℝ) = ∏ f ∈ IrredLe p m, (((UniqueFactorizationMonoid.normalizedFactors B).count f + 1 : ℕ) : ℝ) := by
        unfold tauP
        rw [Nat.cast_prod]
        apply Finset.prod_subset
        · intro f hf; exact mem_IrredLe_of_isSmooth hBs (Multiset.mem_toFinset.mp hf)
        · intro f _ hf
          simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hf)]
      have hnum : (tauP B : ℝ) ^ α =
          ∏ f ∈ IrredLe p m, (((UniqueFactorizationMonoid.normalizedFactors B).count f + 1 : ℕ) : ℝ) ^ α := by
        rw [htau_prod, Real.finsetProd_rpow _ _ (fun f _ => by positivity)]
      have hden : normP p B =
          ∏ f ∈ IrredLe p m, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
        rw [normP, natDegree_eq_sum_count_of_isSmooth hBs, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl (fun f _ => by rw [normP, ← pow_mul, mul_comm])
      rw [hnum, hden, ← Finset.prod_div_distrib]
    have hU_le : ∏ f ∈ IrredLe p m, U f ≤ Real.exp (t + 8) * (m : ℝ) ^ t := by
      calc ∏ f ∈ IrredLe p m, U f
          ≤ ∏ f ∈ IrredLe p m, Real.exp (t / normP p f + 8 / (normP p f) ^ 2) :=
            Finset.prod_le_prod (fun f _ => by
              dsimp only [U]
              have h1 : 0 ≤ t / normP p f := div_nonneg (by positivity) (normP_nonneg f)
              have h2 : 0 ≤ 8 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
              linarith)
              (fun f _ => by dsimp only [U]; linarith [Real.add_one_le_exp (t / normP p f + 8 / (normP p f) ^ 2)])
        _ = Real.exp (t * ∑ f ∈ IrredLe p m, 1 / normP p f + 8 * ∑ f ∈ IrredLe p m, 1 / (normP p f) ^ 2) := by
            rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1; apply Finset.sum_congr rfl; intro f _; ring
        _ ≤ Real.exp (t * (1 + Real.log m) + 8) := by
            apply Real.exp_le_exp.mpr
            have h1 := sum_inv_normP_IrredLe_le p m hm_pos
            have h2 := sum_inv_normP_sq_IrredLe_le p m
            have htpos : (0 : ℝ) < t := by positivity
            nlinarith
        _ = Real.exp (t + 8) * (m : ℝ) ^ t := by
            rw [Real.rpow_def_of_pos hm_rpos, ← Real.exp_add]; congr 1; ring
    have h96 : (96 : ℝ) ≤ Real.exp 5 := by
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hgt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      have hnum : (96 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
      linarith
    calc ∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)
        ≤ (96 / (m : ℝ)) * ∑ B ∈ SB, 1 / normP p B := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro B _
          have hrew : (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) =
              (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) * (1 / normP p B) := by ring
          rw [hrew]
          have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zero_le_one (normP_nonneg B))
      _ ≤ (96 / (m : ℝ)) * ((m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (Real.exp (t + 8) * (m : ℝ) ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hwt_eq] at hrank
          exact hrank.trans (mul_le_mul_of_nonneg_left (heul.trans hU_le) (Real.rpow_nonneg hm_rpos.le _))
      _ = (96 * Real.exp (t + 8)) * (m : ℝ) ^ (t - 1 - (201 / 200 : ℝ) * s) := by
          have hm1 : (m : ℝ) ^ (-1 : ℝ) = 1 / (m : ℝ) := by rw [Real.rpow_neg_one, one_div]
          have hrpow : (m : ℝ) ^ (t - 1 - (201 / 200 : ℝ) * s) =
              (1 / (m : ℝ)) * (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (m : ℝ) ^ t := by
            rw [← hm1, ← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]; congr 1; ring
          rw [hrpow]; ring
      _ ≤ Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
          have hconst : 96 * Real.exp (t + 8) ≤ Real.exp 15 := by
            calc 96 * Real.exp (t + 8) ≤ Real.exp 5 * Real.exp (t + 8) :=
                  mul_le_mul_of_nonneg_right h96 (Real.exp_pos _).le
              _ = Real.exp (5 + t + 8) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp 15 := Real.exp_le_exp.mpr (by norm_num [t])
          have hexp : t - 1 - (201 / 200 : ℝ) * s ≤ -(1 / 160400 : ℝ) := by
            norm_num [t]; linarith
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
          exact mul_le_mul hconst (Real.rpow_le_rpow_of_exponent_le hm1 hexp)
            (Real.rpow_nonneg hm_rpos.le _) (Real.exp_pos _).le
  have hRem : ∑ B ∈ SB, ∑ S ∈ (IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
    let P := SB.product ((IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v))
    let toD : (ZMod p)[X] × Finset (ZMod p)[X] → (ZMod p)[X] := fun x => x.1 * ∏ f ∈ x.2, f
    rw [← Finset.sum_product']
    have hfiber : ∑ x ∈ P, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| =
        ∑ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) *
          |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := toD) (fun x hx => Finset.mem_image_of_mem toD hx)]
      apply Finset.sum_congr rfl; intro D _
      calc ∑ x ∈ P.filter (fun x => toD x = D), |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)|
          = ∑ _x ∈ P.filter (fun x => toD x = D), |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
            Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    change ∑ x ∈ P, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| ≤ _
    rw [hfiber]
    have hcard_fiber : ∀ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) ≤ (2 * m : ℝ) ^ 7 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x0, hx0, rfl⟩
      have hx0p := Finset.mem_product.mp hx0
      have hB0m : x0.1.Monic := (Finset.mem_filter.mp hx0p.1).2.1.1
      have hB0om : omegaP x0.1 < K := (Finset.mem_filter.mp hx0p.1).2.2.1
      have hS0p := Finset.mem_filter.mp hx0p.2
      have hS0ir : ∀ f ∈ x0.2, f.Monic ∧ Irreducible f := fun f hf =>
        ⟨(mem_IrredLe.mp (Finset.mem_powerset.mp hS0p.1 hf)).1,
         (mem_IrredLe.mp (Finset.mem_powerset.mp hS0p.1 hf)).2.2.2.1⟩
      have hG0m : (∏ f ∈ x0.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hS0ir f hf).1)
      have hDm : (toD x0).Monic := hB0m.mul hG0m
      have hfib_le : (P.filter (fun x => toD x = toD x0)).card ≤ 2 ^ omegaP (toD x0) := by
        apply card_factorizations_squarefree_le (toD x0) hDm
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxP, hxEq⟩
        have hxp := Finset.mem_product.mp hxP
        exact ⟨(Finset.mem_filter.mp hxp.1).2.1.1,
          fun f hf => ⟨(mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hxp.2).1 hf)).1,
                       (mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hxp.2).1 hf)).2.2.2.1⟩,
          hxEq⟩
      have hom_G0 : omegaP (∏ f ∈ x0.2, f) ≤ x0.2.card := by
        unfold omegaP
        have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ x0.2, f) = x0.2.val := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
          exact normalizedFactors_of_monic_prod x0.2.val (fun f hf => hS0ir f hf)
        rw [hnf]
        exact Multiset.toFinset_card_le x0.2.val
      have hom_D_le : omegaP (toD x0) ≤ K + 2 * v := by
        change omegaP (x0.1 * ∏ f ∈ x0.2, f) ≤ K + 2 * v
        have h1 := omegaP_mul_le hB0m hG0m
        omega
      have hom_real : (omegaP (toD x0) : ℝ) ≤ 7 * Real.log m + 9 := by
        have hK_lt : (K : ℝ) < 3 * (1 + Real.log m) + 1 := Nat.ceil_lt_add_one (by linarith)
        have hlog_max_nn : 0 ≤ Real.log ((max 11 (m / 24) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (le_max_left 11 (m / 24) |> le_trans (by omega : 1 ≤ 11)))
        have hv_lt : (v : ℝ) < 3 / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
        have hlog_max : Real.log ((max 11 (m / 24) : ℕ) : ℝ) ≤ Real.log m :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega) : max 11 (m / 24) ≤ m))
        have hom_le' : (omegaP (toD x0) : ℝ) ≤ (K : ℝ) + 2 * (v : ℝ) := by exact_mod_cast hom_D_le
        linarith
      have h2pow : (2 : ℝ) ^ omegaP (toD x0) ≤ 2 ^ 9 * (m : ℝ) ^ 5 := by
        have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hrew : (2 : ℝ) ^ omegaP (toD x0) = Real.exp ((omegaP (toD x0) : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        have hrhs : (2 : ℝ) ^ 9 * (m : ℝ) ^ 5 = Real.exp (9 * Real.log 2 + 5 * Real.log m) := by
          rw [Real.exp_add, show (9 : ℝ) * Real.log 2 = ((9 : ℕ) : ℝ) * Real.log 2 by norm_num,
            show (5 : ℝ) * Real.log m = ((5 : ℕ) : ℝ) * Real.log m by norm_num,
            Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hm_rpos]
        rw [hrew, hrhs]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hfib_r : ((P.filter (fun x => toD x = toD x0)).card : ℝ) ≤ (2 : ℝ) ^ omegaP (toD x0) := by
        exact_mod_cast hfib_le
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      calc ((P.filter (fun x => toD x = toD x0)).card : ℝ)
          ≤ 2 ^ 9 * (m : ℝ) ^ 5 := hfib_r.trans h2pow
        _ ≤ 128 * (m : ℝ) ^ 7 := by
            have hcoef : (2 : ℝ) ^ 9 ≤ 128 * (m : ℝ) ^ 2 := by nlinarith
            nlinarith [pow_pos hm_rpos 5]
        _ = (2 * m : ℝ) ^ 7 := by ring
    have hImg_ok : ∀ D ∈ P.image toD, D.Monic ∧ D.natDegree ≤ K_tot ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x, hx, rfl⟩
      have hxp := Finset.mem_product.mp hx
      have hB_m : x.1 ∈ MonicPolyLe p K_deg := (Finset.mem_filter.mp hxp.1).1
      have hB_s : IsSmooth m x.1 := (Finset.mem_filter.mp hxp.1).2.1
      have hS_p := Finset.mem_filter.mp hxp.2
      have hS_sub : x.2 ⊆ IrredLe p (m / 24) := Finset.mem_powerset.mp hS_p.1
      have hG_m : (∏ f ∈ x.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1)
      have hG_c0 : (∏ f ∈ x.2, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ x.2, f).coeff 0 = ∏ f ∈ x.2, f.coeff 0 := by
          induction x.2 using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.mul_coeff_zero, ih]
        rw [hprod_c0]
        exact Finset.prod_ne_zero_iff.mpr (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.2.2)
      have hG_deg : (∏ f ∈ x.2, f).natDegree ≤ 2 * v * (m / 24) := by
        rw [Polynomial.natDegree_prod _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1.ne_zero)]
        calc ∑ f ∈ x.2, f.natDegree
            ≤ ∑ _f ∈ x.2, (m / 24) := Finset.sum_le_sum (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.1)
          _ = x.2.card * (m / 24) := by simp
          _ ≤ 2 * v * (m / 24) := Nat.mul_le_mul_right _ hS_p.2
      refine ⟨hB_s.1.mul hG_m, ?_, ?_⟩
      · rw [Polynomial.natDegree_mul hB_s.1.ne_zero hG_m.ne_zero]
        have hBdeg := (mem_MonicPolyLe.mp hB_m).2
        dsimp only [v] at hG_deg
        omega
      · rw [Polynomial.mul_coeff_zero]
        exact mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hG_c0
    calc ∑ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) *
            |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D|
        ≤ ∑ D ∈ P.image toD, ((2 * m : ℝ) ^ 7) * |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          Finset.sum_le_sum (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = ((2 * m : ℝ) ^ 7) * ∑ D ∈ P.image toD, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K_tot i₀ (P.image toD) hImg_ok) (by positivity)
  linarith

lemma omegaP_le_of_monic_dvd {p : ℕ} [Fact p.Prime] {B C : (ZMod p)[X]}
    (hBm : B.Monic) (hCm : C.Monic) (hdvd : B ∣ C) : omegaP B ≤ omegaP C := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hCm.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hBm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold omegaP
  rw [hQ, normalizedFactors_mul_of_monic hBm hQm, Multiset.toFinset_add]
  exact Finset.card_le_card Finset.subset_union_left

lemma tauP_le_of_monic_dvd {p : ℕ} [Fact p.Prime] {B C : (ZMod p)[X]}
    (hBm : B.Monic) (hCm : C.Monic) (hdvd : B ∣ C) : tauP B ≤ tauP C := by
  rw [← card_monicDivisors_eq_tauP hBm, ← card_monicDivisors_eq_tauP hCm]
  apply Finset.card_le_card
  intro D hD
  rw [mem_monicDivisors hBm] at hD
  rw [mem_monicDivisors hCm]
  exact ⟨hD.1, hD.2.trans hdvd⟩

def GoodAnatomy {M n : ℕ} (m_min m_max : ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
  ∀ i : Fin 4, ∀ m : ℕ, m_min ≤ m → m ≤ m_max →
    (((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ) ≤ 8 * (m : ℝ) * Real.log (2 * (m : ℝ))) ∧
    (omegaP (smoothPart m (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊) ∧
    ((tauP (smoothPart m (A_mod (p4 i) a)) : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))

lemma prob_bad_checkpoint_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hdeg_le : 4 * Real.log m * (m : ℝ) ≤ (K_deg : ℝ))
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => ¬ (
        (((smoothPart m (A_mod (p4 i₀) a)).natDegree : ℝ) ≤ 4 * Real.log m * (m : ℝ)) ∧
        (omegaP (smoothPart m (A_mod (p4 i₀) a)) < ⌈3 * (1 + Real.log m)⌉₊) ∧
        ((tauP (smoothPart m (A_mod (p4 i₀) a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) ≤
      Real.exp 28 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  set p := p4 i₀
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hlogm_ge : (5 : ℝ) ≤ Real.log m := by
    have h200 : Real.exp 5 ≤ (m : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 5) h200
  let E1 (a : Fin n → Fin (M + 1)) : Prop :=
    4 * Real.log m * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)
  let E2 (a : Fin n → Fin (M + 1)) : Prop :=
    (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧
      ⌈3 * (1 + Real.log m)⌉₊ ≤ omegaP (smoothPart m (A_mod p a))
  let E3 (a : Fin n → Fin (M + 1)) : Prop :=
    (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧
      omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + Real.log m)⌉₊ ∧
      (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)
  have hcov : ∀ a ∈ sampleSpace M n,
      ¬ ((((smoothPart m (A_mod p a)).natDegree : ℝ) ≤ 4 * Real.log m * (m : ℝ)) ∧
         (omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + Real.log m)⌉₊) ∧
         ((tauP (smoothPart m (A_mod p a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))) →
      E1 a ∨ E2 a ∨ E3 a := by
    intro a _ hnot
    by_cases h1 : 4 * Real.log m * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)
    · exact Or.inl h1
    · push Not at h1
      have hdegK : (smoothPart m (A_mod p a)).natDegree ≤ K_deg := by
        exact_mod_cast h1.trans hdeg_le
      by_cases h2 : ⌈3 * (1 + Real.log m)⌉₊ ≤ omegaP (smoothPart m (A_mod p a))
      · exact Or.inr (Or.inl ⟨hdegK, h2⟩)
      · push Not at h2
        have h3 : (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod p a)) : ℝ) := by
          by_contra hle; push Not at hle; exact hnot ⟨h1, h2, hle⟩
        exact Or.inr (Or.inr ⟨hdegK, h2, h3⟩)
  have hsplit : prob M n (fun a => ¬ (
        (((smoothPart m (A_mod p a)).natDegree : ℝ) ≤ 4 * Real.log m * (m : ℝ)) ∧
        (omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + Real.log m)⌉₊) ∧
        ((tauP (smoothPart m (A_mod p a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) ≤
      prob M n E1 + prob M n E2 + prob M n E3 := by
    calc _ ≤ prob M n (fun a => E1 a ∨ (E2 a ∨ E3 a)) := prob_mono M n hcov
      _ ≤ prob M n E1 + prob M n (fun a => E2 a ∨ E3 a) := prob_union_le M n E1 (fun a => E2 a ∨ E3 a)
      _ ≤ prob M n E1 + (prob M n E2 + prob M n E3) := add_le_add le_rfl (prob_union_le M n E2 E3)
      _ = prob M n E1 + prob M n E2 + prob M n E3 := by ring
  have hE1 : prob M n E1 ≤ Real.exp 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + deltaP4 M n K_tot := by
    have h91 := prob_deg_smoothPart_gt_le (M := M) (n := n) (m := m) i₀
      (C := 1) (u := 4 * Real.log m) le_rfl (by have h200 : (200 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith) (by linarith)
    have hKfloor : ⌊4 * Real.log m * (m : ℝ)⌋₊ ≤ K_tot := by
      have h1 : ⌊4 * Real.log m * (m : ℝ)⌋₊ ≤ K_deg := Nat.floor_le_of_le hdeg_le
      omega
    have hdel : deltaP4 M n ⌊4 * Real.log m * (m : ℝ)⌋₊ ≤ deltaP4 M n K_tot := deltaP4_mono M n hKfloor
    have hmain1 : Real.exp (Real.exp 1 + 1 + 23) * (m : ℝ) * Real.exp (-1 * (4 * Real.log m)) ≤
        Real.exp 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      have hexp_c : Real.exp (Real.exp 1 + 1 + 23) ≤ Real.exp 27 := by
        apply Real.exp_le_exp.mpr
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        linarith
      have hmpow : (m : ℝ) * Real.exp (-1 * (4 * Real.log m)) = (m : ℝ) ^ (-3 : ℝ) := by
        calc (m : ℝ) * Real.exp (-1 * (4 * Real.log m))
            = Real.exp (Real.log m) * Real.exp (-1 * (4 * Real.log m)) := by rw [Real.exp_log hm_rpos]
          _ = Real.exp (Real.log m * -3) := by rw [← Real.exp_add]; congr 1; ring
          _ = (m : ℝ) ^ (-3 : ℝ) := (Real.rpow_def_of_pos hm_rpos _).symm
      have hrpow_le : (m : ℝ) ^ (-3 : ℝ) ≤ (m : ℝ) ^ (-(1 / 160400 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
      calc Real.exp (Real.exp 1 + 1 + 23) * (m : ℝ) * Real.exp (-1 * (4 * Real.log m))
          = Real.exp (Real.exp 1 + 1 + 23) * ((m : ℝ) * Real.exp (-1 * (4 * Real.log m))) := by ring
        _ = Real.exp (Real.exp 1 + 1 + 23) * (m : ℝ) ^ (-3 : ℝ) := by rw [hmpow]
        _ ≤ Real.exp 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) :=
            mul_le_mul hexp_c hrpow_le (Real.rpow_nonneg hm_rpos.le _) (Real.exp_pos _).le
    linarith
  have hE2 : prob M n E2 ≤ Real.exp 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
    have h92 := prob_omega_smoothPart_ge_three_le (M := M) (n := n) (m := m) (K_deg := K_deg) (K_tot := K_tot)
      i₀ hM hn hm hK
    have hm_inv : 1 / (m : ℝ) ≤ (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have hmain2 : Real.exp 20 / (m : ℝ) ≤ Real.exp 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hm_inv (Real.exp_pos _).le
    linarith
  have hE3 : prob M n E3 ≤ Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
    prob_tau_smoothPart_gt_le i₀ hM hn hm hK
  have hconst_sum' : Real.exp 27 + Real.exp 20 + Real.exp 15 ≤ Real.exp 28 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h20 : Real.exp 20 ≤ (1 / 2 : ℝ) * Real.exp 27 := by
      have h7 : (2 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
      have hmul : Real.exp 20 * Real.exp 7 = Real.exp 27 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 20]
    have h15 : Real.exp 15 ≤ (1 / 2 : ℝ) * Real.exp 27 := by
      have h12 : (2 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
      have hmul : Real.exp 15 * Real.exp 12 = Real.exp 27 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 15]
    have h28 : 2 * Real.exp 27 ≤ Real.exp 28 := by
      have hmul : Real.exp 1 * Real.exp 27 = Real.exp 28 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 27]
    linarith
  have hdel_nn : 0 ≤ deltaP4 M n K_tot :=
    Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n K_tot d c))
  have h2m_ge1 : (1 : ℝ) ≤ 2 * m := by linarith
  have hpow1 : (1 : ℝ) ≤ (2 * m : ℝ) ^ 8 := one_le_pow₀ h2m_ge1
  have hpow7 : ((2 * m : ℝ) ^ 7) ≤ (2 * m : ℝ) ^ 8 := by
    calc (2 * m : ℝ) ^ 7 = (2 * m : ℝ) ^ 7 * 1 := (mul_one _).symm
      _ ≤ (2 * m : ℝ) ^ 7 * (2 * m : ℝ) := mul_le_mul_of_nonneg_left h2m_ge1 (by positivity)
      _ = (2 * m : ℝ) ^ 8 := by ring
  have hdel_comb : deltaP4 M n K_tot + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot ≤
      3 * ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
    nlinarith
  have hmain_comb : Real.exp 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) +
        Real.exp 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) +
        Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) ≤
      Real.exp 28 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hconst_sum' (Real.rpow_nonneg hm_rpos.le (-(1 / 160400 : ℝ)))
    linarith
  linarith

lemma prob_bad_anatomy_le {M n m_min m_max K_deg K_tot : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm_min : 200 ≤ m_min) (hm_le : m_min ≤ m_max)
    (hdeg_le : 4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg : ℝ))
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot) :
    prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a) ≤
      4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
         3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) := by
  set J := Nat.log 2 (m_max / m_min) + 2
  let cp (j : ℕ) : ℕ := m_min * 2 ^ j
  have hm_min_pos : 0 < m_min := by omega
  have hcp_bounds : ∀ j ∈ Finset.range J, m_min ≤ cp j ∧ cp j ≤ 2 * m_max := by
    intro j hj
    rw [Finset.mem_range] at hj
    constructor
    · exact Nat.le_mul_of_pos_right m_min (by positivity)
    · by_cases hj0 : j = 0
      · subst hj0; simp [cp]; omega
      · have hle : j - 1 ≤ Nat.log 2 (m_max / m_min) := by omega
        have hpow : 2 ^ (j - 1) ≤ m_max / m_min :=
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle).trans
            (Nat.pow_log_le_self 2 (Nat.div_pos hm_le hm_min_pos).ne')
        have hmul : m_min * 2 ^ (j - 1) ≤ m_max := by
          calc m_min * 2 ^ (j - 1) ≤ m_min * (m_max / m_min) := Nat.mul_le_mul_left _ hpow
            _ ≤ m_max := Nat.mul_div_le m_max m_min
        have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
        dsimp only [cp]; rw [h2j, ← mul_assoc, mul_comm m_min 2, mul_assoc]; omega
  have hcover : ∀ a ∈ sampleSpace M n, ¬ GoodAnatomy (M := M) (n := n) m_min m_max a →
      ∃ i : Fin 4, ∃ j ∈ Finset.range J, ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))) := by
    intro a _ hnot
    by_contra hall
    push Not at hall
    apply hnot
    intro i m hm1 hm2
    let j := Nat.log 2 (m / m_min) + 1
    have hj_mem : j ∈ Finset.range J := by
      rw [Finset.mem_range]
      have hdiv : m / m_min ≤ m_max / m_min := Nat.div_le_div_right hm2
      have hlog : Nat.log 2 (m / m_min) ≤ Nat.log 2 (m_max / m_min) := Nat.log_mono_right hdiv
      omega
    have hm_le_cp : m ≤ cp j := by
      have hlt : m / m_min < 2 ^ j := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m / m_min)
      have h1 : m < m_min * (m / m_min + 1) := by
        have := Nat.lt_div_mul_add (a := m) hm_min_pos
        linarith [Nat.mul_comm (m / m_min) m_min]
      have h2 : m_min * (m / m_min + 1) ≤ m_min * 2 ^ j := Nat.mul_le_mul_left _ hlt
      dsimp only [cp]; omega
    have hcp_le_2m : cp j ≤ 2 * m := by
      have hpow : 2 ^ (Nat.log 2 (m / m_min)) ≤ m / m_min :=
        Nat.pow_log_le_self 2 (Nat.div_pos hm1 hm_min_pos).ne'
      have hmul : m_min * 2 ^ (Nat.log 2 (m / m_min)) ≤ m :=
        (Nat.mul_le_mul_left _ hpow).trans (Nat.mul_div_le m m_min)
      dsimp only [cp, j]; rw [pow_succ, mul_comm _ 2, ← mul_assoc, mul_comm m_min 2, mul_assoc]; omega
    obtain ⟨hdeg_j, hom_j, htau_j⟩ := hall i j hj_mem
    have hdvd : smoothPart m (A_mod (p4 i) a) ∣ smoothPart (cp j) (A_mod (p4 i) a) :=
      smoothPart_dvd_smoothPart hm_le_cp _
    have hsm_m := smoothPart_monic m (A_mod (p4 i) a)
    have hsm_j := smoothPart_monic (cp j) (A_mod (p4 i) a)
    have hcp_pos : (0 : ℝ) < (cp j : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_min_pos (hcp_bounds j hj_mem).1)
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_min_pos hm1)
    have hcp_le_2m_r : (cp j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hcp_le_2m
    have hlog_le : Real.log (cp j : ℝ) ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hcp_pos hcp_le_2m_r
    have hlog_nn : 0 ≤ Real.log (cp j : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 200) (le_trans hm_min (hcp_bounds j hj_mem).1)))
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ) ≤ ((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) := by
        exact_mod_cast Polynomial.natDegree_le_of_dvd hdvd hsm_j.ne_zero
      calc ((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ)
          ≤ 4 * Real.log (cp j : ℝ) * (cp j : ℝ) := h1.trans hdeg_j
        _ ≤ 4 * Real.log (2 * (m : ℝ)) * (2 * (m : ℝ)) := by
            have hmul := mul_le_mul hlog_le hcp_le_2m_r hcp_pos.le (hlog_nn.trans hlog_le)
            linarith
        _ = 8 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by ring
    · have h1 : omegaP (smoothPart m (A_mod (p4 i) a)) ≤ omegaP (smoothPart (cp j) (A_mod (p4 i) a)) :=
        omegaP_le_of_monic_dvd hsm_m hsm_j hdvd
      have hceil : ⌈3 * (1 + Real.log (cp j : ℝ))⌉₊ ≤ ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ :=
        Nat.ceil_mono (by linarith)
      omega
    · have h1 : (tauP (smoothPart m (A_mod (p4 i) a)) : ℝ) ≤ (tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) := by
        exact_mod_cast tauP_le_of_monic_dvd hsm_m hsm_j hdvd
      have hexp_pos : (0 : ℝ) ≤ (201 / 200 : ℝ) * Real.log 2 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hexp_le1 : (201 / 200 : ℝ) * Real.log 2 ≤ 1 := by
        have hlog2 := Real.log_two_lt_d9
        linarith
      have h2pow : (2 : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) ≤ 2 := by
        calc (2 : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
          _ = 2 := Real.rpow_one 2
      calc (tauP (smoothPart m (A_mod (p4 i) a)) : ℝ)
          ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) := h1.trans htau_j
        _ ≤ (2 * (m : ℝ)) ^ ((201 / 200 : ℝ) * Real.log 2) :=
            Real.rpow_le_rpow hcp_pos.le hcp_le_2m_r hexp_pos
        _ = (2 : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) :=
            Real.mul_rpow (by norm_num) hm_rpos.le
        _ ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hm_rpos.le _)
  have hunion : prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a) ≤
      ∑ i : Fin 4, ∑ j ∈ Finset.range J, prob M n (fun a => ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) := by
    calc _ ≤ prob M n (fun a => ∃ i ∈ (Finset.univ : Finset (Fin 4)), ∃ j ∈ Finset.range J, ¬ (
              (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
              (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
              ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) :=
            prob_mono M n (fun a ha h => by obtain ⟨i, j, hj, hbad⟩ := hcover a ha h; exact ⟨i, Finset.mem_univ i, j, hj, hbad⟩)
      _ ≤ ∑ i : Fin 4, prob M n (fun a => ∃ j ∈ Finset.range J, ¬ (
              (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
              (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
              ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) :=
            prob_bUnion_le M n Finset.univ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ => prob_bUnion_le M n (Finset.range J) _)
  have hterm : ∀ i : Fin 4, ∀ j ∈ Finset.range J,
      prob M n (fun a => ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) ≤
      Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot := by
    intro i j hj
    obtain ⟨hcp_ge, hcp_le⟩ := hcp_bounds j hj
    have hcp_200 : 200 ≤ cp j := le_trans hm_min hcp_ge
    have hcp_pos : (0 : ℝ) < (cp j : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 200) hcp_200)
    have hcp_le_r : (cp j : ℝ) ≤ 2 * (m_max : ℝ) := by exact_mod_cast hcp_le
    have hdeg_j : 4 * Real.log (cp j : ℝ) * (cp j : ℝ) ≤ (K_deg : ℝ) := by
      have hlog_le : Real.log (cp j : ℝ) ≤ Real.log (2 * (m_max : ℝ)) := Real.log_le_log hcp_pos hcp_le_r
      have hlog_nn : 0 ≤ Real.log (cp j : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 200) hcp_200))
      have hmul := mul_le_mul hlog_le hcp_le_r hcp_pos.le (hlog_nn.trans hlog_le)
      linarith
    have hK_j : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ * (cp j / 24) ≤ K_tot := by
      have hdiv : cp j / 24 ≤ 2 * m_max / 24 := Nat.div_le_div_right hcp_le
      have hmax : max 11 (cp j / 24) ≤ max 11 (2 * m_max / 24) := max_le_max le_rfl hdiv
      have hceil : ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ ≤
          ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ := by
        apply Nat.ceil_mono
        have hlog : Real.log ((max 11 (cp j / 24) : ℕ) : ℝ) ≤ Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _)))
            (by exact_mod_cast hmax)
        linarith
      have hmul : 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ * (cp j / 24) ≤
          2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hceil) hdiv
      omega
    have hcp := prob_bad_checkpoint_le (M := M) (n := n) (m := cp j) (K_deg := K_deg) (K_tot := K_tot)
      i hM hn hcp_200 hdeg_j hK_j
    have hrpow_le : (cp j : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [Real.rpow_neg hcp_pos.le, Real.rpow_neg (by exact_mod_cast hm_min_pos.le)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hm_min_pos) _)
      exact Real.rpow_le_rpow (by exact_mod_cast hm_min_pos.le) (by exact_mod_cast hcp_ge) (by norm_num)
    have hpow8 : ((2 * (cp j : ℝ)) ^ 8) ≤ (4 * (m_max : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 8
    have hdel_nn : 0 ≤ deltaP4 M n K_tot :=
      Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n K_tot d c))
    calc _ ≤ Real.exp 28 * (cp j : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((2 * (cp j : ℝ)) ^ 8) * deltaP4 M n K_tot := hcp
      _ ≤ Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * deltaP4 M n K_tot := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow8 (by norm_num)) hdel_nn
  calc prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a)
      ≤ ∑ i : Fin 4, ∑ j ∈ Finset.range J,
          (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) :=
        hunion.trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (hterm i)))
    _ = 4 * (J : ℝ) * (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

lemma smoothPart_dvd_of_monic_dvd {p m : ℕ} [Fact p.Prime] {E A : (ZMod p)[X]}
    (hEm : E.Monic) (hAm : A.Monic) (hdvd : E ∣ A) :
    smoothPart m E ∣ smoothPart m A := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hAm.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hEm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold smoothPart
  rw [hQ, normalizedFactors_mul_of_monic hEm hQm, Multiset.filter_add, Multiset.prod_add]
  exact dvd_mul_right _ _

lemma roughPart_dvd_of_monic_dvd {p m : ℕ} [Fact p.Prime] {E A : (ZMod p)[X]}
    (hEm : E.Monic) (hAm : A.Monic) (hdvd : E ∣ A) :
    roughPart m E ∣ roughPart m A := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hAm.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hEm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold roughPart
  rw [hQ, normalizedFactors_mul_of_monic hEm hQm, Multiset.filter_add, Multiset.prod_add]
  exact dvd_mul_right _ _

lemma smoothPart_mul_of_isSmooth_isRough {p m : ℕ} [Fact p.Prime] {B E : (ZMod p)[X]}
    (hB : IsSmooth m B) (hE : IsRough m E) :
    smoothPart m (B * E) = B ∧ roughPart m (B * E) = E := by
  have hsm : smoothPart m (B * E) = smoothPart m B * smoothPart m E := by
    unfold smoothPart
    rw [normalizedFactors_mul_of_monic hB.1 hE.1, Multiset.filter_add, Multiset.prod_add]
  have hr : roughPart m (B * E) = roughPart m B * roughPart m E := by
    unfold roughPart
    rw [normalizedFactors_mul_of_monic hB.1 hE.1, Multiset.filter_add, Multiset.prod_add]
  have hsmE : smoothPart m E = 1 := by
    unfold smoothPart
    have h0 : (UniqueFactorizationMonoid.normalizedFactors E).filter
        (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m) = 0 :=
      Multiset.filter_eq_nil.mpr (fun I hI h => hE.2 I hI h)
    rw [h0, Multiset.prod_zero]
  have hrB : roughPart m B = 1 := by
    unfold roughPart
    have h0 : (UniqueFactorizationMonoid.normalizedFactors B).filter
        (fun I => ¬ (I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)) = 0 :=
      Multiset.filter_eq_nil.mpr (fun I hI hnot => hnot (hB.2 I hI))
    rw [h0, Multiset.prod_zero]
  rw [hsm, smoothPart_eq_self_of_isSmooth hB, hsmE, mul_one,
      hr, hrB, one_mul, roughPart_eq_self_of_isRough hE]
  exact ⟨rfl, rfl⟩

lemma isRough_mono {p m₁ m₂ : ℕ} [Fact p.Prime] {E : (ZMod p)[X]}
    (hm : m₁ ≤ m₂) (hE : IsRough m₂ E) : IsRough m₁ E :=
  ⟨hE.1, fun I hI ⟨hc0, hdeg⟩ => hE.2 I hI ⟨hc0, hdeg.trans hm⟩⟩

lemma coeff_zero_ne_of_monic_dvd {p : ℕ} [Fact p.Prime] {E D : (ZMod p)[X]}
    (hD0 : D.coeff 0 ≠ 0) (hdvd : E ∣ D) : E.coeff 0 ≠ 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  intro hE0
  apply hD0
  rw [hQ, Polynomial.mul_coeff_zero, hE0, zero_mul]

lemma sum_inv_normP_smooth_le {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (S : Finset (ZMod p)[X]) (hS : ∀ B ∈ S, IsSmooth m B) :
    ∑ B ∈ S, 1 / normP p B ≤ Real.exp 3 * (m : ℝ) := by
  have heul := sum_inv_normP_le_euler_prod (IrredLe p m)
    (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
    S (fun B hB => ⟨(hS B hB).1, fun f hf => mem_IrredLe_of_isSmooth (hS B hB) hf⟩)
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hprod_inv : (∏ f ∈ IrredLe p m, (1 - 1 / normP p f))⁻¹ ≤ Real.exp 3 * (m : ℝ) := by
    rw [← Finset.prod_inv_distrib]
    have hpt : ∀ f ∈ IrredLe p m, (1 - 1 / normP p f)⁻¹ ≤
        Real.exp (1 / normP p f + 2 / (normP p f) ^ 2) := by
      intro f hf
      set x := 1 / normP p f
      have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
      have hx0 : 0 ≤ x := div_nonneg zero_le_one (normP_nonneg f)
      have hx1 : x ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
      have h1x : 0 < 1 - x := by linarith
      rw [← Real.exp_log (inv_pos.mpr h1x)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
      have halg : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
        rw [inv_eq_one_div]
        have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
        rw [h1, div_le_iff₀ h1x]
        nlinarith
      have hsq : 2 * x ^ 2 = 2 / (normP p f) ^ 2 := by simp [x]; ring
      linarith
    calc ∏ f ∈ IrredLe p m, (1 - 1 / normP p f)⁻¹
        ≤ ∏ f ∈ IrredLe p m, Real.exp (1 / normP p f + 2 / (normP p f) ^ 2) :=
          Finset.prod_le_prod (fun f hf => inv_nonneg.mpr (by
            have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
            have : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
            linarith)) hpt
      _ = Real.exp (∑ f ∈ IrredLe p m, 1 / normP p f + 2 * ∑ f ∈ IrredLe p m, 1 / (normP p f) ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro f _; ring
      _ ≤ Real.exp ((1 + Real.log m) + 2) := by
          apply Real.exp_le_exp.mpr
          linarith [sum_inv_normP_IrredLe_le p m hm, sum_inv_normP_sq_IrredLe_le p m]
      _ = Real.exp 3 * Real.exp (Real.log m) := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp 3 * (m : ℝ) := by rw [Real.exp_log hm_rpos]
  exact heul.trans hprod_inv

lemma single_prime_divisor_main_le {p m K_deg k_i v : ℕ} [Fact p.Prime]
    (hm : 200 ≤ m)
    (hv : 4 * ∑ f ∈ IrredLe p (m / 24), 1 / normP p f ≤ (2 * v + 1 : ℝ))
    (hdeg_room : K_deg + 2 * v * (m / 24) ≤ k_i)
    (SB : Finset (ZMod p)[X])
    (hSB : ∀ B ∈ SB, IsSmooth m B ∧ B.natDegree ≤ K_deg ∧
      (tauP B : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))
    (SE : (ZMod p)[X] → Finset (ZMod p)[X])
    (hSE : ∀ B ∈ SB, ∀ E ∈ SE B, IsRough m E ∧
      ∃ E' ∈ monicDivisors B, E'.natDegree + E.natDegree = k_i) :
    (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) *
      (∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2)) ≤
      Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hprod_le : ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 48 / (m : ℝ) := by
    have h1 := prod_one_sub_inv_normP_le p (m / 24)
    have h2 : (m : ℝ) ≤ 24 * ((m / 24 : ℕ) + 1 : ℝ) := by
      have : m ≤ 24 * (m / 24 + 1) := by omega
      exact_mod_cast this
    calc _ ≤ 2 / ((m / 24 : ℕ) + 1 : ℝ) := h1
      _ ≤ 48 / (m : ℝ) := by rw [div_le_div_iff₀ (by positivity) hm_rpos]; linarith
  have hprod_nn : 0 ≤ ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) :=
    Finset.prod_nonneg (fun f hf => by
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
      have : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
      linarith)
  have hsumE : ∀ B ∈ SB, ∑ E ∈ SE B, 1 / normP p E ≤
      192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
    intro B hB
    have hB_s := (hSB B hB).1
    have hB_deg := (hSB B hB).2.1
    have hB_tau := (hSB B hB).2.2
    let U := (monicDivisors B).biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)))
    have hsub : SE B ⊆ U := by
      intro E hE
      obtain ⟨hEr, E', hE'div, hdeg_eq⟩ := hSE B hB E hE
      refine Finset.mem_biUnion.mpr ⟨E', hE'div, Finset.mem_filter.mpr ⟨?_, isRough_mono (Nat.div_le_self m 24) hEr⟩⟩
      exact mem_MonicPoly.mpr ⟨hEr.1, by omega⟩
    have hsumU : ∑ E ∈ SE B, 1 / normP p E ≤
        ∑ E' ∈ monicDivisors B, ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun E _ _ => div_nonneg zero_le_one (normP_nonneg E))).trans ?_
      have hbi : ∀ s : Finset (ZMod p)[X], ∑ E ∈ s.biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24))), 1 / normP p E ≤
          ∑ E' ∈ s, ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          set A1 := (MonicPoly p (k_i - a.natDegree)).filter (IsRough (m / 24))
          set A2 := s.biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)))
          have hui := Finset.sum_union_inter (s₁ := A1) (s₂ := A2) (f := fun E => 1 / normP p E)
          have hnn : 0 ≤ ∑ E ∈ A1 ∩ A2, 1 / normP p E :=
            Finset.sum_nonneg (fun E _ => div_nonneg zero_le_one (normP_nonneg E))
          linarith
      exact hbi (monicDivisors B)
    have hinner : ∀ E' ∈ monicDivisors B,
        ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E ≤ 96 / (m : ℝ) := by
      intro E' hE'
      have hE'deg : E'.natDegree ≤ K_deg :=
        (Polynomial.natDegree_le_of_dvd ((mem_monicDivisors hB_s.1).mp hE').2 hB_s.1.ne_zero).trans hB_deg
      set j := k_i - E'.natDegree
      have hj_ge : 2 * v * (m / 24) ≤ j := by omega
      have hsum_eq : ∑ E ∈ (MonicPoly p j).filter (IsRough (m / 24)), 1 / normP p E =
          (((MonicPoly p j).filter (IsRough (m / 24))).card : ℝ) / (p : ℝ) ^ j := by
        have hconst : ∑ E ∈ (MonicPoly p j).filter (IsRough (m / 24)), 1 / normP p E =
            ∑ _E ∈ (MonicPoly p j).filter (IsRough (m / 24)), (1 / (p : ℝ) ^ j) :=
          Finset.sum_congr rfl (fun E hE => by
            rw [normP, (mem_MonicPoly.mp (Finset.mem_filter.mp hE).1).2])
        rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hsum_eq]
      have hcr := card_rough_MonicPoly_le hv hj_ge
      have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
      linarith
    calc ∑ E ∈ SE B, 1 / normP p E
        ≤ ∑ _E' ∈ monicDivisors B, (96 / (m : ℝ)) := hsumU.trans (Finset.sum_le_sum hinner)
      _ = ((monicDivisors B).card : ℝ) * (96 / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (tauP B : ℝ) * (96 / (m : ℝ)) := by rw [card_monicDivisors_eq_tauP hB_s.1]
      _ ≤ (2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)) * (96 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_tau (by positivity)
      _ = 192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
          rw [Real.rpow_sub hm_rpos, Real.rpow_one]; ring
  have hsig : ∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2) ≤
      (Real.exp 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) := by
    rw [Finset.sum_sigma]
    have hsplit : ∑ B ∈ SB, ∑ E ∈ SE B, 1 / normP p (B * E) =
        ∑ B ∈ SB, (1 / normP p B) * ∑ E ∈ SE B, 1 / normP p E := by
      apply Finset.sum_congr rfl; intro B hB
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro E hE
      rw [normP_mul (hSB B hB).1.1.ne_zero (hSE B hB E hE).1.1.ne_zero, one_div_mul_one_div]
    rw [hsplit]
    calc ∑ B ∈ SB, (1 / normP p B) * ∑ E ∈ SE B, 1 / normP p E
        ≤ ∑ B ∈ SB, (1 / normP p B) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) :=
          Finset.sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (hsumE B hB) (div_nonneg zero_le_one (normP_nonneg B)))
      _ = (∑ B ∈ SB, 1 / normP p B) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.exp 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) :=
          mul_le_mul_of_nonneg_right (sum_inv_normP_smooth_le hm_pos SB (fun B hB => (hSB B hB).1)) (by positivity)
  have hconst : (96 : ℝ) * 192 * Real.exp 3 ≤ Real.exp 13 := by
    have hgt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2.71 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have hnum : (96 : ℝ) * 192 < (2.71 : ℝ) ^ 10 := by norm_num
    have h13 : Real.exp 10 * Real.exp 3 = Real.exp 13 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 3]
  have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
  calc (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) * (∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2))
      ≤ (96 / (m : ℝ)) * ((Real.exp 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1))) :=
        mul_le_mul (by linarith) hsig (Finset.sum_nonneg (fun _ _ => div_nonneg zero_le_one (normP_nonneg _))) (by positivity)
    _ = ((96 : ℝ) * 192 * Real.exp 3) * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
        field_simp
    _ ≤ Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hm_rpos.le _)

lemma prob_good_divisor_deg_tuple_le {M n m_min m_max m k K_tot : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm200 : 200 ≤ m) (hm_lo : m_min ≤ m) (hm_hi : m ≤ m_max)
    (k_tup : Fin 4 → ℕ)
    (hk_lo : ∀ i, ⌊8 * (m : ℝ) * Real.log (2 * (m : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ k_tup i)
    (hk_hi : ∀ i, k_tup i ≤ k)
    (hK_tot : k + ⌊8 * (m : ℝ) * Real.log (2 * (m : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) ≤
      (Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 +
      ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 * deltaP4 M n K_tot := by
  set K_deg := ⌊8 * (m : ℝ) * Real.log (2 * (m : ℝ))⌋₊
  set v := ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hv_ok : ∀ i : Fin 4, 4 * ∑ f ∈ IrredLe (p4 i) (m / 24), 1 / normP (p4 i) f ≤ (2 * v + 1 : ℝ) := by
    intro i
    have hm24 : 1 ≤ m / 24 := by omega
    have hsum := sum_inv_normP_IrredLe_le (p4 i) (m / 24) hm24
    have hlog_le : Real.log ((m / 24 : ℕ) : ℝ) ≤ Real.log ((max 11 (m / 24) : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hm24) (by exact_mod_cast le_max_right 11 (m / 24))
    have hv_ge : (3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ) ≤ (v : ℝ) := Nat.le_ceil _
    linarith
  let SB (i : Fin 4) : Finset (ZMod (p4 i))[X] :=
    (MonicPolyLe (p4 i) K_deg).filter (fun B =>
      IsSmooth m B ∧
      omegaP B < ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ ∧
      (tauP B : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))
  let SE (i : Fin 4) (B : (ZMod (p4 i))[X]) : Finset (ZMod (p4 i))[X] :=
    (MonicPolyLe (p4 i) (k_tup i)).filter (fun E =>
      IsRough m E ∧ E.coeff 0 ≠ 0 ∧ ∃ E' ∈ monicDivisors B, E'.natDegree + E.natDegree = k_tup i)
  let C_i (i : Fin 4) : Finset (Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) := (SB i).sigma (SE i)
  let C : Finset ((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) := Fintype.piFinset C_i
  have hcover : ∀ a ∈ sampleSpace M n,
      (GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) →
      ∃ x ∈ C, ∀ i : Fin 4, (x i).1 * (x i).2 ∣ A_mod (p4 i) a ∧
        ∀ f ∈ IrredLe (p4 i) (m / 24), ¬ ((x i).1 * (x i).2 * f ∣ A_mod (p4 i) a) := by
    intro a _ ⟨hgood, hex⟩
    choose E hEm hEc0 hEdeg hEdvd using hex
    let x : (i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X] :=
      fun i => ⟨smoothPart m (A_mod (p4 i) a), roughPart m (E i)⟩
    refine ⟨x, Fintype.mem_piFinset.mpr (fun i => ?_), fun i => ?_⟩
    · obtain ⟨hdeg_a, hom_a, htau_a⟩ := hgood i m hm_lo hm_hi
      have hB_deg : (smoothPart m (A_mod (p4 i) a)).natDegree ≤ K_deg := Nat.le_floor hdeg_a
      have hB_mem : smoothPart m (A_mod (p4 i) a) ∈ SB i :=
        Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨smoothPart_monic m _, hB_deg⟩,
          isSmooth_smoothPart m _, hom_a, htau_a⟩
      have hE_split := smoothPart_mul_roughPart m (hEm i)
      have hE'_dvd : smoothPart m (E i) ∣ smoothPart m (A_mod (p4 i) a) :=
        smoothPart_dvd_of_monic_dvd (hEm i) (A_mod_monic (p4 i) a) (hEdvd i)
      have hE'_mem : smoothPart m (E i) ∈ monicDivisors (smoothPart m (A_mod (p4 i) a)) :=
        (mem_monicDivisors (smoothPart_monic m _)).mpr ⟨smoothPart_monic m _, hE'_dvd⟩
      have hdeg_add : (smoothPart m (E i)).natDegree + (roughPart m (E i)).natDegree = k_tup i := by
        rw [← Polynomial.natDegree_mul (smoothPart_monic m _).ne_zero (roughPart_monic m _).ne_zero,
          hE_split, hEdeg i]
      have hE''_c0 : (roughPart m (E i)).coeff 0 ≠ 0 :=
        coeff_zero_ne_of_monic_dvd (hEc0 i) ⟨smoothPart m (E i), by rw [mul_comm, hE_split]⟩
      have hE''_mem : roughPart m (E i) ∈ SE i (smoothPart m (A_mod (p4 i) a)) :=
        Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨roughPart_monic m _, by omega⟩,
          isRough_roughPart m _, hE''_c0, smoothPart m (E i), hE'_mem, hdeg_add⟩
      exact Finset.mem_sigma.mpr ⟨hB_mem, hE''_mem⟩
    · have hAm := A_mod_monic (p4 i) a
      have hA_split := smoothPart_mul_roughPart m hAm
      have hE''_dvd_r : roughPart m (E i) ∣ roughPart m (A_mod (p4 i) a) :=
        roughPart_dvd_of_monic_dvd (hEm i) hAm (hEdvd i)
      constructor
      · rw [← hA_split]
        exact mul_dvd_mul_left _ hE''_dvd_r
      · intro f hf hdvd
        rw [← hA_split, mul_assoc, mul_dvd_mul_iff_left (smoothPart_monic m _).ne_zero] at hdvd
        have hf_dvd : f ∣ roughPart m (A_mod (p4 i) a) := (dvd_mul_left _ _).trans hdvd
        have hf_m : f ∈ IrredLe (p4 i) m := by
          rcases mem_IrredLe.mp hf with ⟨h1, h2, h3, h4, h5⟩
          exact mem_IrredLe.mpr ⟨h1, h2, h3.trans (Nat.div_le_self m 24), h4, h5⟩
        exact (isRough_iff_not_dvd_IrredLe (roughPart_monic m _)).mp (isRough_roughPart m _) f hf_m hf_dvd
  let Pset : Finset ((i : Fin 4) → Finset (ZMod (p4 i))[X]) :=
    Fintype.piFinset (fun i : Fin 4 => (IrredLe (p4 i) (m / 24)).powerset.filter (fun s => s.card ≤ 2 * v))
  have hsieve : prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) ≤
      (∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
        (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f))) +
      (∑ x ∈ C, ∑ S ∈ Pset,
        |prob M n (fun a => ∀ i, (x i).1 * (x i).2 * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) ((x i).1 * (x i).2 * ∏ f ∈ S i, f)|) := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ x ∈ C, prob M n (fun a => ∀ i : Fin 4, (x i).1 * (x i).2 ∣ A_mod (p4 i) a ∧
              ∀ f ∈ IrredLe (p4 i) (m / 24), ¬ ((x i).1 * (x i).2 * f ∣ A_mod (p4 i) a)) :=
            (prob_mono M n hcover).trans (prob_bUnion_le M n C _)
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
            have hBm : ∀ i : Fin 4, ((x i).1 * (x i).2).Monic := fun i => by
              have hxi := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hx i)
              exact (Finset.mem_filter.mp hxi.1).2.1.1.mul (Finset.mem_filter.mp hxi.2).2.1.1
            exact brun_sieve_p4 hM hn hBm (fun i => IrredLe (p4 i) (m / 24)) (fun _ => Finset.Subset.rfl) hv_ok)
  have hMain : ∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
        (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) ≤
      (Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 := by
    have hfactor : ∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
          (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) =
        ∏ i : Fin 4, ((2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
          ∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_univ_sum C_i (fun i y => 1 / normP (p4 i) (y.1 * y.2))]
      have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [h16, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      ring
    rw [hfactor]
    have hsingle : ∀ i : Fin 4,
        (2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
          (∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2)) ≤
        Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
      intro i
      exact single_prime_divisor_main_le hm200 (hv_ok i) (hk_lo i) (SB i)
        (fun B hB => ⟨(Finset.mem_filter.mp hB).2.1, (mem_MonicPolyLe.mp (Finset.mem_filter.mp hB).1).2,
          (Finset.mem_filter.mp hB).2.2.2⟩)
        (SE i) (fun B _ E hE => ⟨(Finset.mem_filter.mp hE).2.1, (Finset.mem_filter.mp hE).2.2.2⟩)
    calc ∏ i : Fin 4, ((2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
            ∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2))
        ≤ ∏ _i : Fin 4, (Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) :=
          Finset.prod_le_prod (fun i _ => mul_nonneg
            (mul_nonneg (by norm_num) (Finset.prod_nonneg (fun f hf => by
              have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
              have : 1 / normP (p4 i) f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
              linarith)))
            (Finset.sum_nonneg (fun _ _ => div_nonneg zero_le_one (normP_nonneg _))))
            (fun i _ => hsingle i)
      _ = (Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hRem : ∑ x ∈ C, ∑ S ∈ Pset,
        |prob M n (fun a => ∀ i, (x i).1 * (x i).2 * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) ((x i).1 * (x i).2 * ∏ f ∈ S i, f)| ≤
      ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 * deltaP4 M n K_tot := by
    let P := C ×ˢ Pset
    let toD : (((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) ×
        ((i : Fin 4) → Finset (ZMod (p4 i))[X])) → ((i : Fin 4) → (ZMod (p4 i))[X]) :=
      fun z i => (z.1 i).1 * (z.1 i).2 * ∏ f ∈ z.2 i, f
    rw [← Finset.sum_product']
    have hfiber : ∑ z ∈ P, |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)| =
        ∑ D ∈ P.image toD, ((P.filter (fun z => toD z = D)).card : ℝ) *
          |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := toD) (fun z hz => Finset.mem_image_of_mem toD hz)]
      apply Finset.sum_congr rfl; intro D _
      calc ∑ z ∈ P.filter (fun z => toD z = D),
              |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)|
          = ∑ _z ∈ P.filter (fun z => toD z = D),
              |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| :=
            Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    change ∑ z ∈ P, |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)| ≤ _
    rw [hfiber]
    have hcard_fiber : ∀ D ∈ P.image toD,
        ((P.filter (fun z => toD z = D)).card : ℝ) ≤ ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨z0, hz0, rfl⟩
      let fib_i (i : Fin 4) : Finset ((ZMod (p4 i))[X] × Finset (ZMod (p4 i))[X]) :=
        ((SB i) ×ˢ ((IrredLe (p4 i) (m / 24)).powerset.filter (fun s => s.card ≤ 2 * v))).filter
          (fun bs => bs.1 * (∏ f ∈ bs.2, f) = smoothPart m (toD z0 i))
      let proj : (((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) ×
          ((i : Fin 4) → Finset (ZMod (p4 i))[X])) →
          ((i : Fin 4) → (ZMod (p4 i))[X] × Finset (ZMod (p4 i))[X]) :=
        fun z i => ((z.1 i).1, z.2 i)
      have hsmooth_eq : ∀ z ∈ P, ∀ i : Fin 4,
          smoothPart m (toD z i) = (z.1 i).1 * ∏ f ∈ z.2 i, f ∧
          roughPart m (toD z i) = (z.1 i).2 := by
        intro z hz i
        have hzp := Finset.mem_product.mp hz
        have hxi := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hzp.1 i)
        have hBs : IsSmooth m (z.1 i).1 := (Finset.mem_filter.mp hxi.1).2.1
        have hEr : IsRough m (z.1 i).2 := (Finset.mem_filter.mp hxi.2).2.1
        have hSsub : z.2 i ⊆ IrredLe (p4 i) (m / 24) :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hzp.2 i)).1
        have hGs : IsSmooth m (∏ f ∈ z.2 i, f) := by
          have hGm : (∏ f ∈ z.2 i, f).Monic :=
            monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1)
          refine ⟨hGm, fun f hf => ?_⟩
          have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ g ∈ z.2 i, g) = (z.2 i).val := by
            rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
            exact normalizedFactors_of_monic_prod _ (fun g hg =>
              ⟨(mem_IrredLe.mp (hSsub hg)).1, (mem_IrredLe.mp (hSsub hg)).2.2.2.1⟩)
          rw [hnf] at hf
          exact ⟨(mem_IrredLe.mp (hSsub hf)).2.2.2.2, (mem_IrredLe.mp (hSsub hf)).2.2.1.trans (Nat.div_le_self m 24)⟩
        have hBGs : IsSmooth m ((z.1 i).1 * ∏ f ∈ z.2 i, f) := by
          refine ⟨hBs.1.mul hGs.1, fun f hf => ?_⟩
          rw [normalizedFactors_mul_of_monic hBs.1 hGs.1, Multiset.mem_add] at hf
          rcases hf with h1 | h2
          · exact hBs.2 f h1
          · exact hGs.2 f h2
        have hrew : toD z i = ((z.1 i).1 * ∏ f ∈ z.2 i, f) * (z.1 i).2 := by
          dsimp only [toD]; ring
        rw [hrew]
        exact smoothPart_mul_of_isSmooth_isRough hBGs hEr
      have hmaps : ∀ z ∈ P.filter (fun z => toD z = toD z0), proj z ∈ Fintype.piFinset fib_i := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzP, hzEq⟩
        rw [Fintype.mem_piFinset]
        intro i
        have hzp := Finset.mem_product.mp hzP
        have hxi := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hzp.1 i)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxi.1, Fintype.mem_piFinset.mp hzp.2 i⟩, ?_⟩
        have h1 := (hsmooth_eq z hzP i).1
        rw [hzEq] at h1
        exact h1.symm
      have hinj : Set.InjOn proj (P.filter (fun z => toD z = toD z0)) := by
        intro z₁ hz₁ z₂ hz₂ hEq
        rcases Finset.mem_filter.mp hz₁ with ⟨hz₁P, hz₁Eq⟩
        rcases Finset.mem_filter.mp hz₂ with ⟨hz₂P, hz₂Eq⟩
        have h1 : ∀ i, (z₁.1 i).1 = (z₂.1 i).1 := fun i => congr_arg Prod.fst (congr_fun hEq i)
        have hS : z₁.2 = z₂.2 := funext (fun i => congr_arg Prod.snd (congr_fun hEq i))
        have h2 : ∀ i, (z₁.1 i).2 = (z₂.1 i).2 := fun i => by
          have hr1 := (hsmooth_eq z₁ hz₁P i).2
          have hr2 := (hsmooth_eq z₂ hz₂P i).2
          rw [hz₁Eq] at hr1; rw [hz₂Eq] at hr2
          exact hr1.symm.trans hr2
        refine Prod.ext (funext (fun i => ?_)) hS
        exact Sigma.ext (h1 i) (heq_of_eq (h2 i))
      have hcard_le : (P.filter (fun z => toD z = toD z0)).card ≤ ∏ i : Fin 4, (fib_i i).card := by
        calc (P.filter (fun z => toD z = toD z0)).card
            ≤ (Fintype.piFinset fib_i).card := Finset.card_le_card_of_injOn proj hmaps hinj
          _ = ∏ i : Fin 4, (fib_i i).card := Fintype.card_piFinset fib_i
      have hfib_i_le : ∀ i : Fin 4, ((fib_i i).card : ℝ) ≤ (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 := by
        intro i
        have hcard2 : (fib_i i).card ≤ 2 ^ omegaP (smoothPart m (toD z0 i)) := by
          apply card_factorizations_squarefree_le _ (smoothPart_monic m _)
          intro bs hbs
          rcases Finset.mem_filter.mp hbs with ⟨hbsp, hbeq⟩
          have hbp := Finset.mem_product.mp hbsp
          have hSsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hbp.2).1
          exact ⟨(Finset.mem_filter.mp hbp.1).2.1.1,
            fun f hf => ⟨(mem_IrredLe.mp (hSsub hf)).1, (mem_IrredLe.mp (hSsub hf)).2.2.2.1⟩,
            hbeq⟩
        have hz0p := Finset.mem_product.mp hz0
        have hx0i := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hz0p.1 i)
        have hB0m : (z0.1 i).1.Monic := (Finset.mem_filter.mp hx0i.1).2.1.1
        have hB0om : omegaP (z0.1 i).1 < ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ := (Finset.mem_filter.mp hx0i.1).2.2.1
        have hS0p := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz0p.2 i)
        have hS0sub := Finset.mem_powerset.mp hS0p.1
        have hG0m : (∏ f ∈ z0.2 i, f).Monic :=
          monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS0sub hf)).1)
        have hom_G0 : omegaP (∏ f ∈ z0.2 i, f) ≤ (z0.2 i).card := by
          unfold omegaP
          have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ z0.2 i, f) = (z0.2 i).val := by
            rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
            exact normalizedFactors_of_monic_prod _ (fun f hf =>
              ⟨(mem_IrredLe.mp (hS0sub hf)).1, (mem_IrredLe.mp (hS0sub hf)).2.2.2.1⟩)
          rw [hnf]; exact Multiset.toFinset_card_le _
        have hom_le : omegaP (smoothPart m (toD z0 i)) ≤
            ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ + 2 * v := by
          rw [(hsmooth_eq z0 hz0 i).1]
          have h1 := omegaP_mul_le hB0m hG0m
          omega
        have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm_pos)
        have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log m :=
          Real.log_mul (by norm_num) hm_rpos.ne'
        have hlog_max_nn : 0 ≤ Real.log ((max 11 (m / 24) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 (m / 24))))
        have hlog_max : Real.log ((max 11 (m / 24) : ℕ) : ℝ) ≤ Real.log m :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _)))
            (by exact_mod_cast (max_le (by omega) (by omega) : max 11 (m / 24) ≤ m))
        have hK_lt : (⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ : ℝ) < 3 * (1 + Real.log (2 * (m : ℝ))) + 1 :=
          Nat.ceil_lt_add_one (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
        have hv_lt : (v : ℝ) < 3 / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        have hom_real : (omegaP (smoothPart m (toD z0 i)) : ℝ) ≤ 7 * Real.log m + 12 := by
          have h1 : (omegaP (smoothPart m (toD z0 i)) : ℝ) ≤
              (⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ : ℝ) + 2 * (v : ℝ) := by exact_mod_cast hom_le
          linarith
        have h2pow : (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) ≤ (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 := by
          have hrew : (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) =
              Real.exp ((omegaP (smoothPart m (toD z0 i)) : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          have hrhs : (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 = Real.exp (12 * Real.log 2 + 5 * Real.log m) := by
            rw [Real.exp_add, show (12 : ℝ) * Real.log 2 = ((12 : ℕ) : ℝ) * Real.log 2 by norm_num,
              show (5 : ℝ) * Real.log m = ((5 : ℕ) : ℝ) * Real.log m by norm_num,
              Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hm_rpos]
          rw [hrew, hrhs]
          apply Real.exp_le_exp.mpr
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        have hcr : ((fib_i i).card : ℝ) ≤ (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) := by exact_mod_cast hcard2
        exact hcr.trans h2pow
      calc ((P.filter (fun z => toD z = toD z0)).card : ℝ)
          ≤ ∏ i : Fin 4, ((fib_i i).card : ℝ) := by
            have h1 : ((P.filter (fun z => toD z = toD z0)).card : ℝ) ≤ ((∏ i : Fin 4, (fib_i i).card : ℕ) : ℝ) := by
              exact_mod_cast hcard_le
            rwa [Nat.cast_prod] at h1
        _ ≤ ∏ _i : Fin 4, ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) :=
            Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hfib_i_le i)
        _ = ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hImg_ok : ∀ D ∈ P.image toD, ∀ i : Fin 4, (D i).Monic ∧ (D i).natDegree ≤ K_tot ∧ (D i).coeff 0 ≠ 0 := by
      intro D hD i
      rcases Finset.mem_image.mp hD with ⟨z, hz, rfl⟩
      have hzp := Finset.mem_product.mp hz
      have hxi := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hzp.1 i)
      have hB_s : IsSmooth m (z.1 i).1 := (Finset.mem_filter.mp hxi.1).2.1
      have hB_deg : (z.1 i).1.natDegree ≤ K_deg := (mem_MonicPolyLe.mp (Finset.mem_filter.mp hxi.1).1).2
      have hE_r : IsRough m (z.1 i).2 := (Finset.mem_filter.mp hxi.2).2.1
      have hE_c0 : (z.1 i).2.coeff 0 ≠ 0 := (Finset.mem_filter.mp hxi.2).2.2.1
      have hE_deg : (z.1 i).2.natDegree ≤ k_tup i := (mem_MonicPolyLe.mp (Finset.mem_filter.mp hxi.2).1).2
      have hSp := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hzp.2 i)
      have hSsub := Finset.mem_powerset.mp hSp.1
      have hGm : (∏ f ∈ z.2 i, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1)
      have hGc0 : (∏ f ∈ z.2 i, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ z.2 i, f).coeff 0 = ∏ f ∈ z.2 i, f.coeff 0 := by
          induction (z.2 i) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.mul_coeff_zero, ih]
        rw [hprod_c0]
        exact Finset.prod_ne_zero_iff.mpr (fun f hf => (mem_IrredLe.mp (hSsub hf)).2.2.2.2)
      have hGdeg : (∏ f ∈ z.2 i, f).natDegree ≤ 2 * v * (m / 24) := by
        rw [Polynomial.natDegree_prod _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1.ne_zero)]
        calc ∑ f ∈ z.2 i, f.natDegree
            ≤ ∑ _f ∈ z.2 i, (m / 24) := Finset.sum_le_sum (fun f hf => (mem_IrredLe.mp (hSsub hf)).2.2.1)
          _ = (z.2 i).card * (m / 24) := by simp
          _ ≤ 2 * v * (m / 24) := Nat.mul_le_mul_right _ hSp.2
      refine ⟨(hB_s.1.mul hE_r.1).mul hGm, ?_, ?_⟩
      · dsimp only [toD]
        rw [Polynomial.natDegree_mul (hB_s.1.mul hE_r.1).ne_zero hGm.ne_zero,
          Polynomial.natDegree_mul hB_s.1.ne_zero hE_r.1.ne_zero]
        have := hk_hi i
        omega
      · dsimp only [toD]
        rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
        exact mul_ne_zero (mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hE_c0) hGc0
    calc ∑ D ∈ P.image toD, ((P.filter (fun z => toD z = D)).card : ℝ) *
            |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)|
        ≤ ∑ D ∈ P.image toD, (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) *
            |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| :=
          Finset.sum_le_sum (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) *
            ∑ D ∈ P.image toD, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_le_deltaP4 M n K_tot (P.image toD) hImg_ok) (by positivity)
  linarith

lemma exists_X_pow_mul_coeff_zero_ne {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (hg : g.Monic) :
    ∃ (r : ℕ) (E : (ZMod p)[X]), E.Monic ∧ E.coeff 0 ≠ 0 ∧ g = X ^ r * E := by
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | h d ih =>
    by_cases h0 : g.coeff 0 = 0
    · have hXdvd : (X : (ZMod p)[X]) ∣ g := Polynomial.X_dvd_iff.mpr h0
      rcases hXdvd with ⟨q, hq⟩
      have hqm : q.Monic := by
        have hlc := hg.leadingCoeff
        rw [hq, Polynomial.leadingCoeff_mul, Polynomial.monic_X.leadingCoeff, one_mul] at hlc
        exact hlc
      have hqdeg : q.natDegree < d := by
        have h1 : g.natDegree = 1 + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul Polynomial.monic_X.ne_zero hqm.ne_zero, Polynomial.natDegree_X]
        omega
      obtain ⟨r, E, hEm, hEc0, hqeq⟩ := ih q.natDegree hqdeg q hqm rfl
      refine ⟨r + 1, E, hEm, hEc0, ?_⟩
      rw [hq, hqeq, pow_succ', mul_assoc]
    · exact ⟨0, g, hg, h0, by simp⟩

lemma eventually_log_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, A * Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ε) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hnat : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ε) Filter.atTop (nhds 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have hmul : Filter.Tendsto (fun n : ℕ => A * (Real.log (n : ℝ) / (n : ℝ) ^ ε)) Filter.atTop (nhds 0) := by
    simpa using hnat.const_mul A
  filter_upwards [hmul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos ε
  have h1 : A * Real.log (n : ℝ) / (n : ℝ) ^ ε < 1 := by
    rwa [← mul_div_assoc] at hn
  exact ((div_lt_one hpow_pos).mp h1).le

lemma eventually_rpow_le_rpow {a b : ℝ} (hab : a < b) (A : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, A * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hpos : 0 < b - a := by linarith
  have h0 : Filter.Tendsto (fun n : ℕ => A * (n : ℝ) ^ (-(b - a))) Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul A
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hb_pos : (0 : ℝ) < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn_pos b
  have hrew : A * (n : ℝ) ^ a = (A * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b := by
    rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
  rw [hrew]
  calc (A * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b ≤ 1 * (n : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hn.le hb_pos.le
    _ = (n : ℝ) ^ b := one_mul _

lemma eventually_const_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, A ≤ (n : ℝ) ^ ε := by
  filter_upwards [eventually_rpow_le_rpow (a := 0) (b := ε) hε A,
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn _
  simpa using hn

lemma eventually_log_ge_five : ∀ᶠ n : ℕ in Filter.atTop, (5 : ℝ) ≤ Real.log n := by
  filter_upwards [Filter.eventually_ge_atTop (200 : ℕ)] with n hn
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hnum : (2.72 : ℝ) ^ 5 < 200 := by norm_num
  have h200 : Real.exp 5 ≤ (n : ℝ) := by
    have : (200 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
    _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 5) h200

end BSKK

open scoped BigOperators Classical
open Polynomial

namespace BSKKLarge

open BSKK

lemma eventually_large_params (N₀ : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let K_tot := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
      let m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
      let m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
      let K_deg_cp := ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊
      let ν := ⌈10 * Real.log n⌉₊
      N₀ ≤ n ∧ 100 ≤ n ∧ (5 : ℝ) ≤ Real.log n ∧
      200 ≤ m_min ∧ m_min ≤ m_max ∧ (m_max : ℝ) ≤ (n : ℝ) / 2 ∧
      4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg_cp : ℝ) ∧
      K_deg_cp + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot ∧
      (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * Real.log n) ∧
      (n : ℝ) ^ (88 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ∧
      (ν : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by
  have h1 := Filter.eventually_ge_atTop (max N₀ 200)
  have h2 := eventually_const_le_rpow (ε := 1 / 20) (by norm_num) 201
  have h3 := eventually_log_le_rpow (ε := 1 / 100) (by norm_num) 1
  have h4 := eventually_rpow_le_rpow (a := 1 / 20) (b := 99 / 100) (by norm_num) 80
  have h5 := eventually_const_le_rpow (ε := 1) (by norm_num) 20
  have h6 := eventually_rpow_le_rpow (a := 1 / 20) (b := 78 / 1000) (by norm_num) 40
  have h7 := eventually_rpow_le_rpow (a := 88 / 100) (b := 1) (by norm_num) 2
  have h9 := eventually_rpow_le_rpow (a := 1 / 100) (b := 1 / 10) (by norm_num) 22
  filter_upwards [h1, eventually_log_ge_five, h2, h3, h4, h5, h6, h7, h9]
    with n hn hlog5 h201 hlog_100 hm_comp h20 h40 h88 h22
  set K_tot := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
  set K_deg_cp := ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊
  set ν := ⌈10 * Real.log n⌉₊
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn200 : 200 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hlog_le_100 : Real.log n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
  have hm_min_200 : 200 ≤ m_min := Nat.le_floor (by linarith)
  have hm_max_le_real : (m_max : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n) := Nat.floor_le (by positivity)
  have hm_max_le_half : (m_max : ℝ) ≤ (n : ℝ) / 2 := by
    calc (m_max : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n) := hm_max_le_real
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) / 1 := div_le_div₀ (by positivity) le_rfl one_pos (by linarith)
      _ = (n : ℝ) / 2 := by ring
  have hm_min_le_max : m_min ≤ m_max := by
    apply Nat.floor_mono
    have h1 : 20 * Real.log n ≤ 20 * (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
    have h2 : (n : ℝ) ^ (1 / 20 : ℝ) * (20 * Real.log n) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      calc (n : ℝ) ^ (1 / 20 : ℝ) * (20 * Real.log n)
          ≤ (n : ℝ) ^ (1 / 20 : ℝ) * (20 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn_pos.le _)
        _ = 20 * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by
            have hnn : 0 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_nonneg hn_pos.le _
            nlinarith
        _ = (1 / 4 : ℝ) * (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le
    exact (le_div_iff₀ (by positivity)).mpr h2
  have hdeg_cp : 4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg_cp : ℝ) := by
    have hm_max_pos : (0 : ℝ) < m_max := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 200) (hm_min_200.trans hm_min_le_max))
    have hlog_le : Real.log (2 * (m_max : ℝ)) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith)
    have h2m_le : 2 * (m_max : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) / (10 * Real.log n) := by
      calc 2 * (m_max : ℝ) ≤ 2 * ((1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)) := by linarith
        _ = (1 / 2 : ℝ) * (n : ℝ) / (10 * Real.log n) := by ring
    have hprod : 4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
      calc 4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ))
          ≤ 4 * Real.log n * ((1 / 2 : ℝ) * (n : ℝ) / (10 * Real.log n)) := by
            have hnn : 0 ≤ Real.log (2 * (m_max : ℝ)) := Real.log_nonneg (by
              have : (200 : ℝ) ≤ m_max := by exact_mod_cast (hm_min_200.trans hm_min_le_max)
              linarith)
            have hmul := mul_le_mul hlog_le h2m_le (by positivity) hlog_pos.le
            linarith
        _ = (1 / 5 : ℝ) * (n : ℝ) := by field_simp; norm_num
    have hK_gt : (1 / 2 : ℝ) * (n : ℝ) / 2 - 1 < (K_deg_cp : ℝ) := by linarith [Nat.lt_floor_add_one ((1 / 2 : ℝ) * (n : ℝ) / 2)]
    rw [Real.rpow_one] at h20
    linarith
  have hK_cp : K_deg_cp + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot := by
    have hceil_le : (⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ : ℝ) ≤ 4 * Real.log n := by
      have hmax_le_n : ((max 11 (2 * m_max / 24) : ℕ) : ℝ) ≤ n := by
        have : max 11 (2 * m_max / 24) ≤ n := max_le (by omega) (by
          have h2m : 2 * m_max ≤ n := by exact_mod_cast (show (2 * m_max : ℝ) ≤ n by linarith)
          omega)
        exact_mod_cast this
      have hlog_max : Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ) ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) hmax_le_n
      have hlog_max_nn : 0 ≤ Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 _)))
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ (3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ) by linarith)
      linarith
    have hdiv_le : ((2 * m_max / 24 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) / (240 * Real.log n) := by
      have h1 : ((2 * m_max / 24 : ℕ) : ℝ) ≤ (2 * (m_max : ℝ)) / 24 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self (2 * m_max) 24
      calc ((2 * m_max / 24 : ℕ) : ℝ) ≤ (2 * (m_max : ℝ)) / 24 := h1
        _ ≤ (2 * ((1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n))) / 24 := by linarith
        _ = (1 / 2 : ℝ) * (n : ℝ) / (240 * Real.log n) := by ring
    have hterm2 : ((2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) : ℕ) : ℝ) ≤
        (1 / 60 : ℝ) * (n : ℝ) := by
      have hmul := mul_le_mul hceil_le hdiv_le (Nat.cast_nonneg _) (by positivity)
      have hrew : 4 * Real.log n * ((1 / 2 : ℝ) * (n : ℝ) / (240 * Real.log n)) = (1 / 120 : ℝ) * (n : ℝ) := by
        field_simp; norm_num
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hK_deg_le : (K_deg_cp : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have := Nat.floor_le (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) / 2 by positivity)
      linarith
    apply Nat.le_floor
    rw [Nat.cast_add]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := Real.rpow_nonneg hn_pos.le _
    have hcoeff : (1 / 4 : ℝ) * (n : ℝ) + (1 / 60 : ℝ) * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have hsub : (1 / 4 : ℝ) * (n : ℝ) + (1 / 60 : ℝ) * (n : ℝ) = (4 / 15 : ℝ) * (n : ℝ) := by ring
      rw [hsub]
      exact mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le
    exact (add_le_add hK_deg_le hterm2).trans (hcoeff.trans (le_add_of_nonneg_right hnn))
  have hm_min_vs_k : (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * Real.log n) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 20 : ℝ) := by linarith
    calc ((n : ℝ) ^ (1 / 20 : ℝ) + 1) * (20 * Real.log n)
        ≤ (2 * (n : ℝ) ^ (1 / 20 : ℝ)) * (20 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = (40 * (n : ℝ) ^ (1 / 20 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (78 / 1000 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h40 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (88 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have h88_le : (n : ℝ) ^ (88 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    rw [Real.rpow_one] at h88; linarith
  have hnu_lt_11 : (ν : ℝ) ≤ 11 * Real.log n := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log n by positivity)
    linarith
  have hnu_room : (ν : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by linarith
  exact ⟨hn0, by omega, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, hdeg_cp, hK_cp,
    hm_min_vs_k, h88_le, hnu_room⟩

lemma eventually_large_err1 :
    ∀ᶠ n : ℕ in Filter.atTop,
      4 * (2 / 3 : ℝ) ^ (⌈10 * Real.log n⌉₊ - 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  have h1 := Filter.eventually_ge_atTop (200 : ℕ)
  have h11 := eventually_rpow_le_rpow (a := -(3 : ℝ)) (b := -(1 / 10000000 : ℝ)) (by norm_num) 24
  filter_upwards [h1, eventually_log_ge_five, h11] with n hn hlog5 hnu_ev
  set ν := ⌈10 * Real.log n⌉₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu_ge : 10 * Real.log n - 1 ≤ ((ν - 1 : ℕ) : ℝ) := by
    have h1' : 10 * Real.log n ≤ (ν : ℝ) := Nat.le_ceil _
    have hν1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr (fun h => by rw [h, Nat.cast_zero] at h1'; linarith)
    rw [Nat.cast_sub hν1, Nat.cast_one]; linarith
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    have hneg : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2 : ℝ) := by rw [← Real.log_inv, inv_div]
    linarith
  have hpow_le : (2 / 3 : ℝ) ^ (ν - 1) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by
    have hrew : (2 / 3 : ℝ) ^ (ν - 1) = Real.exp (-((ν - 1 : ℕ) : ℝ) * Real.log (3 / 2 : ℝ)) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), ← inv_pow, inv_div]
    have hrhs : (3 / 2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) = Real.exp (Real.log (3 / 2 : ℝ) - 3 * Real.log n) := by
      rw [Real.rpow_def_of_pos hn_pos]
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew, hrhs]
    apply Real.exp_le_exp.mpr
    nlinarith
  linarith

lemma eventually_large_err2 :
    ∀ᶠ n : ℕ in Filter.atTop,
      let m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
      let m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
      4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
         3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  have hp := eventually_large_params 0
  have h2 := eventually_const_le_rpow (ε := 1 / 20) (by norm_num) 201
  have h12 := eventually_rpow_le_rpow (a := -(1 / 3208000 : ℝ) + 1 / 100000000) (b := -(1 / 10000000 : ℝ)) (by norm_num) (300 * Real.exp 28)
  have h13 := eventually_rpow_le_rpow (a := -(21 : ℝ)) (b := -(1 / 10000000 : ℝ)) (by norm_num) (400 * (4 : ℝ) ^ 8)
  have h14 := eventually_log_le_rpow (ε := 1 / 100000000) (by norm_num) 1
  filter_upwards [hp, h2, h12, h13, h14] with n hpn h201 hcp1_ev hcp2_ev hlog_tiny
  obtain ⟨_, hn100, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, _, _, _, _, _⟩ := hpn
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_min_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) ≤ (m_min : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 20 : ℝ) - 1 < (m_min : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 20 : ℝ))]
    linarith
  have hJ_le : ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) ≤ 4 * Real.log n := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 (m_max / m_min) ≤ (n : ℝ) := by
      have h1 : 2 ^ Nat.log 2 (m_max / m_min) ≤ m_max / m_min :=
        Nat.pow_log_le_self 2 (Nat.div_pos hm_min_le_max (by omega)).ne'
      have h2 : m_max / m_min ≤ m_max := Nat.div_le_self _ _
      have h3 : (m_max : ℝ) ≤ n := by linarith
      have h4 : ((2 ^ Nat.log 2 (m_max / m_min) : ℕ) : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast h1.trans h2
      push_cast at h4; linarith
    have hlog_nat : (Nat.log 2 (m_max / m_min) : ℝ) * Real.log 2 ≤ Real.log n := by
      have := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast; nlinarith
  have h4J_le : 4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) ≤ 16 * Real.log n := by linarith
  have hm_min_rpow : (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / 3208000 : ℝ)) := by
    have h1 : (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ)) ^ (-(1 / 160400 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (by positivity)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      exact Real.rpow_le_rpow (by positivity) hm_min_ge_half (by norm_num)
    have h2 : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ)) ^ (-(1 / 160400 : ℝ)) =
        (2 : ℝ) ^ (1 / 160400 : ℝ) * (n : ℝ) ^ (-(1 / 3208000 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
      norm_num
    have h2le : (2 : ℝ) ^ (1 / 160400 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 160400 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc (m_min : ℝ) ^ (-(1 / 160400 : ℝ))
        ≤ (2 : ℝ) ^ (1 / 160400 : ℝ) * (n : ℝ) ^ (-(1 / 3208000 : ℝ)) := h2 ▸ h1
      _ ≤ 2 * (n : ℝ) ^ (-(1 / 3208000 : ℝ)) := mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hn_pos.le _)
  have hterm_a : 16 * Real.log n * (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ))) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
    have hlog_t : Real.log n ≤ (n : ℝ) ^ (1 / 100000000 : ℝ) := by linarith
    calc 16 * Real.log n * (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)))
        ≤ 16 * (n : ℝ) ^ (1 / 100000000 : ℝ) * (Real.exp 28 * (2 * (n : ℝ) ^ (-(1 / 3208000 : ℝ)))) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hm_min_rpow (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = 32 * Real.exp 28 * (n : ℝ) ^ (-(1 / 3208000 : ℝ) + 1 / 100000000) := by
          rw [Real.rpow_add hn_pos]; ring
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
          have hnn : 0 ≤ Real.exp 28 * (n : ℝ) ^ (-(1 / 3208000 : ℝ) + 1 / 100000000) := by positivity
          linarith
  have hterm_b : 16 * Real.log n * (3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
    have h4m_le : (4 * (m_max : ℝ)) ^ 8 ≤ (4 : ℝ) ^ 8 * (n : ℝ) ^ 8 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 8
    have hlog_le_n : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    calc 16 * Real.log n * (3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ))
        ≤ 16 * (n : ℝ) * (3 * ((4 : ℝ) ^ 8 * (n : ℝ) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4m_le (by norm_num)) (Real.rpow_nonneg hn_pos.le _)) (by positivity) (by positivity)
      _ = 48 * (4 : ℝ) ^ 8 * (n : ℝ) ^ (-21 : ℝ) := by
          have h9 : (n : ℝ) * (n : ℝ) ^ 8 * (n : ℝ) ^ (-30 : ℝ) = (n : ℝ) ^ (-21 : ℝ) := by
            rw [show (n : ℝ) * (n : ℝ) ^ 8 = (n : ℝ) ^ (9 : ℝ) by rw [← pow_succ', ← Real.rpow_natCast]; norm_num,
              ← Real.rpow_add hn_pos]; norm_num
          linarith [show 16 * (n : ℝ) * (3 * ((4 : ℝ) ^ 8 * (n : ℝ) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) =
            48 * (4 : ℝ) ^ 8 * ((n : ℝ) * (n : ℝ) ^ 8 * (n : ℝ) ^ (-30 : ℝ)) by ring]
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
          have hnn : 0 ≤ (4 : ℝ) ^ 8 * (n : ℝ) ^ (-21 : ℝ) := by positivity
          linarith
  have hcomb := mul_le_mul_of_nonneg_right h4J_le (show 0 ≤ Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
    3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ) by positivity)
  linarith

lemma eventually_large_err3 :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (2 * Real.log n) * (n : ℝ) ^ (-(6 / 1000 : ℝ)) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  have h1 := Filter.eventually_ge_atTop (200 : ℕ)
  have h16 := eventually_log_le_rpow (ε := 1 / 10000) (by norm_num) 1
  have h17 := eventually_rpow_le_rpow (a := -(6 / 1000 : ℝ) + 7 / 10000) (b := -(1 / 10000000 : ℝ)) (by norm_num)
    (4 * Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2)
  filter_upwards [h1, eventually_log_ge_five, h16, h17] with n hn hlog5 hlog_10000 hmain_ev
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hlog7 : (Real.log n) ^ 7 ≤ (n : ℝ) ^ (7 / 10000 : ℝ) := by
    calc (Real.log n) ^ 7 ≤ ((n : ℝ) ^ (1 / 10000 : ℝ)) ^ 7 := pow_le_pow_left₀ hlog_pos.le (by linarith) 7
      _ = (n : ℝ) ^ (7 / 10000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hrew : Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (2 * Real.log n) * (n : ℝ) ^ (-(6 / 1000 : ℝ)) =
      (Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((Real.log n) ^ 7 * (n : ℝ) ^ (-(6 / 1000 : ℝ))) := by ring
  rw [hrew]
  calc (Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((Real.log n) ^ 7 * (n : ℝ) ^ (-(6 / 1000 : ℝ)))
      ≤ (Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((n : ℝ) ^ (7 / 10000 : ℝ) * (n : ℝ) ^ (-(6 / 1000 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog7 (Real.rpow_nonneg hn_pos.le _)) (by positivity)
    _ = (Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * (n : ℝ) ^ (-(6 / 1000 : ℝ) + 7 / 10000) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by linarith

lemma eventually_large_err4 :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * ((11 * Real.log n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  have h1 := Filter.eventually_ge_atTop (200 : ℕ)
  have h3 := eventually_log_le_rpow (ε := 1 / 100) (by norm_num) 1
  have h18 := eventually_rpow_le_rpow (a := -(11 : ℝ)) (b := -(1 / 10000000 : ℝ)) (by norm_num)
    (4 * (11 : ℝ) ^ 4 * ((2 ^ 12 : ℝ) ^ 4))
  filter_upwards [h1, eventually_log_ge_five, h3, h18] with n hn hlog5 hlog_100 hrem_ev
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hlog_le_100 : Real.log n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
  have hlog4 : (Real.log n) ^ 4 ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
    calc (Real.log n) ^ 4 ≤ ((n : ℝ) ^ (1 / 100 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_pos.le hlog_le_100 4
      _ = (n : ℝ) ^ (4 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hpow20 : (((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4 = (n : ℝ) ^ (88 / 5 : ℝ) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hrew : (n : ℝ) * ((11 * Real.log n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) =
      ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((Real.log n) ^ 4 * ((n : ℝ) * (((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4 * (n : ℝ) ^ (-30 : ℝ))) := by ring
  rw [hrew, hpow20]
  have hprod : (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) ≤ (n : ℝ) ^ (-11 : ℝ) := by
    have h1' : (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) =
        (n : ℝ) ^ (4 / 100 + 1 + 88 / 5 - 30 : ℝ) := by
      calc (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ))
          = (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (4 / 100 + 1 + 88 / 5 - 30 : ℝ) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    rw [h1']
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  calc ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((Real.log n) ^ 4 * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)))
      ≤ ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog4 (by positivity)) (by positivity)
    _ ≤ ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * (n : ℝ) ^ (-11 : ℝ) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by linarith

lemma prob_div_termC_per_kt_large {M n m_min m_max m_k k K_tot : ℕ}
    (hM : 1 ≤ M) (hn1 : 1 ≤ n) (hlog5 : (5 : ℝ) ≤ Real.log n)
    (hk_gt_ten : (n : ℝ) ^ (1 / 10 : ℝ) < (k : ℝ))
    (hmk_200 : 200 ≤ m_k) (hmk_lo : m_min ≤ m_k) (hmk_hi : m_k ≤ m_max)
    (hmk_le_real : (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n))
    (hmk_ge_half : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n) ≤ (m_k : ℝ))
    (hk88_le : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hK_tot_k : k + ⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ K_tot)
    (hΔ_n : deltaP4 M n K_tot ≤ (n : ℝ) ^ (-30 : ℝ))
    (kt : Fin 4 → ℕ)
    (hk_lo_kt : ∀ i : Fin 4, ⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ kt i)
    (hk_hi_kt : ∀ i : Fin 4, kt i ≤ k) :
    prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a) ≤
      Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hk_pos : (0 : ℝ) < k := lt_trans (Real.rpow_pos_of_pos hn_pos _) hk_gt_ten
  have hk_ge1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by exact_mod_cast (Nat.pos_of_ne_zero (fun h => by rw [h, Nat.cast_zero] at hk_pos; exact lt_irrefl 0 hk_pos))
    exact_mod_cast this
  have hmk_rpos : (0 : ℝ) < m_k := by exact_mod_cast (show 0 < m_k by omega)
  have hmk_ge1 : (1 : ℝ) ≤ m_k := by exact_mod_cast (show 1 ≤ m_k by omega)
  have h94 := prob_good_divisor_deg_tuple_le (M := M) (n := n) (m_min := m_min) (m_max := m_max)
    (m := m_k) (k := k) (K_tot := K_tot) hM hn1 hmk_200 hmk_lo hmk_hi kt hk_lo_kt hk_hi_kt hK_tot_k
  have hm_term : (Real.exp 13 * (m_k : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 ≤
      Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) := by
    have hexp_le : 4 * ((201 / 200 : ℝ) * Real.log 2 - 1) ≤ -(121 / 100 : ℝ) := by
      have hlog2 := Real.log_two_lt_d9; linarith
    have hpow4 : (Real.exp 13 * (m_k : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 =
        Real.exp 52 * (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * Real.log 2 - 1)) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast, ← Real.rpow_mul hmk_rpos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [hpow4]
    have hm121 : (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * Real.log 2 - 1)) ≤ (m_k : ℝ) ^ (-(121 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hmk_ge1 hexp_le
    have hm_lb : (m_k : ℝ) ^ (-(121 / 100 : ℝ)) ≤
        (40 * Real.log n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) := by
      have h1 : (m_k : ℝ) ^ (-(121 / 100 : ℝ)) ≤
          ((k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n)) ^ (-(121 / 100 : ℝ)) := by
        rw [Real.rpow_neg hmk_rpos.le, Real.rpow_neg (by positivity)]
        apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        exact Real.rpow_le_rpow (by positivity) hmk_ge_half (by norm_num)
      have h2 : ((k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n)) ^ (-(121 / 100 : ℝ)) =
          (40 * Real.log n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) := by
        rw [Real.div_rpow (Real.rpow_nonneg hk_pos.le _) (by positivity),
          ← Real.rpow_mul hk_pos.le, Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
        congr 2; ring
      exact h2 ▸ h1
    have h40_le : (40 * Real.log n) ^ (121 / 100 : ℝ) ≤ (40 * Real.log n) ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hk_pow_le : (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) := by
      have h1 : (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(106 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      have h2 : (k : ℝ) ^ (-(106 / 100 : ℝ)) = (k : ℝ) ^ (-(6 / 100 : ℝ)) * (1 / (k : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; norm_num
      have h3 : (k : ℝ) ^ (-(6 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(6 / 1000 : ℝ)) := by
        have h4 : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ (-(6 / 100 : ℝ)) = (n : ℝ) ^ (-(6 / 1000 : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num
        rw [← h4, Real.rpow_neg hk_pos.le, Real.rpow_neg (Real.rpow_nonneg hn_pos.le _)]
        apply inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn_pos _) _)
        exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hk_gt_ten.le (by norm_num)
      calc _ ≤ (k : ℝ) ^ (-(6 / 100 : ℝ)) * (1 / (k : ℝ)) := h2 ▸ h1
        _ ≤ (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    calc Real.exp 52 * (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * Real.log 2 - 1))
        ≤ Real.exp 52 * ((40 * Real.log n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hm121.trans hm_lb) (Real.exp_pos _).le
      _ ≤ Real.exp 52 * ((40 * Real.log n) ^ 2 * ((n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h40_le hk_pow_le (Real.rpow_nonneg hk_pos.le _) (by positivity)) (Real.exp_pos _).le
      _ = Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) := by ring
  have hrem_term : (((2 ^ 12 : ℝ) * (m_k : ℝ) ^ 5) ^ 4) * deltaP4 M n K_tot ≤
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
    have hmk_le_n88 : (m_k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := by
      calc (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n) := hmk_le_real
        _ ≤ (k : ℝ) ^ (88 / 100 : ℝ) / 1 := div_le_div_of_nonneg_left (Real.rpow_nonneg hk_pos.le _) one_pos (by linarith)
        _ = (k : ℝ) ^ (88 / 100 : ℝ) := div_one _
        _ ≤ (n : ℝ) ^ (88 / 100 : ℝ) := hk88_le
    have hpow_le : (((2 ^ 12 : ℝ) * (m_k : ℝ) ^ 5) ^ 4) ≤ (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmk_rpos.le hmk_le_n88 5) (by positivity)) 4
    have hdel_nn : 0 ≤ deltaP4 M n K_tot :=
      Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n K_tot d c))
    exact mul_le_mul hpow_le hΔ_n hdel_nn (by positivity)
  linarith

lemma prob_div_termC_per_k_large {M n : ℕ} (hM : 1 ≤ M) (hn100 : 100 ≤ n)
    (hlog5 : (5 : ℝ) ≤ Real.log n)
    (hm_min_200 : 200 ≤ ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)
    (hm_max_le_half : (⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊ : ℝ) ≤ (n : ℝ) / 2)
    (hm_min_vs_k : (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * Real.log n))
    (h88_le : (n : ℝ) ^ (88 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ))
    (hnu_room : (⌈10 * Real.log n⌉₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ))
    (hΔ_n : deltaP4 M n ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ))
    {k : ℕ} (hk : k ∈ Finset.Icc (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ + 1) (n / 2)) :
    let m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
    let m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
    let ν := ⌈10 * Real.log n⌉₊
    let ktups : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
    let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
      GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
    ∑ kt ∈ ktups, prob M n (E_C_term kt) ≤
      (11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ))) +
      (11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
  dsimp only
  set K_tot := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
  set ν := ⌈10 * Real.log n⌉₊
  let ktups : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
  let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  rw [Finset.mem_Icc] at hk
  have hk_gt_ten : (n : ℝ) ^ (1 / 10 : ℝ) < (k : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 10 : ℝ) < (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith
  have hk_pos : (0 : ℝ) < k := lt_trans (Real.rpow_pos_of_pos hn_pos _) hk_gt_ten
  have hk_le_half : (k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    have h1 : 2 * k ≤ n := by omega
    have h2 : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by linarith
  set m_k := ⌊(k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n)⌋₊
  have hk88_ge : (n : ℝ) ^ (88 / 1000 : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) := by
    calc (n : ℝ) ^ (88 / 1000 : ℝ) = ((n : ℝ) ^ (1 / 10 : ℝ)) ^ (88 / 100 : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ (k : ℝ) ^ (88 / 100 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hk_gt_ten.le (by norm_num)
  have hk88_le : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) :=
    Real.rpow_le_rpow hk_pos.le hk_le_n (by norm_num)
  have hmk_lo : m_min ≤ m_k := by
    apply Nat.floor_mono
    have h1 : (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * Real.log n) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n) :=
      div_le_div_of_nonneg_right hk88_ge (by positivity)
    linarith
  have hmk_hi : m_k ≤ m_max := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (hk88_le.trans h88_le) (by positivity)
  have hmk_200 : 200 ≤ m_k := le_trans hm_min_200 hmk_lo
  have hmk_le_real : (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n) := Nat.floor_le (by positivity)
  have hmk_ge_half : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n) ≤ (m_k : ℝ) := by
    have hlt : (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n) < (m_k : ℝ) + 1 :=
      Nat.lt_floor_add_one ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n))
    have hhalf : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n) =
        (1 / 2 : ℝ) * ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n)) := by ring
    have h200 : (200 : ℝ) ≤ m_k := by exact_mod_cast hmk_200
    linarith
  have hdeg_sieve_le : (⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ : ℝ) +
      ((2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
    have h2mk_le_n : 2 * (m_k : ℝ) ≤ n := by
      have : (m_k : ℝ) ≤ m_max := by exact_mod_cast hmk_hi
      linarith
    have hlog_2mk : Real.log (2 * (m_k : ℝ)) ≤ Real.log n := Real.log_le_log (by positivity) h2mk_le_n
    have h1 : (⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ : ℝ) ≤ (2 / 5 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
      have h200' : (200 : ℝ) ≤ m_k := by exact_mod_cast hmk_200
      have hlog_nn : 0 ≤ Real.log (2 * (m_k : ℝ)) := Real.log_nonneg (by linarith)
      calc (⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ : ℝ)
          ≤ 8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ)) := Nat.floor_le (by positivity)
        _ ≤ 8 * ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n)) * Real.log n := by
            have hmul := mul_le_mul hmk_le_real hlog_2mk hlog_nn (by positivity)
            linarith
        _ = (2 / 5 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by field_simp; norm_num
    have h2 : ((2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤
        (1 / 10 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
      have hceil_le : (⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ : ℝ) ≤ 4 * Real.log n := by
        have hmax_le_n : ((max 11 (m_k / 24) : ℕ) : ℝ) ≤ n := by
          have : max 11 (m_k / 24) ≤ n := max_le (by omega) (by
            have : m_k ≤ n := by exact_mod_cast (show (m_k : ℝ) ≤ n by linarith)
            omega)
          exact_mod_cast this
        have hlog_max : Real.log ((max 11 (m_k / 24) : ℕ) : ℝ) ≤ Real.log n :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) hmax_le_n
        have hlog_max_nn : 0 ≤ Real.log ((max 11 (m_k / 24) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 _)))
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ (3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ) by linarith)
        linarith
      have hdiv_le : ((m_k / 24 : ℕ) : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (480 * Real.log n) := by
        have h1' : ((m_k / 24 : ℕ) : ℝ) ≤ (m_k : ℝ) / 24 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self m_k 24
        calc ((m_k / 24 : ℕ) : ℝ) ≤ (m_k : ℝ) / 24 := h1'
          _ ≤ ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n)) / 24 := by linarith
          _ = (k : ℝ) ^ (88 / 100 : ℝ) / (480 * Real.log n) := by ring
      have hmul := mul_le_mul hceil_le hdiv_le (Nat.cast_nonneg _) (by positivity)
      have hrew : 4 * Real.log n * ((k : ℝ) ^ (88 / 100 : ℝ) / (480 * Real.log n)) = (1 / 120 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
        field_simp; norm_num
      have hk88_nn : 0 ≤ (k : ℝ) ^ (88 / 100 : ℝ) := Real.rpow_nonneg hk_pos.le _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    linarith
  have hK_tot_k : k + ⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ K_tot := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_add]
    linarith
  have hper_kt : ∀ kt ∈ ktups, prob M n (E_C_term kt) ≤
      Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
    intro kt hkt
    have hkt_mem : ∀ i : Fin 4, k - ν < kt i ∧ kt i ≤ k := fun i =>
      Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hkt i)
    have hk_lo_kt : ∀ i : Fin 4, ⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ kt i := by
      intro i
      have h1 : (k : ℝ) - (ν : ℝ) ≤ (kt i : ℝ) := by
        have := (hkt_mem i).1
        by_cases hknu : ν ≤ k
        · have : k - ν ≤ kt i := by omega
          have hcast : ((k - ν : ℕ) : ℝ) ≤ (kt i : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub hknu] at hcast
        · have : (k : ℝ) < (ν : ℝ) := by exact_mod_cast (show k < ν by omega)
          have : (0 : ℝ) ≤ (kt i : ℝ) := Nat.cast_nonneg _
          linarith
      have h2 : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) - (ν : ℝ) := by linarith
      have hk_ge1 : (1 : ℝ) ≤ k := by
        have : 1 ≤ k := by
          have := hk.1
          omega
        exact_mod_cast this
      have hk88_le_k : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (k : ℝ) := by
        calc (k : ℝ) ^ (88 / 100 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
          _ = (k : ℝ) := Real.rpow_one _
      exact_mod_cast (show ((⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
          2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤ (kt i : ℝ) by
        rw [Nat.cast_add]; linarith)
    exact prob_div_termC_per_kt_large hM hn1 hlog5 hk_gt_ten hmk_200 hmk_lo hmk_hi
      hmk_le_real hmk_ge_half hk88_le hK_tot_k hΔ_n kt hk_lo_kt (fun i => (hkt_mem i).2)
  have hkt_card : (ktups.card : ℝ) ≤ (11 * Real.log n) ^ 4 := by
    have hcard_eq : ktups.card = (Finset.Ioc (k - ν) k).card ^ 4 := by
      simp only [ktups, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hioc : (Finset.Ioc (k - ν) k).card ≤ ν := by rw [Nat.card_Ioc]; omega
    have hnu_le : (ν : ℝ) ≤ 11 * Real.log n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log n by positivity)
      linarith
    have h1 : ((Finset.Ioc (k - ν) k).card : ℝ) ≤ 11 * Real.log n := le_trans (by exact_mod_cast hioc) hnu_le
    rw [hcard_eq, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
  calc ∑ kt ∈ ktups, prob M n (E_C_term kt)
      ≤ ∑ _kt ∈ ktups, (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
          (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
        Finset.sum_le_sum hper_kt
    _ = (ktups.card : ℝ) * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
          (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ)) +
          (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
        mul_le_mul_of_nonneg_right hkt_card (by positivity)
    _ = _ := by ring

lemma prob_div_termC_le_large {M n : ℕ} (hM : 1 ≤ M) (hn100 : 100 ≤ n)
    (hlog5 : (5 : ℝ) ≤ Real.log n)
    (hm_min_200 : 200 ≤ ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)
    (hm_max_le_half : (⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊ : ℝ) ≤ (n : ℝ) / 2)
    (hm_min_vs_k : (n : ℝ) ^ (1 / 20 : ℝ) + 1 ≤ (n : ℝ) ^ (88 / 1000 : ℝ) / (20 * Real.log n))
    (h88_le : (n : ℝ) ^ (88 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ))
    (hnu_room : (⌈10 * Real.log n⌉₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ))
    (hΔ_n : deltaP4 M n ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ))
    (herr3 : Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (2 * Real.log n) * (n : ℝ) ^ (-(6 / 1000 : ℝ)) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)))
    (herr4 : (n : ℝ) * ((11 * Real.log n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ))) :
    let m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
    let m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
    let ν := ⌈10 * Real.log n⌉₊
    let ks := Finset.Icc (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ + 1) (n / 2)
    let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
    let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
      GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
    ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
  dsimp only
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
  set ν := ⌈10 * Real.log n⌉₊
  set ks := Finset.Icc (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ + 1) (n / 2)
  let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
  let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hsum_k : ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt) ≤
      ∑ k ∈ ks, ((11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ))) +
        (11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
    Finset.sum_le_sum (fun k hk => prob_div_termC_per_k_large hM hn100 hlog5 hm_min_200 hm_max_le_half
      hm_min_vs_k h88_le hnu_room hΔ_n hk)
  rw [Finset.sum_add_distrib] at hsum_k
  have hharm : ∑ k ∈ ks, (1 / (k : ℝ)) ≤ 2 * Real.log n := by
    have hsub : ks ⊆ Finset.Icc 1 n := by
      intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    have h1 : ∑ k ∈ ks, (1 / (k : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log n :=
      BSKK.harmonic_le_one_add_log n (by omega)
    linarith
  have hpart1 : ∑ k ∈ ks, (11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ))) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
    have hfactor : ∑ k ∈ ks, (11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ)) * (1 / (k : ℝ))) =
        (Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ))) * ∑ k ∈ ks, (1 / (k : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hfactor]
    calc _ ≤ (Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(6 / 1000 : ℝ))) * (2 * Real.log n) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (2 * Real.log n) * (n : ℝ) ^ (-(6 / 1000 : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := herr3
  have hpart2 : ∑ _k ∈ ks, (11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hks_le : (ks.card : ℝ) ≤ (n : ℝ) := by
      have : ks.card ≤ n := by
        have hsub : ks ⊆ Finset.Icc 1 n := by
          intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      exact_mod_cast this
    calc (ks.card : ℝ) * ((11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ))
        ≤ (n : ℝ) * ((11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
          mul_le_mul_of_nonneg_right hks_le (by positivity)
      _ = (n : ℝ) * ((11 * Real.log n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by ring
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 10000000 : ℝ)) := herr4
  linarith

theorem bskk_large_R2_H2_R1_H2 :
    OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.H2 := by
  obtain ⟨N₀, hN₀⟩ := BSKKH2.deltaP4_uniform_bound
  have hhalf : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (-(1 / 10000000 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20000000 : ℝ)) / 2 := by
    have h := eventually_rpow_le_rpow (a := -(1 / 10000000 : ℝ)) (b := -(1 / 20000000 : ℝ)) (by norm_num) 2
    filter_upwards [h] with n hn
    linarith
  have hall := (eventually_large_params N₀).and
    (eventually_large_err1.and (eventually_large_err2.and (eventually_large_err3.and (eventually_large_err4.and hhalf))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₁, hN₁⟩ := hall
  refine ⟨1 / 20000000, by norm_num, N₁, fun M n hM hn _hlogM hF => ?_⟩
  obtain ⟨⟨hn0, hn100, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, hdeg_cp, hK_cp,
      hm_min_vs_k, h88_le, hnu_room⟩,
      herr1, herr2, herr3, herr4, hhalf_n⟩ := hN₁ n hn
  have hn1 : 1 ≤ n := by omega
  have hΔ_n : deltaP4 M n ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ) :=
    hN₀ M n hM hn0 hF
  set K_tot := ⌊(1 / 2 : ℝ) * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
  set m_max := ⌊(1 / 2 : ℝ) * (n : ℝ) / (20 * Real.log n)⌋₊
  set K_deg_cp := ⌊(1 / 2 : ℝ) * (n : ℝ) / 2⌋₊
  set ν := ⌈10 * Real.log n⌉₊
  let c : ℝ := 1 / 10000000
  let E_div (a : Fin n → Fin (M + 1)) : Prop :=
    ∃ d : ℕ, (n : ℝ) ^ (1 / 10 : ℝ) < (d : ℝ) ∧ 2 * d ≤ n ∧
      ∀ i : Fin 4, ∃ g : (ZMod (p4 i))[X], g.Monic ∧ g.natDegree = d ∧ g ∣ A_mod (p4 i) a
  let E_A (a : Fin n → Fin (M + 1)) : Prop := ∃ i : Fin 4, (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a
  let E_B (a : Fin n → Fin (M + 1)) : Prop := ¬ GoodAnatomy (M := M) (n := n) m_min m_max a
  let ks := Finset.Icc (⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ + 1) (n / 2)
  let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
  let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hsplit : prob M n E_div ≤
      prob M n E_A + prob M n E_B + ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt) := by
    have hcov : ∀ a ∈ sampleSpace M n, E_div a →
        E_A a ∨ E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term kt a := by
      intro a _ ⟨k, hlo, hhi, hdiv4⟩
      by_cases hA : E_A a
      · exact Or.inl hA
      · by_cases hB : E_B a
        · exact Or.inr (Or.inl hB)
        · right; right
          have hgood : GoodAnatomy (M := M) (n := n) m_min m_max a := not_not.mp hB
          have hk_mem : k ∈ ks := by
            rw [Finset.mem_Icc]
            refine ⟨?_, by omega⟩
            have : ⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ < k := (Nat.floor_lt (by positivity)).mpr hlo
            omega
          have hnu_le_k : ν ≤ k := by
            have hle_r : (ν : ℝ) ≤ (k : ℝ) := by linarith
            exact_mod_cast hle_r
          have hexE : ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X],
              E.Monic ∧ E.coeff 0 ≠ 0 ∧ k - ν < E.natDegree ∧ E.natDegree ≤ k ∧ E ∣ A_mod (p4 i) a := by
            intro i
            obtain ⟨gp, hgpm, hgp_deg, hgp_dvd⟩ := hdiv4 i
            obtain ⟨r, E, hEm, hEc0, hgeq⟩ := exists_X_pow_mul_coeff_zero_ne gp hgpm
            have hr_lt : r < ν := by
              by_contra hge; push Not at hge
              apply hA
              refine ⟨i, ?_⟩
              calc (X : (ZMod (p4 i))[X]) ^ ν ∣ X ^ r := pow_dvd_pow X hge
                _ ∣ gp := ⟨E, hgeq⟩
                _ ∣ A_mod (p4 i) a := hgp_dvd
            have hdeg_add : r + E.natDegree = k := by
              rw [← hgp_deg, hgeq, Polynomial.natDegree_mul (pow_ne_zero r Polynomial.monic_X.ne_zero) hEm.ne_zero,
                Polynomial.natDegree_X_pow]
            have hE_dvd : E ∣ A_mod (p4 i) a := dvd_trans ⟨X ^ r, by rw [mul_comm, hgeq]⟩ hgp_dvd
            exact ⟨E, hEm, hEc0, by omega, by omega, hE_dvd⟩
          choose E hEm hEc0 hElo hEhi hEdvd using hexE
          refine ⟨k, hk_mem, fun i => (E i).natDegree, ?_, hgood, fun i => ⟨E i, hEm i, hEc0 i, rfl, hEdvd i⟩⟩
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_Ioc.mpr ⟨hElo i, hEhi i⟩
    calc prob M n E_div
        ≤ prob M n (fun a => E_A a ∨ (E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term kt a)) := prob_mono M n hcov
      _ ≤ prob M n E_A + prob M n (fun a => E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term kt a) :=
          prob_union_le M n E_A _
      _ ≤ prob M n E_A + (prob M n E_B + prob M n (fun a => ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term kt a)) :=
          add_le_add le_rfl (prob_union_le M n E_B _)
      _ ≤ prob M n E_A + (prob M n E_B + ∑ k ∈ ks, prob M n (fun a => ∃ kt ∈ ktups k, E_C_term kt a)) :=
          add_le_add le_rfl (add_le_add le_rfl (prob_bUnion_le M n ks _))
      _ ≤ prob M n E_A + (prob M n E_B + ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt)) :=
          add_le_add le_rfl (add_le_add le_rfl (Finset.sum_le_sum (fun k _ => prob_bUnion_le M n (ktups k) _)))
      _ = _ := by ring
  have hprobA : prob M n E_A ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
    have h1 : prob M n E_A ≤ ∑ i : Fin 4, prob M n (fun a => (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a) := by
      have hsub : ∀ a ∈ sampleSpace M n, E_A a → ∃ i ∈ (Finset.univ : Finset (Fin 4)), (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a :=
        fun a _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
      exact (prob_mono M n hsub).trans (prob_bUnion_le M n Finset.univ _)
    have hnu1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr (fun h => by
      have h1 : 10 * Real.log n ≤ (ν : ℝ) := Nat.le_ceil _
      rw [h, Nat.cast_zero] at h1; linarith)
    have h2 : ∑ i : Fin 4, prob M n (fun a => (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a) ≤
        4 * (2 / 3 : ℝ) ^ (ν - 1) := by
      calc _ ≤ ∑ _i : Fin 4, (2 / 3 : ℝ) ^ (ν - 1) :=
            Finset.sum_le_sum (fun i _ => prob_X_pow_dvd_le (p := p4 i) hM hn1 hnu1)
        _ = 4 * (2 / 3 : ℝ) ^ (ν - 1) := by simp
    linarith
  have hprobB : prob M n E_B ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
    have h1 := prob_bad_anatomy_le (M := M) (n := n) (m_min := m_min) (m_max := m_max)
      (K_deg := K_deg_cp) (K_tot := K_tot) hM hn1 hm_min_200 hm_min_le_max hdeg_cp hK_cp
    have h2 : 4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * deltaP4 M n K_tot) ≤
        4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left hΔ_n (by positivity)
    exact (h1.trans h2).trans herr2
  have hprobC : ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term kt) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) :=
    prob_div_termC_le_large hM hn100 hlog5 hm_min_200 hm_max_le_half hm_min_vs_k h88_le
      hnu_room hΔ_n herr3 herr4
  have hprob_total : prob M n E_div ≤ (n : ℝ) ^ (-(1 / 20000000 : ℝ)) / 2 := by
    have h1 : prob M n E_div ≤ (n : ℝ) ^ (-c) := by linarith
    exact h1.trans hhalf_n
  dsimp only
  let D : Fin n → Finset (Fin (M + 1)) := fun i => Finset.univ.filter fun x : Fin (M + 1) => i.val = 0 → x.val ≠ 0
  let w : (Fin n → ZMod 210) → ℕ := fun b => ∏ i, ((D i).filter fun x => (x.val : ZMod 210) = b i).card
  let S := Finset.univ.filter fun b : Fin n → ZMod 210 => ∃ d : ℕ,
    (n : ℝ) ^ (1 / 10 : ℝ) < d ∧ 2 * d ≤ n ∧
    ∀ p : ℕ, p.Prime → ∀ hp : p ∣ 210, ∃ g : (ZMod p)[X],
      g.Monic ∧ g.natDegree = d ∧ g ∣ X ^ n +
        ∑ i : Fin n, C (ZMod.castHom hp (ZMod p) (b i)) * X ^ (i : ℕ)
  have hpi_eq : Fintype.piFinset D = sampleSpace M n := by
    ext a
    simp only [Fintype.mem_piFinset, D, Finset.mem_filter, Finset.mem_univ, true_and, sampleSpace]
    rw [monicPoly_coeff_zero hn1 a]
    constructor
    · intro h
      have h0 := h ⟨0, hn1⟩ rfl
      exact_mod_cast h0
    · intro h i hi
      have hi0 : i = ⟨0, hn1⟩ := Fin.ext hi
      rw [hi0]
      exact_mod_cast h
  have hsum_S : ∑ b ∈ S, w b = ((sampleSpace M n).filter fun a => (fun i => ((a i).val : ZMod 210)) ∈ S).card := by
    have hcr := OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.count_residues D (fun x => (x.val : ZMod 210)) S
    rw [← hpi_eq]
    dsimp only [w]
    convert hcr.symm
  have hsum_all : ∑ b : Fin n → ZMod 210, w b = M * (M + 1) ^ (n - 1) := by
    have h1 := OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.count_residues D (fun x => (x.val : ZMod 210)) Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true] at h1
    have h1' : ∑ b : Fin n → ZMod 210, w b = (Fintype.piFinset D).card := by
      dsimp only [w]
      convert h1.symm
    rw [h1', hpi_eq, card_sampleSpace hn1]
  have hcard_le : ((sampleSpace M n).filter fun a => (fun i => ((a i).val : ZMod 210)) ∈ S).card ≤
      ((sampleSpace M n).filter E_div).card := by
    apply Finset.card_le_card
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have hS_mem := ha.2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hS_mem
    obtain ⟨d, hd_lo, hd_hi, hdiv⟩ := hS_mem
    refine ⟨d, hd_lo, hd_hi, fun i => ?_⟩
    have hp_prime : (p4 i).Prime := (p4_prime i).out
    have hp_dvd : p4 i ∣ 210 := BSKKH2.p4_dvd_210 i
    obtain ⟨g, hgm, hgd, hgdvd⟩ := hdiv (p4 i) hp_prime hp_dvd
    refine ⟨g, hgm, hgd, ?_⟩
    convert hgdvd using 1
    unfold A_mod Green93.monicPoly
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    simp only [map_natCast]
  rw [hsum_S, hsum_all]
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  unfold prob at hprob_total
  have hprob_mul := (div_le_iff₀ hden_pos).mp hprob_total
  have hcard_r : ((((sampleSpace M n).filter fun a => (fun i => ((a i).val : ZMod 210)) ∈ S).card : ℕ) : ℝ) ≤
      ((((sampleSpace M n).filter E_div).card : ℕ) : ℝ) := by exact_mod_cast hcard_le
  exact hcard_r.trans hprob_mul

end BSKKLarge

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1.H2 :=
  BSKKLarge.bskk_large_R2_H2_R1_H2
