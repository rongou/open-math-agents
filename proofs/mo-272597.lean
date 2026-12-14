import OMAStatements.S_mo_272597
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open OMA.S_mo_272597

namespace OMA.P_mo_272597

lemma prod_diag {n m : ℕ} (z : ℂ) (i j : Fin m → Fin n) :
    (∏ k, if i k = j k then z else 0) = if i = j then z ^ m else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma scalar_entries {n : ℕ} (z : ℂ) (hz : z ≠ 0) (i j : Fin n) :
    (scalarGL n z hz).mat i j = (if i = j then z else 0) ∧
    (scalarGL n z hz).inv.transpose i j = (if i = j then z⁻¹ else 0) ∧
    conjMat (scalarGL n z hz).mat i j = (if i = j then starRingEnd ℂ z else 0) ∧
    (conjMat (scalarGL n z hz).inv).transpose i j =
      (if i = j then (starRingEnd ℂ z)⁻¹ else 0) := by
  by_cases h : i = j
  · subst j
    simp [scalarGL, conjMat, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_inv₀]
  · simp [scalarGL, conjMat, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, h, Ne.symm h]

lemma mixed_scalar {n p q r s : ℕ} (z : ℂ) (hz : z ≠ 0)
    (T : MixedTensor n p q r s) ip iq ir is_ :
    mixedAct (scalarGL n z hz) T ip iq ir is_ =
      z ^ ((p : ℤ) - q) * (starRingEnd ℂ z) ^ ((r : ℤ) - s) * T ip iq ir is_ := by
  classical
  simp_rw [mixedAct, (scalar_entries z hz _ _).1, (scalar_entries z hz _ _).2.1,
    (scalar_entries z hz _ _).2.2.1, (scalar_entries z hz _ _).2.2.2, prod_diag]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [zpow_natCast_sub_natCast₀ hz, zpow_natCast_sub_natCast₀ (by simpa using hz)]
  simp only [inv_pow, div_eq_mul_inv, mul_assoc]

lemma char_unique (a b : ℤ)
    (h : ∀ z : ℂ, z ≠ 0 → z ^ a * (starRingEnd ℂ z) ^ b = 1) : a = 0 ∧ b = 0 := by
  have he (t : ℂ) : Complex.exp ((a : ℂ) * t + (b : ℂ) * starRingEnd ℂ t) = 1 := by
    rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_conj]
    exact h _ (Complex.exp_ne_zero _)
  have ha : a + b = 0 := by
    have hh : Complex.exp (↑((a : ℝ) + (b : ℝ)) : ℂ) = 1 := by simpa using he 1
    rw [← Complex.ofReal_exp] at hh
    have hr : (a : ℝ) + (b : ℝ) = 0 := by
      simpa only [Complex.ofReal_re, Complex.one_re, Real.exp_eq_one_iff] using congrArg Complex.re hh
    exact_mod_cast hr
  have hb : a - b = 0 := by
    by_contra hne
    have hc : ((a : ℂ) - (b : ℂ)) ≠ 0 := by exact_mod_cast hne
    let t : ℝ := Real.pi / ((a : ℝ) - (b : ℝ))
    have hh := he ((t : ℂ) * Complex.I)
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I] at hh
    have ht : (a : ℂ) * ((t : ℂ) * Complex.I) +
        (b : ℂ) * ((t : ℂ) * -Complex.I) = (Real.pi : ℂ) * Complex.I := by
      change _ = _
      simp only [t, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_intCast]
      field_simp
      <;> ring
    rw [ht, Complex.exp_pi_mul_I] at hh
    norm_num at hh
  omega

lemma scalar_vanish {n p q r s : ℕ} {act : GLMat n → (Fin n → ℂ) → Fin n → ℂ}
    {f : (Fin n → ℂ) → MixedTensor n p q r s} (hf : IsEquivMap act f)
    (u v : ℤ) (hact : ∀ z (hz : z ≠ 0) (x : Fin n → ℂ) i,
      act (scalarGL n z hz) x i = (z ^ u * (starRingEnd ℂ z) ^ v) * x i)
    (hne : ¬ ((p : ℤ) - q = u ∧ (r : ℤ) - s = v)) :
    ∀ x ip iq ir is_, f x ip iq ir is_ = 0 := by
  intro x ip iq ir is_
  by_contra h0
  apply hne
  have H z (hz : z ≠ 0) :
      z ^ ((p : ℤ) - q) * (starRingEnd ℂ z) ^ ((r : ℤ) - s) =
        z ^ u * (starRingEnd ℂ z) ^ v := by
    have he := hf.2 (scalarGL n z hz) x ip iq ir is_
    rw [show act (scalarGL n z hz) x = _ from funext (hact z hz x), hf.1, mixed_scalar] at he
    exact (mul_right_cancel₀ h0 he).symm
  have hh := char_unique ((p : ℤ) - q - u) ((r : ℤ) - s - v) (fun z hz => by
    have hc : starRingEnd ℂ z ≠ 0 := by simpa using hz
    rw [zpow_sub₀ hz, zpow_sub₀ hc, div_mul_div_comm, H z hz]
    exact div_self (mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ hc)))
  omega

lemma degrees (a : ℤ) : ∃ p q : ℕ, (p : ℤ) - q = a := by
  by_cases ha : 0 ≤ a
  · exact ⟨a.toNat, 0, by simp [Int.toNat_of_nonneg ha]⟩
  · exact ⟨0, (-a).toNat, by simp [Int.toNat_of_nonneg (by omega : 0 ≤ -a)]⟩

lemma conj_bracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (lieBracket A B) = lieBracket (conjMat A) (conjMat B) := by
  apply Matrix.ext
  intro i j
  simp [conjMat, lieBracket, Matrix.mul_apply, Matrix.sub_apply, map_sum]

lemma bracket_add_I {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    lieBracket (A + Complex.I • B) (C + Complex.I • D) =
      lieBracket A C - lieBracket B D + Complex.I • (lieBracket A D + lieBracket B C) := by
  simp only [lieBracket, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul, smul_add, smul_sub]
  abel

lemma split_linear {n : ℕ} (w : ℂ) (P : ComplexifiedGL n) :
    cpxSplit (cpxSmul w P) = (w • (cpxSplit P).1, w • (cpxSplit P).2) := by
  apply Prod.ext <;> apply Matrix.ext <;> intro i j
  all_goals
    simp only [cpxSplit, cpxSmul, conjMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, Complex.conj_ofReal]
    conv_rhs => rw [← Complex.re_add_im w]
    ring_nf
    rw [Complex.I_sq]
    ring

lemma split_bracket {n : ℕ} (P Q : ComplexifiedGL n) :
    cpxSplit (cpxBracket P Q) =
      (lieBracket (cpxSplit P).1 (cpxSplit Q).1, lieBracket (cpxSplit P).2 (cpxSplit Q).2) := by
  have h (A B : Matrix (Fin n) (Fin n) ℂ) :
      conjMat (A + B) = conjMat A + conjMat B ∧
      conjMat (A - B) = conjMat A - conjMat B := by
    constructor <;> (apply Matrix.ext; intro i j; simp [conjMat, Matrix.add_apply, Matrix.sub_apply])
  simp only [cpxSplit, cpxBracket, bracket_add_I, (h _ _).1, (h _ _).2, conj_bracket]

lemma split_bijective (n : ℕ) : Function.Bijective (@cpxSplit n) := by
  let inv (P : ComplexifiedGL n) : ComplexifiedGL n :=
    ((1 / 2 : ℂ) • (P.1 + conjMat P.2), (Complex.I / 2) • (conjMat P.2 - P.1))
  have hl : Function.LeftInverse inv (@cpxSplit n) := by
    intro P
    apply Prod.ext <;> apply Matrix.ext <;> intro i j
    all_goals
      simp only [inv, cpxSplit, conjMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_I, starRingEnd_apply, star_star]
      ring_nf <;> norm_num [Complex.I_sq, Complex.I_mul_I, div_eq_mul_inv] <;>
        ring_nf <;> norm_num [Complex.I_sq] <;> ring
  have hr : Function.RightInverse inv (@cpxSplit n) := by
    intro P
    apply Prod.ext <;> apply Matrix.ext <;> intro i j
    all_goals
      simp only [inv, cpxSplit, conjMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, map_div₀, map_ofNat,
        map_one, Complex.conj_I, starRingEnd_apply, star_star]
      ring_nf <;> norm_num [Complex.I_sq, Complex.I_mul_I, div_eq_mul_inv] <;>
        ring_nf <;> norm_num [Complex.I_sq] <;> ring
  exact ⟨hl.injective, hr.surjective⟩

end OMA.P_mo_272597

open OMA.P_mo_272597

theorem OMA.solution : type_of% @OMA.S_mo_272597.main := by
  refine ⟨?_, ⟨char_unique, ?_⟩, fun n => ⟨split_linear, split_bracket, split_bijective n⟩, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a b c f hf
    · apply scalar_vanish hf 0 1 _ (by omega)
      intro z hz x i
      simp [conjAct, (scalar_entries z hz _ _).2.2.1, ite_mul]
    · apply scalar_vanish hf 0 (-1) _ (by omega)
      intro z hz x i
      simp only [conjDualAct, (scalar_entries z hz _ _).2.2.2, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, zpow_zero, zpow_neg_one, one_mul]
    · apply scalar_vanish hf (-1) 0 _ (by omega)
      intro z hz x i
      simp only [dualAct, (scalar_entries z hz _ _).2.1, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, zpow_zero, zpow_neg_one, mul_one]
    · apply scalar_vanish hf 1 0 _ (by omega)
      intro z hz x i
      simp [stdAct, (scalar_entries z hz _ _).1, ite_mul]
  · intro n a b
    obtain ⟨p, q, rfl⟩ := degrees a
    obtain ⟨r, s, rfl⟩ := degrees b
    exact ⟨p, q, r, s, rfl, rfl, mixed_scalar⟩
  · intro n g
    constructor
    · intro hu
      unfold conjTransposeMat at hu
      have hv : g.inv.transpose = conjMat g.mat := by rw [← hu, Matrix.transpose_transpose]
      have hw : (conjMat g.inv).transpose = g.mat := by
        rw [← hu]
        apply Matrix.ext
        intro i j
        simp only [conjMat, Matrix.transpose_apply, Matrix.of_apply, starRingEnd_apply, star_star]
      exact ⟨fun v => by unfold conjAct dualAct; rw [hv],
        fun v => by unfold conjDualAct stdAct; rw [hw]⟩
    · intro hc ht
      have hv : g.inv.transpose = g.mat := by rw [← ht, Matrix.transpose_transpose]
      have hw : conjMat g.inv = g.inv := by
        calc
          conjMat g.inv = (conjMat g.mat).transpose := by rw [← ht] <;> rfl
          _ = g.inv := by rw [hc, ht]
      exact ⟨fun v => by unfold dualAct stdAct; rw [hv],
        fun v => by unfold conjAct stdAct; rw [hc],
        fun v => by unfold conjDualAct stdAct; rw [hw, hv]⟩
