import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1
import Mathlib

namespace GowersEngine

open Finset Real Complex
open scoped BigOperators ComplexConjugate

noncomputable def eChar (q : ℕ) (t : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ))

lemma eChar_zero (q : ℕ) : eChar q 0 = 1 := by
  simp [eChar]

lemma eChar_natCast (q : ℕ) [NeZero q] (n : ℕ) :
    eChar q (n : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)) := by
  unfold eChar
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hval : ((n : ZMod q).val : ℕ) = n % q := by simp [ZMod.val_natCast]
  rw [hval]
  have hdiv : (n : ℂ) = ((n % q : ℕ) : ℂ) + (q : ℂ) * ((n / q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have harg : 2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * ((n % q : ℕ) : ℂ) / (q : ℂ) +
      ((n / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hq]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eChar_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    eChar q (a + b) = eChar q a * eChar q b := by
  have ha : (a.val : ZMod q) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod q) = b := ZMod.natCast_zmod_val b
  have hab : ((a.val + b.val : ℕ) : ZMod q) = a + b := by
    push_cast
    rw [ha, hb]
  rw [← hab, eChar_natCast]
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma eChar_mul_conj (q : ℕ) [NeZero q] (t : ZMod q) :
    star (eChar q t) = eChar q (-t) := by
  have h1 : eChar q t * eChar q (-t) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have hnorm : ‖eChar q t‖ = 1 := by
    unfold eChar
    have harg : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ) =
        (((2 * Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h2 : eChar q t * star (eChar q t) = 1 := by
    rw [← ofReal_norm_sq, hnorm]
    simp
  have hne : eChar q t ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma eChar_ne_one_of_ne_zero (q : ℕ) [NeZero q] {t : ZMod q} (ht : t ≠ 0) :
    eChar q t ≠ 1 := by
  unfold eChar
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((t.val : ℕ) : ℂ) = (k : ℂ) * (q : ℂ) := by
    have h1 : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := by
      have := (div_eq_iff hq).mp hk
      exact this
    have h2 : (2 * Real.pi * Complex.I) * ((t.val : ℕ) : ℂ) =
        (2 * Real.pi * Complex.I) * ((k : ℂ) * (q : ℂ)) := by
      calc (2 * Real.pi * Complex.I) * ((t.val : ℕ) : ℂ)
          = (k : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := h1
        _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (q : ℂ)) := by ring
    exact mul_left_cancel₀ hpi h2
  have hmul_int : (t.val : ℤ) = k * (q : ℤ) := by
    exact_mod_cast hmul
  have htpos : 0 < t.val := by
    by_contra h0
    have hz : t.val = 0 := by omega
    apply ht
    rw [← ZMod.natCast_zmod_val t, hz]
    simp
  have htlt : t.val < q := ZMod.val_lt t
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast NeZero.pos q
  have hkpos : 0 < k := by nlinarith
  have hk1 : 1 ≤ k := by omega
  nlinarith

lemma eChar_orthog (q : ℕ) [NeZero q] (t : ZMod q) :
    ∑ r : ZMod q, eChar q (t * r) = if t = 0 then (q : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp [eChar_zero, ZMod.card]
  · simp only [ht, if_false]
    have hshift : eChar q t * (∑ r : ZMod q, eChar q (t * r)) =
        ∑ r : ZMod q, eChar q (t * r) := by
      rw [Finset.mul_sum]
      calc ∑ r : ZMod q, eChar q t * eChar q (t * r)
          = ∑ r : ZMod q, eChar q (t * (r + 1)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← eChar_add]
            congr 1
            ring
        _ = ∑ r : ZMod q, eChar q (t * r) := by
            exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun r => eChar q (t * r))
    have hsub : (eChar q t - 1) * (∑ r : ZMod q, eChar q (t * r)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eChar_ne_one_of_ne_zero q ht))

lemma parseval_zmod (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 =
      (q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 := by
  have hC : ((∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ r : ZMod q,
        ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) =
          ∑ x : ZMod q, ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * eChar q ((x - y) * r) := by
      intro r
      rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
      have harg : (x - y) * r = x * r + -(y * r) := by ring
      rw [harg, eChar_add]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans ∑ x : ZMod q, ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * ∑ r : ZMod q, eChar q ((x - y) * r)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
    · simp_rw [eChar_orthog]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * (if x - y = 0 then (q : ℂ) else 0) =
          (q : ℂ) * ((g x : ℂ) ^ 2) := by
        rw [Finset.sum_eq_single x]
        · simp [sq, mul_comm]
        · intro y _ hy
          have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
          simp [hne]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      exact hinner
  exact Complex.ofReal_injective hC

lemma u2_fourier_fourth (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    (q : ℝ) * (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) =
      ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 := by
  have hC : (((q : ℝ) * (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) : ℝ) : ℂ) =
      ((∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 : ℝ) : ℂ) := by
    symm
    push_cast
    have h4 : ∀ r : ZMod q,
        ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 4) =
          ∑ a : ZMod q, ∑ b : ZMod q, ∑ c : ZMod q, ∑ d : ZMod q,
            ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
              eChar q ((a - b + c - d) * r) := by
      intro r
      have hsq : ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) =
          ∑ a : ZMod q, ∑ b : ZMod q, ((g a : ℂ) * (g b : ℂ)) * eChar q ((a - b) * r) := by
        rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
        have harg : (a - b) * r = a * r + -(b * r) := by ring
        rw [harg, eChar_add]
        ring
      have hpow : ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 4) =
          ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) := by ring
      rw [hpow, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have harg : (a - b + c - d) * r = (a - b) * r + (c - d) * r := by ring
      rw [harg, eChar_add]
      ring
    simp_rw [h4]
    -- Push sum over r to innermost position
    trans ∑ a : ZMod q, ∑ b : ZMod q, ∑ c : ZMod q, ∑ d : ZMod q,
        ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
          ∑ r : ZMod q, eChar q ((a - b + c - d) * r)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
    · simp_rw [eChar_orthog]
      have hcollapse : ∀ a b c : ZMod q,
          ∑ d : ZMod q, ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
            (if a - b + c - d = 0 then (q : ℂ) else 0) =
          (q : ℂ) * ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (a - b + c) : ℂ)) := by
        intro a b c
        rw [Finset.sum_eq_single (a - b + c)]
        · simp [mul_comm, mul_left_comm, mul_assoc]
        · intro d _ hd
          have hne : a - b + c - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hcollapse, ← Finset.mul_sum]
      congr 1
      -- Reindex (a, b, c) -> (x, h₃, h₄) via a = x, b = x + h₃, c = x + h₃ + h₄ (so a - b + c = x + h₄)
      trans ∑ x : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
          (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ)
      · refine Finset.sum_congr rfl fun x _ => ?_
        calc ∑ b : ZMod q, ∑ c : ZMod q,
              (g x : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (x - b + c) : ℂ)
            = ∑ h₃ : ZMod q, ∑ c : ZMod q,
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g c : ℂ) * (g (x - (x + h₃) + c) : ℂ) := by
              exact (Equiv.sum_comp (Equiv.addLeft x)
                (fun b => ∑ c : ZMod q, (g x : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (x - b + c) : ℂ))).symm
          _ = ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ) := by
              refine Finset.sum_congr rfl fun h₃ _ => ?_
              have hinner := (Equiv.sum_comp (Equiv.addLeft (x + h₃))
                (fun c => (g x : ℂ) * (g (x + h₃) : ℂ) * (g c : ℂ) * (g (x - (x + h₃) + c) : ℂ))).symm
              rw [hinner]
              refine Finset.sum_congr rfl fun h₄ _ => ?_
              have hsimp : x - (x + h₃) + (x + h₃ + h₄) = x + h₄ := by ring
              show (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₃ + h₄) : ℂ) * (g (x - (x + h₃) + (x + h₃ + h₄)) : ℂ) =
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ)
              rw [hsimp]
              ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₃ _ => ?_
        rw [Finset.sum_comm]
  exact Complex.ofReal_injective hC

lemma u2_parseval_extract (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r₀ : ZMod q,
      ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤
        (q : ℝ) * ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2 := by
  have hne : (Finset.univ : Finset (ZMod q)).Nonempty := Finset.univ_nonempty
  obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q))
    (fun r => ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2) hne
  refine ⟨r₀, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsum2 : ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
    rw [parseval_zmod]
    have hgx : ∑ x : ZMod q, (g x) ^ 2 ≤ (q : ℝ) := by
      calc ∑ x : ZMod q, (g x) ^ 2
          ≤ ∑ _x : ZMod q, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 : |g x| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
            simpa [sq_abs] using h1
        _ = (q : ℝ) := by simp [ZMod.card]
    nlinarith
  have hsum4 : ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 ≤
      ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2 *
      ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hr := hmax r (Finset.mem_univ r)
    have hnn : 0 ≤ ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 := sq_nonneg _
    have hpow : ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 =
        ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 *
        ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hr hnn
  have h4le : (q : ℝ) * (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
      g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) ≤
      (q : ℝ) * ((q : ℝ) * ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2) := by
    rw [u2_fourier_fourth]
    calc ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4
        ≤ ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2 *
          ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 := hsum4
      _ ≤ ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2 * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
      _ = (q : ℝ) * ((q : ℝ) * ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left h4le hqpos

lemma u4_parseval_extract (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod q → ZMod q → ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          eChar q (x * ξ h₁ h₂)‖ ^ 2 := by
  have hex : ∀ h₁ h₂ : ZMod q, ∃ r₀ : ZMod q,
      ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (q : ℝ) * ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        eChar q (x * r₀)‖ ^ 2 := by
    intro h₁ h₂
    let g : ZMod q → ℝ := fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)
    have hg : ∀ x, |g x| ≤ 1 := fun x => by
      dsimp only [g]
      have h1 : |f x| ≤ 1 := hf x
      have h2 : |f (x + h₁)| ≤ 1 := hf (x + h₁)
      have h3 : |f (x + h₂)| ≤ 1 := hf (x + h₂)
      have h4 : |f (x + h₁ + h₂)| ≤ 1 := hf (x + h₁ + h₂)
      simp only [abs_mul]
      have ha : |f x| * |f (x + h₁)| ≤ 1 := by
        calc |f x| * |f (x + h₁)| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hb : |f x| * |f (x + h₁)| * |f (x + h₂)| ≤ 1 := by
        calc |f x| * |f (x + h₁)| * |f (x + h₂)| ≤ 1 * 1 := mul_le_mul ha h3 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc |f x| * |f (x + h₁)| * |f (x + h₂)| * |f (x + h₁ + h₂)| ≤ 1 * 1 :=
            mul_le_mul hb h4 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨r₀, hr₀⟩ := u2_parseval_extract q g hg
    refine ⟨r₀, ?_⟩
    have hEq : (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) =
      ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q, g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      have s9 : x + h₃ + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₃ + h₄ := by ring
      have s6 : x + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₄ := by ring
      have s3 : x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ := by ring
      have s8 : x + h₃ + h₄ + h₂ = x + h₂ + h₃ + h₄ := by ring
      have s7 : x + h₃ + h₄ + h₁ = x + h₁ + h₃ + h₄ := by ring
      have s5 : x + h₄ + h₂ = x + h₂ + h₄ := by ring
      have s4 : x + h₄ + h₁ = x + h₁ + h₄ := by ring
      have s2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
      have s1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      rw [s9, s8, s7, s6, s5, s4, s3, s2, s1]
      ring
    rw [hEq]
    exact hr₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₂ _ => hξ h₁ h₂

end GowersEngine


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro q _ f hf
  exact GowersEngine.u4_parseval_extract q f hf
