import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3_H3_R2
import Mathlib

namespace GowersEngine

open Finset Real Complex
open scoped BigOperators ComplexConjugate

noncomputable def eChar (q : ℕ) (t : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ))

lemma eS (q : ℕ) [NeZero q] (a : ZMod q) : eChar q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]; rfl

lemma eChar_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    eChar q (a + b) = eChar q a * eChar q b := by
  simp [eS, AddChar.map_add_eq_mul]

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * star z := (Complex.mul_conj' z).symm

lemma eChar_mul_conj (q : ℕ) [NeZero q] (t : ZMod q) :
    star (eChar q t) = eChar q (-t) := by
  rw [eS, eS, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]; rfl

lemma eChar_norm (q : ℕ) (t : ZMod q) : ‖eChar q t‖ = 1 := by
  unfold eChar
  have harg : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma eChar_orthog (q : ℕ) [NeZero q] (t : ZMod q) :
    ∑ r : ZMod q, eChar q (t * r) = if t = 0 then (q : ℂ) else 0 := by
  simp_rw [eS, mul_comm t, AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  push_cast; rfl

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

lemma fourier_sq_le_sq_card (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) (r : ZMod q) :
    ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
  have h1 : ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ≤ (q : ℝ) := by
    calc ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖
        ≤ ∑ x : ZMod q, ‖(g x : ℂ) * eChar q (x * r)‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one]
          exact hg x
      _ = (q : ℝ) := by simp [ZMod.card]
  nlinarith [norm_nonneg (∑ x : ZMod q, (g x : ℂ) * eChar q (x * r))]

lemma u3_additive_energy (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (ξ : ZMod q → ZMod q) {η : ℝ}
    (hg : ∀ x, |g x| ≤ 1) (hη : 0 ≤ η)
    (hS : (q : ℝ) ^ 3 * η ≤
      ∑ h : ZMod q, ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h)‖ ^ 2) :
    (q : ℝ) ^ 3 * η ^ 4 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  classical
  let S : ℝ := ∑ h : ZMod q, ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h)‖ ^ 2
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Step 1: Rewrite S in terms of (x, u) and inner sum over h
  have hS_eq : (S : ℂ) = ∑ x : ZMod q, ∑ u : ZMod q,
      ((g x * g (x + u) : ℝ) : ℂ) *
        (∑ h : ZMod q, ((g (x + h) * g (x + u + h) : ℝ) : ℂ) * eChar q (-(u * ξ h))) := by
    unfold S
    simp only [Complex.ofReal_sum, Complex.ofReal_pow]
    have hterm : ∀ h : ZMod q,
        ((‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h)‖ : ℂ) ^ 2) =
          ∑ x : ZMod q, ∑ u : ZMod q,
            ((g x * g (x + u) : ℝ) : ℂ) *
              (((g (x + h) * g (x + u + h) : ℝ) : ℂ) * eChar q (-(u * ξ h))) := by
      intro h
      rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      calc ∑ y : ZMod q,
            ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h) *
              star (((g y * g (y + h) : ℝ) : ℂ) * eChar q (y * ξ h))
          = ∑ u : ZMod q,
            ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h) *
              star (((g (x + u) * g (x + u + h) : ℝ) : ℂ) * eChar q ((x + u) * ξ h)) := by
            exact (Equiv.sum_comp (Equiv.addLeft x)
              (fun y => ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h) *
                star (((g y * g (y + h) : ℝ) : ℂ) * eChar q (y * ξ h)))).symm
        _ = ∑ u : ZMod q,
            ((g x * g (x + u) : ℝ) : ℂ) *
              (((g (x + h) * g (x + u + h) : ℝ) : ℂ) * eChar q (-(u * ξ h))) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
            have harg : -(u * ξ h) = x * ξ h + -((x + u) * ξ h) := by ring
            rw [harg, eChar_add]
            push_cast
            ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]
  -- Step 2: Cauchy-Schwarz #1 over (x, u)
  let A (x u : ZMod q) : ℂ :=
    ∑ h : ZMod q, ((g (x + h) * g (x + u + h) : ℝ) : ℂ) * eChar q (-(u * ξ h))
  have hS_norm : S ≤ ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ := by
    have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSnn]
    rw [h1, hS_eq]
    calc ‖∑ x : ZMod q, ∑ u : ZMod q, ((g x * g (x + u) : ℝ) : ℂ) * A x u‖
        ≤ ∑ x : ZMod q, ‖∑ u : ZMod q, ((g x * g (x + u) : ℝ) : ℂ) * A x u‖ := norm_sum_le _ _
      _ ≤ ∑ x : ZMod q, ∑ u : ZMod q, ‖((g x * g (x + u) : ℝ) : ℂ) * A x u‖ :=
          Finset.sum_le_sum fun x _ => norm_sum_le _ _
      _ ≤ ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hle1 : |g x| * |g (x + u)| ≤ 1 := by
            calc |g x| * |g (x + u)| ≤ 1 * 1 := mul_le_mul (hg x) (hg (x + u)) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |g x| * |g (x + u)| * ‖A x u‖ ≤ 1 * ‖A x u‖ :=
                mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
            _ = ‖A x u‖ := one_mul _
  have hCS1 : S ^ 2 ≤ (q : ℝ) ^ 2 * ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 := by
    have hprod : ∑ p : ZMod q × ZMod q, ‖A p.1 p.2‖ = ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ :=
      Fintype.sum_prod_type _
    have hprod2 : ∑ p : ZMod q × ZMod q, ‖A p.1 p.2‖ ^ 2 = ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 :=
      Fintype.sum_prod_type _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun _ => (1 : ℝ)) (fun p => ‖A p.1 p.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul, mul_one] at hcs
    rw [Nat.cast_mul, ← sq] at hcs
    rw [hprod, hprod2] at hcs
    calc S ^ 2 ≤ (∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖) ^ 2 :=
          pow_le_pow_left₀ hSnn hS_norm 2
      _ ≤ (q : ℝ) ^ 2 * ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 := hcs
  -- Step 3: Exact identity for ∑ x u, ‖A x u‖^2 = ∑ h₁ t, ‖∑ z, g z * g (z + t) * eChar q (z * (ξ h₁ - ξ (h₁ + t)))‖^2
  have hA2 : ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 =
      ∑ h₁ : ZMod q, ∑ t : ZMod q,
        ‖∑ z : ZMod q, ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * (ξ h₁ - ξ (h₁ + t)))‖ ^ 2 := by
    have hC : ((∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 : ℝ) : ℂ) =
        ((∑ h₁ : ZMod q, ∑ t : ZMod q,
          ‖∑ z : ZMod q, ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * (ξ h₁ - ξ (h₁ + t)))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      have hL : ∀ x u : ZMod q, ((‖A x u‖ : ℂ) ^ 2) =
          ∑ h₁ : ZMod q, ∑ t : ZMod q,
            ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
            ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
            eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
        intro x u
        rw [ofReal_norm_sq]
        dsimp only [A]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum]
        calc ∑ h₂ : ZMod q,
              ((g (x + h₁) * g (x + u + h₁) : ℝ) : ℂ) * eChar q (-(u * ξ h₁)) *
                star (((g (x + h₂) * g (x + u + h₂) : ℝ) : ℂ) * eChar q (-(u * ξ h₂)))
            = ∑ t : ZMod q,
              ((g (x + h₁) * g (x + u + h₁) : ℝ) : ℂ) * eChar q (-(u * ξ h₁)) *
                star (((g (x + (h₁ + t)) * g (x + u + (h₁ + t)) : ℝ) : ℂ) * eChar q (-(u * ξ (h₁ + t)))) := by
              exact (Equiv.sum_comp (Equiv.addLeft h₁)
                (fun h₂ => ((g (x + h₁) * g (x + u + h₁) : ℝ) : ℂ) * eChar q (-(u * ξ h₁)) *
                  star (((g (x + h₂) * g (x + u + h₂) : ℝ) : ℂ) * eChar q (-(u * ξ h₂))))).symm
          _ = ∑ t : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
              have harg : -(u * (ξ h₁ - ξ (h₁ + t))) = -(u * ξ h₁) + -(-(u * ξ (h₁ + t))) := by ring
              rw [harg, eChar_add]
              have ha1 : x + (h₁ + t) = x + h₁ + t := by ring
              have ha2 : x + u + (h₁ + t) = x + u + h₁ + t := by ring
              rw [ha1, ha2]
              push_cast
              ring
      simp_rw [hL]
      -- Swap (x, u) inside (h₁, t)
      trans ∑ h₁ : ZMod q, ∑ t : ZMod q, ∑ x : ZMod q, ∑ u : ZMod q,
          ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
          ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
          eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
      · rw [Finset.sum_comm]
        calc ∑ u : ZMod q, ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ t : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
            = ∑ u : ZMod q, ∑ h₁ : ZMod q, ∑ t : ZMod q, ∑ x : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [Finset.sum_comm]
          _ = ∑ h₁ : ZMod q, ∑ t : ZMod q, ∑ x : ZMod q, ∑ u : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun t _ => ?_
        -- Reindex x -> z = x + h₁, then u -> w = z + u
        rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
        calc ∑ x : ZMod q, ∑ u : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
            = ∑ z : ZMod q, ∑ u : ZMod q,
              ((g z * g (z + t) : ℝ) : ℂ) *
              ((g (z + u) * g (z + u + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
              have hcomp := Equiv.sum_comp (Equiv.addRight h₁)
                (fun z => ∑ u : ZMod q,
                  ((g z * g (z + t) : ℝ) : ℂ) *
                  ((g (z + u) * g (z + u + t) : ℝ) : ℂ) *
                  eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))))
              rw [← hcomp]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
              have h1 : x + h₁ + u = x + u + h₁ := by ring
              show ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) * ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
                  eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) =
                ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) * ((g (x + h₁ + u) * g (x + h₁ + u + t) : ℝ) : ℂ) *
                  eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
              rw [h1]
          _ = ∑ z : ZMod q,
              ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * (ξ h₁ - ξ (h₁ + t))) *
                ∑ w : ZMod q, star (((g w * g (w + t) : ℝ) : ℂ) * eChar q (w * (ξ h₁ - ξ (h₁ + t)))) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              calc ∑ u : ZMod q,
                    ((g z * g (z + t) : ℝ) : ℂ) *
                    ((g (z + u) * g (z + u + t) : ℝ) : ℂ) *
                    eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
                  = ∑ w : ZMod q,
                    ((g z * g (z + t) : ℝ) : ℂ) *
                    ((g w * g (w + t) : ℝ) : ℂ) *
                    eChar q (-((w - z) * (ξ h₁ - ξ (h₁ + t)))) := by
                    have hcomp := (Equiv.sum_comp (Equiv.addLeft z)
                      (fun w => ((g z * g (z + t) : ℝ) : ℂ) *
                        ((g w * g (w + t) : ℝ) : ℂ) *
                        eChar q (-((w - z) * (ξ h₁ - ξ (h₁ + t)))))).symm
                    rw [hcomp]
                    refine Finset.sum_congr rfl fun u _ => ?_
                    simp
                _ = ∑ w : ZMod q,
                    ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * (ξ h₁ - ξ (h₁ + t))) *
                      star (((g w * g (w + t) : ℝ) : ℂ) * eChar q (w * (ξ h₁ - ξ (h₁ + t)))) := by
                    refine Finset.sum_congr rfl fun w _ => ?_
                    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
                    have harg : -((w - z) * (ξ h₁ - ξ (h₁ + t))) =
                        z * (ξ h₁ - ξ (h₁ + t)) + -(w * (ξ h₁ - ξ (h₁ + t))) := by ring
                    rw [harg, eChar_add]
                    ring
    exact Complex.ofReal_injective hC
  -- Step 4: Group by (t, s) with N(t, s) = #{h₁ : ξ h₁ - ξ (h₁ + t) = s}
  let N (t s : ZMod q) : ℕ :=
    ((Finset.univ : Finset (ZMod q)).filter (fun h₁ => ξ h₁ - ξ (h₁ + t) = s)).card
  let G (t s : ZMod q) : ℝ :=
    ‖∑ z : ZMod q, ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * s)‖ ^ 2
  have hgroup : ∑ h₁ : ZMod q, ∑ t : ZMod q, G t (ξ h₁ - ξ (h₁ + t)) =
      ∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    calc ∑ h₁ : ZMod q, G t (ξ h₁ - ξ (h₁ + t))
        = ∑ s : ZMod q, ∑ h₁ ∈ (Finset.univ : Finset (ZMod q)).filter (fun h₁ => ξ h₁ - ξ (h₁ + t) = s),
            G t (ξ h₁ - ξ (h₁ + t)) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ s : ZMod q, (N t s : ℝ) * G t s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          calc ∑ h₁ ∈ (Finset.univ : Finset (ZMod q)).filter (fun h₁ => ξ h₁ - ξ (h₁ + t) = s),
                G t (ξ h₁ - ξ (h₁ + t))
              = ∑ _h₁ ∈ (Finset.univ : Finset (ZMod q)).filter (fun h₁ => ξ h₁ - ξ (h₁ + t) = s),
                G t s := by
                refine Finset.sum_congr rfl fun h₁ hh => ?_
                rw [(Finset.mem_filter.mp hh).2]
            _ = (N t s : ℝ) * G t s := by simp [N]
  -- Step 5: Cauchy-Schwarz #2 over (t, s)
  have hCS2 : (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 ≤
      (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) ^ 2) *
      (∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun p => (N p.1 p.2 : ℝ)) (fun p => G p.1 p.2)
    simpa only [Fintype.sum_prod_type] using hcs
  -- Step 6: ∑ t s, (G t s)^2 ≤ q^5
  have hG4 : ∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2 ≤ (q : ℝ) ^ 5 := by
    calc ∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2
        ≤ ∑ _t : ZMod q, (q : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hgt : ∀ z, |g z * g (z + t)| ≤ 1 := fun z => by
            rw [abs_mul]
            calc |g z| * |g (z + t)| ≤ 1 * 1 := mul_le_mul (hg z) (hg (z + t)) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hGmax : ∀ s, G t s ≤ (q : ℝ) ^ 2 := fun s => fourier_sq_le_sq_card q (fun z => g z * g (z + t)) hgt s
          have hGsum : ∑ s : ZMod q, G t s ≤ (q : ℝ) ^ 2 := by
            dsimp only [G]
            rw [parseval_zmod]
            have h1 : ∑ z : ZMod q, (g z * g (z + t)) ^ 2 ≤ (q : ℝ) := by
              calc ∑ z : ZMod q, (g z * g (z + t)) ^ 2
                  ≤ ∑ _z : ZMod q, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun z _ => ?_
                    have h : |g z * g (z + t)| ^ 2 ≤ (1 : ℝ) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) (hgt z) 2
                    simpa [sq_abs] using h
                _ = (q : ℝ) := by simp [ZMod.card]
            nlinarith
          calc ∑ s : ZMod q, (G t s) ^ 2
              ≤ ∑ s : ZMod q, (q : ℝ) ^ 2 * G t s := by
                refine Finset.sum_le_sum fun s _ => ?_
                have hnn : 0 ≤ G t s := sq_nonneg _
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hGmax s) hnn
            _ = (q : ℝ) ^ 2 * ∑ s : ZMod q, G t s := by rw [← Finset.mul_sum]
            _ ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hGsum (sq_nonneg _)
            _ = (q : ℝ) ^ 4 := by ring
      _ = (q : ℝ) ^ 5 := by simp [ZMod.card]; ring
  -- Step 7: ∑ t s, (N t s)^2 = E(ξ)
  let E : ℕ := ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card
  have hN2_eq : ∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) ^ 2 = (E : ℝ) := by
    suffices hNat : ∑ t : ZMod q, ∑ s : ZMod q, (N t s) ^ 2 = E by
      exact_mod_cast hNat
    -- Bijection between {(t, h₁, h₂) : ξ h₁ - ξ (h₁ + t) = ξ h₂ - ξ (h₂ + t)} and E
    let Tset : Finset (ZMod q × ZMod q × ZMod q) :=
      Finset.univ.filter (fun p => ξ p.2.1 - ξ (p.2.1 + p.1) = ξ p.2.2 - ξ (p.2.2 + p.1))
    have hLHS : ∑ t : ZMod q, ∑ s : ZMod q, (N t s) ^ 2 = Tset.card := by
      have h1 : ∀ t : ZMod q, ∑ s : ZMod q, (N t s) ^ 2 =
          ((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = ξ p.2 - ξ (p.2 + t))).card := by
        intro t
        have hfib : ((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = ξ p.2 - ξ (p.2 + t))).card =
          ∑ s : ZMod q, (((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = ξ p.2 - ξ (p.2 + t))).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = s)).card := by
          exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun s _ => ?_
        let Fts := (Finset.univ : Finset (ZMod q)).filter (fun h => ξ h - ξ (h + t) = s)
        have hprod : (((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = ξ p.2 - ξ (p.2 + t))).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = s)) = Fts ×ˢ Fts := by
          ext ⟨h₁, h₂⟩
          simp only [Fts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
          constructor
          · rintro ⟨heq, hs⟩
            exact ⟨hs, heq.symm.trans hs⟩
          · rintro ⟨h1s, h2s⟩
            exact ⟨h1s.trans h2s.symm, h1s⟩
        rw [hprod, Finset.card_product, sq]
      simp_rw [h1]
      have hfib2 : Tset.card = ∑ t : ZMod q, (Tset.filter (fun p => p.1 = t)).card := by
        exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      rw [hfib2]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.card_bij (fun p _ => (t, p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp, trivial⟩
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2.1 heq.2.2
      · intro p hp
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨t', h₁, h₂⟩
        dsimp only at hp
        obtain ⟨hp1, rfl⟩ := hp
        refine ⟨(h₁, h₂), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp1
    rw [hLHS]
    -- Bijection Tset ≃ E via (t, h₁, h₂) ↦ (h₁, h₂ + t, h₂, h₁ + t)
    refine Finset.card_bij (fun p _ => (p.2.1, p.2.2 + p.1, p.2.2, p.2.1 + p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨by ring, ?_⟩
      linear_combination hp
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases p₁ with ⟨t₁, a₁, c₁⟩
      rcases p₂ with ⟨t₂, a₂, c₂⟩
      dsimp only at heq
      obtain ⟨rfl, _, rfl, ht⟩ := heq
      have ht' : t₁ = t₂ := add_left_cancel ht
      subst ht'
      rfl
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases r with ⟨a, b, c, d⟩
      dsimp only at hr
      refine ⟨(d - a, a, c), ?_, ?_⟩
      · simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcb : c + (d - a) = b := by linear_combination -hr.1
        have had : a + (d - a) = d := by ring
        rw [had, hcb]
        linear_combination hr.2
      · exact Prod.ext rfl (Prod.ext (by linear_combination -hr.1) (Prod.ext rfl (by ring)))
  -- Step 8: Combine!
  have hS4 : S ^ 4 ≤ (q : ℝ) ^ 9 * (E : ℝ) := by
    have h1 : S ^ 2 ≤ (q : ℝ) ^ 2 * ∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s := by
      rw [← hgroup, ← hA2]
      exact hCS1
    have h1sq : S ^ 4 ≤ (q : ℝ) ^ 4 * (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 := by
      have h := pow_le_pow_left₀ (sq_nonneg S) h1 2
      have hpow4 : (S ^ 2) ^ 2 = S ^ 4 := by ring
      have hrhs : ((q : ℝ) ^ 2 * ∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 =
          (q : ℝ) ^ 4 * (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 := by ring
      rw [hpow4, hrhs] at h
      exact h
    calc S ^ 4
        ≤ (q : ℝ) ^ 4 * (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 := h1sq
      _ ≤ (q : ℝ) ^ 4 * ((∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) ^ 2) *
          (∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS2 (by positivity)
      _ = (q : ℝ) ^ 4 * ((E : ℝ) * (∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2)) := by
          rw [hN2_eq]
      _ ≤ (q : ℝ) ^ 4 * ((E : ℝ) * (q : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG4 (Nat.cast_nonneg E)) (by positivity)
      _ = (q : ℝ) ^ 9 * (E : ℝ) := by ring
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hlow : ((q : ℝ) ^ 3 * η) ^ 4 ≤ S ^ 4 :=
    pow_le_pow_left₀ (by positivity) hS 4
  have hmul : (q : ℝ) ^ 9 * ((q : ℝ) ^ 3 * η ^ 4) ≤ (q : ℝ) ^ 9 * (E : ℝ) := by
    calc (q : ℝ) ^ 9 * ((q : ℝ) ^ 3 * η ^ 4) = ((q : ℝ) ^ 3 * η) ^ 4 := by ring
      _ ≤ S ^ 4 := hlow
      _ ≤ (q : ℝ) ^ 9 * (E : ℝ) := hS4
  exact le_of_mul_le_mul_left hmul (pow_pos hqpos 9)

end GowersEngine
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3_H3_R2.H3 := by
  intro q _ f ξ hf
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S : ℝ := ∑ h : ZMod q, ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) * GowersEngine.eChar q (x * ξ h)‖ ^ 2
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let η : ℝ := S / (q : ℝ) ^ 3
  have hη : 0 ≤ η := div_nonneg hSnn (pow_nonneg hqpos.le 3)
  have hbound : (q : ℝ) ^ 3 * η ≤ S := by dsimp only [η]; field_simp [hqpos.ne']; exact le_rfl
  have hE := GowersEngine.u3_additive_energy q f ξ hf hη hbound
  have hcalc : S ^ 4 = (q : ℝ) ^ 9 * ((q : ℝ) ^ 3 * η ^ 4) := by dsimp only [η]; field_simp [hqpos.ne']
  change S ^ 4 ≤ _
  rw [hcalc]
  exact mul_le_mul_of_nonneg_left hE (pow_nonneg hqpos.le 9)
