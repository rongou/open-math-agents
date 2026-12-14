import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2
import Mathlib
open Finset Nat Real Complex

/-!
# Step H1: Parseval for a set against a progression, modulo `P`

For `T ⊆ [1, N]`, `2 N < P` and `M q ≤ N`, the sum over `t < P` of
`|∑_{x ∈ T} e(t x / P)|^2 |∑_{j < M} e(t j q / P)|^2` equals `P` times the sum over `u < P` of the squared number
of `j < M` with `u + j q - N ∈ T`.

Proof. Write `ζ = exp (2 π i / P)`. For each `t` the product of the first sum, the conjugate of the second and
`ζ^(t N)` (of norm one) is `∑_{x, j} ζ^(t (x + N - j q))`, and `x + N - j q` lies in `[1, 2 N] ⊆ [0, P)`, so this is
`∑_{u < P} g u ζ^(t u)` with `g u` the number of pairs with `x + N - j q = u`, which is the count in the statement
(`hcard`). Parseval (`parseval`, from the orthogonality `orth` of the powers of `ζ`) finishes.

This proof was written by this fleet (lane e142-fresh-c) from the statement.
-/

namespace E142Pars

open Filter Real
open scoped BigOperators ComplexConjugate

/-- The root of unity `exp (2 π i / P)`. -/
noncomputable def zeta (P : ℕ) : ℂ := exp (2 * π * Complex.I / P)

lemma zeta_pow (P : ℕ) (hP : P ≠ 0) : zeta P ^ P = 1 := (isPrimitiveRoot_exp P hP).pow_eq_one

lemma zeta_norm (P : ℕ) (hP : P ≠ 0) : ‖zeta P‖ = 1 := norm_eq_one_of_pow_eq_one (zeta_pow P hP) hP

lemma exp_eq (P n : ℕ) (r : ℝ) (h : r = 2 * π * n / P) :
    Complex.exp ((r : ℂ) * Complex.I) = zeta P ^ n := by
  rw [zeta, ← Complex.exp_nat_mul, h]
  congr 1
  push_cast
  ring

lemma conj_zeta_pow (P : ℕ) (hP : P ≠ 0) (m : ℕ) : conj (zeta P ^ m) = zeta P ^ ((P - 1) * m) := by
  have h1 : zeta P ^ (P - 1) * zeta P = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hP), zeta_pow P hP]
  have h2 : conj (zeta P) = zeta P ^ (P - 1) := by
    rw [← inv_eq_conj (zeta_norm P hP)]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  rw [map_pow, h2, ← pow_mul]

lemma orth (P : ℕ) (hP : P ≠ 0) (u u' : ℕ) (hu : u < P) (hu' : u' < P) :
    ∑ t ∈ range P, zeta P ^ (t * u) * conj (zeta P ^ (t * u'))
      = if u = u' then (P : ℂ) else 0 := by
  have hterm : ∀ t, zeta P ^ (t * u) * conj (zeta P ^ (t * u'))
      = (zeta P ^ (u + (P - 1) * u')) ^ t := by
    intro t
    rw [conj_zeta_pow P hP, ← pow_add, ← pow_mul]
    congr 1
    ring
  simp only [hterm]
  have hPu : ∀ v : ℕ, (P - 1) * v + v = P * v := by
    intro v
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hP)]
  by_cases h : u = u'
  · subst h
    have h1 : zeta P ^ (u + (P - 1) * u) = 1 := by
      rw [add_comm, hPu u, pow_mul, zeta_pow P hP, one_pow]
    simp [h1]
  · rw [if_neg h]
    have hw : zeta P ^ (u + (P - 1) * u') ≠ 1 := by
      intro h1
      have hdvd : P ∣ u + (P - 1) * u' := ((isPrimitiveRoot_exp P hP).pow_eq_one_iff_dvd _).mp h1
      have h2 : (u + (P - 1) * u' + u') % P = u' % P := by
        rw [add_mod, mod_eq_zero_of_dvd hdvd, zero_add, mod_mod]
      have h3 : u + (P - 1) * u' + u' = u + P * u' := by rw [add_assoc, hPu u']
      rw [h3, add_mul_mod_self_left, mod_eq_of_lt hu, mod_eq_of_lt hu'] at h2
      exact h h2
    rw [geom_sum_eq hw P, ← pow_mul, mul_comm, pow_mul, zeta_pow P hP, one_pow, sub_self, zero_div]

lemma parseval (P : ℕ) (hP : P ≠ 0) (g : ℕ → ℝ) :
    ∑ t ∈ range P, ‖∑ u ∈ range P, (g u : ℂ) * zeta P ^ (t * u)‖ ^ 2
      = (P : ℝ) * ∑ u ∈ range P, g u ^ 2 := by
  have hC : ((∑ t ∈ range P, ‖∑ u ∈ range P, (g u : ℂ) * zeta P ^ (t * u)‖ ^ 2 : ℝ) : ℂ)
      = (((P : ℝ) * ∑ u ∈ range P, g u ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h1 : ∀ t, ((‖∑ u ∈ range P, (g u : ℂ) * zeta P ^ (t * u)‖ : ℂ)) ^ 2
        = ∑ u ∈ range P, ∑ u' ∈ range P,
            ((g u : ℂ) * (g u' : ℂ)) * (zeta P ^ (t * u) * conj (zeta P ^ (t * u'))) := by
      intro t
      rw [← mul_conj', map_sum, sum_mul_sum]
      refine sum_congr rfl (fun u _ => sum_congr rfl (fun u' _ => ?_))
      rw [map_mul, conj_ofReal]
      ring
    simp only [h1]
    rw [sum_comm]
    have h2 : ∀ u ∈ range P, ∑ t ∈ range P, ∑ u' ∈ range P,
        ((g u : ℂ) * (g u' : ℂ)) * (zeta P ^ (t * u) * conj (zeta P ^ (t * u')))
          = (P : ℂ) * (g u : ℂ) ^ 2 := by
      intro u hu
      rw [sum_comm]
      simp only [← mul_sum]
      have h3 : ∀ u' ∈ range P, (g u : ℂ) * (g u' : ℂ)
          * ∑ t ∈ range P, zeta P ^ (t * u) * conj (zeta P ^ (t * u'))
            = if u = u' then (P : ℂ) * (g u : ℂ) ^ 2 else 0 := by
        intro u' hu'
        rw [orth P hP u u' (mem_range.mp hu) (mem_range.mp hu')]
        split_ifs with h
        · subst h; ring
        · ring
      rw [sum_congr rfl h3, sum_ite_eq, if_pos hu]
    rw [sum_congr rfl h2, ← mul_sum]
  exact_mod_cast hC

theorem pars : ∀ (N P q M : ℕ) (T : Finset ℕ), T ⊆ Finset.Icc 1 N → 2 * N < P → M * q ≤ N →
    ∑ t ∈ range P,
      ‖∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 *
      ‖∑ j ∈ range M,
        Complex.exp ((2 * Real.pi * (t : ℝ) * (j : ℝ) * (q : ℝ) / (P : ℝ) : ℝ) * Complex.I)‖ ^ 2 =
    (P : ℝ) * ∑ u ∈ range P,
      ((((range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ) ^ 2) := by
  intro N P q M T hT hP hMq
  have hP0 : P ≠ 0 := by omega
  rw [← parseval P hP0
    (fun u => (((range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ))]
  refine sum_congr rfl (fun t _ => ?_)
  have ha : ∑ x ∈ T, Complex.exp ((2 * Real.pi * (t : ℝ) * (x : ℝ) / (P : ℝ) : ℝ) * Complex.I)
      = ∑ x ∈ T, zeta P ^ (t * x) :=
    Finset.sum_congr rfl (fun x _ => exp_eq P (t * x) _ (by push_cast; ring))
  have hb : ∑ j ∈ range M,
      Complex.exp ((2 * Real.pi * (t : ℝ) * (j : ℝ) * (q : ℝ) / (P : ℝ) : ℝ) * Complex.I)
      = ∑ j ∈ range M, zeta P ^ (t * (j * q)) :=
    Finset.sum_congr rfl (fun j _ => exp_eq P (t * (j * q)) _ (by push_cast; ring))
  rw [ha, hb]
  have hpair : ∀ x ∈ T, ∀ j ∈ range M,
      zeta P ^ (t * x) * conj (zeta P ^ (t * (j * q))) * zeta P ^ (t * N)
        = zeta P ^ (t * (x + N - j * q)) := by
    intro x hx j hj
    have hjq : j * q ≤ N := le_trans (mul_le_mul_right q (mem_range.mp hj).le) hMq
    have hn : ‖zeta P ^ (t * (j * q))‖ = 1 := by rw [norm_pow, zeta_norm P hP0, one_pow]
    have hne : zeta P ^ (t * (j * q)) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hsum : x + N - j * q + j * q = x + N := Nat.sub_add_cancel (by omega)
    rw [← inv_eq_conj hn, mul_assoc, mul_comm _ (zeta P ^ (t * N)), ← mul_assoc, ← pow_add,
      mul_inv_eq_iff_eq_mul₀ hne, ← pow_add, ← mul_add, ← mul_add, hsum]
  have hmaps : ∀ p ∈ T ×ˢ range M, p.1 + N - p.2 * q ∈ range P := by
    intro p hp
    have hx := mem_Icc.mp (hT (mem_product.mp hp).1)
    rw [mem_range]
    omega
  have hkey : (∑ x ∈ T, zeta P ^ (t * x)) * conj (∑ j ∈ range M, zeta P ^ (t * (j * q)))
        * zeta P ^ (t * N)
      = ∑ u ∈ range P,
          ((((range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card : ℝ) : ℂ)
            * zeta P ^ (t * u) := by
    calc (∑ x ∈ T, zeta P ^ (t * x)) * conj (∑ j ∈ range M, zeta P ^ (t * (j * q)))
          * zeta P ^ (t * N)
        = ∑ x ∈ T, ∑ j ∈ range M, zeta P ^ (t * (x + N - j * q)) := by
          rw [map_sum, sum_mul_sum, sum_mul]
          refine sum_congr rfl (fun x hx => ?_)
          rw [sum_mul]
          exact sum_congr rfl (fun j hj => hpair x hx j hj)
      _ = ∑ p ∈ T ×ˢ range M, zeta P ^ (t * (p.1 + N - p.2 * q)) :=
          (sum_product' _ _ _).symm
      _ = ∑ u ∈ range P, ∑ p ∈ (T ×ˢ range M).filter (fun p => p.1 + N - p.2 * q = u),
            zeta P ^ (t * (p.1 + N - p.2 * q)) :=
          (sum_fiberwise_of_maps_to hmaps _).symm
      _ = _ := sum_congr rfl (fun u hu => ?_)
    have hcard : ((T ×ˢ range M).filter (fun p => p.1 + N - p.2 * q = u)).card
        = ((range M).filter (fun j ↦ N ≤ u + j * q ∧ u + j * q - N ∈ T)).card := by
      apply card_nbij' (fun p => p.2) (fun j => (u + j * q - N, j))
      · intro p hp
        simp only [mem_coe, mem_filter, mem_product, mem_range] at hp ⊢
        obtain ⟨⟨hx, hj⟩, hpu⟩ := hp
        have hjq : p.2 * q ≤ N := le_trans (mul_le_mul_right q hj.le) hMq
        have hx1 := mem_Icc.mp (hT hx)
        have h5 : u + p.2 * q - N = p.1 := by omega
        exact ⟨hj, by omega, by rw [h5]; exact hx⟩
      · intro j hj
        simp only [mem_coe, mem_filter, mem_product, mem_range] at hj ⊢
        obtain ⟨hj, hN, hx⟩ := hj
        exact ⟨⟨hx, hj⟩, by omega⟩
      · intro p hp
        simp only [mem_coe, mem_filter, mem_product, mem_range] at hp
        obtain ⟨⟨hx, hj⟩, hpu⟩ := hp
        have hjq : p.2 * q ≤ N := le_trans (mul_le_mul_right q hj.le) hMq
        have hx1 := mem_Icc.mp (hT hx)
        exact Prod.ext (by simp only; omega) rfl
      · intro j _
        rfl
    rw [sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2] :
      ∀ p ∈ (T ×ˢ range M).filter (fun p => p.1 + N - p.2 * q = u),
        zeta P ^ (t * (p.1 + N - p.2 * q)) = zeta P ^ (t * u)), sum_const, nsmul_eq_mul, hcard,
      ofReal_natCast]
  rw [← hkey, norm_mul, norm_mul, norm_conj, norm_pow, zeta_norm P hP0, one_pow, mul_one, mul_pow]

end E142Pars

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2.H1 :=
  E142Pars.pars
