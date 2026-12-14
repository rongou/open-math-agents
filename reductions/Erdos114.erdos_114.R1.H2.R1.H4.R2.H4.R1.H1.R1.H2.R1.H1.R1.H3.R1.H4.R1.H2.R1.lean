import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2
(exterior inverse expansion, Parseval energy bound eq:exterior-parseval, and fibre-average
identity eq:curvature-fibre-average for G = P 1 on rho > 1).

Split the step into two independent leaves:

- H1 (exterior inverse expansion and fibre-average identity eq:curvature-fibre-average for G = P 1):
  there exists a sequence h_j (j >= 2) with sum_{j >= 2} |h_j| r^(-j) < infty for every r > 1
  satisfying eq:curvature-fibre-average for all rho > 1 and real theta.
- H2 (universal unit-circle inverse-speed length bound eq:universal-length-bound):
  for every monic polynomial Q of degree n >= 16, the unit-circle inverse-speed integral
  integral_0^(2 pi) S Q (e^(i theta)) d theta is at most 2 n + 2 pi.

The main theorem rescales G = P 1 to G_r(z) = r^(-n) G(r z) for r > 1, proves the rescaling
identity S G_r (e^(i theta)) = r^(n - 1) S G (r^n e^(i theta)), combines the n-term fibre average
over (0, 2 pi) into a single circle integral of |g_r(t)|^2, applies Parseval on (0, 2 pi) via
trigonometric orthogonality and dominated convergence, invokes H2 on G_r to bound every partial sum
sum_{j < N} |h_(j + 2)|^2 r^(-2 (j + 2)) <= n / pi, and lets r -> 1+ to conclude summability and
sum_{j >= 2} |h_j|^2 <= n / pi.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

open Polynomial MeasureTheory Set Filter Topology Finset

/- Section 1: Polynomial rescaling and inverse-speed identity -/

private noncomputable def Sfun (Q : ℂ[X]) (w : ℂ) : ℝ :=
  ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum

private noncomputable def rescalePoly (n : ℕ) (r : ℝ) (G : ℂ[X]) : ℂ[X] :=
  C (((r : ℂ) ^ n)⁻¹) * G.comp (C (r : ℂ) * X)

private lemma natDegree_C_mul_X_eq_one {c : ℂ} (hc : c ≠ 0) :
    (C c * X).natDegree = 1 := by
  rw [natDegree_C_mul hc, natDegree_X]

private lemma leadingCoeff_C_mul_X (c : ℂ) :
    (C c * X).leadingCoeff = c := by
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]

private lemma rescalePoly_natDegree {n : ℕ} {r : ℝ} {G : ℂ[X]}
    (hr : 0 < r) (hGd : G.natDegree = n) :
    (rescalePoly n r G).natDegree = n := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrn : ((r : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hrc)
  unfold rescalePoly
  rw [natDegree_C_mul hrn, natDegree_comp, natDegree_C_mul_X_eq_one hrc, hGd, mul_one]

private lemma rescalePoly_monic {n : ℕ} {r : ℝ} {G : ℂ[X]}
    (hr : 0 < r) (hGm : G.Monic) (hGd : G.natDegree = n) :
    (rescalePoly n r G).Monic := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrn : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n hrc
  unfold rescalePoly
  rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [natDegree_C_mul_X_eq_one hrc]; exact Nat.one_ne_zero),
    hGm.leadingCoeff, leadingCoeff_C_mul_X (r : ℂ), hGd, one_mul, inv_mul_cancel₀ hrn]

private lemma roots_comp_C_mul_X (Q : ℂ[X]) (hQ : Q ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    (Q.comp (C c * X)).roots = Q.roots.map (fun a => c⁻¹ * a) := by
  have hQ_eq : Q = C Q.leadingCoeff * (Q.roots.map (fun a => X - C a)).prod :=
    (IsAlgClosed.splits Q).eq_prod_roots
  have hterm : ∀ a : ℂ, (X - C a).comp (C c * X) = C c * (X - C (c⁻¹ * a)) := by
    intro a
    rw [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_inv_cancel_left₀ hc]
  have hmap_prod :
      ((Q.roots.map (fun a => X - C a)).prod).comp (C c * X) =
        C (c ^ Q.roots.card) *
          ((Q.roots.map (fun a => c⁻¹ * a)).map (fun b => X - C b)).prod := by
    rw [Polynomial.multiset_prod_comp, Multiset.map_map]
    have h1 :
        (Multiset.map ((fun p => p.comp (C c * X)) ∘ fun a => X - C a) Q.roots) =
          (Q.roots.map (fun a => C c * (X - C (c⁻¹ * a)))) :=
      Multiset.map_congr rfl fun a _ => hterm a
    rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← C_pow,
      Multiset.map_map]
    rfl
  have hcomp_eq :
      Q.comp (C c * X) =
        C (Q.leadingCoeff * c ^ Q.roots.card) *
          ((Q.roots.map (fun a => c⁻¹ * a)).map (fun b => X - C b)).prod := by
    conv_lhs => rw [hQ_eq]
    rw [mul_comp, C_comp, hmap_prod, ← mul_assoc, ← C_mul]
  have hlead_ne : Q.leadingCoeff * c ^ Q.roots.card ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hQ) (pow_ne_zero _ hc)
  rw [hcomp_eq, Polynomial.roots_C_mul _ hlead_ne, Polynomial.roots_multiset_prod_X_sub_C]

private lemma Sfun_rescalePoly {n : ℕ} {r : ℝ} {G : ℂ[X]}
    (hn : 1 ≤ n) (hr : 0 < r) (hGm : G.Monic) (hGd : G.natDegree = n) (w : ℂ) :
    Sfun (rescalePoly n r G) w = r ^ (n - 1) * Sfun G ((r : ℂ) ^ n * w) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrn : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n hrc
  have hrn_inv : ((r : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero hrn
  let Q : ℂ[X] := G - C ((r : ℂ) ^ n * w)
  have hQ_ne : Q ≠ 0 := by
    have hdeg : Q.natDegree = n := by
      have hlt : (C ((r : ℂ) ^ n * w)).natDegree < G.natDegree := by
        rw [natDegree_C, hGd]; omega
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hGd]
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hsub_eq : rescalePoly n r G - C w = C (((r : ℂ) ^ n)⁻¹) * Q.comp (C (r : ℂ) * X) := by
    unfold rescalePoly Q
    rw [sub_comp, C_comp, mul_sub, ← C_mul, inv_mul_cancel_left₀ hrn]
  have hroots :
      (rescalePoly n r G - C w).roots = Q.roots.map (fun a => (r : ℂ)⁻¹ * a) := by
    rw [hsub_eq, Polynomial.roots_C_mul _ hrn_inv, roots_comp_C_mul_X Q hQ_ne hrc]
  have hderiv :
      (rescalePoly n r G).derivative =
        C (((r : ℂ) ^ n)⁻¹) * (G.derivative.comp (C (r : ℂ) * X) * C (r : ℂ)) := by
    unfold rescalePoly
    rw [derivative_C_mul, derivative_comp, derivative_C_mul, derivative_X, mul_one]
    ring
  have heval_deriv : ∀ a : ℂ,
      (‖(rescalePoly n r G).derivative.eval ((r : ℂ)⁻¹ * a)‖)⁻¹ =
        r ^ (n - 1) * (‖G.derivative.eval a‖)⁻¹ := by
    intro a
    rw [hderiv, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_mul, eval_C, eval_X,
      mul_inv_cancel_left₀ hrc]
    rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hpow :
        (r ^ n)⁻¹ * (‖G.derivative.eval a‖ * r) = (r ^ (n - 1))⁻¹ * ‖G.derivative.eval a‖ := by
      have hsplit : r ^ n = r ^ (n - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hsplit, mul_inv]
      have hr0 : r ≠ 0 := hr.ne'
      field_simp [hr0]
    rw [hpow, mul_inv, inv_inv]
  unfold Sfun
  rw [hroots, Multiset.map_map]
  have hmap_eq :
      Q.roots.map ((fun z => (‖(rescalePoly n r G).derivative.eval z‖)⁻¹) ∘
          fun a => (r : ℂ)⁻¹ * a) =
        Q.roots.map (fun a => r ^ (n - 1) * (‖G.derivative.eval a‖)⁻¹) :=
    Multiset.map_congr rfl fun a _ => heval_deriv a
  rw [hmap_eq, ← Multiset.sum_map_mul_left]

/- Section 2: Fibre-average combination and Parseval on (0, 2 pi) -/

private lemma integral_fibre_average (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (1 / (n : ℝ)) * ∑ ν : Fin n, f ((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ)) =
    ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi,
    intervalIntegral.integral_const_mul]
  have hint_sum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ ν : Fin n, f ((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ)) =
      ∑ ν : Fin n, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ)) := by
    apply intervalIntegral.integral_finsetSum
    intro ν _
    exact (hf.comp ((continuous_id.add continuous_const).div_const _)).intervalIntegrable _ _
  rw [hint_sum, Finset.mul_sum]
  let a : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hpiece : ∀ ν : Fin n,
      (1 / (n : ℝ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ)) =
      ∫ t in a (ν : ℕ)..a ((ν : ℕ) + 1), f t := by
    intro ν
    have hrewrite :
        (fun θ : ℝ => f ((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ))) =
        (fun θ : ℝ => f ((n : ℝ)⁻¹ * θ + a (ν : ℕ))) := by
      ext θ
      congr 1
      dsimp only [a]
      ring
    rw [hrewrite, one_div]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := f) (c := (n : ℝ)⁻¹) (inv_ne_zero hn_ne) (a (ν : ℕ))
    have hmul : (n : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((n : ℝ)⁻¹ * θ + a (ν : ℕ)) =
        ∫ t in ((n : ℝ)⁻¹ * 0 + a (ν : ℕ))..((n : ℝ)⁻¹ * (2 * Real.pi) + a (ν : ℕ)), f t := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, inv_inv, inv_mul_cancel₀ hn_ne, one_mul]
    have hlo : (n : ℝ)⁻¹ * 0 + a (ν : ℕ) = a (ν : ℕ) := by ring
    have hhi : (n : ℝ)⁻¹ * (2 * Real.pi) + a (ν : ℕ) = a ((ν : ℕ) + 1) := by
      dsimp only [a]
      push_cast
      ring
    rw [hmul, hlo, hhi]
  simp_rw [hpiece]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in a k..a (k + 1), f t)]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf.intervalIntegrable _ _)]
  have ha0 : a 0 = 0 := by dsimp only [a]; simp
  have han : a n = 2 * Real.pi := by dsimp only [a]; field_simp [hn_ne]
  rw [ha0, han]

private lemma integral_exp_int_mul {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) = 0 := by
  have hkC : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) t := by
      simpa [mul_one] using h1.const_mul (Complex.I * (k : ℂ))
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * (Complex.I * (k : ℂ))) t := h2.cexp
    have h4 : HasDerivAt F
        ((Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * (Complex.I * (k : ℂ))) /
          (Complex.I * (k : ℂ))) t := h3.div_const (Complex.I * (k : ℂ))
    rwa [mul_div_cancel_right₀ _ hkC] at h4
  have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]
  have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have heq : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  rw [h2pi]
  simp

private lemma finite_parseval (N : ℕ) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖(1 : ℂ) + ∑ j ∈ Finset.range N,
        c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))‖ ^ 2 =
    2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c j‖ ^ 2) := by
  let a : ℕ → ℂ := fun m => if m = 0 then 1 else if m = 1 then 0 else c (m - 2)
  have ha0 : a 0 = 1 := rfl
  have ha1 : a 1 = 0 := rfl
  have ha2 : ∀ j : ℕ, a (j + 1 + 1) = c j := fun j => by
    dsimp only [a]
    have h0 : j + 1 + 1 ≠ 0 := by omega
    have h1 : j + 1 + 1 ≠ 1 := by omega
    rw [if_neg h0, if_neg h1]
    rfl
  let g : ℝ → ℂ := fun t =>
    (1 : ℂ) + ∑ j ∈ Finset.range N,
      c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))
  have hg_eq : ∀ t : ℝ,
      g t = ∑ m ∈ Finset.range (N + 2), a m * Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) := by
    intro t
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp_rw [ha0, ha1, ha2]
    dsimp only [g]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    push_cast
    ring
  have hnorm_sq : ∀ t : ℝ,
      ((‖g t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range (N + 2), ∑ k ∈ Finset.range (N + 2),
          a m * starRingEnd ℂ (a k) *
            Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    intro t
    have hmul : ((‖g t‖ ^ 2 : ℝ) : ℂ) = g t * starRingEnd ℂ (g t) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [hmul, hg_eq t, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-Complex.I * (k : ℂ) * (t : ℂ)) =
        Complex.I * (k : ℂ) * (t : ℂ) := by
      simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj]
    have hexp :
        Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      a m * Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (a k) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        = a m * starRingEnd ℂ (a k) *
            (Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) := by ring
      _ = a m * starRingEnd ℂ (a k) *
            Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by rw [hexp]
  have hcast :
      ((∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c j‖ ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hnorm_sq]
    have hcont_term : ∀ m k : ℕ, Continuous (fun t : ℝ =>
        a m * starRingEnd ℂ (a k) *
          Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
      intro m k
      exact continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ m ∈ Finset.range (N + 2),
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ∑ k ∈ Finset.range (N + 2),
              a m * starRingEnd ℂ (a k) *
                Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
          ((2 * Real.pi : ℝ) : ℂ) * ((‖a m‖ ^ 2 : ℝ) : ℂ) := by
        intro m hm
        rw [intervalIntegral.integral_finsetSum (fun k _ => (hcont_term m k).intervalIntegrable _ _)]
        rw [Finset.sum_eq_single m]
        · simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
            intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.mul_conj',
            Complex.ofReal_pow]
        · intro k _ hkm
          have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
          rw [intervalIntegral.integral_const_mul, integral_exp_int_mul hne, mul_zero]
        · intro hm'; exact absurd hm hm'
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have hsum_a :
          ∑ m ∈ Finset.range (N + 2), ((‖a m‖ ^ 2 : ℝ) : ℂ) =
            (1 : ℂ) + ∑ j ∈ Finset.range N, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp_rw [ha0, ha1, ha2]
        simp only [norm_one, one_pow, Complex.ofReal_one, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero, add_zero]
        rw [add_comm]
      rw [hsum_a]
      push_cast
      ring
    · intro m _
      exact (continuous_finsetSum _ fun k _ => hcont_term m k).intervalIntegrable _ _
  exact Complex.ofReal_injective hcast

private lemma parseval_partial_sum_le {c : ℕ → ℂ} (hc : Summable (fun j : ℕ => ‖c j‖)) :
    let g : ℝ → ℂ := fun t =>
      (1 : ℂ) + ∑' j : ℕ, c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))
    Continuous g ∧
    ∀ N : ℕ,
      2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c j‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2 := by
  intro g
  have hterm_norm : ∀ (j : ℕ) (t : ℝ),
      ‖c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))‖ = ‖c j‖ := by
    intro j t
    rw [norm_mul]
    have hexp_norm : ‖Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
      have heq : -Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ) =
          ((-(((j + 2 : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]
  have hg_cont : Continuous g := by
    apply continuous_const.add
    apply continuous_tsum (u := fun j => ‖c j‖)
    · intro j
      exact continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
    · exact hc
    · intro j t
      exact (hterm_norm j t).le
  refine ⟨hg_cont, fun N => ?_⟩
  let gN : ℕ → ℝ → ℂ := fun M t =>
    (1 : ℂ) + ∑ j ∈ Finset.range M,
      c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))
  have hB : ∀ M t, ‖‖gN M t‖ ^ 2‖ ≤ (1 + ∑' j : ℕ, ‖c j‖) ^ 2 := by
    intro M t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hgN_le : ‖gN M t‖ ≤ 1 + ∑' j : ℕ, ‖c j‖ := by
      calc
        ‖gN M t‖ ≤ ‖(1 : ℂ)‖ +
            ‖∑ j ∈ Finset.range M,
              c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))‖ :=
          norm_add_le _ _
        _ ≤ 1 + ∑ j ∈ Finset.range M,
              ‖c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))‖ := by
          rw [norm_one]
          exact add_le_add le_rfl (norm_sum_le _ _)
        _ = 1 + ∑ j ∈ Finset.range M, ‖c j‖ := by simp_rw [hterm_norm]
        _ ≤ 1 + ∑' j : ℕ, ‖c j‖ :=
          add_le_add le_rfl (hc.sum_le_tsum (Finset.range M) (fun j _ => norm_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) hgN_le 2
  have hpi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have htend :
      Tendsto (fun M : ℕ => ∫ t in (0 : ℝ)..(2 * Real.pi), ‖gN M t‖ ^ 2)
        atTop (nhds (∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le hpi_nonneg]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
      MeasureTheory.isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    apply MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun _ => (1 + ∑' j : ℕ, ‖c j‖) ^ 2)
    · intro M
      have hcontM : Continuous (fun t => ‖gN M t‖ ^ 2) := by
        apply Continuous.pow
        apply Continuous.norm
        apply continuous_const.add
        apply continuous_finsetSum
        intro j _
        exact continuous_const.mul
          (Complex.continuous_exp.comp
            (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
      exact hcontM.aestronglyMeasurable
    · exact integrable_const _
    · intro M
      exact ae_of_all _ fun t => hB M t
    · exact ae_of_all _ fun t => by
        have hsum_t : Summable (fun j : ℕ =>
            c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))) :=
          Summable.of_norm (by simpa only [hterm_norm] using hc)
        have hlim : Tendsto (fun M => gN M t) atTop (nhds (g t)) :=
          tendsto_const_nhds.add hsum_t.hasSum.tendsto_sum_nat
        exact (hlim.norm).pow 2
  have htend_rhs :
      Tendsto (fun M : ℕ => 2 * Real.pi * (1 + ∑ j ∈ Finset.range M, ‖c j‖ ^ 2))
        atTop (nhds (∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2)) := by
    have heq : (fun M : ℕ => ∫ t in (0 : ℝ)..(2 * Real.pi), ‖gN M t‖ ^ 2) =
        (fun M : ℕ => 2 * Real.pi * (1 + ∑ j ∈ Finset.range M, ‖c j‖ ^ 2)) := by
      ext M
      exact finite_parseval M c
    rwa [heq] at htend
  have hmono : Monotone (fun M : ℕ => 2 * Real.pi * (1 + ∑ j ∈ Finset.range M, ‖c j‖ ^ 2)) := by
    intro M₁ M₂ hM
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) (fun _ _ _ => sq_nonneg _))
  exact hmono.ge_of_tendsto htend_rhs N

/- Section 3: Reduction hypotheses and main theorem -/

/-- Exterior inverse expansion and fibre-average identity (eq:curvature-fibre-average) for
G = P 1 on |w| > 1, with absolute convergence of the exterior series on every radius r > 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ h : ℕ → ℂ,
      (∀ r : ℝ, 1 < r → Summable (fun j : ℕ => ‖h (j + 2)‖ * r ^ (-(((j + 2 : ℕ) : ℝ))))) ∧
      ∀ ρ : ℝ, 1 < ρ → ∀ θ : ℝ,
        S (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2

/-- Universal unit-circle inverse-speed length bound (cor:universal-length-bound with
U_n <= 2 n + 2 pi for n >= 16): for every monic polynomial Q of degree n >= 16, the integral of
S Q (e^(i theta)) over (0, 2 pi) is at most 2 n + 2 pi. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ Q : ℂ[X],
    Q.Monic → Q.natDegree = n →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), S Q (Complex.exp (Complex.I * (θ : ℂ))) ≤
      2 * (n : ℝ) + 2 * Real.pi

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨h, hsumm_r, hfibre⟩ := h1 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have hP1 := hflow 1 ⟨zero_le_one, le_rfl⟩
  have hGm : (P 1).Monic := hP1.1
  have hGd : (P 1).natDegree = n := hP1.2.1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpartial_r : ∀ (N : ℕ) (r : ℝ), 1 < r →
      ∑ j ∈ Finset.range N, ‖h (j + 2)‖ ^ 2 * r ^ (-(2 * ((j + 2 : ℕ) : ℝ))) ≤
        (n : ℝ) / Real.pi := by
    intro N r hr
    have hr_pos : 0 < r := by linarith
    let Gr : ℂ[X] := rescalePoly n r (P 1)
    have hGr_m : Gr.Monic := rescalePoly_monic hr_pos hGm hGd
    have hGr_d : Gr.natDegree = n := rescalePoly_natDegree hr_pos hGd
    have hGr_bound := h2 n hn hn15 Gr hGr_m hGr_d
    let c : ℕ → ℂ := fun j => h (j + 2) * ((r ^ (-(((j + 2 : ℕ) : ℝ))) : ℝ) : ℂ)
    have hc_norm : ∀ j : ℕ, ‖c j‖ = ‖h (j + 2)‖ * r ^ (-(((j + 2 : ℕ) : ℝ))) := by
      intro j
      dsimp only [c]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
    have hc_summ : Summable (fun j : ℕ => ‖c j‖) := by
      simpa only [hc_norm] using hsumm_r r hr
    obtain ⟨hg_cont, hparseval⟩ := parseval_partial_sum_le hc_summ
    let g : ℝ → ℂ := fun t =>
      (1 : ℂ) + ∑' j : ℕ, c j * Complex.exp (-Complex.I * ((((j + 2 : ℕ) : ℝ) * t : ℝ) : ℂ))
    have hρ_gt : 1 < r ^ n := one_lt_pow₀ hr (by omega)
    have hSGr_eq : ∀ θ : ℝ,
        Sfun Gr (Complex.exp (Complex.I * (θ : ℂ))) =
          (1 / (n : ℝ)) *
            ∑ ν : Fin n, ‖g ((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ))‖ ^ 2 := by
      intro θ
      have hres := Sfun_rescalePoly hn1 hr_pos hGm hGd (Complex.exp (Complex.I * (θ : ℂ)))
      have hcast_pow : ((r : ℂ) ^ n) = ((r ^ n : ℝ) : ℂ) := by push_cast; rfl
      have hfib := hfibre (r ^ n) hρ_gt θ
      dsimp only [Sfun] at hres hfib ⊢
      rw [hres, hcast_pow, hfib]
      have hfac : r ^ (n - 1) * ((r ^ n) ^ (1 / (n : ℝ) - 1) / (n : ℝ)) = 1 / (n : ℝ) := by
        have h1 : (r ^ n) ^ (1 / (n : ℝ) - 1) = (r ^ (n - 1))⁻¹ := by
          rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le]
          have hexp : (n : ℝ) * (1 / (n : ℝ) - 1) = -(((n - 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_sub hn1, Nat.cast_one]
            field_simp [hn_pos.ne']
            ring
          rw [hexp, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
        rw [h1]
        have hne : r ^ (n - 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
        field_simp [hne]
      rw [← mul_assoc, hfac]
      congr 1
      apply Finset.sum_congr rfl
      intro ν _
      congr 2
      dsimp only [g]
      congr 1
      apply tsum_congr
      intro j
      dsimp only [c]
      have hpow_j : (r ^ n) ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) = r ^ (-(((j + 2 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le]
        congr 1
        field_simp [hn_pos.ne']
      rw [hpow_j]
      congr 2
      congr 1
      push_cast
      ring
    have hint_eq :
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          Sfun Gr (Complex.exp (Complex.I * (θ : ℂ))) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2 := by
      simp_rw [hSGr_eq]
      exact integral_fibre_average n hn1 (fun t => ‖g t‖ ^ 2) (hg_cont.norm.pow 2)
    have hle_2pi :
        2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c j‖ ^ 2) ≤ 2 * (n : ℝ) + 2 * Real.pi := by
      calc
        2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c j‖ ^ 2)
          ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2 := hparseval N
        _ = ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
              Sfun Gr (Complex.exp (Complex.I * (θ : ℂ))) := hint_eq.symm
        _ ≤ 2 * (n : ℝ) + 2 * Real.pi := hGr_bound
    have hsum_c :
        ∑ j ∈ Finset.range N, ‖c j‖ ^ 2 =
          ∑ j ∈ Finset.range N, ‖h (j + 2)‖ ^ 2 * r ^ (-(2 * ((j + 2 : ℕ) : ℝ))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hc_norm j, mul_pow, ← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr_pos.le]
      congr 2
      push_cast
      ring
    rw [hsum_c] at hle_2pi
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [le_div_iff₀ hpi_pos]
    nlinarith
  have hpartial : ∀ N : ℕ, ∑ j ∈ Finset.range N, ‖h (j + 2)‖ ^ 2 ≤ (n : ℝ) / Real.pi := by
    intro N
    have htend :
        Tendsto (fun r : ℝ =>
            ∑ j ∈ Finset.range N, ‖h (j + 2)‖ ^ 2 * r ^ (-(2 * ((j + 2 : ℕ) : ℝ))))
          (nhdsWithin 1 (Set.Ioi 1))
          (nhds (∑ j ∈ Finset.range N, ‖h (j + 2)‖ ^ 2)) := by
      have hlim :
          Tendsto (fun r : ℝ =>
              ∑ j ∈ Finset.range N, ‖h (j + 2)‖ ^ 2 * r ^ (-(2 * ((j + 2 : ℕ) : ℝ))))
            (nhdsWithin 1 (Set.Ioi 1))
            (nhds (∑ j ∈ Finset.range N,
              ‖h (j + 2)‖ ^ 2 * (1 : ℝ) ^ (-(2 * ((j + 2 : ℕ) : ℝ))))) := by
        apply tendsto_finsetSum
        intro j _
        apply Tendsto.const_mul
        exact (Real.continuousAt_rpow_const (1 : ℝ) (-(2 * ((j + 2 : ℕ) : ℝ)))
          (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Real.one_rpow, mul_one] using hlim
    have : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun r hr => hpartial_r N r hr)
  refine ⟨h, ?_, ?_, hfibre⟩
  · exact summable_of_sum_range_le (fun j => sq_nonneg _) hpartial
  · exact Real.tsum_le_of_sum_range_le (fun j => sq_nonneg _) hpartial

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
