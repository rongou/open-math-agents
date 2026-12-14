import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos820.erdos_820.variants.erdos_lower.lean (credits as in the file below)
-- Copied verbatim except: the embedded copy of reduction R1 is dropped (it is imported instead), a copy of
-- target_of_scaleMass without its first `apply` is added as h1_of_scaleMass, and the final theorem proves H1.
-- (proverF2v for @YevhenDiachenko0)

/-!
Erdős, Remarks on some problems in number theory, §II
(https://www.renyi.hu/~p_erdos/1974-27.pdf#page=4).
Prachar, Über die Anzahl der Teiler einer natürlichen Zahl welche die Form p−1 haben,
Satz 2 (https://doi.org/10.1007/BF01302992). See also Fan and Pollack, §2
(https://arxiv.org/html/2510.14167v1#S2).
Vaughan, Mean value theorems in prime number theory
(https://doi.org/10.1112/jlms/s2-10.2.153).

We average the totient-weighted count of primes congruent to one over divisors
of a squarefree primorial with at most one prime removed. A primitive conductor
f accounts for a fraction 2^(-ω(f)) of the divisor moduli. This absorbs the
logarithmic loss in Vaughan's mean value theorem for large conductors. A
smoothed Landau–Page estimate controls the remaining conductors. Prachar's
finite averaging then produces an n with many shifted-prime divisors, whose
product divides the product of the two bases attaining H(n).

The Landau–Page core is adapted from the Erdos687 fgkmt reduction proof by
carterleffen in lefttosolve2/open-math-agents. The single endpoint Vaughan and
Mellin smoothing lemmas are adapted from OpenAI, openai/math, commit
3344da59991ed94f9ba711217b29c1d760badfa6, via the Erdos5 Hildebrand–Maier
reduction proof in the same repository. The finite averaging, growth comparison
and product obstruction reuse the Erdos820 reductions and ivillar's H2 proof.
-/

section

namespace Erdos820Analysis

open scoped Classical

end Erdos820Analysis

-- Proof of Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @carterleffen
-- The Perron contour-integral and character-block infrastructure is adapted from
-- Jonas Whidden (kimihiro64/bombieri-vinogradov, commit
-- 7a1748306e026825ed6a5555516cc2f28989b2ac), PrimeNumberTheoremAnd
-- (commit 0f15a38c619298b5cd786d39a84dd4bb8997324c), Robin1984
-- (commit bfa72aec0c25c8ee29cefe4449d778ff30412bee), and openai/math
-- (commit 3344da59991ed94f9ba711217b29c1d760badfa6), all Apache-2.0.
-- The Borel-Caratheodory, Blaschke-factorization, Landau logarithmic-derivative, and
-- Euler-Maclaurin zeta regularization lemmas are adapted from nil-commits
-- Arithmetica4 (commit 023f6441c22a9ca0db1670e351e8ac44f00555ea, Apache-2.0), via
-- open-math-agents PR 5370 (commit 3476a8ef).

/- Landau–Page zero-free region and logarithmic derivative bounds.
The endpoint estimate below uses a smoothed Mellin inversion. -/

section

section

open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

end Rectangle

end

section

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Set

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set Topology

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set Topology

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

namespace Real

end Real

end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Set

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

end BombieriVinogradov.SiegelWalfisz

end
end

section

open Complex Filter LSeries Metric Set Topology
namespace BVHeight
noncomputable section
variable (t : ℝ)
lemma hre {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at hs
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma hnorm {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := norm_sub_norm_le s (2+I*t)
  have h' := norm_add_le (2:ℂ) (I*t)
  simp [Real.norm_eq_abs] at h'
  linarith

noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]

theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)

theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 4 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := hmv
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring

noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant t N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le t hxone hxy
          (le_of_lt (hre t hs))
          (hnorm t hs)
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by positivity)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring

noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s

theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant t N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact hshift.mul_left ((4+|t|) * (N : ℝ) ^ 2)

theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable t N)
    (fun k ↦ characterLBlock_differentiableOn t χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le t χ hχ k hs)

theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s ∧ Summable (fun k => characterLBlock χ k s) := by
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl

  · classical
    have aux (S : Finset (ZMod N)) : Summable (fun k : ℕ => ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.sum_insert hj] using (hsub j).add ih
    exact aux _

theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (characterLBlockSeries_differentiableOn t χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [hV] with z hz
    exact (LFunction_eq_characterLBlockSeries_of_one_lt_re χ (by rintro rfl; exact hχ (Subsingleton.elim _ _)) hz).1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected h2 heq hs

end
end BVHeight
end

section

open Complex Set Filter DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
namespace BVRect

end BVRect

end

section
open Filter Complex DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
namespace BVRect

end BVRect
end

-- ## From RHDirect/ElementaryEquiv.lean
noncomputable section

open Complex DirichletCharacter Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect

theorem LSeries_vonMangoldt_eq_neg_deriv_zeta_div {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

theorem LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs, deriv_LFunction_eq_deriv_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs

end RHDirect

end

-- ## From RHDirect/Stage3RealAnalyticLandau.lean
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage3RealAnalyticLandau

def stepSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem stepSum_const_on_Ico (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, Nat.floor_natCast]

theorem measurable_stepSum (a : ℕ → ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ Nat.floor := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor

private lemma intervalIntegral_stepSum_unit (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
    rw [stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]

private lemma intervalIntegrable_stepSum_mul_unit (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
  exact (congrArg (· * φ' t) (stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm

theorem abel_summation_general (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  
  have hint_nat : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x →
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have hint_step := intervalIntegrable_stepSum_mul_unit a m (hc.mono hsub_u)
      have hval_step := intervalIntegral_stepSum_unit a m (fun t ht => hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_step]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep_succ : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [Nat.floor_natCast, Nat.floor_natCast, hIcc, Finset.sum_insert hnot]
        ring
      rw [hIcc, Finset.sum_insert hnot, heq_m, hstep_succ]
      ring
  obtain ⟨hint_N, heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le
  
  have hsub_tail : Set.uIcc (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hfl_le]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1, ht.2⟩
  have htail_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x →
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hfl_le, Set.mem_Ioc] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [stepSum_const_on_Ico a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae htail_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail, hval_tail, heq_N,
    hstep_x]
  ring

theorem abel_summation_dirichlet (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)))
        (cexp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t := by
      exact (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp : cexp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-s - 1))) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
  have hab := abel_summation_general a hx hd hc
  have hcast : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint]
  ring

theorem integrableOn_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

theorem hasDerivAt_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z - 1))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s - 1)))).aestronglyMeasurable
  have hint := integrableOn_mellin_of_rpow_bound hE hbd hs
  have hdom_int : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_z : (-z - 1).re = -z.re - 1 := by simp
    rw [hre_z]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hcomb : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul hlog hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((Real.log t : ℂ) * (-w - 1)) := by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (-w - 1)) (-(Real.log t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    ring

theorem analyticOnNhd_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1 + s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have hopen : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  have hd := hasDerivAt_mellin_of_rpow_bound hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt

theorem LSeries_eq_mul_mellin_stepSum {a : ℕ → ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by
  
  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
  
  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← Real.rpow_add hN0]; congr 2; ring
  
  have hint := integrableOn_mellin_of_rpow_bound (measurable_stepSum a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := abel_summation_dirichlet a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS

theorem LSeries_sub_pole_eq_mellin_error {a : ℕ → ℂ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t) {s : ℂ} (hs : 1 < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s - 1 / (s - 1) =
      1 + s * ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ha_pow : (-s).re < -1 := by simp; linarith
  have hlin_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_cpow_of_lt ha_pow zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
  have hlin_val : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := fun t ht => by
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_of_lt ha_pow zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    have h1s : -s + 1 = -(s - 1) := by ring
    rw [h1s]; field_simp
  have hstep_int : IntegrableOn (fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_mellin_of_rpow_bound (measurable_stepSum a)
      (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs
  have hL := LSeries_eq_mul_mellin_stepSum
    (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs hsum
  have hsub_eq : ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    have hpt : (fun t : ℝ => (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1)) =
        fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1) - (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      funext t; ring
    rw [hpt, integral_sub hstep_int hlin_int, hlin_val]
  rw [hL, hsub_eq]
  field_simp
  ring

end RHDirect.Stage3RealAnalyticLandau

end

-- ## From RHDirect/Stage3ZeroFreeRegion.lean
noncomputable section

open Complex DirichletCharacter Finset RHDirect

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage3ZeroFreeRegion

def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

def negLogDerivL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

theorem three_four_one_complex_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h1
    linarith
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  rw [hsq]
  nlinarith [sq_nonneg (1 + z.re)]

theorem negLogDerivZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    negLogDerivZeta s = LSeries (fun n => (Λ n : ℂ)) s :=
  (RHDirect.LSeries_vonMangoldt_eq_neg_deriv_zeta_div hs).symm

theorem negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivL χ s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
  (RHDirect.LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div χ hs).symm

private lemma LSeries_term_add_I_mul (f : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => f m * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
    ring

theorem three_four_one_negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
      4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
      negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ)) =
    LSeries (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs0,
      negLogDerivL_eq_LSeries χ hs1,
      negLogDerivL_eq_LSeries (χ ^ 2) hs2]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  have hsum2 : LSeriesSummable (fun n => (χ ^ 2) n * (Λ n : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n :=
    fun n => LSeries_term_add_I_mul _ σ t n
  have hterm2 : ∀ n, LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsum1' : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum1.congr hterm1
  have hsum2' : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum2.congr hterm2
  unfold LSeries
  rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1'.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1'.mul_left 4)).tsum_add hsum2']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring

private lemma real_tsum_nonneg_of_complex {f : ℕ → ℂ} (hf : Summable f)
    (hre : ∀ n, 0 ≤ (f n).re) : 0 ≤ (∑' n, f n).re := by
  have hsum_re : Summable (fun n => (f n).re) := Complex.reCLM.summable hf
  have heq : (∑' n, f n).re = ∑' n, (f n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hf
  rw [heq]
  exact tsum_nonneg hre

private lemma norm_cpow_neg_I_mul_nat {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-(I * (t : ℂ))).re = 0 := by simp
  rw [hre, Real.rpow_zero]

theorem three_four_one_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hre_comb :
      3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
          4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
          negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
    simp
  rw [hre_comb, three_four_one_negLogDerivL_eq_LSeries χ hσ t]
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr (fun n => LSeries_term_add_I_mul _ σ t n)
  have hsum2 : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) := by
    refine ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).congr fun n => ?_
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsumm : Summable (LSeries.term (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ)) := by
    refine (((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  refine real_tsum_nonneg_of_complex hsumm fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.ofReal_inv]
    have hcoeff :
        ((Λ n : ℂ) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
          ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)).re =
        (Λ n * ((n : ℝ) ^ σ)⁻¹) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      have hreorder :
          (Λ n : ℂ) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
            ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) =
          (((Λ n * ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [hreorder, Complex.re_ofReal_mul]
    rw [hcoeff]
    refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hnR.le σ))) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · set z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_sq : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        have hpow2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
          rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
          congr 1; ring
        rw [sq, MulChar.mul_apply, hpow2]
        dsimp only [z]
        ring
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hu
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [norm_mul, norm_cpow_neg_I_mul_nat hn t, mul_one]
        exact χ.norm_le_one _
      have hre_z :
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re =
          3 + 4 * z.re + (z ^ 2).re := by
        rw [h1, hz_sq]
        have h4 : 4 * χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ))) = 4 * z := by
          dsimp only [z]; ring
        rw [h4]
        simp
      rw [hre_z]
      exact three_four_one_complex_nonneg hz_norm
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp

theorem negLogDerivL_one_re_le_negLogDerivZeta_re {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re ≤ (negLogDerivZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs, negLogDerivZeta_eq_LSeries hs]
  have hsum1 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs
  have hsumZ : LSeriesSummable (fun n => (Λ n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hdiff : 0 ≤ (LSeries (fun n => (Λ n : ℂ)) (σ : ℂ) -
      LSeries (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ)).re := by
    unfold LSeries
    rw [← Summable.tsum_sub hsumZ hsum1]
    refine real_tsum_nonneg_of_complex (Summable.sub hsumZ hsum1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn.ne', ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
      rw [hcpow]
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu, one_mul, sub_self, Complex.zero_re]
      · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, sub_zero, ← Complex.ofReal_div,
          Complex.ofReal_re]
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)
  simpa [Complex.sub_re] using hdiff

theorem three_four_one_zeta_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h1 := three_four_one_negLogDerivL_re_nonneg χ hσ t
  have h2 := negLogDerivL_one_re_le_negLogDerivZeta_re (q := q) hσ
  linarith

end RHDirect.Stage3ZeroFreeRegion

end

-- ## From RHDirect/Stage5ZetaZeroFree.lean
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage5ZetaZeroFree

theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

theorem borelCaratheodory_deriv_at_center {f : ℂ → ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ (2 / R) * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => ‖(f (z₀ + (t : ℂ)) - f z₀) / (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖) := by
    have h1 : Tendsto (fun w : ℂ => (f (z₀ + w) - f z₀) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)) := by
      have hs := hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have hlim_rhs : Tendsto (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / R) * (M - (f z₀).re))) := by
    have hcont : ContinuousAt (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re)) 0 := by
      have hsub : ContinuousAt (fun t : ℝ => R - t) 0 := continuousAt_const.sub continuousAt_id
      have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
      exact ((continuousAt_const.div hsub hne).mul continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0 : 0 < t := ht.1
  have htR : t < R := ht.2
  have hbc := borelCaratheodory_sub_center hR htR hf hre
    (z := z₀ + (t : ℂ)) (r := t) (by simp [Real.norm_of_nonneg ht0.le])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
  have hmul : (2 / (R - t)) * (M - (f z₀).re) * t = (2 * t / (R - t)) * (M - (f z₀).re) := by
    ring
  linarith

private lemma circleIntegral_sub_sq_inv_mul_eq_deriv {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ Metric.ball c R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f z = (2 * Real.pi * I) * deriv f w := by
  have hmem_nhds : Metric.closedBall c R ∈ 𝓝 w :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
      (fun x hx => by
        rw [Metric.mem_closedBall]
        exact le_of_lt (lt_of_le_of_lt (dist_triangle x w c) (by
          rw [Metric.mem_ball] at hx
          linarith)))
  have hds_diff : DifferentiableOn ℂ (dslope f w) (Metric.closedBall c R) :=
    (Complex.differentiableOn_dslope hmem_nhds).mpr hf
  have hds_dc : DiffContOnCl ℂ (dslope f w) (Metric.ball c R) := by
    refine ⟨hds_diff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact hds_diff.continuousOn
  have hcauchy := hds_dc.circleIntegral_sub_inv_smul hw
  rw [dslope_same] at hcauchy
  
  have hzero : ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f w = 0 := by
    unfold circleIntegral
    have hcm_ne : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := by
      intro θ h0
      have heq : circleMap c R θ = w := sub_eq_zero.mp h0
      have hdist : dist w c = R := by
        rw [← heq]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere c hR.le θ)
      exact (Metric.mem_ball.mp hw).ne hdist
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => -(circleMap c R t - w)⁻¹ * f w)
          (deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => circleMap c R t - w) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact (hasDerivAt_circleMap c R θ).sub_const w
      have h2 := (h1.inv (hcm_ne θ)).neg.mul_const (f w)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hcm_ne θ]
    have hcont : ContinuousOn (fun θ : ℝ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w))
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      have hEq : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap c R θ
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap c R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => (circleMap c R θ - w)⁻¹ ^ 2 * f w)
          (Set.uIcc 0 (2 * Real.pi)) :=
        ((ContinuousOn.inv₀ ((continuous_circleMap c R).continuousOn.sub continuousOn_const)
          (fun θ _ => hcm_ne θ)).pow 2).mul continuousOn_const
      exact h1.smul h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    rw [h2pi, sub_self]
  have hcongr : EqOn (fun z : ℂ => (z - w)⁻¹ • dslope f w z)
      (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z - (z - w)⁻¹ ^ 2 * f w) (Metric.sphere c R) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hzw : z ≠ w := by
      intro h; subst h; exact (Metric.mem_ball.mp hw).ne hz
    dsimp only
    rw [dslope_of_ne f hzw, slope_def_field, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzw]
  have hint1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      (hf.continuousOn.mono Metric.sphere_subset_closedBall)
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hint2 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f w) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      continuousOn_const
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hsub := circleIntegral.integral_sub hint1 hint2
  rw [hzero, sub_zero] at hsub
  rw [← hsub, ← circleIntegral.integral_congr hR.le hcongr]
  simpa [smul_eq_mul] using hcauchy

theorem borelCaratheodory_deriv_le {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R))
    (hre : ∀ ζ ∈ Metric.closedBall z₀ R, (f ζ).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖deriv f z‖ ≤ (2 * R / (R - r) ^ 2) * (M - (f z₀).re) := by
  have hz_ball : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz hrR
  set w : ℂ := z - z₀ with hw_def
  have hw_norm : ‖w‖ ≤ r := hz
  have hw_lt : ‖w‖ < R := lt_of_le_of_lt hz hrR
  
  have hcauchy := circleIntegral_sub_sq_inv_mul_eq_deriv hR hz_ball hf

  have hden_ne : ∀ ζ ∈ Metric.closedBall z₀ R,
      (R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀) ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ w * (ζ - z₀) := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
    have hlt : ‖w‖ * ‖ζ - z₀‖ < R ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg (ζ - z₀)]
    linarith
  have hconj_zero :
      ∮ ζ in C(z₀, R), f ζ * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀))⁻¹ ^ 2 = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · refine (hf.continuousOn.mul continuousOn_const).mul ?_
      refine (ContinuousOn.inv₀ (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun ζ hζ => hden_ne ζ hζ)).pow 2
    · intro ζ hζ
      have hζ_ball : ζ ∈ Metric.ball z₀ R := hζ.1
      have hζ_cb : ζ ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hζ_ball
      have hf_at : DifferentiableAt ℂ f ζ :=
        (hf.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
      have hden_at : DifferentiableAt ℂ
          (fun u : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ w * (u - z₀)) ζ :=
        (differentiableAt_const _).sub
          ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _)))
      exact (hf_at.mul (differentiableAt_const _)).mul ((hden_at.inv (hden_ne ζ hζ_cb)).pow 2)
  
  have hM_zero : ∮ ζ in C(z₀, R), (ζ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ) = 0 := by
    have hconst := circleIntegral_sub_sq_inv_mul_eq_deriv (f := fun _ => ((2 * M : ℝ) : ℂ))
      hR hz_ball (differentiableOn_const _)
    simpa [deriv_const] using hconst
  
  have hmean := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hR Set.countable_empty hf.continuousOn
    (fun ζ hζ => (hf.mono Metric.ball_subset_closedBall).differentiableAt
      (Metric.isOpen_ball.mem_nhds hζ.1))
  
  unfold circleIntegral at hcauchy hconj_zero hM_zero hmean
  
  have hkern_conj : ∀ θ : ℝ,
      starRingEnd ℂ (deriv (circleMap z₀ R) θ *
        (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) =
      -(deriv (circleMap z₀ R) θ *
        ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) := by
    intro θ
    set e : ℂ := cexp ((θ : ℂ) * I) with he_def
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have he_conj : starRingEnd ℂ e = e⁻¹ := by
      rw [he_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        Complex.exp_neg]
    have hcm : circleMap z₀ R θ - z₀ = (R : ℂ) * e := by simp [circleMap, he_def]
    have hcm_z : circleMap z₀ R θ - z = (R : ℂ) * e - w := by
      rw [hw_def]; simp [circleMap, he_def]; ring
    have hdcm : deriv (circleMap z₀ R) θ = (R : ℂ) * e * I := by
      rw [deriv_circleMap, circleMap, zero_add, he_def]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hsub_ne : (R : ℂ) * e - w ≠ 0 := by
      intro h0
      have h1 : (R : ℂ) * e = w := sub_eq_zero.mp h0
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, he_def,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      linarith
    rw [hcm, hcm_z, hdcm, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_inv₀, map_sub, map_pow, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
      he_conj, Complex.conj_conj]
    have hfac : (R : ℂ) ^ 2 - w * ((R : ℂ) * e⁻¹) = (R : ℂ) * e⁻¹ * ((R : ℂ) * e - w) := by
      field_simp [he_ne]
    rw [hfac]
    field_simp [hRne, he_ne, hsub_ne]
  
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) = 0 := by
    have hint_conj : IntervalIntegrable (fun θ : ℝ =>
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2))
        volume 0 (2 * Real.pi) := by
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact deriv_circleMap z₀ R θ
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ) * (R : ℂ) ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) :=
        (hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
          (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))).mul
          continuousOn_const
      have h3 : ContinuousOn (fun θ : ℝ =>
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul
          ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const))) fun θ _ => ?_).pow 2
        exact hden_ne _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
      exact (h1.mul (h2.mul h3)).intervalIntegrable
    have h1 : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) = 0 := by
      simpa [smul_eq_mul] using congrArg (starRingEnd ℂ) hconj_zero
    rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
      ← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_conj] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) = 0 := by
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun θ _ => (hkern_conj θ).symm
    rw [intervalIntegral.integral_neg] at h2
    exact neg_eq_zero.mp h2
  
  have hcont_f : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ)) (Set.uIcc 0 (2 * Real.pi)) :=
    hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
      (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
  have hcont_kern : ContinuousOn (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
    refine ContinuousOn.mul ?_ ?_
    · show ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi))
      have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap z₀ R θ
      rw [hEq]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    · refine (ContinuousOn.inv₀ ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const)
        fun θ _ => ?_).pow 2
      intro h0
      have h1 : circleMap z₀ R θ = z := sub_eq_zero.mp h0
      have h2 : dist z z₀ = R := by
        rw [← h1]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
      rw [Metric.mem_ball] at hz_ball
      linarith
  have hint_f : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul hcont_f).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hint_fc : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (Complex.continuous_conj.comp_continuousOn hcont_f)).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply, Function.comp]; ring
  have hint_M : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (continuousOn_const (c := ((2 * M : ℝ) : ℂ)))).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hcomb : (2 * Real.pi * I) * deriv f z =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
          (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
    have h1 : (2 * Real.pi * I) * deriv f z =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ))) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))) := by
      simp only [smul_eq_mul] at hcauchy hM_zero
      rw [hcauchy, hconj_int, hM_zero]
      ring
    rw [h1, ← intervalIntegral.integral_add hint_f hint_fc,
      ← intervalIntegral.integral_sub (hint_f.add hint_fc) hint_M]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hre_sum : f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) =
        (((2 * (f (circleMap z₀ R θ)).re : ℝ) : ℂ)) := by
      simpa using Complex.add_conj (f (circleMap z₀ R θ))
    calc deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)) +
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) -
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))
        = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) - ((2 * M : ℝ) : ℂ)) := by
          ring
      _ = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
          rw [hre_sum]; push_cast; ring
  
  have hmean_re :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (f (circleMap z₀ R θ)).re) =
        2 * Real.pi * (M - (f z₀).re) := by
    have hsimpl : ∀ θ : ℝ,
        deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) =
          I * f (circleMap z₀ R θ) := by
      intro θ
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have h1 : circleMap z₀ R θ - z₀ = circleMap 0 R θ := by simp [circleMap]
      have hne : circleMap 0 R θ ≠ 0 := by
        simp [circleMap, hR.ne', Complex.exp_ne_zero]
      rw [h1]
      field_simp [hne]
    have hmean2 : I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        (2 * Real.pi * I) * f z₀ := by
      rw [← intervalIntegral.integral_const_mul]
      have hEq : ∫ θ in (0 : ℝ)..(2 * Real.pi), I * f (circleMap z₀ R θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) :=
        intervalIntegral.integral_congr fun θ _ => (hsimpl θ).symm
      rw [hEq]
      simpa [smul_eq_mul] using hmean
    have hmean3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        ((2 * Real.pi : ℝ) : ℂ) * f z₀ := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hmean2]; push_cast; ring
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap z₀ R θ)).re =
        2 * Real.pi * (f z₀).re := by
      have h1 := congrArg Complex.re hmean3
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hcont_f.intervalIntegrable] at h1
      simpa [Complex.reCLM_apply] using h1
    have hint_re : IntervalIntegrable (fun θ : ℝ => (f (circleMap z₀ R θ)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp_continuousOn hcont_f).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_re,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hre_int]
    ring
  
  have hnorm_lhs : ‖(2 * Real.pi * I) * deriv f z‖ = (2 * Real.pi) * ‖deriv f z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hRr_pos : 0 < R - r := by linarith
  have hnorm_bound :
      (2 * Real.pi) * ‖deriv f z‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * R / (R - r) ^ 2) * (M - (f (circleMap z₀ R θ)).re) := by
    rw [← hnorm_lhs, hcomb]
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on h2pi_pos.le ?_ ?_ fun θ _ => ?_
    · exact ((hcont_kern.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hcont_f).sub
          continuousOn_const)))).norm).intervalIntegrable
    · exact (continuousOn_const.mul (continuousOn_const.sub
        (Complex.continuous_re.comp_continuousOn hcont_f))).intervalIntegrable
    · have hmem : circleMap z₀ R θ ∈ Metric.closedBall z₀ R :=
        Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ)
      have hMge : 0 ≤ M - (f (circleMap z₀ R θ)).re := sub_nonneg.mpr (hre _ hmem)
      have hdist : R - r ≤ ‖circleMap z₀ R θ - z‖ := by
        have htri : ‖circleMap z₀ R θ - z₀‖ ≤ ‖circleMap z₀ R θ - z‖ + ‖z - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap z₀ R θ - z) (z - z₀)
        have hnormR : ‖circleMap z₀ R θ - z₀‖ = R := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
        linarith
      have hd_norm : ‖deriv (circleMap z₀ R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere (0 : ℂ) hR.le θ)
      rw [norm_mul, norm_mul, norm_pow, norm_inv, hd_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos, abs_sub_comm, abs_of_nonneg hMge]
      have hinv_le : (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 ≤ ((R - r) ^ 2)⁻¹ := by
        rw [← inv_pow]
        simpa [inv_pow] using inv_anti₀ (sq_pos_of_pos hRr_pos) (pow_le_pow_left₀ hRr_pos.le hdist 2)
      calc R * (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 * (2 * (M - (f (circleMap z₀ R θ)).re))
          ≤ R * ((R - r) ^ 2)⁻¹ * (2 * (M - (f (circleMap z₀ R θ)).re)) := by
            gcongr
        _ = 2 * R / (R - r) ^ 2 * (M - (f (circleMap z₀ R θ)).re) := by ring
  rw [intervalIntegral.integral_const_mul, hmean_re] at hnorm_bound
  have hfinal : (2 * Real.pi) * ‖deriv f z‖ ≤
      (2 * Real.pi) * ((2 * R / (R - r) ^ 2) * (M - (f z₀).re)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal h2pi_pos

def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

theorem blaschkeFactor_hasDerivAt_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (blaschkeFactor s₀ R ρ)
      (1 / (R : ℂ) - (ρ - s₀) * starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 3) s₀ := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).fun_sub h1
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hRne]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_logDeriv_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀ =
      1 / (s₀ - ρ) - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
  rw [(blaschkeFactor_hasDerivAt_center hR).deriv, blaschkeFactor_eval_center hR]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub' : ρ - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hneg : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
    rw [← map_neg]; congr 1; ring
  rw [hneg]
  field_simp [hRne, hsub, hsub']
  ring

theorem blaschkeFactor_logDeriv_center_re {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  rw [blaschkeFactor_logDeriv_center hR hne, Complex.sub_re, one_div, Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hR2, Complex.div_ofReal_re, Complex.conj_re]
  ring

lemma blaschkeFactor_logDeriv_center_re_nonneg {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re := by
  rw [blaschkeFactor_logDeriv_center_re hR hne]
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_lt : ‖s₀ - ρ‖ < R := by rwa [norm_sub_rev]
  have h1 : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hnorm_lt.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)

theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      · 
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      · 
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]

theorem landau_negLogDeriv_full {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L : List ℂ,
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      (-deriv g s₀ / g s₀).re ≤
        (2 / r) * Real.log M -
          (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, h, hL, hL_cov, hh_an, hh_nz, hh_eq, hh_M⟩ :=
    exists_blaschke_factorization hr hrR hg hg0
      (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))
  
  have hprod_le_one : ‖(L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, ‖ρ - s₀‖ ≤ R) →
        ‖(l.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, norm_mul]
        have ha : ‖blaschkeFactor s₀ R a s₀‖ ≤ 1 := by
          rw [blaschkeFactor_norm_center hR]
          exact (div_le_one hR).mpr (hl a (List.mem_cons_self ..))
        have ht := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))
        nlinarith [norm_nonneg (blaschkeFactor s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1 := congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le_one
  have hh0_ne : h s₀ ≠ 0 := hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have hh0_pos : 0 < ‖h s₀‖ := norm_pos_iff.mpr hh0_ne
  
  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
    exists_holomorphic_log_ball hr hh_diff (fun z hz => hh_nz z (Metric.ball_subset_closedBall hz))
  have hLog_diff : DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz => (hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re : ∀ z ∈ Metric.ball s₀ r, (Log z).re ≤ Real.log M := by
    intro z hz
    have h1 : Real.exp (Log z).re = ‖h z / h s₀‖ := by
      rw [← Complex.norm_exp, hLog_exp z hz]
    have h2 : ‖h z / h s₀‖ ≤ M := by
      rw [norm_div, div_le_iff₀ hh0_pos]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0 : 0 ≤ M := by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3 : (Log z).re = Real.log ‖h z / h s₀‖ := by
      rw [← h1, Real.log_exp]
    rw [h3]
    have hpos : 0 < ‖h z / h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) hh0_pos
    exact Real.log_le_log hpos h2
  have hbc_h : ‖deriv h s₀ / h s₀‖ ≤ (2 / r) * Real.log M := by
    have h1 := borelCaratheodory_deriv_at_center hr hLog_diff hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv, hLog0, Complex.zero_re, sub_zero] at h1
    exact h1
  
  have hB_nz : ∀ ρ ∈ L, blaschkeFactor s₀ R ρ s₀ ≠ 0 := by
    intro ρ hρ
    rw [blaschkeFactor_eval_center hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d := hasDerivAt_logDeriv_list_prod (s₀ := s₀) (L := L)
    (F := fun ρ z => blaschkeFactor s₀ R ρ z)
    (F' := fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀)
    (fun ρ _ => (blaschkeFactor_hasDerivAt_center hR).congr_deriv
      (blaschkeFactor_hasDerivAt_center hR).deriv.symm)
    hB_nz
  have hh_at : HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d := hh_at.fun_mul hP_d
  have hEq_nhds : g =ᶠ[𝓝 s₀] fun z => h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod := by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d : deriv g s₀ =
      deriv h s₀ * (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod +
      h s₀ * ((L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum) := by
    rw [hEq_nhds.deriv_eq, hmul_d.deriv]
  have hP_ne : (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod ≠ 0 :=
    List.prod_ne_zero (by
      intro hmem
      obtain ⟨ρ, hρL, h0⟩ := List.mem_map.mp hmem
      exact hB_nz ρ hρL h0)
  have hlogd : deriv g s₀ / g s₀ =
      deriv h s₀ / h s₀ +
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum := by
    rw [hg_d, hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hh0_ne, hP_ne]
  have hre_sum :
      ((L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    have hmap_re : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ ≠ s₀) →
        ((l.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        rw [blaschkeFactor_logDeriv_center_re hR (hl a (List.mem_cons_self ..)),
          ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))]
    exact hmap_re L (fun ρ hρ => (hL ρ hρ).2.1)
  have hneg_le : (-(deriv h s₀ / h s₀)).re ≤ (2 / r) * Real.log M := by
    rw [Complex.neg_re]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (deriv h s₀ / h s₀))).1
    linarith
  refine ⟨L, hL, hL_cov, ?_⟩
  have hneg_eq : -deriv g s₀ / g s₀ = -(deriv g s₀ / g s₀) := by ring
  rw [hneg_eq, hlogd, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re, hre_sum]
  rw [Complex.neg_re] at hneg_le
  linarith

theorem landau_negLogDeriv_le {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re) :
    (-deriv g s₀ / g s₀).re ≤ (2 / r) * Real.log M := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, _, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0 ≤ (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨ρ, hρL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith

theorem landau_negLogDeriv_le_one_zero {g : ℂ → ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₀_mem : ρ₀ ∈ Metric.closedBall s₀ r) (hρ₀_zero : g ρ₀ = 0) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₀).re / R ^ 2 - (1 / (s₀ - ρ₀)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀ ∈ L := hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nonneg : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀ ≤ (L.map φ).sum := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₀ ∈ l → φ ρ₀ ≤ (l.map φ).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro hl hmem
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht_nn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun x hx => by
            obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hx
            exact hl ρ (List.mem_cons_of_mem _ hρt)
          linarith
        · have ha_nn : 0 ≤ φ a := hl a (List.mem_cons_self ..)
          have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀ = (1 / (s₀ - ρ₀)).re - (s₀ - ρ₀).re / R ^ 2 := by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ₀)).re = (s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  linarith

def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)

lemma fractNat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (Nat.floor_le ht)

lemma fractNat_lt_one (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [Nat.lt_floor_add_one t]

lemma norm_fractNat_le_one {t : ℝ} (ht : 0 ≤ t) : ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fractNat_nonneg ht)]
  exact (fractNat_lt_one t).le

lemma measurable_fractNat : Measurable fractNat :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)

private lemma stepSum_const_one (t : ℝ) :
    Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
  unfold Stage3RealAnalyticLandau.stepSum
  simp

private lemma isPreconnected_re_pos_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    intro h; have := congrArg Complex.re h; norm_num at this
  have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
      JoinedIn U a b := by
    intro a b ha hb hmem
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => hmem t t.2⟩
  have hjoin2 : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine hseg z 2 hz h2U fun t ht => ?_
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = (1 - t) * z.re + 2 * t := by
          simp [Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re by rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
        intro h1
        have h1' : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = 1 := by
          rw [Set.mem_singleton_iff] at h1; rw [h1, Complex.one_re]
        rw [hre] at h1'
        have hnn : 0 ≤ (1 - t) * (z.re - 1) := mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      · 
        have hlt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          hz_ne (Complex.ext heq (by simpa using him))
        have hzI : z + I ∈ U := by
          refine ⟨by simpa using hz_re, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp [him] at this
        have h2I : (2 : ℂ) + I ∈ U := by
          refine ⟨by norm_num, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp at this
        have h1 : JoinedIn U z (z + I) := hseg z (z + I) hz hzI fun t ht => by
          have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re = z.re := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re by rw [hre]; exact hz_re, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; linarith
        have h2 : JoinedIn U (z + I) (2 + I) := hseg (z + I) (2 + I) hzI h2I fun t ht => by
          have hre : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re = (1 - t) * z.re + 2 * t := by
            simp [Complex.mul_re]; ring
          have him' : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).im = 1 := by
            simp [Complex.mul_im, him]
          refine ⟨show 0 < ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re by
            rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; norm_num at this
        have h3 : JoinedIn U (2 + I) 2 := hseg (2 + I) 2 h2I h2U fun t ht => by
          have hre : ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re = 2 := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
        exact (h1.trans h2).trans h3
    · 
      set w : ℂ := (2 : ℂ) + I * (z.im : ℂ)
      have hw : w ∈ U := by
        refine ⟨by simp [w], ?_⟩
        intro h1; have := congrArg Complex.re h1; simp [w] at this
      have h1 : JoinedIn U z w := hseg z w hz hw fun t ht => by
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * w).re = (1 - t) * z.re + 2 * t := by
          simp [w, Complex.mul_re]; ring
        have him' : ((1 - (t : ℂ)) * z + (t : ℂ) * w).im = z.im := by
          simp [w, Complex.mul_im]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2], ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; exact him this
      have h2 : JoinedIn U w 2 := hseg w 2 hw h2U fun t ht => by
        have hre : ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re = 2 := by
          simp [w, Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz => (hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected

theorem riemannZeta_sub_pole_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hLHS_an : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hE_meas : Measurable (fun t : ℝ => -((fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖-((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact norm_fractNat_le_one (zero_le_one.trans ht)
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U := by
    have h1 := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
    have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ), (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
      funext z
      have hneg : (fun t : ℝ => (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
          fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by funext t; ring
      rw [hneg, integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz => hz.1)
  have hEq_gt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta z - 1 / (z - 1) =
        1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro z hz
    have hL_eq : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have h1 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have hsum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z := by
      have h1 := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
    have hbd_step : ∀ t : ℝ, 1 ≤ t → ‖Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t := by
      intro t ht
      rw [stepSum_const_one, one_mul, Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel := Stage3RealAnalyticLandau.LSeries_sub_pole_eq_mellin_error hbd_step hz hsum
    rw [hL_eq] at hmel
    rw [hmel]
    have hpt : (fun t : ℝ => (Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t - (t : ℂ)) *
          (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      rw [stepSum_const_one]
      unfold fractNat
      push_cast
      ring
    rw [hpt, integral_neg]
    ring
  have hEv : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, fun h => by
    have := congrArg Complex.re h; norm_num at this⟩
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_re_pos_sdiff_one
    h2U hEv ⟨hs, hs1⟩

lemma norm_eulerMaclaurin_tail_le {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hre : -s.re - 1 < -1 := by linarith
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have hint_val : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun t ht => ?_
        · have hint_full : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
            Stage3RealAnalyticLandau.integrableOn_mellin_of_rpow_bound
              (Complex.measurable_ofReal.comp measurable_fractNat)
              (fun u hu => by simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans hu)) hs
          exact (hint_full.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0 : 0 < t := ha0.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre' : (-s - 1).re = -s.re - 1 := by simp
          rw [hre']
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (norm_fractNat_le_one ht0.le)
    _ = a ^ (-s.re) / s.re := hint_val

theorem riemannZeta_real_bounds {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs0 hs1
  have hreal_int : ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
      (((∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact Complex.ofRealCLM.integral_comp_comm (by
      have hre : -σ - 1 < -1 := by linarith
      refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
        ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le)
  have hzeta_real : riemannZeta (σ : ℂ) =
      (((1 / (σ - 1) + 1 - σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have h1 : riemannZeta (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + 1 - (σ : ℂ) * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) := by
      linear_combination hem
    rw [h1, hreal_int]
    push_cast; rfl
  have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _)
  have hint_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
    have hre : -σ - 1 < -1 := by linarith
    have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hre zero_lt_one
    have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
      refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
    have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
      rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
      have h1 : -σ - 1 + 1 = -σ := by ring
      rw [h1]; field_simp [(by linarith : σ ≠ 0)]
    rw [← hval]
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
  rw [hzeta_real, Complex.ofReal_im, Complex.ofReal_re]
  have hσ_pos : 0 < σ := by linarith
  have hσ1_ne : σ - 1 ≠ 0 := by linarith
  have hupper : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [hσ1_ne]; ring
  have hmul_le : σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hint_le hσ_pos.le
    rw [mul_one_div_cancel hσ_pos.ne'] at h1
    exact h1
  refine ⟨rfl, ?_, ?_⟩
  · linarith
  · linarith [mul_nonneg hσ_pos.le hint_nn]

private lemma norm_LSeries_le_riemannZeta_real {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

theorem norm_riemannZeta_and_inv_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have h1 : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    refine norm_LSeries_le_riemannZeta_real (fun n => ?_) hσ t
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [ArithmeticFunction.zeta_apply, hn]
  have h2 : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
    have hinv : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have hne : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re hs.le
      rw [div_eq_iff hne, mul_comm, hmul]
    rw [hinv]
    exact norm_LSeries_le_riemannZeta_real norm_moebius_le_one hσ t
  exact ⟨h1, h2, (riemannZeta_real_bounds hσ).2.2⟩

theorem negLogDerivZeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hE_meas : Measurable (fun t : ℝ => ((fractNat t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_fractNat
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht; simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans ht)
  
  have hI_d := Stage3RealAnalyticLandau.hasDerivAt_mellin_of_rpow_bound hE_meas zero_le_one hE_bd hs0
  have hEq : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z : ℂ =>
      1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with z hz
    linear_combination riemannZeta_sub_pole_eq_eulerMaclaurin hz.1 hz.2
  have hpole_d : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) := by
    have h1 := ((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (sub_ne_zero.mpr hs1)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [one_div])).congr_deriv ?_
    ring
  have hzeta_d : deriv riemannZeta (σ : ℂ) =
      -1 / ((σ : ℂ) - 1) ^ 2 -
        (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
        (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [hEq.deriv_eq]
    have h1 := (hpole_d.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul hI_d)
    rw [h1.deriv]
    ring
  
  have hint_real1 : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
    have hre : -σ - 1 < -1 := by linarith
    refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
      ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
  have hreal1 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re =
      ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real1
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re hcomm
  have hint_real2 : IntegrableOn (fun t : ℝ => -(fractNat t * Real.log t * t ^ (-σ - 1))) (Ioi (1 : ℝ)) := by
    set e : ℝ := (σ - 1) / 2
    have he0 : 0 < e := by dsimp only [e]; linarith
    have hre : e - σ - 1 < -1 := by dsimp only [e]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul e⁻¹).mono'
      (((measurable_fractNat.mul Real.measurable_log).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le)
      (Real.log_nonneg ht1.le)) (Real.rpow_nonneg ht0.le _))]
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    have hcomb : t ^ e * t ^ (-σ - 1) = t ^ (e - σ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h1 : fractNat t * Real.log t ≤ 1 * (e⁻¹ * t ^ e) :=
      mul_le_mul (fractNat_lt_one t).le hlog (Real.log_nonneg ht1.le) zero_le_one
    calc fractNat t * Real.log t * t ^ (-σ - 1)
        ≤ (1 * (e⁻¹ * t ^ e)) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ = e⁻¹ * (t ^ e * t ^ (-σ - 1)) := by ring
      _ = e⁻¹ * t ^ (e - σ - 1) := by rw [hcomb]
  have hreal2 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
        (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re =
      -(∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)))
        (fun t : ℝ => (((-(fractNat t * Real.log t * t ^ (-σ - 1)) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real2
    simpa [Complex.ofRealCLM_apply, integral_neg] using congrArg Complex.re hcomm
  have hneg_deriv_re : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have h1 : (-deriv riemannZeta (σ : ℂ)).re =
        1 / (σ - 1) ^ 2 +
          (∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1)) -
          σ * (∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
      rw [hzeta_d]
      have hp : (1 / ((σ : ℂ) - 1) ^ 2).re = 1 / (σ - 1) ^ 2 := by
        have hcast : ((σ : ℂ) - 1) ^ 2 = ((((σ - 1) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [neg_sub, Complex.sub_re, Complex.re_ofReal_mul, hreal1, hreal2]
      have hp' : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
        rw [neg_div, Complex.neg_re, hp]
      rw [hp']
      ring
    rw [h1]
    have hint1_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
      have hre : -σ - 1 < -1 := by linarith
      have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt hre zero_lt_one
      have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
        refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
        rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
      have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
        rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
        have h2 : -σ - 1 + 1 = -σ := by ring
        rw [h2]; field_simp [(by linarith : σ ≠ 0)]
      rw [← hval]
      refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
    have hint2_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      exact mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.log_nonneg ht1.le))
        (Real.rpow_nonneg ht0.le _)
    nlinarith
  
  obtain ⟨hz_im, hz_ge, _⟩ := riemannZeta_real_bounds hσ
  have hz_pos : 0 < (riemannZeta (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hz_ge
  have hz_eq : riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hz_im])
  unfold Stage3ZeroFreeRegion.negLogDerivZeta
  rw [hz_eq, Complex.div_ofReal_re]
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hσ_pos : 0 < σ := by linarith
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := by
        refine div_le_div₀ (by positivity) hneg_deriv_re (by positivity) hz_ge
    _ = 1 / (σ - 1) + (σ - 1) / σ := by
        field_simp [hσ1_pos.ne', hσ_pos.ne']
    _ ≤ 1 / (σ - 1) + 1 := by
        have hfrac : (σ - 1) / σ ≤ 1 := (div_le_one hσ_pos).mpr (by linarith)
        linarith

end RHDirect.Stage5ZetaZeroFree
end

-- ## From RHDirect/Stage6EffectivePNT.lean
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage6EffectivePNT

def zetaReg (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))

def negLogDerivZetaReg (z : ℂ) : ℂ :=
  -deriv zetaReg z / zetaReg z

theorem zetaReg_eq_mul_riemannZeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    zetaReg z = (z - 1) * riemannZeta z := by
  unfold zetaReg
  rw [← Stage5ZetaZeroFree.riemannZeta_sub_pole_eq_eulerMaclaurin hz hz1]
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hne]
  ring

theorem differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re} := by
  have hE_meas : Measurable (fun t : ℝ => -((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp Stage5ZetaZeroFree.measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t →
      ‖-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact Stage5ZetaZeroFree.norm_fractNat_le_one (zero_le_one.trans ht)
  have hH_an := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
  have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ),
        (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
      fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    funext z
    have hneg : (fun t : ℝ => (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t; ring
    rw [hneg, integral_neg]; ring
  rw [hEq] at hH_an
  have hH_diff : DifferentiableOn ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) {z : ℂ | 0 < z.re} :=
    hH_an.differentiableOn
  unfold zetaReg
  exact (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul hH_diff)

theorem negLogDerivZetaReg_eq_sub_pole {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hnz : riemannZeta z ≠ 0) :
    negLogDerivZetaReg z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : zetaReg =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hz, hz1⟩] with w hw
    exact zetaReg_eq_mul_riemannZeta hw.1 hw.2
  have hdz : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  have hderiv_eq : deriv zetaReg z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [hev.deriv_eq, hdz.deriv, one_mul]
  unfold negLogDerivZetaReg
  rw [hderiv_eq, zetaReg_eq_mul_riemannZeta hz hz1]
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hsub_ne, hnz]
  ring

end RHDirect.Stage6EffectivePNT
end

noncomputable section

namespace LandauPage

open Complex Real Filter MeasureTheory Metric Set Topology DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
open RHDirect.Stage3ZeroFreeRegion RHDirect.Stage5ZetaZeroFree RHDirect.Stage6EffectivePNT
open scoped ArithmeticFunction.vonMangoldt BigOperators

-- ============================================================================
-- Part 1: Uniform polynomial bounds and Dirichlet L-function identities
-- ============================================================================

def blockC : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma summable_blockC : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))

lemma one_le_blockC : (1 : ℝ) ≤ blockC := by
  have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) = 1 := by simp
  rw [← h0]
  exact summable_blockC.le_tsum 0 (fun k _ => by positivity)

lemma norm_LFunction_le_of_mem_ball {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (2 + I * (t : ℂ)) (7 / 4 : ℝ)) :
    ‖χ.LFunction z‖ ≤ blockC * (4 + |t|) * (N : ℝ) ^ 2 := by
  rw [BVHeight.LFunction_eq_characterLBlockSeries t χ hχ hz, BVHeight.characterLBlockSeries]
  have hmaj : Summable (BVHeight.characterLBlockMajorant t N) :=
    BVHeight.characterLBlockMajorant_summable t N
  have hsum : Summable (fun k => ‖BVHeight.characterLBlock χ k z‖) :=
    hmaj.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => BVHeight.norm_characterLBlock_le t χ hχ k hz)
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine (hsum.tsum_le_tsum (fun k => BVHeight.norm_characterLBlock_le t χ hχ k hz) hmaj).trans ?_
  have heq : (∑' k : ℕ, BVHeight.characterLBlockMajorant t N k) =
      ((4 + |t|) * (N : ℝ) ^ 2) * blockC := by
    unfold BVHeight.characterLBlockMajorant blockC
    exact tsum_mul_left
  rw [heq]
  linarith [show ((4 + |t|) * (N : ℝ) ^ 2) * blockC = blockC * (4 + |t|) * (N : ℝ) ^ 2 by ring]

lemma norm_LFunction_le_closedBall {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {σ t : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 5 / 4)
    {z : ℂ} (hz : z ∈ Metric.closedBall ((σ : ℂ) + I * (t : ℂ)) (1 / 2 : ℝ)) :
    ‖χ.LFunction z‖ ≤ blockC * (4 + |t|) * (N : ℝ) ^ 2 := by
  apply norm_LFunction_le_of_mem_ball χ hχ t
  rw [Metric.mem_ball]
  rw [Metric.mem_closedBall] at hz
  have hdist : dist ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ)) = 2 - σ := by
    rw [dist_eq_norm]
    have hsub : ((σ : ℂ) + I * (t : ℂ)) - (2 + I * (t : ℂ)) = (((σ - 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have htri := dist_triangle z ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ))
  linarith

lemma norm_LSeries_le_riemannZeta_real' {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)

lemma norm_moebius_le_one' (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

lemma LSeriesSummable_of_norm_le_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s := by
  have hsumZ := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs).norm
  apply Summable.of_norm
  refine hsumZ.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply,
      if_neg hn, Nat.cast_one, norm_div, norm_div, norm_one]
    exact div_le_div_of_nonneg_right (hf n) (norm_nonneg _)

lemma LFunction_mul_LSeries_twist_moebius {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s * LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hf : LSeriesSummable (fun n : ℕ => χ n) s :=
    LSeriesSummable_of_norm_le_one (fun n => χ.norm_le_one n) hs
  have hg : LSeriesSummable (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s :=
    LSeriesSummable_of_norm_le_one (fun n => by
      rw [norm_mul]
      exact mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) (norm_moebius_le_one' n)) hs
  rw [← LSeries_convolution' hf hg]
  have hconv : LSeries.convolution (fun n : ℕ => χ n)
      (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) =
      fun n : ℕ => if n = 1 then (1 : ℂ) else 0 := by
    funext n
    rw [LSeries.convolution_def]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hsum : ∑ p ∈ n.divisorsAntidiagonal, χ p.1 * (χ p.2 * (ArithmeticFunction.moebius p.2 : ℂ)) =
          χ n * ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.2 : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hχ : χ p.1 * χ p.2 = χ n := by
          rw [← map_mul, ← Nat.cast_mul, hmul]
        rw [← mul_assoc, hχ]
      dsimp only
      rw [hsum]
      have hmoeb : (∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.2 : ℂ)) =
          if n = 1 then (1 : ℂ) else 0 := by
        have h1 := congrArg (fun (f : ArithmeticFunction ℤ) => (f n : ℂ))
          ArithmeticFunction.coe_zeta_mul_moebius
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply,
          Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h1
        convert h1 using 1
        apply Finset.sum_congr rfl
        intro p hp
        have hp1 : p.1 ≠ 0 := by
          intro h0; exact hn (by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, h0, zero_mul])
        simp [hp1]
      rw [hmoeb]
      split_ifs with h1
      · subst h1; simp
      · simp
  rw [hconv]
  unfold LSeries
  rw [tsum_eq_single 1]
  · simp [LSeries.term]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · simp [LSeries.term, hn0, hn]

lemma norm_inv_LFunction_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ))‖ ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hmul := LFunction_mul_LSeries_twist_moebius χ hs
  have hne : χ.LFunction ((σ : ℂ) + I * (t : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hinv : 1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ)) =
      LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    rw [div_eq_iff hne, mul_comm, hmul]
  rw [hinv]
  refine (norm_LSeries_le_riemannZeta_real' (fun n => ?_) hσ t).trans (riemannZeta_real_bounds hσ).2.2
  rw [norm_mul]
  exact mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) (norm_moebius_le_one' n)

lemma norm_negLogDerivL_le_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))‖ ≤ 1 / (σ - 1) + 1 := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  refine le_trans ?_ (negLogDerivZeta_real_le hσ)
  rw [negLogDerivL_eq_LSeries χ hs, negLogDerivZeta_eq_LSeries hsσ]
  have hsumσ := ArithmeticFunction.LSeriesSummable_vonMangoldt hsσ
  have hsumt : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  unfold LSeries
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumσ]
  refine (norm_tsum_le_tsum_norm hsumt.norm).trans ?_
  refine hsumt.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsumσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
    rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
      (Real.rpow_nonneg hn0.le σ)

lemma norm_zetaReg_le_strip {z : ℂ} (hlo : 1 / 2 ≤ z.re) (hhi : z.re ≤ 2) :
    ‖zetaReg z‖ ≤ 10 * (|z.im| + 4) ^ 2 := by
  have hz0 : 0 < z.re := by linarith
  have htail := norm_eulerMaclaurin_tail_le (a := 1) le_rfl hz0
  rw [Real.one_rpow] at htail
  have htail2 : ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 2 :=
    htail.trans (by rw [div_le_iff₀ hz0]; linarith)
  have hnz : ‖z‖ ≤ |z.im| + 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz0] at h; linarith
  have hnz1 : ‖z - 1‖ ≤ |z.im| + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    have hre1 : |z.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hinner : ‖(1 : ℂ) - z * ∫ t in Ioi (1 : ℝ),
      ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 1 + 2 * (|z.im| + 2) := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by
          rw [norm_one, norm_mul]
      _ ≤ 1 + (|z.im| + 2) * 2 := by gcongr
      _ = 1 + 2 * (|z.im| + 2) := by ring
  unfold zetaReg
  calc _ ≤ ‖(1 : ℂ)‖ + ‖(z - 1) * (1 - z * ∫ t in Ioi (1 : ℝ),
            ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))‖ := norm_add_le _ _
    _ = 1 + ‖z - 1‖ * ‖1 - z * ∫ t in Ioi (1 : ℝ),
            ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + (|z.im| + 1) * (1 + 2 * (|z.im| + 2)) := by gcongr
    _ ≤ 10 * (|z.im| + 4) ^ 2 := by nlinarith [abs_nonneg z.im]

-- ============================================================================
-- Part 2: Quadratic character identities and Landau repulsion inequalities
-- ============================================================================

lemma quadratic_apply_cases {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 := by
  by_cases hu : IsUnit (n : ZMod N)
  · right
    have h1 : (χ (n : ZMod N)) ^ 2 = 1 := by
      have := congrArg (fun (ψ : DirichletCharacter ℂ N) => ψ (n : ZMod N)) hsq
      rw [sq, MulChar.mul_apply, MulChar.one_apply hu] at this
      simpa [sq] using this
    exact sq_eq_one_iff.mp h1
  · left; exact MulChar.map_nonunit _ hu

lemma quadratic_apply_conj {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    starRingEnd ℂ (χ n) = χ n := by
  rcases quadratic_apply_cases χ hsq n with h | h | h <;> simp [h]

lemma quadratic_apply_re_ge {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    -1 ≤ (χ n).re := by
  rcases quadratic_apply_cases χ hsq n with h | h | h <;> simp [h]

lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {s d : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ s)) :
    HasDerivAt (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h1 : Tendsto (fun t : ℂ => starRingEnd ℂ ((starRingEnd ℂ t)⁻¹ •
      (f (starRingEnd ℂ s + starRingEnd ℂ t) - f (starRingEnd ℂ s)))) (𝓝[≠] 0) (𝓝 (starRingEnd ℂ d)) := by
    have hconj0 : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h0 => ht (by simpa using congrArg (starRingEnd ℂ) h0)
    exact (Complex.continuous_conj.tendsto d).comp (hf.comp hconj0)
  refine h1.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, Complex.conj_conj]

lemma LFunction_conj_of_sq_eq_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (s : ℂ) :
    χ.LFunction (starRingEnd ℂ s) = starRingEnd ℂ (χ.LFunction s) := by
  set F : ℂ → ℂ := fun z => starRingEnd ℂ (χ.LFunction (starRingEnd ℂ z))
  have hF_diff : Differentiable ℂ F := fun z =>
    (hasDerivAt_conj_comp (DirichletCharacter.differentiable_LFunction hχ (starRingEnd ℂ z)).hasDerivAt).differentiableAt
  have hF_an : AnalyticOnNhd ℂ F Set.univ := hF_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hev : F =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hU] with z hz
    have hzc : 1 < (starRingEnd ℂ z).re := by simpa using hz
    dsimp only [F]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hzc, DirichletCharacter.LFunction_eq_LSeries χ hz]
    unfold LSeries
    have hsum := χ.LSeriesSummable_of_one_lt_re hzc
    have hmap := Complex.conjCLE.toContinuousLinearMap.map_tsum hsum
    change Complex.conjCLE.toContinuousLinearMap (∑' n, LSeries.term (fun m => χ m) (starRingEnd ℂ z) n) = _
    rw [hmap]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, map_div₀, quadratic_apply_conj χ hsq n]
      congr 1
      have harg : ((n : ℂ)).arg ≠ Real.pi := by
        rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_ne_zero.symm
      have hcp := Complex.cpow_conj (n : ℂ) z harg
      rw [Complex.conj_natCast] at hcp
      have hcp' := congrArg (starRingEnd ℂ) hcp
      simpa using hcp'
  have hEq := hF_an.eqOn_of_preconnected_of_eventuallyEq hL_an isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ s)
  have := congrArg (starRingEnd ℂ) hEq
  simpa [F] using this

lemma three_four_one_zeta_quadratic_re_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]; ring
  have hterm2 : ∀ n, LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]; ring
  have hsum0 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs0
  have hsum1 : Summable (fun n => LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr hterm1
  have hsum2 : Summable (fun n => LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs2).congr hterm2
  have hcomb :
      3 * (negLogDerivZeta (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re =
      (∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
          4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
          LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n)).re := by
    have hre : 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivZeta (σ : ℂ) +
        4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
        negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by simp
    rw [hre, negLogDerivZeta_eq_LSeries hs0, negLogDerivL_eq_LSeries χ hs1,
      negLogDerivZeta_eq_LSeries hs2]
    unfold LSeries
    rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1.mul_left 4)).tsum_add hsum2]
  rw [hcomb]
  have hsumm := ((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2
  have heq : (∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
      4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n)).re =
      ∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
      4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hsumm
  rw [heq]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow]
    have hfact : 3 * ((Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)) +
        4 * (χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ))) / (((n : ℝ) ^ σ : ℝ) : ℂ)) +
        (Λ n : ℂ) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) *
        (3 + 4 * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))) + (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    have hnorm2 : ‖(n : ℂ) ^ (-(2 * I * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn]
      have : (-(2 * I * (t : ℂ))).re = 0 := by simp
      rw [this, Real.rpow_zero]
    have hnorm1 : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn]
      have : (-(I * (t : ℂ))).re = 0 := by simp
      rw [this, Real.rpow_zero]
    rcases quadratic_apply_cases χ hsq n with h0 | h1 | hm1
    · rw [h0, zero_mul, mul_zero, add_zero]
      have hre := (abs_le.mp (Complex.abs_re_le_norm ((n : ℂ) ^ (-(2 * I * (t : ℂ)))))).1
      simp only [Complex.add_re, Complex.re_ofNat]
      linarith
    · set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        dsimp only [z]; rw [h1, one_mul, sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
        congr 1; ring
      have hzn : ‖z‖ ≤ 1 := by dsimp only [z]; rw [norm_mul, h1, norm_one, hnorm1, mul_one]
      rw [hz2]
      simpa using three_four_one_complex_nonneg hzn
    · set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        dsimp only [z]
        rw [hm1, neg_one_mul, neg_sq, sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
        congr 1; ring
      have hzn : ‖z‖ ≤ 1 := by dsimp only [z]; rw [norm_mul, hm1, norm_neg, norm_one, hnorm1, mul_one]
      rw [hz2]
      simpa using three_four_one_complex_nonneg hzn

lemma one_add_quadratic_re_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsumZ : Summable (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsumχ : Summable (LSeries.term (fun m => χ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  have hcomb : (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ (σ : ℂ)).re =
      (∑' n, (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ m * (Λ m : ℂ)) (σ : ℂ) n)).re := by
    rw [← Complex.add_re, negLogDerivZeta_eq_LSeries hs, negLogDerivL_eq_LSeries χ hs]
    unfold LSeries
    rw [← hsumZ.tsum_add hsumχ]
  rw [hcomb]
  have hmap := Complex.reCLM.map_tsum (hsumZ.add hsumχ)
  rw [← Complex.reCLM_apply, hmap]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow, Complex.reCLM_apply]
    have hfact : (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) * (1 + χ n) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    simp only [Complex.add_re, Complex.one_re]
    linarith [quadratic_apply_re_ge χ hsq n]

lemma four_char_re_nonneg {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] [NeZero (Nat.lcm d₁ d₂)]
    (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂)
    (hsq₁ : χ₁ ^ 2 = 1) (hsq₂ : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ₁ (σ : ℂ)).re +
        (negLogDerivL χ₂ (σ : ℂ)).re + (negLogDerivL (DirichletCharacter.mul χ₁ χ₂) (σ : ℂ)).re := by
  set ψ := DirichletCharacter.mul χ₁ χ₂
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsumZ : Summable (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsum1 : Summable (LSeries.term (fun m => χ₁ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ₁.LSeriesSummable_twist_vonMangoldt hs
  have hsum2 : Summable (LSeries.term (fun m => χ₂ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ₂.LSeriesSummable_twist_vonMangoldt hs
  have hsum3 : Summable (LSeries.term (fun m => ψ m * (Λ m : ℂ)) (σ : ℂ)) :=
    ψ.LSeriesSummable_twist_vonMangoldt hs
  have hcomb : (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ₁ (σ : ℂ)).re +
      (negLogDerivL χ₂ (σ : ℂ)).re + (negLogDerivL ψ (σ : ℂ)).re =
      (∑' n, (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ₁ m * (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ₂ m * (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => ψ m * (Λ m : ℂ)) (σ : ℂ) n)).re := by
    have hre : (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ₁ (σ : ℂ)).re +
        (negLogDerivL χ₂ (σ : ℂ)).re + (negLogDerivL ψ (σ : ℂ)).re =
        (negLogDerivZeta (σ : ℂ) + negLogDerivL χ₁ (σ : ℂ) +
        negLogDerivL χ₂ (σ : ℂ) + negLogDerivL ψ (σ : ℂ)).re := by simp
    rw [hre, negLogDerivZeta_eq_LSeries hs, negLogDerivL_eq_LSeries χ₁ hs,
      negLogDerivL_eq_LSeries χ₂ hs, negLogDerivL_eq_LSeries ψ hs]
    unfold LSeries
    rw [← hsumZ.tsum_add hsum1, ← (hsumZ.add hsum1).tsum_add hsum2,
      ← ((hsumZ.add hsum1).add hsum2).tsum_add hsum3]
  rw [hcomb]
  have hsumm := ((hsumZ.add hsum1).add hsum2).add hsum3
  have hmap := Complex.reCLM.map_tsum hsumm
  rw [← Complex.reCLM_apply, hmap]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow, Complex.reCLM_apply]
    have hfact : (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ₁ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ₂ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        ψ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) * (1 + χ₁ n + χ₂ n + ψ n) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    by_cases hcop : Nat.Coprime n (Nat.lcm d₁ d₂)
    · have hu : IsUnit (n : ZMod (Nat.lcm d₁ d₂)) := (ZMod.isUnit_iff_coprime n _).mpr hcop
      obtain ⟨u, hu'⟩ := hu
      have hψ_eq : ψ (n : ZMod (Nat.lcm d₁ d₂)) = χ₁ (n : ZMod d₁) * χ₂ (n : ZMod d₂) := by
        dsimp only [ψ, DirichletCharacter.mul]
        rw [← hu', MulChar.mul_apply,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (Nat.dvd_lcm_left d₁ d₂) u,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (Nat.dvd_lcm_right d₁ d₂) u,
          hu', ZMod.cast_natCast (Nat.dvd_lcm_left d₁ d₂), ZMod.cast_natCast (Nat.dvd_lcm_right d₁ d₂)]
      rw [hψ_eq]
      rcases quadratic_apply_cases χ₁ hsq₁ n with h1 | h1 | h1 <;>
        rcases quadratic_apply_cases χ₂ hsq₂ n with h2 | h2 | h2 <;>
        (simp [h1, h2]; try norm_num)
    · have hnu : ¬ IsUnit (n : ZMod (Nat.lcm d₁ d₂)) :=
        fun hu => hcop ((ZMod.isUnit_iff_coprime n _).mp hu)
      rw [MulChar.map_nonunit ψ hnu, add_zero]
      have hnotboth : ¬ Nat.Coprime n d₁ ∨ ¬ Nat.Coprime n d₂ := by
        by_contra hboth
        push Not at hboth
        exact hcop ((hboth.1.mul_right hboth.2).coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂))
      rcases hnotboth with hnc1 | hnc2
      · have hnu1 : ¬ IsUnit (n : ZMod d₁) := fun hu => hnc1 ((ZMod.isUnit_iff_coprime n d₁).mp hu)
        rw [MulChar.map_nonunit χ₁ hnu1]
        simp only [add_zero, Complex.add_re, Complex.one_re]
        linarith [quadratic_apply_re_ge χ₂ hsq₂ n]
      · have hnu2 : ¬ IsUnit (n : ZMod d₂) := fun hu => hnc2 ((ZMod.isUnit_iff_coprime n d₂).mp hu)
        rw [MulChar.map_nonunit χ₂ hnu2]
        simp only [add_zero, Complex.add_re, Complex.one_re]
        linarith [quadratic_apply_re_ge χ₁ hsq₁ n]

lemma mul_ne_one_of_primitive_ne_level {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂)
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive) (hsq₁ : χ₁ ^ 2 = 1) (hne : d₁ ≠ d₂) :
    DirichletCharacter.mul χ₁ χ₂ ≠ 1 := by
  have : NeZero (Nat.lcm d₁ d₂) := ⟨Nat.lcm_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  intro h1
  set ψ₁ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left d₁ d₂) χ₁
  set ψ₂ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right d₁ d₂) χ₂
  have hψ₁_sq : ψ₁ ^ 2 = 1 := by
    dsimp only [ψ₁]
    rw [← map_pow, hsq₁, map_one]
  have hmul : ψ₁ * ψ₂ = 1 := h1
  have heq : ψ₁ = ψ₂ := by
    calc ψ₁ = ψ₁ * 1 := (mul_one _).symm
      _ = ψ₁ * (ψ₁ * ψ₂) := by rw [hmul]
      _ = ψ₁ ^ 2 * ψ₂ := by rw [sq, mul_assoc]
      _ = ψ₂ := by rw [hψ₁_sq, one_mul]
  have hc1 : ψ₁.conductor = d₁ := by
    rw [DirichletCharacter.conductor_changeLevel, hp₁]
  have hc2 : ψ₂.conductor = d₂ := by
    rw [DirichletCharacter.conductor_changeLevel, hp₂]
  exact hne (by rw [← hc1, heq, hc2])

lemma landau_negLogDeriv_le_two_zeros {g : ℂ → ℂ} {s₀ ρ₁ ρ₂ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₁_mem : ρ₁ ∈ Metric.closedBall s₀ r) (hρ₁_zero : g ρ₁ = 0)
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall s₀ r) (hρ₂_zero : g ρ₂ = 0)
    (hρ_ne : ρ₁ ≠ ρ₂) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₁).re / R ^ 2 + (s₀ - ρ₂).re / R ^ 2 -
        (1 / (s₀ - ρ₁)).re - (1 / (s₀ - ρ₂)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have h1L : ρ₁ ∈ L := hL_cov ρ₁ hρ₁_mem hρ₁_zero
  have h2L : ρ₂ ∈ L := hL_cov ρ₂ hρ₂_mem hρ₂_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nn : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne0, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne0]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne0 hρR (hzeros ρ hρ_mem hρ_zero)
  have hsum_one : ∀ (l : List ℂ) (a : ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → a ∈ l → φ a ≤ (l.map φ).sum := by
    intro l a
    induction l with
    | nil => intro _ h; simp at h
    | cons x t ih =>
      intro hl hmem
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | ht
      · have htnn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun y hy => by
          obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hy
          exact hl ρ (List.mem_cons_of_mem _ hρt)
        linarith
      · have hxnn : 0 ≤ φ x := hl x (List.mem_cons_self ..)
        have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem x hρ)) ht
        linarith
  have hsum_two : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₁ ∈ l → ρ₂ ∈ l →
      φ ρ₁ + φ ρ₂ ≤ (l.map φ).sum := by
    intro l
    induction l with
    | nil => intro _ h1 _; simp at h1
    | cons x t ih =>
      intro hl h1 h2
      simp only [List.map_cons, List.sum_cons]
      have hlt : ∀ ρ ∈ t, 0 ≤ φ ρ := fun ρ hρ => hl ρ (List.mem_cons_of_mem x hρ)
      rcases List.mem_cons.mp h1 with rfl | h1t
      · rcases List.mem_cons.mp h2 with heq | h2t
        · exact absurd heq.symm hρ_ne
        · linarith [hsum_one t ρ₂ hlt h2t]
      · rcases List.mem_cons.mp h2 with rfl | h2t
        · linarith [hsum_one t ρ₁ hlt h1t]
        · have hxnn : 0 ≤ φ x := hl x (List.mem_cons_self ..)
          linarith [ih hlt h1t h2t]
  have hpair := hsum_two L hφ_nn h1L h2L
  have hφ_eq : ∀ ρ : ℂ, φ ρ = (1 / (s₀ - ρ)).re - (s₀ - ρ).re / R ^ 2 := fun ρ => by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ)).re = (s₀ - ρ).re / ‖s₀ - ρ‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  rw [hφ_eq ρ₁, hφ_eq ρ₂] at hpair
  linarith

-- ============================================================================
-- Part 3: Landau-Page Zero-Free Region (all 3 cases + B construction)
-- ============================================================================

def lpC0 : ℝ := max (8 * blockC) 80

lemma lpC0_ge_80 : (80 : ℝ) ≤ lpC0 := le_max_right _ _

lemma lpC0_ge_8blockC : 8 * blockC ≤ lpC0 := le_max_left _ _

def lpK : ℝ := 10 * (604 + 20 * Real.log lpC0)

lemma lpK_ge_6040 : (6040 : ℝ) ≤ lpK := by
  have hlog : 0 ≤ Real.log lpC0 := Real.log_nonneg (by linarith [lpC0_ge_80])
  unfold lpK; linarith

lemma lp_log_budget {L : ℝ} (hL : 2 < L) :
    7 + 40 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) < lpK * L / 4 := by
  have hKpos : 0 < lpK := by linarith [lpK_ge_6040]
  have hlog1000 : Real.log (1000 : ℝ) ≤ 10 := by
    have hpow : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1000) hpow
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast at h1; linarith
  have hlogK : Real.log lpK ≤ 10 + lpK / 1000 := by
    have heq : lpK = 1000 * (lpK / 1000) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have hsub := Real.log_le_sub_one_of_pos (show 0 < lpK / 1000 by positivity)
    linarith
  have hlogC0_nn : 0 ≤ Real.log lpC0 := Real.log_nonneg (by linarith [lpC0_ge_80])
  have hstep1 : 7 + 40 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) ≤
      (807 + 40 * Real.log lpC0) + (2 / 25 : ℝ) * lpK + 200 * L := by
    linarith
  have hstep2 : (807 + 40 * Real.log lpC0) + (2 / 25 : ℝ) * lpK + 200 * L <
      (604 + 20 * Real.log lpC0) * L + (1 / 25 : ℝ) * lpK * L := by
    nlinarith [hlogC0_nn, hKpos]
  have hstep3 : (604 + 20 * Real.log lpC0) * L + (1 / 25 : ℝ) * lpK * L =
      (7 / 50 : ℝ) * lpK * L := by
    unfold lpK; ring
  nlinarith [hKpos, hL]

lemma lp_M_ge_one {X : ℝ} (hX : 1 ≤ X) : (1 : ℝ) ≤ lpC0 * lpK ^ 2 * X ^ 5 := by
  have h1 : (1 : ℝ) ≤ lpC0 := by linarith [lpC0_ge_80]
  have h2 : (1 : ℝ) ≤ lpK ^ 2 := by have := lpK_ge_6040; nlinarith
  have h3 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX
  have h12 : (1 : ℝ) ≤ lpC0 * lpK ^ 2 := by nlinarith
  nlinarith

lemma lp_log_M {X : ℝ} (hX : 0 < X) :
    Real.log (lpC0 * lpK ^ 2 * X ^ 5) = Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log X := by
  have hC0 : 0 < lpC0 := by linarith [lpC0_ge_80]
  have hK : 0 < lpK := by linarith [lpK_ge_6040]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hC0.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast; ring

lemma lp_character_ball_setup {N Q : ℕ} [NeZero N] (hQ : 2 ≤ Q) (hN : N ≤ Q * Q)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T t : ℝ} (hT : 2 ≤ T)
    (ht : |t| ≤ 2 * (T + 1)) :
    let X : ℝ := (Q : ℝ) * (T + 4)
    let L : ℝ := Real.log X
    let σ : ℝ := 1 + 1 / (lpK * L)
    let s₀ : ℂ := (σ : ℂ) + I * (t : ℂ)
    let M : ℝ := lpC0 * lpK ^ 2 * X ^ 5
    0 < X ∧ 1 ≤ M ∧ AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall s₀ (1 / 2)) ∧
      χ.LFunction s₀ ≠ 0 ∧
      (∀ z ∈ Metric.closedBall s₀ (1 / 2), ‖χ.LFunction z‖ ≤ M * ‖χ.LFunction s₀‖) ∧
      (∀ ρ ∈ Metric.closedBall s₀ (1 / 4), χ.LFunction ρ = 0 → ρ.re ≤ s₀.re) := by
  intro X L σ s₀ M
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX_ge12 : (12 : ℝ) ≤ X := by dsimp only [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < X := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  have hL_le_X : L ≤ X := (Real.log_le_sub_one_of_pos hX_pos).trans (by linarith)
  have hK_ge : (6040 : ℝ) ≤ lpK := lpK_ge_6040
  have hK_pos : 0 < lpK := by linarith
  have hC0_pos : 0 < lpC0 := by linarith [lpC0_ge_80]
  have hbc_pos : 0 < blockC := by linarith [one_le_blockC]
  set δ := 1 / (lpK * L)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  have hσ2 : σ ≤ 5 / 4 := by dsimp only [σ]; linarith
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_nz : χ.LFunction s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by rw [hs₀_re]; linarith)
  have hAn : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall s₀ (1 / 2)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (Set.subset_univ _)
  have hM_ge1 : 1 ≤ M := lp_M_ge_one (by linarith)
  refine ⟨hX_pos, hM_ge1, hAn, hs₀_nz, ?_, ?_⟩
  · intro z hz
    have htop := norm_LFunction_le_closedBall χ hχ hσ1 hσ2 hz
    have hinv := norm_inv_LFunction_le χ hσ1 t
    have hσ_sub : σ - 1 = δ := by dsimp only [σ, δ]; ring
    rw [hσ_sub] at hinv
    have hinv2 : ‖1 / χ.LFunction s₀‖ ≤ 2 / δ := hinv.trans (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
    have h4t : 4 + |t| ≤ 2 * (T + 4) := by linarith
    have hN_le : (N : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (N : ℝ) ≤ ((Q * Q : ℕ) : ℝ) := by exact_mod_cast hN
      simpa [sq] using this
    have hN2 : (N : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 := by
      calc (N : ℝ) ^ 2 ≤ ((Q : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
        _ = (Q : ℝ) ^ 4 := by ring
    have hprod_le : blockC * (4 + |t|) * (N : ℝ) ^ 2 * (2 / δ) ≤ M := by
      have h1 : 2 / δ = 2 * lpK * L := by dsimp only [δ]; field_simp [hL_pos.ne']
      rw [h1]
      have hQ4 : (Q : ℝ) ^ 4 * (T + 4) ≤ X ^ 4 := by
        dsimp only [X]
        have hT4_3 : (1 : ℝ) ≤ (T + 4) ^ 3 := one_le_pow₀ (by linarith)
        have : (Q : ℝ) ^ 4 * (T + 4) * 1 ≤ (Q : ℝ) ^ 4 * (T + 4) * (T + 4) ^ 3 :=
          mul_le_mul_of_nonneg_left hT4_3 (by positivity)
        linarith [show (Q : ℝ) ^ 4 * (T + 4) * (T + 4) ^ 3 = ((Q : ℝ) * (T + 4)) ^ 4 by ring]
      have hK_le : lpK ≤ lpK ^ 2 := by nlinarith
      have h4b : 4 * blockC ≤ lpC0 := by linarith [lpC0_ge_8blockC, one_le_blockC]
      calc blockC * (4 + |t|) * (N : ℝ) ^ 2 * (2 * lpK * L)
          ≤ blockC * (2 * (T + 4)) * (Q : ℝ) ^ 4 * (2 * lpK * L) := by gcongr
        _ = (4 * blockC) * lpK * ((Q : ℝ) ^ 4 * (T + 4)) * L := by ring
        _ ≤ lpC0 * lpK ^ 2 * X ^ 4 * X := by gcongr
        _ = M := by dsimp only [M]; ring
    have hdiv : ‖χ.LFunction z‖ / ‖χ.LFunction s₀‖ ≤ M := by
      rw [← norm_div, show χ.LFunction z / χ.LFunction s₀ = χ.LFunction z * (1 / χ.LFunction s₀) by ring,
        norm_mul]
      exact (mul_le_mul htop hinv2 (norm_nonneg _) (by positivity)).trans hprod_le
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₀_nz)).mp hdiv
  · intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by rw [hs₀_re] at hgt; linarith) hρ0

lemma lp_negLogDerivL_bound {N Q : ℕ} [NeZero N] (hQ : 2 ≤ Q) (hN : N ≤ Q * Q)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T t : ℝ} (hT : 2 ≤ T)
    (ht : |t| ≤ 2 * (T + 1)) :
    (negLogDerivL χ (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log ((Q : ℝ) * (T + 4))) := by
  obtain ⟨hX_pos, hM_ge1, hAn, hs₀_nz, hbd, hzeros⟩ := lp_character_ball_setup hQ hN χ hχ hT ht
  have hland := landau_negLogDeriv_le (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₀_nz hbd hzeros
  unfold negLogDerivL
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8, lp_log_M hX_pos] at hland
  exact hland

lemma lp_negLogDerivL_bound_one_zero {N Q : ℕ} [NeZero N] (hQ : 2 ≤ Q) (hN : N ≤ Q * Q)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T t : ℝ} (hT : 2 ≤ T)
    (ht : |t| ≤ 2 * (T + 1)) {ρ : ℂ}
    (hρ_mem : ρ ∈ Metric.closedBall (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)) (1 / 4))
    (hρ_zero : χ.LFunction ρ = 0) :
    (negLogDerivL χ (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log ((Q : ℝ) * (T + 4))) + 1 -
        (1 / ((((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)) - ρ)).re := by
  obtain ⟨hX_pos, hM_ge1, hAn, hs₀_nz, hbd, hzeros⟩ := lp_character_ball_setup hQ hN χ hχ hT ht
  set s₀ : ℂ := ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)
  have hland := landau_negLogDeriv_le_one_zero (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₀_nz hbd hzeros hρ_mem hρ_zero
  have herr : (s₀ - ρ).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hρ_mem
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (ρ - s₀)).trans hρ_mem)).1
    rw [Complex.sub_re] at hre ⊢
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
  unfold negLogDerivL
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8, lp_log_M hX_pos] at hland
  linarith

lemma lp_negLogDerivL_bound_two_zeros {N Q : ℕ} [NeZero N] (hQ : 2 ≤ Q) (hN : N ≤ Q * Q)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T : ℝ} (hT : 2 ≤ T)
    {ρ₁ ρ₂ : ℂ}
    (hρ₁_mem : ρ₁ ∈ Metric.closedBall ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) (1 / 4))
    (hρ₁_zero : χ.LFunction ρ₁ = 0)
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) (1 / 4))
    (hρ₂_zero : χ.LFunction ρ₂ = 0)
    (hρ_ne : ρ₁ ≠ ρ₂) :
    (negLogDerivL χ ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ)).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log ((Q : ℝ) * (T + 4))) + 2 -
        (1 / (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) - ρ₁)).re -
        (1 / (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) - ρ₂)).re := by
  obtain ⟨hX_pos, hM_ge1, hAn, hs₀_nz, hbd, hzeros⟩ :=
    lp_character_ball_setup hQ hN χ hχ hT (t := 0) (by simp; linarith)
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hAn hs₀_nz hbd hzeros
  set s₀ : ℂ := ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ)
  have hland := landau_negLogDeriv_le_two_zeros (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₀_nz hbd hzeros hρ₁_mem hρ₁_zero hρ₂_mem hρ₂_zero hρ_ne
  have herr1 : (s₀ - ρ₁).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hρ₁_mem
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (ρ₁ - s₀)).trans hρ₁_mem)).1
    rw [Complex.sub_re] at hre ⊢
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
  have herr2 : (s₀ - ρ₂).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hρ₂_mem
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (ρ₂ - s₀)).trans hρ₂_mem)).1
    rw [Complex.sub_re] at hre ⊢
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
  unfold negLogDerivL
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8, lp_log_M hX_pos] at hland
  linarith

lemma lp_negLogDerivZetaReg_bound {Q : ℕ} (hQ : 2 ≤ Q) {T γ : ℝ} (hT : 2 ≤ T)
    (hγ : |γ| ≤ T + 1) :
    (negLogDerivZeta (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + 2 * I * (γ : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log ((Q : ℝ) * (T + 4))) +
        (1 / (lpK * Real.log ((Q : ℝ) * (T + 4)))) /
          ((1 / (lpK * Real.log ((Q : ℝ) * (T + 4)))) ^ 2 + 4 * γ ^ 2) := by
  set L := Real.log ((Q : ℝ) * (T + 4))
  set δ := 1 / (lpK * L)
  set σ := 1 + δ
  set s₂ : ℂ := (σ : ℂ) + 2 * I * (γ : ℂ)
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  set X : ℝ := (Q : ℝ) * (T + 4)
  have hX_ge12 : (12 : ℝ) ≤ X := by dsimp only [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < X := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  have hL_le_X : L ≤ X := (Real.log_le_sub_one_of_pos hX_pos).trans (by linarith)
  have hK_ge : (6040 : ℝ) ≤ lpK := lpK_ge_6040
  have hK_pos : 0 < lpK := by linarith
  have hC0_pos : 0 < lpC0 := by linarith [lpC0_ge_80]
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  have hσ2 : σ ≤ 5 / 4 := by dsimp only [σ]; linarith
  have hs₂_re : s₂.re = σ := by simp [s₂]
  have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
  have hs₂_ne1 : s₂ ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs₂_re, Complex.one_re] at this; linarith
  have hs₂_nz_zeta : riemannZeta s₂ ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re]; linarith)
  have hs₂_nz : zetaReg s₂ ≠ 0 := by
    rw [zetaReg_eq_mul_riemannZeta (by rw [hs₂_re]; linarith) hs₂_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hs₂_ne1) hs₂_nz_zeta
  have hAn : AnalyticOnNhd ℂ zetaReg (Metric.closedBall s₂ (1 / 2)) := by
    refine (differentiableOn_zetaReg.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz)).1
    rw [Complex.sub_re, hs₂_re] at hre
    change 0 < z.re; linarith
  set M : ℝ := lpC0 * lpK ^ 2 * X ^ 5
  have hM_ge1 : 1 ≤ M := lp_M_ge_one (by linarith)
  have hbd : ∀ z ∈ Metric.closedBall s₂ (1 / 2), ‖zetaReg z‖ ≤ M * ‖zetaReg s₂‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz)
    have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₂)).trans hz)
    rw [Complex.sub_re, hs₂_re] at hre_diff
    rw [Complex.sub_im, hs₂_im] at him_diff
    have hz_strip := norm_zetaReg_le_strip (by linarith : 1 / 2 ≤ z.re) (by linarith : z.re ≤ 2)
    have hzim : |z.im| + 4 ≤ 2 * (T + 4) := by
      have htri : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by
        simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos two_pos]
      linarith [abs_le.mpr him_diff]
    have hz_top : ‖zetaReg z‖ ≤ 40 * (T + 4) ^ 2 := by
      have hsq : (|z.im| + 4) ^ 2 ≤ (2 * (T + 4)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hzim 2
      linarith [show 10 * (2 * (T + 4)) ^ 2 = 40 * (T + 4) ^ 2 by ring]
    have hs₂_eq : s₂ = (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ) := by dsimp only [s₂]; push_cast; ring
    have hinv_zeta : ‖1 / riemannZeta s₂‖ ≤ 2 / δ := by
      rw [hs₂_eq]
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 (2 * γ)
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      exact (h.2.1.trans h.2.2).trans (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
    have hsub_ge : δ ≤ ‖s₂ - 1‖ := by
      have h := Complex.abs_re_le_norm (s₂ - 1)
      rw [Complex.sub_re, hs₂_re, Complex.one_re, show σ - 1 = δ by dsimp only [σ]; ring,
        abs_of_pos hδ_pos] at h
      exact h
    have hinv_sub : ‖1 / (s₂ - 1)‖ ≤ 1 / δ := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hδ_pos hsub_ge
    have hinv_reg : ‖1 / zetaReg s₂‖ ≤ 2 / δ ^ 2 := by
      rw [zetaReg_eq_mul_riemannZeta (by rw [hs₂_re]; linarith) hs₂_ne1,
        show (1 : ℂ) / ((s₂ - 1) * riemannZeta s₂) = (1 / (s₂ - 1)) * (1 / riemannZeta s₂) by
          rw [div_mul_div_comm, one_mul],
        norm_mul]
      calc ‖1 / (s₂ - 1)‖ * ‖1 / riemannZeta s₂‖
          ≤ (1 / δ) * (2 / δ) := mul_le_mul hinv_sub hinv_zeta (norm_nonneg _) (by positivity)
        _ = 2 / δ ^ 2 := by ring
    have hprod_le : 40 * (T + 4) ^ 2 * (2 / δ ^ 2) ≤ M := by
      have h1 : 2 / δ ^ 2 = 2 * lpK ^ 2 * L ^ 2 := by dsimp only [δ]; field_simp [hL_pos.ne']
      rw [h1]
      have hT4X : T + 4 ≤ X := by dsimp only [X]; nlinarith
      have hT42 : (T + 4) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hT4X 2
      have hL2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_X 2
      have hX45 : X ^ 4 ≤ X ^ 5 := by
        have : X ^ 4 * 1 ≤ X ^ 4 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [show X ^ 4 * X = X ^ 5 by ring]
      have h80 : (80 : ℝ) ≤ lpC0 := lpC0_ge_80
      calc 40 * (T + 4) ^ 2 * (2 * lpK ^ 2 * L ^ 2)
          = 80 * lpK ^ 2 * ((T + 4) ^ 2 * L ^ 2) := by ring
        _ ≤ lpC0 * lpK ^ 2 * (X ^ 2 * X ^ 2) := by gcongr
        _ = lpC0 * lpK ^ 2 * X ^ 4 := by ring
        _ ≤ M := by dsimp only [M]; gcongr
    have hdiv : ‖zetaReg z‖ / ‖zetaReg s₂‖ ≤ M := by
      rw [← norm_div, show zetaReg z / zetaReg s₂ = zetaReg z * (1 / zetaReg s₂) by ring, norm_mul]
      exact (mul_le_mul hz_top hinv_reg (norm_nonneg _) (by positivity)).trans hprod_le
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₂_nz)).mp hdiv
  have hzeros : ∀ ρ ∈ Metric.closedBall s₂ (1 / 4), zetaReg ρ = 0 → ρ.re ≤ s₂.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    have hρ1 : 1 < ρ.re := by rw [hs₂_re] at hgt; linarith
    have hρne : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    rw [zetaReg_eq_mul_riemannZeta (by linarith) hρne] at hρ0
    exact mul_ne_zero (sub_ne_zero.mpr hρne) (riemannZeta_ne_zero_of_one_le_re hρ1.le) hρ0
  have hland := landau_negLogDeriv_le (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₂_nz hbd hzeros
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8, lp_log_M hX_pos] at hland
  have hrel := negLogDerivZetaReg_eq_sub_pole (by rw [hs₂_re]; linarith) hs₂_ne1 hs₂_nz_zeta
  have hpole_re : (1 / (s₂ - 1)).re = δ / (δ ^ 2 + 4 * γ ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    have hre1 : (s₂ - 1).re = δ := by rw [Complex.sub_re, hs₂_re, Complex.one_re]; dsimp only [σ]; ring
    have him1 : (s₂ - 1).im = 2 * γ := by rw [Complex.sub_im, hs₂_im, Complex.one_im, sub_zero]
    rw [hre1, him1]; ring
  have hzeta_re : (negLogDerivZeta s₂).re = (negLogDerivZetaReg s₂).re + (1 / (s₂ - 1)).re := by
    unfold negLogDerivZeta
    have h1 := congrArg Complex.re hrel
    rw [Complex.sub_re] at h1
    linarith
  rw [hzeta_re, hpole_re]
  unfold negLogDerivZetaReg
  linarith

def lpC : ℝ := 1 / (15 * lpK)

lemma lpC_pos : 0 < lpC := by
  unfold lpC; have := lpK_ge_6040; positivity

lemma lpC_le_quarter : lpC ≤ 1 / 4 := by
  unfold lpC; rw [div_le_div_iff₀ (by linarith [lpK_ge_6040]) (by norm_num)]
  linarith [lpK_ge_6040]

lemma zeroFree_of_sq_ne_one {d Q : ℕ} [NeZero d] (hQ : 2 ≤ Q) (hdQ : d ≤ Q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (hsq : χ ^ 2 ≠ 1) {T : ℝ} (hT : 2 ≤ T)
    {s : ℂ} (hre : 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (him : |s.im| ≤ T + 1) :
    χ.LFunction s ≠ 0 := by
  intro hz
  have hlt1 : s.re < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hge hz
  set L := Real.log ((Q : ℝ) * (T + 4))
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX_ge12 : (12 : ℝ) ≤ (Q : ℝ) * (T + 4) := by nlinarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < (Q : ℝ) * (T + 4) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  set δ := 1 / (lpK * L)
  have hK_ge := lpK_ge_6040
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set σ := 1 + δ
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  set γ := s.im
  set β := s.re
  have h1mβ : 1 - β ≤ δ / 15 := by
    have heq : lpC / L = δ / 15 := by unfold lpC; dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have hdQQ : d ≤ Q * Q := hdQ.trans (Nat.le_mul_self Q)
  have hs_mem : s ∈ Metric.closedBall ((σ : ℂ) + I * (γ : ℂ)) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - ((σ : ℂ) + I * (γ : ℂ)) = (((β - σ : ℝ) : ℂ)) :=
      Complex.ext (by simp [β]) (by simp [γ])
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [σ]; linarith)]
    have hδ_le : δ ≤ 1 / 16 := by
      dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp only [σ]; linarith
  have hb0 : (negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hsub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hsub] at h
  have hb1 := lp_negLogDerivL_bound_one_zero hQ hdQQ χ hχ hT (by linarith [abs_nonneg γ] : |γ| ≤ 2 * (T + 1)) hs_mem hz
  have hb2 := lp_negLogDerivL_bound hQ hdQQ (χ ^ 2) hsq hT (by rw [abs_mul, abs_of_pos two_pos]; linarith : |2 * γ| ≤ 2 * (T + 1))
  have hre_inv : (1 / (((σ : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (σ - β) := by
    have hdiff : ((σ : ℂ) + I * (γ : ℂ)) - s = (((σ - β : ℝ) : ℂ)) :=
      Complex.ext (by simp [β]) (by simp [γ])
    rw [hdiff, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre_inv] at hb1
  have h341 := three_four_one_zeta_negLogDerivL_re_nonneg χ hσ1 γ
  have h2eq : (σ : ℂ) + 2 * I * (γ : ℂ) = (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ) := by push_cast; ring
  rw [h2eq] at h341
  have hbud := lp_log_budget hL_gt2
  have hKL : lpK * L = 1 / δ := by dsimp only [δ]; field_simp [hL_pos.ne']
  rw [hKL] at hbud
  have hσβ_pos : 0 < σ - β := by dsimp only [σ]; linarith
  have hσβ_le : σ - β ≤ (16 / 15 : ℝ) * δ := by dsimp only [σ]; linarith
  have h4ge : 15 / (4 * δ) ≤ 4 / (σ - β) := by
    rw [div_le_div_iff₀ (by positivity) hσβ_pos]; linarith
  have hcomb : 4 / (σ - β) < 13 / (4 * δ) := by
    have h4eq : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
    have h3eq : 3 * (1 / δ) + (1 / δ) / 4 = 13 / (4 * δ) := by ring
    change (negLogDerivL χ ((σ : ℂ) + I * (γ : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) + 1 - 1 / (σ - β) at hb1
    change (negLogDerivL (χ ^ 2) ((σ : ℂ) + I * ((2 * γ : ℝ) : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) at hb2
    linarith
  have : 15 / (4 * δ) < 13 / (4 * δ) := lt_of_le_of_lt h4ge hcomb
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this
  linarith

lemma zeroFree_of_sq_eq_one_im_ne_zero {d Q : ℕ} [NeZero d] (hQ : 2 ≤ Q) (hdQ : d ≤ Q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) {T : ℝ} (hT : 2 ≤ T)
    {s : ℂ} (hre : 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re)
    (him : |s.im| ≤ T + 1) (him0 : s.im ≠ 0) :
    χ.LFunction s ≠ 0 := by
  intro hz
  have hlt1 : s.re < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hge hz
  set L := Real.log ((Q : ℝ) * (T + 4))
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX_ge12 : (12 : ℝ) ≤ (Q : ℝ) * (T + 4) := by nlinarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < (Q : ℝ) * (T + 4) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  set δ := 1 / (lpK * L)
  have hK_ge := lpK_ge_6040
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 16 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set σ := 1 + δ
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  set γ := s.im
  set β := s.re
  have h1mβ : 1 - β ≤ δ / 15 := by
    have heq : lpC / L = δ / 15 := by unfold lpC; dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have hdQQ : d ≤ Q * Q := hdQ.trans (Nat.le_mul_self Q)
  have hb0 : (negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hsub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hsub] at h
  have hbud := lp_log_budget hL_gt2
  have hKL : lpK * L = 1 / δ := by dsimp only [δ]; field_simp [hL_pos.ne']
  rw [hKL] at hbud
  by_cases hγ_big : δ / 2 < |γ|
  · -- Subcase 2a: |γ| > δ / 2, use 3-4-1 with zetaReg
    have hs_mem : s ∈ Metric.closedBall ((σ : ℂ) + I * (γ : ℂ)) (1 / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : s - ((σ : ℂ) + I * (γ : ℂ)) = (((β - σ : ℝ) : ℂ)) :=
        Complex.ext (by simp [β]) (by simp [γ])
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [σ]; linarith)]
      dsimp only [σ]; linarith
    have hb1 := lp_negLogDerivL_bound_one_zero hQ hdQQ χ hχ hT
      (by linarith [abs_nonneg γ] : |γ| ≤ 2 * (T + 1)) hs_mem hz
    have hre_inv : (1 / (((σ : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (σ - β) := by
      have hdiff : ((σ : ℂ) + I * (γ : ℂ)) - s = (((σ - β : ℝ) : ℂ)) :=
        Complex.ext (by simp [β]) (by simp [γ])
      rw [hdiff, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre_inv] at hb1
    have hb2 := lp_negLogDerivZetaReg_bound hQ hT him
    have hpole_le : δ / (δ ^ 2 + 4 * γ ^ 2) ≤ 1 / (2 * δ) := by
      have hγsq : δ ^ 2 < 4 * γ ^ 2 := by
        have h1 : (δ / 2) ^ 2 < |γ| ^ 2 := by nlinarith
        rw [sq_abs] at h1; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h341 := three_four_one_zeta_quadratic_re_nonneg χ hsq hσ1 γ
    have hσβ_pos : 0 < σ - β := by dsimp only [σ]; linarith
    have hσβ_le : σ - β ≤ (16 / 15 : ℝ) * δ := by dsimp only [σ]; linarith
    have h4ge : 15 / (4 * δ) ≤ 4 / (σ - β) := by
      rw [div_le_div_iff₀ (by positivity) hσβ_pos]; linarith
    have hcomb : 4 / (σ - β) < 15 / (4 * δ) := by
      have h4eq : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
      have hsum : 3 * (1 / δ) + 1 / (2 * δ) + (1 / δ) / 4 = 15 / (4 * δ) := by ring
      change (negLogDerivL χ ((σ : ℂ) + I * (γ : ℂ))).re ≤
        8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) + 1 - 1 / (σ - β) at hb1
      change (negLogDerivZeta ((σ : ℂ) + 2 * I * (γ : ℂ))).re ≤
        8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) + δ / (δ ^ 2 + 4 * γ ^ 2) at hb2
      linarith
    linarith
  · -- Subcase 2b: 0 < |γ| ≤ δ / 2, use ζ(σ) L(σ, χ) with conjugate pair ρ, conj ρ
    push Not at hγ_big
    have hconj_zero : χ.LFunction (starRingEnd ℂ s) = 0 := by
      rw [LFunction_conj_of_sq_eq_one χ hχ hsq s, hz, map_zero]
    have hne_conj : s ≠ starRingEnd ℂ s := by
      intro heq
      have := congrArg Complex.im heq
      simp only [Complex.conj_im] at this
      exact him0 (by linarith)
    have hdist_s : ‖s - (σ : ℂ)‖ ≤ 1 / 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [abs_of_neg (by dsimp only [σ]; linarith)]
      dsimp only [σ]; linarith
    have hs_mem : s ∈ Metric.closedBall (σ : ℂ) (1 / 4) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist_s
    have hsc_mem : starRingEnd ℂ s ∈ Metric.closedBall (σ : ℂ) (1 / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : starRingEnd ℂ s - (σ : ℂ) = starRingEnd ℂ (s - (σ : ℂ)) := by simp
      rw [this, Complex.norm_conj]; exact hdist_s
    have hb2z := lp_negLogDerivL_bound_two_zeros hQ hdQQ χ hχ hT hs_mem hz hsc_mem hconj_zero hne_conj
    have hone := one_add_quadratic_re_nonneg χ hsq hσ1
    have hre1 : (1 / ((σ : ℂ) - s)).re = (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      have h1 : ((σ : ℂ) - s).re = σ - β := by simp [β]
      have h2 : ((σ : ℂ) - s).im = -γ := by simp [γ]
      rw [h1, h2]; ring
    have hre2 : (1 / ((σ : ℂ) - starRingEnd ℂ s)).re = (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      have h1 : ((σ : ℂ) - starRingEnd ℂ s).re = σ - β := by simp [β]
      have h2 : ((σ : ℂ) - starRingEnd ℂ s).im = γ := by simp [γ]
      rw [h1, h2]; ring
    rw [hre1, hre2] at hb2z
    have hlog_nn : 0 ≤ Real.log lpC0 + 2 * Real.log lpK + 5 * L := by
      have h1 : 0 ≤ Real.log lpC0 := Real.log_nonneg (by linarith [lpC0_ge_80])
      have h2 : 0 ≤ Real.log lpK := Real.log_nonneg (by linarith [lpK_ge_6040])
      linarith
    have hub : 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) < 5 / (4 * δ) := by
      have h2eq : (σ - β) / ((σ - β) ^ 2 + γ ^ 2) + (σ - β) / ((σ - β) ^ 2 + γ ^ 2) =
          2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by ring
      have hsum : 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) := by ring
      change (negLogDerivL χ (σ : ℂ)).re ≤
        8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) + 2 -
          (σ - β) / ((σ - β) ^ 2 + γ ^ 2) - (σ - β) / ((σ - β) ^ 2 + γ ^ 2) at hb2z
      linarith
    have hx_lo : δ ≤ σ - β := by dsimp only [σ]; linarith
    have hx_hi : σ - β ≤ (16 / 15 : ℝ) * δ := by dsimp only [σ]; linarith
    have hγsq : γ ^ 2 ≤ (1 / 4 : ℝ) * δ ^ 2 := by
      have h1 : |γ| ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [abs_nonneg γ]
      rw [sq_abs] at h1; linarith
    have hden_pos : 0 < (σ - β) ^ 2 + γ ^ 2 := by positivity
    have hden_le : (σ - β) ^ 2 + γ ^ 2 ≤ (1249 / 900 : ℝ) * δ ^ 2 := by
      have h1 : (σ - β) ^ 2 ≤ ((16 / 15 : ℝ) * δ) ^ 2 := by nlinarith
      linarith [show ((16 / 15 : ℝ) * δ) ^ 2 + (1 / 4 : ℝ) * δ ^ 2 = (1249 / 900 : ℝ) * δ ^ 2 by ring]
    have hlb : 5 / (4 * δ) ≤ 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith
    linarith

lemma landau_two_real_zeros_contradiction {d₁ d₂ Q : ℕ} [NeZero d₁] [NeZero d₂]
    (hQ : 2 ≤ Q) (hd₁Q : d₁ ≤ Q) (hd₂Q : d₂ ≤ Q) (hne : d₁ ≠ d₂)
    (χ₁ : DirichletCharacter ℂ d₁) (hp₁ : χ₁.IsPrimitive) (hχ₁ : χ₁ ≠ 1) (hsq₁ : χ₁ ^ 2 = 1)
    (χ₂ : DirichletCharacter ℂ d₂) (hp₂ : χ₂.IsPrimitive) (hχ₂ : χ₂ ≠ 1) (hsq₂ : χ₂ ^ 2 = 1)
    {T : ℝ} (hT : 2 ≤ T)
    {β₁ β₂ : ℝ}
    (hβ₁ : 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ β₁) (hz₁ : χ₁.LFunction (β₁ : ℂ) = 0)
    (hβ₂ : 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ β₂) (hz₂ : χ₂.LFunction (β₂ : ℂ) = 0) :
    False := by
  have : NeZero (Nat.lcm d₁ d₂) := ⟨Nat.lcm_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  have hβ₁_lt : β₁ < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₁ (.inl hχ₁) (by simpa using hge) hz₁
  have hβ₂_lt : β₂ < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₂ (.inl hχ₂) (by simpa using hge) hz₂
  set L := Real.log ((Q : ℝ) * (T + 4))
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX_ge12 : (12 : ℝ) ≤ (Q : ℝ) * (T + 4) := by nlinarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < (Q : ℝ) * (T + 4) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  set δ := 1 / (lpK * L)
  have hK_ge := lpK_ge_6040
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 16 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set σ := 1 + δ
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  have h1mβ₁ : 1 - β₁ ≤ δ / 15 := by
    have heq : lpC / L = δ / 15 := by unfold lpC; dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have h1mβ₂ : 1 - β₂ ≤ δ / 15 := by
    have heq : lpC / L = δ / 15 := by unfold lpC; dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have hmem₁ : (β₁ : ℂ) ∈ Metric.closedBall ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : (β₁ : ℂ) - ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) = (((β₁ - σ : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [σ]; linarith)]
    dsimp only [σ]; linarith
  have hmem₂ : (β₂ : ℂ) ∈ Metric.closedBall ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : (β₂ : ℂ) - ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) = (((β₂ - σ : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [σ]; linarith)]
    dsimp only [σ]; linarith
  have hb0 : (negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hsub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hsub] at h
  have hb1 := lp_negLogDerivL_bound_one_zero hQ (hd₁Q.trans (Nat.le_mul_self Q)) χ₁ hχ₁ hT
    (by simp; linarith : |(0 : ℝ)| ≤ 2 * (T + 1)) hmem₁ hz₁
  have hb2 := lp_negLogDerivL_bound_one_zero hQ (hd₂Q.trans (Nat.le_mul_self Q)) χ₂ hχ₂ hT
    (by simp; linarith : |(0 : ℝ)| ≤ 2 * (T + 1)) hmem₂ hz₂
  have hmul_ne1 : DirichletCharacter.mul χ₁ χ₂ ≠ 1 :=
    mul_ne_one_of_primitive_ne_level χ₁ χ₂ hp₁ hp₂ hsq₁ hne
  have hlcm_le : Nat.lcm d₁ d₂ ≤ Q * Q :=
    (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos d₁) (NeZero.pos d₂)) (Nat.lcm_dvd_mul d₁ d₂)).trans
      (Nat.mul_le_mul hd₁Q hd₂Q)
  have hb12 := lp_negLogDerivL_bound hQ hlcm_le (DirichletCharacter.mul χ₁ χ₂) hmul_ne1 hT
    (by simp; linarith : |(0 : ℝ)| ≤ 2 * (T + 1))
  have hsimp0 : (σ : ℂ) + I * ((0 : ℝ) : ℂ) = (σ : ℂ) := by simp
  rw [hsimp0] at hb1 hb2 hb12
  have hre1 : (1 / ((σ : ℂ) - (β₁ : ℂ))).re = 1 / (σ - β₁) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : (1 / ((σ : ℂ) - (β₂ : ℂ))).re = 1 / (σ - β₂) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at hb1
  rw [hre2] at hb2
  have hfour := four_char_re_nonneg χ₁ χ₂ hsq₁ hsq₂ hσ1
  have hbud := lp_log_budget hL_gt2
  have hKL : lpK * L = 1 / δ := by dsimp only [δ]; field_simp [hL_pos.ne']
  rw [hKL] at hbud
  have hlog_nn : 0 ≤ Real.log lpC0 + 2 * Real.log lpK + 5 * L := by
    have h1 : 0 ≤ Real.log lpC0 := Real.log_nonneg (by linarith [lpC0_ge_80])
    have h2 : 0 ≤ Real.log lpK := Real.log_nonneg (by linarith [lpK_ge_6040])
    linarith
  have hub : 1 / (σ - β₁) + 1 / (σ - β₂) < 5 / (4 * δ) := by
    have : 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) := by ring
    linarith
  have hlb1 : 15 / (16 * δ) ≤ 1 / (σ - β₁) := by
    rw [div_le_div_iff₀ (by positivity) (by dsimp only [σ]; linarith)]
    dsimp only [σ]; linarith
  have hlb2 : 15 / (16 * δ) ≤ 1 / (σ - β₂) := by
    rw [div_le_div_iff₀ (by positivity) (by dsimp only [σ]; linarith)]
    dsimp only [σ]; linarith
  have : 15 / (8 * δ) < 5 / (4 * δ) := by
    have : 15 / (16 * δ) + 15 / (16 * δ) = 15 / (8 * δ) := by ring
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this
  linarith

theorem landau_page_zeroFree {Q : ℕ} (hQ : 2 ≤ Q) {T : ℝ} (hT : 2 ≤ T) :
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ B ≤ Q ∧
      ∀ (d : ℕ) [NeZero d], 1 ≤ d → d ≤ Q → Nat.Coprime d B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
          ∀ s : ℂ, 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re → |s.im| ≤ T + 1 →
            χ.LFunction s ≠ 0 := by
  by_cases hex : ∃ (d₀ : ℕ) (_ : NeZero d₀) (_ : 1 ≤ d₀ ∧ d₀ ≤ Q) (χ₀ : DirichletCharacter ℂ d₀),
      χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
      ∃ β₀ : ℝ, 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ β₀ ∧ χ₀.LFunction (β₀ : ℂ) = 0
  · obtain ⟨d₀, hd₀_nz, ⟨hd₀1, hd₀Q⟩, χ₀, hp₀, hχ₀, hsq₀, β₀, hβ₀, hz₀⟩ := hex
    have hd₀_ne1 : d₀ ≠ 1 := by
      rintro rfl
      exact hχ₀ (Subsingleton.elim _ _)
    set B := d₀.minFac
    have hB_prime : B.Prime := Nat.minFac_prime hd₀_ne1
    have hB_dvd : B ∣ d₀ := Nat.minFac_dvd d₀
    have hB_le : B ≤ Q := (Nat.minFac_le (by omega)).trans hd₀Q
    refine ⟨B, Or.inr hB_prime, hB_le, ?_⟩
    intro d _ hd1 hdQ hcop χ hp hχ s hre him hz
    by_cases hsq : χ ^ 2 = 1
    · by_cases him0 : s.im = 0
      · have hd_ne : d ≠ d₀ := by
          rintro rfl
          have h1 : B ∣ Nat.gcd d B := Nat.dvd_gcd hB_dvd (dvd_refl B)
          rw [hcop.gcd_eq_one] at h1
          exact hB_prime.ne_one (Nat.dvd_one.mp h1)
        have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simpa using him0)
        rw [hs_eq] at hz
        exact landau_two_real_zeros_contradiction hQ hdQ hd₀Q hd_ne χ hp hχ hsq χ₀ hp₀ hχ₀ hsq₀
          hT hre hz hβ₀ hz₀
      · exact zeroFree_of_sq_eq_one_im_ne_zero hQ hdQ χ hχ hsq hT hre him him0 hz
    · exact zeroFree_of_sq_ne_one hQ hdQ χ hχ hsq hT hre him hz
  · refine ⟨1, Or.inl rfl, by omega, ?_⟩
    intro d hd_nz hd1 hdQ _ χ hp hχ s hre him hz
    by_cases hsq : χ ^ 2 = 1
    · by_cases him0 : s.im = 0
      · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simpa using him0)
        rw [hs_eq] at hz
        exact hex ⟨d, hd_nz, ⟨hd1, hdQ⟩, χ, hp, hχ, hsq, s.re, hre, hz⟩
      · exact zeroFree_of_sq_eq_one_im_ne_zero hQ hdQ χ hχ hsq hT hre him him0 hz
    · exact zeroFree_of_sq_ne_one hQ hdQ χ hχ hsq hT hre him hz

-- ============================================================================
-- Part 4: Borel-Caratheodory log-derivative bound in zero-free rectangle
-- ============================================================================

def lpC_zf : ℝ := lpC / 16

lemma lpC_zf_pos : 0 < lpC_zf := by unfold lpC_zf; have := lpC_pos; positivity

def lpC_M : ℝ :=
  max (1 / lpC_zf + 1) ((16 / lpC) * (Real.log (4 * blockC * (8 / lpC)) + 4))

lemma lpC_M_pos : 0 < lpC_M := by
  unfold lpC_M
  exact lt_of_lt_of_le (by have := lpC_zf_pos; positivity) (le_max_left _ _)

theorem logDeriv_bound_of_zeroFree {d Q : ℕ} [NeZero d] (hQ : 2 ≤ Q) (hdQ : d ≤ Q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) {T : ℝ} (hT : 2 ≤ T)
    (hzf : ∀ z : ℂ, 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ z.re → |z.im| ≤ T + 1 →
      χ.LFunction z ≠ 0)
    {s : ℂ} (hre_lo : 1 - lpC_zf / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re)
    (_hre_hi : s.re ≤ 2) (him : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
      lpC_M * (Real.log ((Q : ℝ) * (T + 4))) ^ 2 := by
  set L := Real.log ((Q : ℝ) * (T + 4))
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  set X : ℝ := (Q : ℝ) * (T + 4)
  have hX_ge12 : (12 : ℝ) ≤ X := by dsimp only [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < X := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  have hL_le_X : L ≤ X := (Real.log_le_sub_one_of_pos hX_pos).trans (by linarith)
  have hs_nz : χ.LFunction s ≠ 0 := by
    apply hzf s _ (by linarith)
    have : lpC_zf ≤ lpC := by unfold lpC_zf; linarith [lpC_pos]
    have := div_le_div_of_nonneg_right this hL_pos.le
    linarith
  refine ⟨hs_nz, ?_⟩
  by_cases hright : 1 + lpC_zf / L ≤ s.re
  · have hs_gt1 : 1 < s.re := by
      have : 0 < lpC_zf / L := div_pos lpC_zf_pos hL_pos
      linarith
    have hs_eq : s = (s.re : ℂ) + I * (s.im : ℂ) := Complex.ext (by simp) (by simp)
    have hbd := norm_negLogDerivL_le_of_one_lt_re χ hs_gt1 s.im
    rw [← hs_eq] at hbd
    unfold negLogDerivL at hbd
    rw [neg_div, norm_neg] at hbd
    have hinv_le : 1 / (s.re - 1) ≤ L / lpC_zf := by
      rw [div_le_div_iff₀ (by linarith) lpC_zf_pos, one_mul]
      have h1 : lpC_zf / L ≤ s.re - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      rw [div_mul_cancel₀ _ hL_pos.ne'] at h2
      linarith
    have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
    have h1_le_L2 : 1 ≤ L ^ 2 := by nlinarith
    calc ‖deriv χ.LFunction s / χ.LFunction s‖
        ≤ 1 / (s.re - 1) + 1 := hbd
      _ ≤ (1 / lpC_zf) * L + 1 := by linarith [show L / lpC_zf = (1 / lpC_zf) * L by ring]
      _ ≤ (1 / lpC_zf) * L ^ 2 + 1 * L ^ 2 := by
          have := mul_le_mul_of_nonneg_left hL_le_L2 (show 0 ≤ 1 / lpC_zf by have := lpC_zf_pos; positivity)
          linarith
      _ = (1 / lpC_zf + 1) * L ^ 2 := by ring
      _ ≤ lpC_M * L ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg L)
  · push Not at hright
    set η : ℝ := lpC / (8 * L)
    have hη_pos : 0 < η := by dsimp only [η]; have := lpC_pos; positivity
    have hη_le : η ≤ 1 / 32 := by
      dsimp only [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [lpC_le_quarter]
    set R_open : ℝ := 5 * η
    set R : ℝ := 4 * η
    set r : ℝ := 2 * η
    have hR_open_pos : 0 < R_open := by positivity
    have hR_pos : 0 < R := by positivity
    have hrR : r < R := by dsimp only [r, R]; linarith
    set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + I * (s.im : ℂ)
    have hs₀_re : s₀.re = 1 + η := by simp [s₀]
    have hs₀_im : s₀.im = s.im := by simp [s₀]
    have hball_nz : ∀ z ∈ Metric.ball s₀ R_open, χ.LFunction z ≠ 0 := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz.le)
      have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz.le)
      rw [Complex.sub_re, hs₀_re] at hre_diff
      rw [Complex.sub_im, hs₀_im] at him_diff
      have h4η : 4 * η = lpC / (2 * L) := by dsimp only [η]; ring
      have hz_re : 1 - lpC / L ≤ z.re := by
        have : lpC / (2 * L) ≤ lpC / L := by
          rw [div_le_div_iff₀ (by positivity) hL_pos]; nlinarith [lpC_pos]
        dsimp only [R_open] at hre_diff; linarith
      have hz_im : |z.im| ≤ T + 1 := by
        have htri : |z.im| ≤ |s.im| + |z.im - s.im| := by
          simpa [add_sub_cancel] using abs_add_le s.im (z.im - s.im)
        dsimp only [R_open] at him_diff
        linarith [abs_le.mpr him_diff]
      exact hzf z hz_re hz_im
    have hball_diff : DifferentiableOn ℂ χ.LFunction (Metric.ball s₀ R_open) :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
      exists_holomorphic_log_ball hR_open_pos hball_diff hball_nz
    have hcb_sub : Metric.closedBall s₀ R ⊆ Metric.ball s₀ R_open :=
      Metric.closedBall_subset_ball (by dsimp only [R, R_open]; linarith)
    have hLog_diff_cb : DifferentiableOn ℂ Log (Metric.closedBall s₀ R) := fun z hz =>
      (hLog_d z (hcb_sub hz)).differentiableAt.differentiableWithinAt
    set M_re : ℝ := (Real.log (4 * blockC * (8 / lpC)) + 4) * L
    have hLog_re : ∀ z ∈ Metric.closedBall s₀ R, (Log z).re ≤ M_re := by
      intro z hz
      have hz_ball : z ∈ Metric.ball s₀ R_open := hcb_sub hz
      have h1 : Real.exp (Log z).re = ‖χ.LFunction z / χ.LFunction s₀‖ := by
        rw [← Complex.norm_exp, hLog_exp z hz_ball]
      have hz_cb : z ∈ Metric.closedBall s₀ (1 / 2) :=
        Metric.closedBall_subset_closedBall (by dsimp only [R]; linarith) hz
      have htop := norm_LFunction_le_closedBall χ hχ (by linarith : 1 < 1 + η) (by linarith : 1 + η ≤ 5 / 4) hz_cb
      have hinv := norm_inv_LFunction_le χ (by linarith : 1 < 1 + η) s.im
      have hsub : (1 + η) - 1 = η := by ring
      rw [hsub] at hinv
      have hinv2 : ‖1 / χ.LFunction s₀‖ ≤ 2 / η :=
        hinv.trans (div_le_div_of_nonneg_right (by linarith) hη_pos.le)
      have hratio : ‖χ.LFunction z / χ.LFunction s₀‖ ≤
          (4 * blockC * (8 / lpC)) * X ^ 4 := by
        rw [show χ.LFunction z / χ.LFunction s₀ = χ.LFunction z * (1 / χ.LFunction s₀) by ring, norm_mul]
        have h4s : 4 + |s.im| ≤ T + 4 := by linarith
        have hd2 : (d : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := by
          have hdR : (d : ℝ) ≤ Q := by exact_mod_cast hdQ
          exact pow_le_pow_left₀ (Nat.cast_nonneg d) hdR 2
        have h2η : 2 / η = 2 * (8 / lpC) * L := by
          dsimp only [η]; field_simp [hL_pos.ne', lpC_pos.ne']
        have hQ2T : (Q : ℝ) ^ 2 * (T + 4) ≤ X ^ 3 := by
          dsimp only [X]
          have hQT : (1 : ℝ) ≤ (Q : ℝ) * (T + 4) ^ 2 := by nlinarith
          have : (Q : ℝ) ^ 2 * (T + 4) * 1 ≤ (Q : ℝ) ^ 2 * (T + 4) * ((Q : ℝ) * (T + 4) ^ 2) :=
            mul_le_mul_of_nonneg_left hQT (by positivity)
          linarith [show (Q : ℝ) ^ 2 * (T + 4) * ((Q : ℝ) * (T + 4) ^ 2) = ((Q : ℝ) * (T + 4)) ^ 3 by ring]
        calc ‖χ.LFunction z‖ * ‖1 / χ.LFunction s₀‖
            ≤ (blockC * (4 + |s.im|) * (d : ℝ) ^ 2) * (2 / η) :=
              mul_le_mul htop hinv2 (norm_nonneg _) (by have := one_le_blockC; positivity)
          _ ≤ (blockC * (T + 4) * (Q : ℝ) ^ 2) * (2 * (8 / lpC) * L) := by
              rw [h2η]; have hbc : 0 ≤ blockC := by linarith [one_le_blockC]
              have hc : 0 < 8 / lpC := by have := lpC_pos; positivity
              gcongr
          _ = (2 * blockC * (8 / lpC)) * ((Q : ℝ) ^ 2 * (T + 4)) * L := by ring
          _ ≤ (4 * blockC * (8 / lpC)) * X ^ 3 * X := by
              have hbc : 0 < blockC := by linarith [one_le_blockC]
              have hc : 0 < 8 / lpC := by have := lpC_pos; positivity
              have h24 : 2 * blockC * (8 / lpC) ≤ 4 * blockC * (8 / lpC) := by nlinarith
              gcongr
          _ = (4 * blockC * (8 / lpC)) * X ^ 4 := by ring
      have hpos_r : 0 < ‖χ.LFunction z / χ.LFunction s₀‖ := by
        rw [norm_div]
        exact div_pos (norm_pos_iff.mpr (hball_nz z hz_ball))
          (norm_pos_iff.mpr (hball_nz s₀ (Metric.mem_ball_self hR_open_pos)))
      have hlog_eq : (Log z).re = Real.log ‖χ.LFunction z / χ.LFunction s₀‖ := by
        rw [← h1, Real.log_exp]
      rw [hlog_eq]
      have hlog_le := Real.log_le_log hpos_r hratio
      rw [Real.log_mul (by have := one_le_blockC; have := lpC_pos; positivity) (by positivity),
        Real.log_pow] at hlog_le
      push_cast at hlog_le
      have hA_nn : 0 ≤ Real.log (4 * blockC * (8 / lpC)) := by
        apply Real.log_nonneg
        have h1 : 1 ≤ blockC := one_le_blockC
        have h2 : 1 ≤ 8 / lpC := by rw [one_le_div lpC_pos]; linarith [lpC_le_quarter]
        nlinarith
      dsimp only [M_re, L]
      nlinarith
    have hs_dist : ‖s - s₀‖ ≤ r := by
      have hdiff : s - s₀ = (((s.re - (1 + η) : ℝ) : ℂ)) :=
        Complex.ext (by simp [hs₀_re]) (by simp [hs₀_im])
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h1 : lpC_zf / L = η / 2 := by unfold lpC_zf; dsimp only [η]; ring
      dsimp only [r]; constructor <;> linarith
    have hs_ball : s ∈ Metric.ball s₀ R_open := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp only [r, R_open] at hs_dist ⊢; linarith
    have hbc := borelCaratheodory_deriv_le hR_pos hrR hLog_diff_cb hLog_re hs_dist
    rw [(hLog_d s hs_ball).deriv, hLog0, Complex.zero_re, sub_zero] at hbc
    have hcoef : 2 * R / (R - r) ^ 2 * M_re =
        ((16 / lpC) * (Real.log (4 * blockC * (8 / lpC)) + 4)) * L ^ 2 := by
      dsimp only [R, r, M_re, η]
      field_simp [hL_pos.ne', lpC_pos.ne']; ring
    rw [hcoef] at hbc
    exact hbc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L))

-- ============================================================================
-- Part 5: Perron contour shift assembly to target H1
-- ============================================================================

end LandauPage

end

end

section

/- Bombieri–Vinogradov, step H1 of reduction Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.
Proof adapted from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6,
OAI.NumberTheory.PrimeGaps (Apache-2.0; theorem OAI.LargePrimeGaps.bombieriVinogradov via
Siegel–Walfisz). Declarations outside the kernel closure of that theorem were removed. -/

-- OrthantIntegrals
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divisorMultiplicity (k n : ℕ) : ℕ := (ArithmeticFunction.zeta ^ k) n
theorem divisorMultiplicity_succ (k n : ℕ) :
    divisorMultiplicity (k+1) n = ∑ d ∈ n.divisors, divisorMultiplicity k d := by
  simp only [divisorMultiplicity, pow_succ, ArithmeticFunction.mul_zeta_apply]
theorem reciprocal_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (Finset.Icc 1 Q).sigma fun q => q.divisors
  let t := (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hdq,hq0⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq1
    have hdle : d ≤ q := Nat.le_of_dvd hq1 hdq
    have hdivpos : 0 < q/d := Nat.div_pos hdle hd0
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdle.trans hqQ⟩,
      Finset.mem_Icc.mpr ⟨hdivpos, (Nat.div_le_self q d).trans hqQ⟩⟩
  have he_inj : Set.InjOn e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq',hd'⟩ := Finset.mem_sigma.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdq' : d' ∣ q' := (Nat.mem_divisors.mp hd').1
    have hqq : q = q' := by
      rw [← Nat.div_mul_cancel hdq, ← Nat.div_mul_cancel hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) =
      ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 := by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdq := (Nat.mem_divisors.mp hd).1
    dsimp only [e]
    rw [div_div, ← Nat.cast_mul, Nat.mul_div_cancel' hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := by
      rw [Finset.sum_image he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by
      simp only [t, Finset.sum_product, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
        harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.sum_comm]
theorem sum_divisorMultiplicity_reciprocal_le (k Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (divisorMultiplicity k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ
      simp [divisorMultiplicity, ArithmeticFunction.one_apply, ite_div, hQ1]
  | succ k ih =>
    have h := reciprocal_divisor_sum_le (fun n => (divisorMultiplicity k n : ℝ))
      (fun n => Nat.cast_nonneg _) Q
    simp only [divisorMultiplicity_succ, Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n
noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c
end LargePrimeGaps
end OAI
-- MangoldtBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def endpointError (x : ℝ) (q : ℕ) : NNReal :=
  (Finset.range q).sup fun c => if Nat.Coprime c q then
    NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
theorem endpointClassError_le (X : ℕ) {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt X q c - (X:ℝ)/q.totient| ≤
      (endpointError X q : ℝ) := by
  have h := Finset.le_sup (f := fun c => if Nat.Coprime c q then
    NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (Finset.mem_range.mpr hc)
  have hr := NNReal.coe_le_coe.mpr h
  simpa only [if_pos hcop, NNReal.coe_mk, Nat.floor_natCast, endpointError] using hr
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x^(1/2:ℝ) * (Real.log x)^(-b)⌋₊,
        (endpointError x q : ℝ)) ≤ M*x*(Real.log x)^(-A)
theorem harmonic_le_twice_log {Q X : ℕ} (hQX : Q ≤ X) (hL : 1 ≤ Real.log (X:ℝ)) :
    (harmonic Q : ℝ) ≤ 2 * Real.log (X:ℝ) := by
  have hmono : (harmonic Q : ℝ) ≤ (harmonic X : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
  have hh := harmonic_le_one_add_log X
  linarith
end LargePrimeGaps
end OAI
-- CharacterErrors
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)
noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0
theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,Complex.ofReal_sum,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp
theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (Nat.totient_pos.mpr hq)
  simp only [primeCharacterError,mul_sub,Finset.sum_sub_distrib]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp
theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
noncomputable def characterMeanError (x : ℝ) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ)
theorem characterMeanError_nonneg (x : ℝ) (q : ℕ) : 0≤characterMeanError x q := by
  unfold characterMeanError
  positivity
theorem endpointError_le_characterMeanError (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤characterMeanError x q := by
  change (endpointError x q:ℝ)≤(⟨characterMeanError x q,characterMeanError_nonneg x q⟩:NNReal)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro c hc
  split_ifs with hcop
  · exact NNReal.coe_le_coe.mp (endpointClassError_le_character_sum x hq (Finset.mem_range.mp hc) hcop)
  · exact bot_le
theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^(Nat.log 2 X):ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]
theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one
theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _ = ‖∑ n∈Finset.Ioc 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ n∈Finset.Ioc 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq
theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ
theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)
theorem characterMeanError_le_primitive_average (x : ℝ) {q : ℕ} (hq : 0<q) :
    characterMeanError x q≤
      (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  unfold characterMeanError
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q,(‖primeCharacterError x χ.primitiveCharacter‖+
        (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q))/(q.totient:ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun χ _ => primeCharacterError_le_primitive x hq χ)) hphi.le
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,add_div]
      congr 1
      exact mul_div_cancel_left₀ _ hphi.ne'
noncomputable def primitiveErrorMass (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
    ‖primeCharacterError x χ‖
theorem primitiveErrorMass_nonneg (x : ℝ) (d : ℕ) : 0≤primitiveErrorMass x d := by
  unfold primitiveErrorMass
  positivity
theorem induced_primitive_sum_le (x : ℝ) {q : ℕ} (hq : 0<q) :
    (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)≤
      ∑ d∈q.divisors,primitiveErrorMass x d := by
  classical
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ)=χ := by
    dsimp [lift,i]
    rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : Function.Injective i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d =>
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hsub : Finset.univ.image i⊆S := by
    intro p hp
    obtain ⟨χ,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _ = ∑ p∈Finset.univ.image i,‖primeCharacterError x p.2‖ := by
      rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
    _ ≤ ∑ p∈S,‖primeCharacterError x p.2‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = _ := by rw [Finset.sum_sigma]; rfl
theorem endpointError_le_primitive_conductors (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  apply (endpointError_le_characterMeanError x hq).trans
  apply (characterMeanError_le_primitive_average x hq).trans
  exact add_le_add_left (div_le_div_of_nonneg_right (induced_primitive_sum_le x hq) (Nat.cast_nonneg _)) _
theorem nat_le_card_divisors_mul_totient (q : ℕ) : q≤q.divisors.card*q.totient := by
  calc
    q = ∑ d∈q.divisors,d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d∈q.divisors,q.totient := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2))
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
theorem divisorMultiplicity_two (q : ℕ) : divisorMultiplicity 2 q=q.divisors.card := by
  rw [show 2=1+1 from rfl,divisorMultiplicity_succ]
  calc
    _ = ∑ _d∈q.divisors,1 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [divisorMultiplicity,ArithmeticFunction.zeta_apply_ne
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)).ne']
    _ = _ := by simp
theorem sum_totient_reciprocal_le (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2 := by
  apply le_trans (Finset.sum_le_sum (g:=fun q => (divisorMultiplicity 2 q:ℝ)/(q:ℝ)) ?_)
    (sum_divisorMultiplicity_reciprocal_le 2 Q)
  intro q hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
  have hp : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1
  rw [divisorMultiplicity_two,div_le_div_iff₀ hp hq0,one_mul]
  exact_mod_cast nat_le_card_divisors_mul_totient q
theorem reciprocal_totient_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 Q, f d / (d.totient : ℝ)) * (harmonic Q : ℝ)^2 := by
  classical
  let s := (Finset.Icc 1 Q).sigma fun q => q.divisors
  let t := (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hdq,hq0⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq1
    have hdle : d ≤ q := Nat.le_of_dvd hq1 hdq
    have hdivpos : 0 < q/d := Nat.div_pos hdle hd0
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdle.trans hqQ⟩,
      Finset.mem_Icc.mpr ⟨hdivpos, (Nat.div_le_self q d).trans hqQ⟩⟩
  have he_inj : Set.InjOn e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq',hd'⟩ := Finset.mem_sigma.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdq' : d' ∣ q' := (Nat.mem_divisors.mp hd').1
    have hqq : q = q' := by
      rw [← Nat.div_mul_cancel hdq, ← Nat.div_mul_cancel hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      ∑ x ∈ s, f (e x).1 / (e x).1.totient / (e x).2.totient := by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply Finset.sum_le_sum
    intro q hq
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro d hd
    have hdq := (Nat.mem_divisors.mp hd).1
    have hq0 : 0<q := (Finset.mem_Icc.mp hq).1
    have hd0 : 0<d := Nat.pos_of_dvd_of_pos hdq hq0
    have hk0 : 0<q/d := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd0
    have ht : (d.totient:ℝ)*(q/d).totient≤q.totient := by
      have hh := Nat.totient_super_multiplicative d (q/d)
      rw [Nat.mul_div_cancel' hdq] at hh
      exact_mod_cast hh
    dsimp only [e]
    rw [div_div]
    exact div_le_div_of_nonneg_left (hf d) (mul_pos
      (by exact_mod_cast Nat.totient_pos.mpr hd0) (by exact_mod_cast Nat.totient_pos.mpr hk0)) ht
  apply hsum.trans
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) := by
      rw [Finset.sum_image he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = (∑ d∈Finset.Icc 1 Q,f d/(d.totient:ℝ))*(∑ k∈Finset.Icc 1 Q,(1:ℝ)/k.totient) := by
      simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q)
      (Finset.sum_nonneg (fun _ _ => div_nonneg (hf _) (Nat.cast_nonneg _)))
theorem endpointErrors_le_primitive_weighted_sum (x : ℝ) (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(endpointError x q:ℝ))≤
      (∑ d∈Finset.Icc 1 Q,primitiveErrorMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
      (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*Real.log Q := by
  calc
    _ ≤ ∑ q∈Finset.Icc 1 Q,((∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
        (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q) :=
      Finset.sum_le_sum (fun q hq => endpointError_le_primitive_conductors x (Finset.mem_Icc.mp hq).1)
    _ = (∑ q∈Finset.Icc 1 Q,(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ))+
        ∑ q∈Finset.Icc 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := Finset.sum_add_distrib
    _ ≤ _ := by
      apply add_le_add (reciprocal_totient_divisor_sum_le _ (primitiveErrorMass_nonneg x) Q)
      calc
        _ ≤ ∑ _q∈Finset.Icc 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*Real.log Q := by
          apply Finset.sum_le_sum
          intro q hq
          exact mul_le_mul_of_nonneg_left (Real.log_le_log
            (by exact_mod_cast (Finset.mem_Icc.mp hq).1) (by exact_mod_cast (Finset.mem_Icc.mp hq).2))
            (Nat.cast_nonneg _)
        _ = _ := by simp [mul_assoc]
noncomputable def arithmeticCutoff (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] theorem arithmeticCutoff_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    arithmeticCutoff T f n=if n≤T then f n else 0 := rfl
theorem vaughan_identity (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      arithmeticCutoff U ArithmeticFunction.vonMangoldt+
      arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
      arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
        arithmeticCutoff U ArithmeticFunction.vonMangoldt*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)+
      ((ArithmeticFunction.moebius:ArithmeticFunction ℝ)-arithmeticCutoff V ArithmeticFunction.moebius)*
        (ArithmeticFunction.vonMangoldt-arithmeticCutoff U ArithmeticFunction.vonMangoldt)*
        (ArithmeticFunction.zeta:ArithmeticFunction ℝ) := by
  rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
  have hmu : (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*ArithmeticFunction.zeta=1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  linear_combination
    (arithmeticCutoff U ArithmeticFunction.vonMangoldt-ArithmeticFunction.vonMangoldt)*hmu
noncomputable def vaughanSecondCoefficient (U : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.vonMangoldt-arithmeticCutoff U ArithmeticFunction.vonMangoldt)*
    (ArithmeticFunction.zeta:ArithmeticFunction ℝ)
theorem vaughanSecondCoefficient_eq (U n : ℕ) :
    vaughanSecondCoefficient U n=
      ∑ d∈n.divisors,if U<d then ArithmeticFunction.vonMangoldt d else 0 := by
  rw [vaughanSecondCoefficient,ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_congr rfl
  intro d _
  change ArithmeticFunction.vonMangoldt d-(if d≤U then ArithmeticFunction.vonMangoldt d else 0)=_
  by_cases hd : d≤U
  · simp [hd,not_lt_of_ge hd]
  · simp [hd,lt_of_not_ge hd]
theorem vaughanSecondCoefficient_nonneg (U n : ℕ) :
    0≤vaughanSecondCoefficient U n := by
  rw [vaughanSecondCoefficient_eq]
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
theorem vaughanSecondCoefficient_le_log (U n : ℕ) :
    vaughanSecondCoefficient U n≤Real.log n := by
  rw [vaughanSecondCoefficient_eq,←ArithmeticFunction.vonMangoldt_sum]
  apply Finset.sum_le_sum
  intro d _
  split_ifs
  · rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg
theorem vaughanSecondCoefficient_zero_of_le {U n : ℕ} (hn : n≤U) :
    vaughanSecondCoefficient U n=0 := by
  rw [vaughanSecondCoefficient_eq]
  apply Finset.sum_eq_zero
  intro d hd
  have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1
  exact if_neg (by omega)
end LargePrimeGaps
end OAI
-- AdditiveSieve
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem symmetric_kernel_quadratic_le {ι : Type*} (s : Finset ι) (a : ι→ℝ)
    (w : ι→ι→ℝ) (hw : ∀ i∈s,∀ j∈s,0≤w i j)
    (hs : ∀ i∈s,∀ j∈s,w i j=w j i) :
    (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j) := by
  have hh : (∑ i∈s,∑ j∈s,a i*a j*w i j)≤
      ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
    nlinarith
  have hswap : (∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      rw [hswap]
      simp only [Finset.mul_sum]
      ring
theorem norm_sum_smul_sq_le_gram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) (c : ι→ℂ) :
    ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖) := by
  calc
    _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,map_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (c j * (conj (c i) * inner ℂ (v i) (v j))).re = _
      congr 1
      ring
    _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
        Complex.re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
    _ ≤ _ := symmetric_kernel_quadratic_le s (fun i => ‖c i‖)
      (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
theorem gram_large_sieve {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) {B : ℝ} (hB : 0≤B)
    (hrows : ∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x : E) :
    (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2 := by
  let c : ι→ℂ := fun i => inner ℂ (v i) x
  let y : E := ∑ i∈s,c i • v i
  let A : ℝ := ∑ i∈s,‖c i‖^2
  have hA : 0≤A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hy : ‖y‖^2≤B*A := by
    apply (norm_sum_smul_sq_le_gram s v c).trans
    calc
      _ ≤ ∑ i∈s,‖c i‖^2*B := Finset.sum_le_sum
        (fun i hi => mul_le_mul_of_nonneg_left (hrows i hi) (sq_nonneg _))
      _ = B*A := by rw [←Finset.sum_mul,mul_comm]
  have hxy : inner ℂ x y=(A:ℂ) := by
    simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (v i) x * inner ℂ x (v i)=_
    rw [←inner_conj_symm x (v i)]
    simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
  have hn := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hxy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at hn
  have hn2 : A^2≤‖x‖^2*‖y‖^2 := by
    nlinarith [norm_nonneg x,norm_nonneg y]
  have hprod := mul_le_mul_of_nonneg_left hy (sq_nonneg ‖x‖)
  change A≤B*‖x‖^2
  by_cases hA0 : A=0
  · rw [hA0]
    exact mul_nonneg hB (sq_nonneg _)
  · apply le_of_mul_le_mul_right (a := A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
    calc
      A*A = A^2 := by ring
      _ ≤ _ := hn2.trans hprod
      _ = (B*‖x‖^2)*A := by ring
noncomputable def bvExp (x : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero : bvExp 0=1 := by simp [bvExp]
@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Complex.norm_exp]
theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem conj_bvExp (x : ℝ) : conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring
theorem bvExp_nat_mul (n : ℕ) (x : ℝ) : bvExp ((n:ℝ)*x)=bvExp x^n := by
  unfold bvExp
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem bvExp_sub_one_lower {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have hpi : Real.pi≠0 := ne_of_gt Real.pi_pos
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
theorem exponential_sum_bound (N : ℕ) {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) :
    ‖∑ n∈Finset.range N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|) := by
  have ha : 0 < |x| := abs_pos.mpr hx0
  have hden := bvExp_sub_one_lower hx
  have hn : 0<‖bvExp x-1‖ := lt_of_lt_of_le (by positivity : 0<4*|x|) hden
  have he := geom_sum_mul (bvExp x) N
  have hnorm := congrArg norm he
  rw [norm_mul] at hnorm
  have hu : ‖bvExp x^N-1‖≤2 := by
    calc
      _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow]; norm_num
  have htimes : ‖∑ n∈Finset.range N,bvExp x^n‖*(4*|x|)≤2 := by
    exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (hnorm.trans_le hu)
  simp_rw [bvExp_nat_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*|x|)).mpr
  nlinarith
theorem reciprocal_sum_le_harmonic {ι : Type*} (s : Finset ι) (t : ι→ℝ) (D : ℕ)
    (ht : ∀ i∈s,1≤t i ∧ t i≤D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(harmonic D:ℝ) := by
  classical
  let r : ι→ℕ := fun i => ⌊t i⌋₊
  have hr : ∀ i∈s,r i∈Finset.Icc 1 D := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa using (ht i hi).1),
      Nat.floor_le_of_le (ht i hi).2⟩
  have hinj : Set.InjOn r s := by
    intro i hi j hj he
    by_contra hij
    have h := hsep i hi j hj hij
    have hil := Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    have hjl := Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht j hj).1)
    have hiu := Nat.lt_floor_add_one (t i)
    have hju := Nat.lt_floor_add_one (t j)
    change ⌊t i⌋₊=⌊t j⌋₊ at he
    rw [he] at hil hiu
    rcases le_abs.mp h with h|h <;> linarith
  calc
    _ ≤ ∑ i∈s,1/(r i:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply one_div_le_one_div_of_le
      · exact_mod_cast (Finset.mem_Icc.mp (hr i hi)).1
      · exact Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    _ = ∑ k∈s.image r,1/(k:ℝ) := (Finset.sum_image (f := fun k : ℕ => (1:ℝ)/k) hinj).symm
    _ ≤ ∑ k∈Finset.Icc 1 D,1/(k:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
        (fun _ _ _ => by positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc]
theorem reciprocal_sum_le_scaled_harmonic {ι : Type*} (s : Finset ι) (t : ι→ℝ)
    {D : ℕ} (hD : 0<D) (ht : ∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ) := by
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hh := reciprocal_sum_le_harmonic s (fun i => (D:ℝ)*t i) D
    (fun i hi => ⟨by have h := mul_le_mul_of_nonneg_left (ht i hi).1 hDr.le
                     field_simp at h
                     nlinarith,
      by nlinarith [(ht i hi).2]⟩)
    (fun i hi j hj hij => by
      rw [←mul_sub,abs_mul,abs_of_pos hDr]
      have h := (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
      nlinarith)
  have hm := mul_le_mul_of_nonneg_left hh hDr.le
  rw [Finset.mul_sum] at hm
  calc
    _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    _ ≤ _ := hm
@[simp] theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : Complex.I * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
theorem bvExp_sub_int (x : ℝ) (m : ℤ) : bvExp (x-m)=bvExp x := by
  rw [sub_eq_add_neg,bvExp_add]
  have h : bvExp (-(m:ℝ))=1 := by simpa using bvExp_int (-m)
  rw [h,mul_one]
noncomputable def bvCentered (x : ℝ) : ℝ := x-(⌊x+1/2⌋:ℤ)
theorem abs_bvCentered_le (x : ℝ) : |bvCentered x|≤1/2 := by
  have hl := Int.floor_le (x+1/2)
  have hu := Int.lt_floor_add_one (x+1/2)
  dsimp [bvCentered]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem bvExp_centered (x : ℝ) : bvExp (bvCentered x)=bvExp x := bvExp_sub_int _ _
theorem exponential_sum_centered (N : ℕ) (x : ℝ) :
    (∑ n∈Finset.range N,bvExp ((n:ℝ)*bvCentered x))=
      ∑ n∈Finset.range N,bvExp ((n:ℝ)*x) := by
  simp_rw [bvExp_nat_mul,bvExp_centered]
theorem centered_difference_separated {ι : Type*} (s : Finset ι) (θ : ι→ℝ) {D : ℕ}
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (a : ℝ) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)| := by
  have h := hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
  dsimp [bvCentered]
  convert h using 2
  push_cast
  ring
theorem exponential_kernel_row_bound {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
  classical
  let t := s.erase i
  let r := fun j => bvCentered (θ j-θ i)
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hr : ∀ j∈t,1/(D:ℝ)≤|r j| := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hji,hjs⟩
    exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
  have hn : ∀ j∈t,r j≠0 := by
    intro j hj hj0
    have h := hr j hj
    rw [hj0,abs_zero] at h
    exact (not_le_of_gt (one_div_pos.mpr hDr)) h
  have hpair : ∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k| := by
    intro j hj k hk hjk
    exact centered_difference_separated s θ hsep (θ i)
      (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
  have hhalf : ∀ b:Bool,
      (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ) := by
    intro b
    apply reciprocal_sum_le_scaled_harmonic _ _ hD
    · intro j hj
      exact ⟨hr j ((Finset.mem_filter.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
    · intro j hj k hk hjk
      have h := hpair j ((Finset.mem_filter.mp hj).1) k ((Finset.mem_filter.mp hk).1) hjk
      have hjb := (Finset.mem_filter.mp hj).2
      have hkb := (Finset.mem_filter.mp hk).2
      cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
      · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
      · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
  have hrec : (∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ) := by
    have hp := hhalf true
    have hm := hhalf false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
    have he := Finset.sum_filter_add_sum_filter_not t (fun j => 0≤r j) (fun j => 1/|r j|)
    linarith
  have hoff : (∑ j∈t,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
    calc
      _ ≤ ∑ j∈t,1/(2*|r j|) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [←exponential_sum_centered]
        exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
      _ = (∑ j∈t,1/|r j|)/2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := by linarith
  rw [←Finset.sum_erase_add _ _ hi]
  have hd : ‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd]
  linarith
noncomputable def bvExponentialVector (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
theorem inner_bvExponentialVector (N : ℕ) (θ η : ℝ) :
    inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
      ∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ-η)) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  simp_rw [mul_comm (bvExp _)]
  simp_rw [conj_bvExp,←bvExp_add]
  have he : ∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η) := by
    intro n
    ring
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => bvExp ((n:ℝ)*(θ-η))) N
theorem inner_bvExponentialVector_coefficients (N : ℕ) (θ : ℝ) (a : Fin N→ℂ) :
    inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  apply Finset.sum_congr rfl
  intro n _
  rw [conj_bvExp]
  congr 2
  ring
theorem additive_large_sieve {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) (a : Fin N→ℂ) :
    (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
      ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have hH : 0≤(harmonic D:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact Finset.sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  have hB : 0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by positivity
  have hr : ∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
      (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
    intro i hi
    simp_rw [inner_bvExponentialVector]
    have hh := exponential_kernel_row_bound s (fun i => -θ i) hD
      (fun j hj k hk hjk m => by
        have h := hsep j hj k hk hjk (-m)
        have he : -θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)) := by
          push_cast
          ring
        rw [he,abs_neg]
        exact h) N hi
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    ring
  have h := gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
  simpa only [inner_bvExponentialVector_coefficients,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
theorem rat_abs_lower (r : ℚ) (hr : r≠0) : 1/(r.den:ℝ)≤|(r:ℝ)| := by
  have hn : r.num≠0 := fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)
theorem rational_frequency_separation {r t : ℚ} {Q : ℕ}
    (hr : 0≤r ∧ r<1) (ht : 0≤t ∧ t<1) (hrt : r≠t)
    (hrQ : r.den≤Q) (htQ : t.den≤Q) (m : ℤ) :
    1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m| := by
  have hu0 : r-t-(m:ℚ)≠0 := by
    intro he
    have hm0 : m=0 := by
      have hlo : (-1:ℚ)<(m:ℚ) := by linarith [hr.1,ht.2]
      have hup : (m:ℚ)<1 := by linarith [ht.1,hr.2]
      have h1 : (-1:ℤ) < m := by exact_mod_cast hlo
      have h2 : m<1 := by exact_mod_cast hup
      omega
    simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2 := by
    rw [Rat.sub_intCast_den]
    calc
      _ ≤ r.den*t.den := Nat.le_of_dvd (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _ ≤ Q*Q := Nat.mul_le_mul hrQ htQ
      _ = _ := by ring
  have hl := rat_abs_lower (r-t-(m:ℚ)) hu0
  push_cast at hl
  exact (one_div_le_one_div_of_le
    (by exact_mod_cast (r-t-(m:ℚ)).den_pos : (0:ℝ)<(r-t-(m:ℚ)).den)
    (by exact_mod_cast hd)).trans hl
theorem rational_additive_large_sieve (s : Finset ℚ) {Q : ℕ} (hQ : 0<Q)
    (hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N : ℕ) (a : Fin N→ℂ) :
    (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have h := additive_large_sieve s (fun r => (r:ℝ)) (pow_pos hQ 2)
    (fun r hr t ht hrt m => rational_frequency_separation
      ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
      (hs r hr).2.2 (hs t ht).2.2 m) N a
  simpa only [Nat.cast_pow] using h
end LargePrimeGaps
end OAI
-- MultiplicativeSieve
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem conj_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
theorem conj_gaussSum_eq_dft_inverse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹ : DirichletCharacter ℂ q) 1 := by
  simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
  apply Finset.sum_congr rfl
  intro a _
  rw [conj_stdAddChar]
  have h : conj (χ a)=(χ⁻¹) a := MulChar.star_apply' χ a
  rw [h,mul_comm]
theorem primitive_gauss_mul_conjugate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ) := by
  have hf : ZMod.dft χ=(fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar) := by
    funext k
    exact hχ.fourierTransform_eq_inv_mul_gaussSum k
  have hh := congrFun (ZMod.dft_dft χ) (-1)
  rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
  change ZMod.dft (χ⁻¹ : DirichletCharacter ℂ q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
  simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
  rw [conj_gaussSum_eq_dft_inverse,mul_comm]
  exact hh
theorem primitive_gauss_norm_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ) := by
  have h := primitive_gauss_mul_conjugate hχ
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
noncomputable def characterUnitVector {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q) := WithLp.toLp 2 (fun χ => χ u)
theorem conj_character_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u)=χ (u.val⁻¹) := by
  change star (χ (u:ZMod q))=_
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
theorem inner_characterUnitVector {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    inner ℂ (characterUnitVector u) (characterUnitVector v)=if u=v then (q.totient:ℂ) else 0 := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,characterUnitVector]
  simp_rw [conj_character_unit]
  have he : (∑ χ : DirichletCharacter ℂ q,χ v*χ (u.val⁻¹))=
      ∑ χ : DirichletCharacter ℂ q,χ (u.val⁻¹)*χ v := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [mul_comm]
  rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]
theorem character_transform_bound {q : ℕ} [NeZero q] (f : (ZMod q)ˣ→ℂ) :
    (∑ χ : DirichletCharacter ℂ q,‖∑ u : (ZMod q)ˣ, f u*χ u‖^2)≤
      (q.totient:ℝ)*(∑ u : (ZMod q)ˣ,‖f u‖^2) := by
  classical
  have hv : ∀ u : (ZMod q)ˣ,(∑ v : (ZMod q)ˣ,
      ‖inner ℂ (characterUnitVector u) (characterUnitVector v)‖)=(q.totient:ℝ) := by
    intro u
    simp only [inner_characterUnitVector]
    simp_rw [apply_ite norm]
    simp
  have h := norm_sum_smul_sq_le_gram Finset.univ (fun u : (ZMod q)ˣ => characterUnitVector u) f
  simp_rw [hv] at h
  rw [←Finset.sum_mul,mul_comm] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,characterUnitVector,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using h
noncomputable def sequenceCharacterSum {q N : ℕ} (a : Fin N→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def modularFourierSum {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : ZMod q) : ℂ :=
  ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
theorem primitive_inverse {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  change (χ⁻¹).conductor=q
  rw [DirichletCharacter.conductor_inv]
  exact hχ
theorem multiply_sum_units {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : ZMod q→ℂ) :
    (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u := by
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro x hx
    have hu : ¬IsUnit x := by
      rintro ⟨u,rfl⟩
      exact hx ⟨u,rfl⟩
    rw [MulChar.map_nonunit _ hu,zero_mul]
  · intro u
    rfl
theorem primitive_character_gauss_expansion {q N : ℕ} [NeZero q]
    (a : Fin N→ℂ) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum (χ⁻¹) ZMod.stdAddChar*sequenceCharacterSum a χ=
      ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u := by
  have hg (n:Fin N) := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
    (primitive_inverse hχ) (((n:ℕ):ZMod q))
  simp only [inv_inv] at hg
  unfold sequenceCharacterSum
  rw [Finset.mul_sum]
  calc
    _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [hg]
      ring
    _ = ∑ x:ZMod q,(χ⁻¹) x*modularFourierSum a x := by
      simp only [gaussSum,AddChar.mulShift_apply,Finset.mul_sum,modularFourierSum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a (u:ZMod q) := multiply_sum_units _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [mul_comm]
theorem primitive_character_energy_le {q N : ℕ} [NeZero q] (a : Fin N→ℂ) :
    (q:ℝ)/(q.totient:ℝ)*
        (∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2 := by
  classical
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hs : (q:ℝ)*
        (∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 := by
        apply Finset.sum_congr rfl
        intro χ hχ
        have hp := (Finset.mem_filter.mp hχ).2
        have h := congrArg (fun z:ℂ => ‖z‖^2) (primitive_character_gauss_expansion a hp)
        rwa [norm_mul,mul_pow,primitive_gauss_norm_sq (primitive_inverse hp)] at h
      _ ≤ ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2 := by
        exact Fintype.sum_bijective (fun χ : DirichletCharacter ℂ q => χ⁻¹)
          inv_involutive.bijective _ _ (fun _ => rfl)
      _ ≤ _ := character_transform_bound _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
noncomputable def unitFrequency {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : ℚ := (u.val.val:ℚ)/q
theorem unitFrequency_den {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (unitFrequency u).den=q := by
  have hc : Nat.Coprime u.val.val q := (ZMod.isUnit_iff_coprime _ _).mp
    (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
  have he : unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ) := by
    rw [Rat.divInt_eq_div]
    simp only [unitFrequency,Int.cast_natCast]
  rw [he,Rat.den_divInt]
  simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
    Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
theorem unitFrequency_bounds {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    0≤unitFrequency u ∧ unitFrequency u<1 := by
  have hq : (0:ℚ)<q := by exact_mod_cast NeZero.pos q
  exact ⟨div_nonneg (Nat.cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
noncomputable def fareyFrequency {Q : ℕ} (x : Σ q:Fin Q,(ZMod (q.val+1))ˣ) : ℚ := unitFrequency x.2
theorem fareyFrequency_injective (Q : ℕ) :
    Function.Injective (fareyFrequency (Q:=Q)) := by
  rintro ⟨q,u⟩ ⟨r,v⟩ he
  have hd := congrArg Rat.den he
  simp only [fareyFrequency,unitFrequency_den] at hd
  have hqr : q=r := Fin.ext (by omega)
  subst r
  have hv : u=v := by
    apply Units.val_injective
    apply ZMod.val_injective
    change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
    have hq : ((q.val+1:ℕ):ℚ)≠0 := by positivity
    have he' := (div_left_inj' hq).mp he
    exact_mod_cast he'
  subst v
  rfl
theorem modularFourierSum_eq_bvExp {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : (ZMod q)ˣ) :
    modularFourierSum (q:=q) a (u:ZMod q)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)) := by
  unfold modularFourierSum
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  have he : (((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q) := by simp
  rw [←he]
  have hh := ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
  simp only [Int.cast_natCast] at hh
  rw [hh]
  unfold bvExp unitFrequency
  push_cast
  congr 1
  ring
theorem multiplicative_large_sieve (Q N : ℕ) (a : Fin N→ℂ) :
    (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
      (∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ => χ.IsPrimitive),
        ‖sequenceCharacterSum a χ‖^2))≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  classical
  by_cases hQ : Q=0
  · subst Q
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero,zero_pow (by decide : 2≠0),
      zero_mul,add_zero]
    positivity
  have hQpos : 0<Q := Nat.pos_of_ne_zero hQ
  let s : Finset ℚ := Finset.univ.image (fareyFrequency (Q:=Q))
  have hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q := by
    intro r hr
    obtain ⟨⟨q,u⟩,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
      rw [fareyFrequency,unitFrequency_den]
      omega⟩
  calc
    _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modularFourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
      Finset.sum_le_sum (fun _ _ => primitive_character_energy_le a)
    _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2 := by
      dsimp only [s]
      rw [Finset.sum_image (fareyFrequency_injective Q).injOn,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro u _
      rw [modularFourierSum_eq_bvExp]
      rfl
    _ ≤ _ := rational_additive_large_sieve s hQpos hs N a
theorem weighted_sum_mul_sq_le {ι : Type*} (s : Finset ι) (w f g : ι→ℝ)
    (hw : ∀ i∈s,0≤w i) :
    (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)
noncomputable def primitiveCharacterMean (Q : ℕ)
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) : ℝ :=
  ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
    ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
theorem primitiveCharacterMean_nonneg {Q : ℕ}
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ)
    (hf : ∀ q χ,0≤f q χ) : 0≤primitiveCharacterMean Q f := by
  apply Finset.sum_nonneg
  intro q _
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun χ _ => hf q χ))
theorem primitiveCharacterMean_cauchy {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    (primitiveCharacterMean Q (fun q χ=>f q χ*g q χ))^2≤
      primitiveCharacterMean Q (fun q χ=>f q χ^2)*
      primitiveCharacterMean Q (fun q χ=>g q χ^2) := by
  classical
  let w : (Σ q:Fin Q,DirichletCharacter ℂ (q.val+1))→ℝ := fun x =>
    if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
  have hw (x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1)) : 0≤w x := by
    dsimp [w]
    split <;> positivity
  have hsum (a : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
      (∑ x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1),w x*a x.1 x.2)=
        primitiveCharacterMean Q a := by
    rw [Fintype.sum_sigma]
    unfold primitiveCharacterMean
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro χ _
    dsimp [w]
    split <;> simp_all
  have h:=weighted_sum_mul_sq_le Finset.univ w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
    (fun x _ => hw x)
  rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
    ←hsum (fun q χ=>g q χ^2)]
  exact h
theorem bilinear_multiplicative_large_sieve (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    (primitiveCharacterMean Q (fun _ χ=>‖sequenceCharacterSum a χ*sequenceCharacterSum b χ‖))^2≤
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)) := by
  have h:=primitiveCharacterMean_cauchy (Q:=Q)
    (fun _ χ=>‖sequenceCharacterSum a χ‖) (fun _ χ=>‖sequenceCharacterSum b χ‖)
  simp only [norm_mul]
  exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
    (primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _))
    ((primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _)).trans (multiplicative_large_sieve Q M a)))
theorem exponential_kernel_offdiagonal_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s.erase i,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
  have h:=exponential_kernel_row_bound s θ hD hsep N hi
  rw [←Finset.sum_erase_add _ _ hi] at h
  have hd : ‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd] at h
  linarith
theorem residue_frequency_separation {q : ℕ} [NeZero q] {a b : ZMod q}
    (hab : a≠b) (m : ℤ) :
    1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m| := by
  have hz : (a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0 := by
    intro he
    have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
      sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
    exact hab (sub_eq_zero.mp h)
  have hnum : (1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he : (a.val:ℝ)/q-(b.val:ℝ)/q-m=
      ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ) := by
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos hq]
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
    div_le_div_of_nonneg_right hnum hq.le
theorem modularFourierSum_one {q N : ℕ} [NeZero q] (u : ZMod q) :
    modularFourierSum (q:=q) (fun _:Fin N=>1) u=
      ∑ n∈Finset.range N,bvExp ((n:ℝ)*((u.val:ℝ)/q)) := by
  unfold modularFourierSum
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  rw [one_mul]
  have he : (((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u := by simp
  rw [←he]
  have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
  simp only [Int.cast_natCast] at hh
  rw [hh]
  unfold bvExp
  push_cast
  congr 1
  ring
theorem primitive_polya_vinogradov {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤Real.sqrt q*(harmonic q:ℝ) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let : Fact (1<q) := ⟨hq⟩
  let θ : ZMod q→ℝ := fun x=>(x.val:ℝ)/q
  let f : ZMod q→ℝ := fun u=>‖∑ n∈Finset.range N,bvExp ((n:ℝ)*θ u)‖
  have hr : (∑ u∈(Finset.univ : Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ) := by
    have h:=exponential_kernel_offdiagonal_bound Finset.univ θ (by omega : 0<q)
      (fun _ _ _ _ hne m => residue_frequency_separation hne m) N (Finset.mem_univ (0:ZMod q))
    simpa only [θ,ZMod.val_zero,Nat.cast_zero,zero_div,sub_zero,f] using h
  have hu : Finset.univ.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(Finset.univ : Finset (ZMod q)).erase 0 := by
    intro x hx
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨Units.ne_zero u,Finset.mem_univ _⟩
  have hg:=primitive_character_gauss_expansion (fun _:Fin N=>1) hχ
  have hnorm : ‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
      ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ) := by
    calc
      _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := by
        simpa only [norm_mul,sequenceCharacterSum,one_mul] using congrArg norm hg
      _ ≤ ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := norm_sum_le _ _
      _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q) := by
        apply Finset.sum_le_sum
        intro u _
        rw [norm_mul,modularFourierSum_one]
        exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
      _ = ∑ x∈Finset.univ.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x := by
        rw [Finset.sum_image Units.val_injective.injOn]
      _ ≤ ∑ x∈(Finset.univ : Finset (ZMod q)).erase 0,f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hr
  have hgn : ‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=Real.sqrt q := by
    have hs:=primitive_gauss_norm_sq (primitive_inverse hχ)
    rw [←hs,Real.sqrt_sq (norm_nonneg _)]
  rw [hgn] at hnorm
  have hsq : (Real.sqrt (q:ℝ))^2=(q:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpos : 0<Real.sqrt (q:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
  have he : (q:ℝ)*(harmonic q:ℝ)=Real.sqrt q*(Real.sqrt q*(harmonic q:ℝ)) := by
    calc
      _ = (Real.sqrt (q:ℝ))^2*(harmonic q:ℝ) := by rw [hsq]
      _ = _ := by ring
  rw [he] at hnorm
  exact (mul_le_mul_iff_right₀ hpos).mp hnorm
end LargePrimeGaps
end OAI
-- VaughanIdentity
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem monotone_weighted_prefix_bound (g : ℕ→ℂ) (w : ℕ→ℝ) (hw : Monotone w)
    (hw0 : 0≤w 0) {B : ℝ} (hB : 0≤B) (N : ℕ)
    (hg : ∀ n≤N,‖∑ i∈Finset.range n,g i‖≤B) :
    ‖∑ i∈Finset.range N,(w i:ℂ)*g i‖≤2*w (N-1)*B := by
  have hwpos (n : ℕ) : 0≤w n := hw0.trans (hw (Nat.zero_le n))
  have hd (n : ℕ) : 0≤w (n+1)-w n := sub_nonneg.mpr (hw (by omega))
  have he:=Finset.sum_range_by_parts w g N
  simp only [Complex.real_smul] at he
  rw [he]
  calc
    _ ≤ ‖(w (N-1):ℂ)*(∑ i∈Finset.range N,g i)‖+
        ‖∑ i∈Finset.range (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈Finset.range (i+1),g j)‖ := norm_sub_le _ _
    _ ≤ w (N-1)*B+(∑ i∈Finset.range (N-1),(w (i+1)-w i)*B) := by
      apply add_le_add
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hwpos _)]
        exact mul_le_mul_of_nonneg_left (hg N le_rfl) (hwpos _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
        intro i hi
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd _)]
        exact mul_le_mul_of_nonneg_left (hg (i+1) (by have h:=Finset.mem_range.mp hi; omega)) (hd _)
    _ = w (N-1)*B+(w (N-1)-w 0)*B := by
      rw [←Finset.sum_mul,Finset.sum_range_sub]
    _ ≤ _ := by nlinarith
theorem log_nat_monotone : Monotone (fun n:ℕ=>Real.log n) := by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,Real.log_zero]
    by_cases hm : m=0
    · simp [hm]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast hnm)
theorem primitive_log_character_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n∈Finset.range N,(Real.log n:ℂ)*χ (n:ZMod q)‖≤
      2*Real.log N*(Real.sqrt q*(harmonic q:ℝ)) := by
  have hH : 0≤(harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hB : 0≤Real.sqrt q*(harmonic q:ℝ) := mul_nonneg (Real.sqrt_nonneg _) hH
  have h:=monotone_weighted_prefix_bound (fun n=>χ (n:ZMod q)) (fun n:ℕ=>Real.log n)
    log_nat_monotone (by simp) hB N (fun n _ => by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
      exact primitive_polya_vinogradov hq hχ n)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_nat_monotone (Nat.sub_le N 1)) (by norm_num)) hB)
theorem primitive_typeI_log_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈Finset.Icc 1 D,a d*χ (d:ZMod q)*
      (∑ n∈Finset.range (X/d+1),(Real.log n:ℂ)*χ (n:ZMod q))‖≤
      (∑ d∈Finset.Icc 1 D,‖a d‖)*
        (2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ))) := by
  calc
    _ ≤ ∑ d∈Finset.Icc 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈Finset.range (X/d+1),(Real.log n:ℂ)*χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈Finset.Icc 1 D,‖a d‖*(2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ))) := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · exact (primitive_log_character_bound hq hχ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_nat_monotone (Nat.add_le_add_right (Nat.div_le_self X d) 1)) (by norm_num))
            (mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega : q≠0)).le)))
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [Finset.sum_mul]
theorem primitive_typeI_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈Finset.Icc 1 D,a d*χ (d:ZMod q)*
      (∑ n∈Finset.range (X/d+1),χ (n:ZMod q))‖≤
      (∑ d∈Finset.Icc 1 D,‖a d‖)*(Real.sqrt q*(harmonic q:ℝ)) := by
  calc
    _ ≤ ∑ d∈Finset.Icc 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈Finset.range (X/d+1),χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈Finset.Icc 1 D,‖a d‖*(Real.sqrt q*(harmonic q:ℝ)) := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
        exact primitive_polya_vinogradov hq hχ (X/d+1)
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [Finset.sum_mul]
noncomputable def sequenceSize {N : ℕ} (a : Fin N→ℂ) : ℝ :=
  Real.sqrt (∑ n:Fin N,‖a n‖^2)
theorem sequenceSize_nonneg {N : ℕ} (a : Fin N→ℂ) : 0 ≤ sequenceSize a := Real.sqrt_nonneg _
theorem sequenceSize_sq {N : ℕ} (a : Fin N→ℂ) :
    sequenceSize a^2=∑ n:Fin N,‖a n‖^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
noncomputable def sequenceMask {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) : Fin N→ℂ :=
  fun n=>if p n then a n else 0
theorem sequenceMask_size_le {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    sequenceSize (sequenceMask p a) ≤ sequenceSize a := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro n _
  dsimp [sequenceMask]
  split <;> simp
theorem sequenceMask_size_partition {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)^2+sequenceSize (sequenceMask (fun n=>¬p n) a)^2=
      sequenceSize a^2 := by
  rw [sequenceSize_sq,sequenceSize_sq,sequenceSize_sq,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h:p n <;> simp [sequenceMask,h]
theorem sequenceMask_cauchy {M N : ℕ} (p : Fin M→Prop) (r : Fin N→Prop)
    (a : Fin M→ℂ) (b : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)*sequenceSize (sequenceMask r b)+
      sequenceSize (sequenceMask (fun m=>¬p m) a)*sequenceSize (sequenceMask (fun n=>¬r n) b) ≤
      sequenceSize a*sequenceSize b := by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Bool)
    (fun z=>if z then sequenceSize (sequenceMask p a) else sequenceSize (sequenceMask (fun m=>¬p m) a))
    (fun z=>if z then sequenceSize (sequenceMask r b) else sequenceSize (sequenceMask (fun n=>¬r n) b))
  simp at h
  rw [sequenceMask_size_partition,sequenceMask_size_partition,←mul_pow] at h
  exact (sq_le_sq₀ (add_nonneg (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))
    (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))) (mul_nonneg (sequenceSize_nonneg a) (sequenceSize_nonneg b))).mp h
noncomputable def sieveBilinearConstant (Q M N : ℕ) : ℝ :=
  Real.sqrt ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
    Real.sqrt ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
theorem sieveBilinearConstant_nonneg (Q M N : ℕ) : 0 ≤ sieveBilinearConstant Q M N := by
  unfold sieveBilinearConstant
  positivity
theorem bilinear_primitive_mean_le (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    primitiveCharacterMean Q (fun _ χ=>‖sequenceCharacterSum a χ*sequenceCharacterSum b χ‖) ≤
      sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  have h:=bilinear_multiplicative_large_sieve Q M N a b
  have hH : 0 ≤ (harmonic (Q^2):ℝ) := by
    by_cases hh:Q=0
    · simp [hh]
    · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
  have hM : 0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have hN : 0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have he : (sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b)^2=
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)) := by
    rw [mul_pow,mul_pow,sequenceSize_sq,sequenceSize_sq]
    unfold sieveBilinearConstant
    rw [mul_pow,Real.sq_sqrt hM,Real.sq_sqrt hN]
    ring
  rw [←he] at h
  exact (sq_le_sq₀ (primitiveCharacterMean_nonneg _ (fun _ _=>norm_nonneg _))
    (mul_nonneg (mul_nonneg (sieveBilinearConstant_nonneg _ _ _) (sequenceSize_nonneg _))
      (sequenceSize_nonneg _))).mp h
theorem primitiveCharacterMean_mono {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,f q χ ≤ g q χ) : primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply Finset.sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _=>h q χ)) (by positivity)
theorem primitiveCharacterMean_add {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>f q χ+g q χ)=
      primitiveCharacterMean Q f+primitiveCharacterMean Q g := by
  simp only [primitiveCharacterMean,Finset.sum_add_distrib,mul_add]
noncomputable def triangularCharacterSum {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
theorem triangularCharacterSum_split {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (H : ℕ) :
    triangularCharacterSum a b t χ=
      triangularCharacterSum (sequenceMask (fun m=>t m ≤ H) a) (sequenceMask (fun n=>n.val<H) b) t χ+
      sequenceCharacterSum (sequenceMask (fun m=>¬t m ≤ H) a) χ*
        sequenceCharacterSum (sequenceMask (fun n=>n.val<H) b) χ+
      triangularCharacterSum (sequenceMask (fun m=>¬t m ≤ H) a) (sequenceMask (fun n=>¬n.val<H) b) t χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
    simp [sequenceMask,hm,hn,ht] <;> (try omega) ; ring
theorem triangularCharacterSum_single {q M N L : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (hb : ∀ n,b n≠0→n.val=L) :
    triangularCharacterSum a b t χ=
      sequenceCharacterSum (sequenceMask (fun m=>L<t m) a) χ*sequenceCharacterSum b χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn:b n=0
  · simp [hn,sequenceMask]
  · have he:=hb n hn
    by_cases ht:L<t m <;> simp [sequenceMask,he,ht] ; ring
theorem triangular_primitive_mean_dyadic (Q M N k L : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (hb : ∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum a b t χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  induction k generalizing L a b with
  | zero =>
    have he (q:Fin Q) (χ : DirichletCharacter ℂ (q.val+1)) :=
      triangularCharacterSum_single a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega : n.val=L))
    simp only [he,Nat.cast_zero,zero_add,one_mul]
    exact (bilinear_primitive_mean_le Q M N _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sequenceMask_size_le _ _) (sieveBilinearConstant_nonneg _ _ _))
        (sequenceSize_nonneg _))
  | succ k ih =>
    let H:=L+2^k
    let p : Fin M→Prop := fun m=>t m ≤ H
    let r : Fin N→Prop := fun n=>n.val<H
    let a₀:=sequenceMask p a
    let a₁:=sequenceMask (fun m=>¬p m) a
    let b₀:=sequenceMask r b
    let b₁:=sequenceMask (fun n=>¬r n) b
    have hb₀ : ∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k := by
      intro n hn
      have hn' : b n≠0 ∧ n.val<H := by
        dsimp [b₀,sequenceMask,r] at hn
        split at hn <;> simp_all
      exact ⟨(hb n hn'.1).1,hn'.2⟩
    have hb₁ : ∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k := by
      intro n hn
      have hn' : b n≠0 ∧ ¬n.val<H := by
        dsimp [b₁,sequenceMask,r] at hn
        split at hn <;> simp_all
      have h:=hb n hn'.1
      simp only [pow_succ] at h
      dsimp [H]
      omega
    have hsplit := primitiveCharacterMean_mono (Q:=Q)
      (f:=fun _ χ=>‖triangularCharacterSum a b t χ‖)
      (g:=fun _ χ=>‖triangularCharacterSum a₀ b₀ t χ‖+
        ‖sequenceCharacterSum a₁ χ*sequenceCharacterSum b₀ χ‖+
        ‖triangularCharacterSum a₁ b₁ t χ‖) (fun _ χ=>by
          rw [triangularCharacterSum_split a b t χ H]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    rw [primitiveCharacterMean_add,primitiveCharacterMean_add] at hsplit
    have h0:=ih L a₀ b₀ hb₀
    have h1:=ih H a₁ b₁ hb₁
    have hR:=bilinear_primitive_mean_le Q M N a₁ b₀
    have hpair:=sequenceMask_cauchy p r a b
    have hcross : sequenceSize a₁*sequenceSize b₀ ≤ sequenceSize a*sequenceSize b :=
      mul_le_mul (sequenceMask_size_le _ _) (sequenceMask_size_le _ _)
        (sequenceSize_nonneg _) (sequenceSize_nonneg _)
    have hC:=sieveBilinearConstant_nonneg Q M N
    have hk : 0 ≤ (k:ℝ)+1 := by positivity
    have hp:=mul_le_mul_of_nonneg_left hpair (mul_nonneg hk hC)
    have hc:=mul_le_mul_of_nonneg_left hcross hC
    change sequenceSize a₀*sequenceSize b₀+sequenceSize a₁*sequenceSize b₁ ≤ _ at hpair
    change ((k:ℝ)+1)*sieveBilinearConstant Q M N*
      (sequenceSize a₀*sequenceSize b₀+sequenceSize a₁*sequenceSize b₁) ≤ _ at hp
    push_cast
    nlinarith only [hsplit,h0,h1,hR,hp,hc]
theorem triangular_primitive_mean_le (Q M N k : ℕ) (hk : N ≤ 2^k)
    (a : Fin M→ℂ) (b : Fin N→ℂ) (t : Fin M→ℕ) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum a b t χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  apply triangular_primitive_mean_dyadic Q M N k 0 a b t
  intro n _
  exact ⟨Nat.zero_le _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
theorem sum_divisorsAntidiagonal_hyperbola (X : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ n∈Finset.Icc 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈Finset.Icc 1 X,∑ m∈Finset.Icc 1 (X/d),F d m := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hn1,hnX⟩:=Finset.mem_Icc.mp hn
    obtain ⟨hdm,hn0⟩:=Nat.mem_divisorsAntidiagonal.mp hdm
    dsimp only at hn1 hnX hdm hn0
    have hd : 0 < d := by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,zero_mul] at hdm
      omega
    have hm : 0 < m := by
      by_contra hh
      have he : m=0 := by omega
      simp only [he,mul_zero] at hdm
      omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd,by nlinarith⟩,
      Finset.mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    have hn': d'*m' = n' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy).2).1
    subst d'; subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn; rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=Finset.mem_sigma.mp hy
    obtain ⟨hd1,hdX⟩:=Finset.mem_Icc.mp hd
    obtain ⟨hm1,hmX⟩:=Finset.mem_Icc.mp hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
      by have h: m*d ≤ X:=(Nat.le_div_iff_mul_le hd1).mp hmX; nlinarith⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
  · intro x _; rfl
noncomputable def arithmeticCharacterSum {q : ℕ} (X : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Icc 1 X,(f n:ℂ)*χ (n:ZMod q)
theorem arithmeticCharacterSum_convolution {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ d∈Finset.Icc 1 X,(f d:ℂ)*χ (d:ZMod q)*
        (∑ m∈Finset.Icc 1 (X/d),(g m:ℂ)*χ (m:ZMod q)) := by
  unfold arithmeticCharacterSum
  calc
    _ = ∑ n∈Finset.Icc 1 X,∑ p∈n.divisorsAntidiagonal,
        (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [ArithmeticFunction.mul_apply]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have he: p.1*p.2=n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [←he,Nat.cast_mul,map_mul]
      ring
    _ = _ := by
      rw [sum_divisorsAntidiagonal_hyperbola X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
      simp only [Finset.mul_sum,mul_assoc]
@[simp] theorem arithmeticCharacterSum_add {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f+g) χ=arithmeticCharacterSum X f χ+arithmeticCharacterSum X g χ := by
  simp [arithmeticCharacterSum,ArithmeticFunction.add_apply,add_mul,Finset.sum_add_distrib]
@[simp] theorem arithmeticCharacterSum_sub {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f-g) χ=arithmeticCharacterSum X f χ-arithmeticCharacterSum X g χ := by
  unfold arithmeticCharacterSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
  push_cast
  ring
theorem vaughan_character_identity {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ=
      arithmeticCharacterSum X (arithmeticCutoff U ArithmeticFunction.vonMangoldt) χ+
      arithmeticCharacterSum X (arithmeticCutoff V ArithmeticFunction.moebius*ArithmeticFunction.log) χ-
      arithmeticCharacterSum X (arithmeticCutoff V ArithmeticFunction.moebius*
        arithmeticCutoff U ArithmeticFunction.vonMangoldt*ArithmeticFunction.zeta) χ+
      arithmeticCharacterSum X ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ := by
  have h:=congrArg (fun f=>arithmeticCharacterSum X f χ) (vaughan_identity U V)
  simpa only [arithmeticCharacterSum_add,arithmeticCharacterSum_sub,vaughanSecondCoefficient,mul_assoc] using h
end LargePrimeGaps
end OAI
-- VaughanBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem sequenceSize_le_of_norm_le {N : ℕ} (a : Fin N→ℂ) {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ n,‖a n‖ ≤ A) : sequenceSize a ≤ Real.sqrt N*A := by
  have hh : sequenceSize a^2 ≤ (N:ℝ)*A^2 := by
    rw [sequenceSize_sq]
    calc
      _ ≤ ∑ _n:Fin N,A^2 := Finset.sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      _ = _ := by simp
  have hs : (Real.sqrt (N:ℝ))^2=(N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  apply (sq_le_sq₀ (sequenceSize_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hA)).mp
  simpa only [mul_pow,hs] using hh
noncomputable def vaughanFirstSequence (V M : ℕ) : Fin M→ℂ :=
  fun m=>if V < m.val then (ArithmeticFunction.moebius m.val:ℂ) else 0
noncomputable def vaughanSecondSequence (U N : ℕ) : Fin N→ℂ :=
  fun n=>(vaughanSecondCoefficient U n.val:ℂ)
theorem vaughanFirstSequence_norm_le (V M : ℕ) (m : Fin M) :
    ‖vaughanFirstSequence V M m‖ ≤ 1 := by
  unfold vaughanFirstSequence
  split_ifs
  · rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
  · simp
theorem vaughanFirstSequence_size_le (V M : ℕ) :
    sequenceSize (vaughanFirstSequence V M) ≤ Real.sqrt M := by
  simpa only [mul_one] using sequenceSize_le_of_norm_le (vaughanFirstSequence V M)
    zero_le_one (vaughanFirstSequence_norm_le V M)
theorem vaughanSecondSequence_norm_le (U N : ℕ) (n : Fin N) :
    ‖vaughanSecondSequence U N n‖ ≤ Real.log N := by
  rw [vaughanSecondSequence,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vaughanSecondCoefficient_nonneg _ _)]
  exact (vaughanSecondCoefficient_le_log _ _).trans (log_nat_monotone n.isLt.le)
theorem vaughanSecondSequence_size_le (U N : ℕ) :
    sequenceSize (vaughanSecondSequence U N) ≤ Real.sqrt N*Real.log N := by
  apply sequenceSize_le_of_norm_le _ _ (vaughanSecondSequence_norm_le U N)
  simpa using log_nat_monotone (Nat.zero_le N)
theorem vaughan_typeII_block_mean (Q X U V M N k : ℕ) (hk : N ≤ 2^k)
    (p : Fin M→Prop) (r : Fin N→Prop) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum
      (sequenceMask p (vaughanFirstSequence V M))
      (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*Real.sqrt M*(Real.sqrt N*Real.log N) := by
  have h:=triangular_primitive_mean_le Q M N k hk
    (sequenceMask p (vaughanFirstSequence V M))
    (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1)
  apply h.trans
  have hC : 0 ≤ ((k:ℝ)+1)*sieveBilinearConstant Q M N :=
    mul_nonneg (by positivity) (sieveBilinearConstant_nonneg _ _ _)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left
      ((sequenceMask_size_le _ _).trans (vaughanFirstSequence_size_le _ _)) hC
  · exact (sequenceMask_size_le _ _).trans (vaughanSecondSequence_size_le _ _)
  · exact sequenceSize_nonneg _
  · exact mul_nonneg hC (Real.sqrt_nonneg _)
theorem sum_Icc_one_eq_range_of_zero {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) (hF : F 0=0) (N : ℕ) :
    (∑ n∈Finset.Icc 1 N,F n)=∑ n∈Finset.range (N+1),F n := by
  apply Finset.sum_subset
  · intro n hn
    have h:=Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro n hn hn'
    have h:=Finset.mem_range.mp hn
    have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
    have he:n=0:=by omega
    simpa [he] using hF
theorem sum_range_filter_prefix {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) {N K : ℕ} (hK : K ≤ N) :
    (∑ n∈Finset.range (N+1),if n<K+1 then F n else 0)=
      ∑ n∈Finset.range (K+1),F n := by
  rw [←Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter,Finset.mem_range]
  omega
theorem arithmeticCharacterSum_convolution_triangular {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
        (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution]
  rw [sum_Icc_one_eq_range_of_zero (fun d=>(f d:ℂ)*χ (d:ZMod q)*
    (∑ m∈Finset.Icc 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
  have he : triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
      (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
      ∑ m∈Finset.range (X+1),∑ n∈Finset.range (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum
    trans ∑ m:Fin (X+1),∑ n∈Finset.range (X+1),
      if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply Finset.sum_congr rfl
      intro m _
      exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
        if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈Finset.range (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  apply Finset.sum_congr rfl
  intro m _
  rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [←sum_range_filter_prefix (fun n=>(g n:ℂ)*χ (n:ZMod q)) (Nat.div_le_self X m)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> ring
theorem vaughan_typeII_exact {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ=
      triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution_triangular]
  congr 1
  funext m
  change (((ArithmeticFunction.moebius m.val:ℝ)-
    (if m.val ≤ V then (ArithmeticFunction.moebius m.val:ℝ) else 0):ℝ):ℂ)=_
  by_cases hm:m.val ≤ V
  · simp [vaughanFirstSequence,hm,not_lt_of_ge hm]
  · simp [vaughanFirstSequence,hm,lt_of_not_ge hm]
noncomputable def arithmeticL1 (X : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ n∈Finset.Icc 1 X,|f n|
theorem arithmeticCharacterSum_le_l1 {q : ℕ} (X : ℕ)
    (f : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    ‖arithmeticCharacterSum X f χ‖ ≤ arithmeticL1 X f := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
theorem arithmeticL1_cutoff_le (X D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ n∈Finset.Icc 1 D,|f n| ≤ A) :
    arithmeticL1 X (arithmeticCutoff D f) ≤ (D:ℝ)*A := by
  have he : arithmeticL1 X (arithmeticCutoff D f)=
      ∑ n∈(Finset.Icc 1 X).filter (fun n=>n ≤ D),|f n| := by
    simp only [arithmeticL1,arithmeticCutoff_apply,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  rw [he]
  have hs : (Finset.Icc 1 X).filter (fun n=>n ≤ D) ⊆ Finset.Icc 1 D := by
    intro n hn
    obtain ⟨hn,hnD⟩:=Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,hnD⟩
  calc
    _ ≤ ∑ _n∈(Finset.Icc 1 X).filter (fun n=>n ≤ D),A :=
      Finset.sum_le_sum (fun n hn=>hf n (hs hn))
    _ = (((Finset.Icc 1 X).filter (fun n=>n ≤ D)).card:ℝ)*A := by simp
    _ ≤ (D:ℝ)*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast (by simpa using Finset.card_le_card hs)
theorem arithmeticCharacterSum_log_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*ArithmeticFunction.log) χ‖ ≤
      arithmeticL1 X f*(2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ))) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈Finset.Icc 1 (X/d),
      (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
      ∑ n∈Finset.range (X/d+1),(Real.log n:ℂ)*χ (n:ZMod q) := by
    exact sum_Icc_one_eq_range_of_zero _ (by simp) _
  simp only [he]
  have h:=primitive_typeI_log_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,Complex.norm_real,Real.norm_eq_abs] using h
theorem arithmeticCharacterSum_zeta_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) χ‖ ≤
      arithmeticL1 X f*(Real.sqrt q*(harmonic q:ℝ)) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈Finset.Icc 1 (X/d),
      ((ArithmeticFunction.zeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
      ∑ n∈Finset.range (X/d+1),χ (n:ZMod q) := by
    trans ∑ n∈Finset.Icc 1 (X/d),χ (n:ZMod q)
    · apply Finset.sum_congr rfl
      intro n hn
      have hn0:n≠0:=by have h:=(Finset.mem_Icc.mp hn).1; omega
      simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
    · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
  simp only [he]
  have h:=primitive_typeI_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,Complex.norm_real,Real.norm_eq_abs] using h
theorem arithmeticCutoff_mul_support (U V n : ℕ) (f g : ArithmeticFunction ℝ)
    (hn : U*V < n) : (arithmeticCutoff U f*arithmeticCutoff V g) n=0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have he:p.1*p.2=n:=(Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h1:p.1 ≤ U
  · by_cases h2:p.2 ≤ V
    · have h:=Nat.mul_le_mul h1 h2
      omega
    · simp [arithmeticCutoff_apply,h2]
  · simp [arithmeticCutoff_apply,h1]
theorem vaughanShortCoefficient_abs_le (U V n : ℕ) :
    |(arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
      arithmeticCutoff U ArithmeticFunction.vonMangoldt) n| ≤ Real.log n := by
  rw [ArithmeticFunction.mul_apply]
  calc
    _ ≤ ∑ p∈n.divisorsAntidiagonal,
        |arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ) p.1*
          arithmeticCutoff U ArithmeticFunction.vonMangoldt p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p∈n.divisorsAntidiagonal,ArithmeticFunction.vonMangoldt p.2 := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul]
      have hm: |arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ) p.1| ≤ 1 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · rw [ArithmeticFunction.intCoe_apply]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
        · simp
      have hl: |arithmeticCutoff U ArithmeticFunction.vonMangoldt p.2| ≤
          ArithmeticFunction.vonMangoldt p.2 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · exact (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
        · simp
      exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>ArithmeticFunction.vonMangoldt d),
        ArithmeticFunction.vonMangoldt_sum]
theorem arithmeticCutoff_eq_of_support (D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ n,D<n→f n=0) : arithmeticCutoff D f=f := by
  ext n
  by_cases hn:n ≤ D
  · simp [arithmeticCutoff_apply,hn]
  · simp [arithmeticCutoff_apply,hn,hf n (lt_of_not_ge hn)]
theorem vonMangoldt_cutoff_l1 (X U : ℕ) :
    arithmeticL1 X (arithmeticCutoff U ArithmeticFunction.vonMangoldt) ≤ (U:ℝ)*Real.log U := by
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (Nat.zero_le U)
  · intro n hn
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (log_nat_monotone (Finset.mem_Icc.mp hn).2)
theorem moebius_cutoff_l1 (X V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)) ≤ V := by
  have h:=arithmeticL1_cutoff_le X V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)
    zero_le_one (fun n _=>by
      rw [ArithmeticFunction.intCoe_apply]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
  simpa only [mul_one] using h
theorem vaughanShortCoefficient_l1 (X U V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
      arithmeticCutoff U ArithmeticFunction.vonMangoldt) ≤ (V*U:ℕ)*Real.log (V*U:ℕ) := by
  let f:=arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
    arithmeticCutoff U ArithmeticFunction.vonMangoldt
  have he : arithmeticCutoff (V*U) f=f :=
    arithmeticCutoff_eq_of_support _ _ (fun n hn=>arithmeticCutoff_mul_support V U n _ _ hn)
  change arithmeticL1 X f ≤ _
  rw [←he]
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (Nat.zero_le (V*U))
  · intro n hn
    exact (vaughanShortCoefficient_abs_le U V n).trans (log_nat_monotone (Finset.mem_Icc.mp hn).2)
theorem primitive_vaughan_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X U V : ℕ) :
    ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ ≤
      (U:ℝ)*Real.log U+
      (V:ℝ)*(2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ)))+
      ((V*U:ℕ)*Real.log (V*U:ℕ))*(Real.sqrt q*(harmonic q:ℝ))+
      ‖triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ‖ := by
  have hH : 0 ≤ (harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hK : 0 ≤ Real.sqrt q*(harmonic q:ℝ) := mul_nonneg (Real.sqrt_nonneg _) hH
  have hL : 0 ≤ (2:ℝ)*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
  have h0 := (arithmeticCharacterSum_le_l1 X (arithmeticCutoff U ArithmeticFunction.vonMangoldt) χ).trans
    (vonMangoldt_cutoff_l1 X U)
  have h1 := (arithmeticCharacterSum_log_convolution_bound hq hχ X
    (arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ))).trans
      (mul_le_mul_of_nonneg_right (moebius_cutoff_l1 X V) hL)
  have h2 := (arithmeticCharacterSum_zeta_convolution_bound hq hχ X
    (arithmeticCutoff V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
      arithmeticCutoff U ArithmeticFunction.vonMangoldt)).trans
      (mul_le_mul_of_nonneg_right (vaughanShortCoefficient_l1 X U V) hK)
  rw [vaughan_character_identity,vaughan_typeII_exact]
  apply le_trans (norm_add_le _ _)
  apply add_le_add _ le_rfl
  apply le_trans (norm_sub_le _ _)
  apply add_le_add _ h2
  exact (norm_add_le _ _).trans (add_le_add h0 h1)
noncomputable def hyperbolaBlock {q : ℕ} (X D E : ℕ)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m∈Finset.Ico D E,a m*χ (m:ZMod q)*
    (∑ n∈Finset.range (X/m+1),b n*χ (n:ZMod q))
theorem hyperbolaBlock_eq_triangle {q : ℕ} (X D E : ℕ) (hD : 0 < D)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E a b χ=
      triangularCharacterSum (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
        (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ := by
  classical
  have hf : (Finset.range E).filter (fun m=>D ≤ m)=Finset.Ico D E := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  have he : triangularCharacterSum
      (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
      (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
      ∑ m∈Finset.range E,∑ n∈Finset.range (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum sequenceMask
    trans ∑ m:Fin E,∑ n∈Finset.range (X/D+1),
      if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply Finset.sum_congr rfl
      intro m _
      by_cases hm:D ≤ m.val <;>
        simpa only [hm,ite_true,ite_false] using
          (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
            if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈Finset.range (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  unfold hyperbolaBlock
  rw [←hf,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm:D ≤ m
  · simp only [hm,ite_true]
    rw [←sum_range_filter_prefix (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  · simp [hm]
theorem sum_Ico_one_pow_two {A : Type*} [AddCommMonoid A] (F : ℕ→A) (k : ℕ) :
    (∑ m∈Finset.Ico 1 (2^k),F m)=
      ∑ j∈Finset.range k,∑ m∈Finset.Ico (2^j) (2^(j+1)),F m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,←ih,Finset.sum_Ico_consecutive]
    · exact one_le_pow₀ (by omega)
    · exact pow_le_pow_right₀ (by omega) (Nat.le_succ k)
theorem vaughan_hyperbolaBlock_mean (Q X U V D E k : ℕ) (hD : 0 < D)
    (hk : X/D+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q E (X/D+1)*Real.sqrt E*
        (Real.sqrt ((X/D+1:ℕ):ℝ)*Real.log ((X/D+1:ℕ):ℝ)) := by
  have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
    (fun m=>D ≤ m.val) (fun _=>True)
  have hr : sequenceMask (fun _ : Fin (X/D+1)=>True)
      (vaughanSecondSequence U (X/D+1))=vaughanSecondSequence U (X/D+1) := by
    funext n
    simp [sequenceMask]
  rw [hr] at h
  have he : (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖)=
      (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖triangularCharacterSum
        (sequenceMask (fun m:Fin E=>D ≤ m.val) (vaughanFirstSequence V E))
        (vaughanSecondSequence U (X/D+1)) (fun m=>X/m.val+1) χ‖) := by
    funext q χ
    rw [hyperbolaBlock_eq_triangle X D E hD]
    rfl
  rw [he]
  exact h
theorem hyperbolaBlock_extend {q : ℕ} (X E : ℕ) (hE : X+1 ≤ E)
    (a b : ℕ→ℂ) (hb : b 0=0) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ := by
  unfold hyperbolaBlock
  apply Finset.sum_subset
  · intro m hm
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
      ((Finset.mem_Ico.mp hm).2).trans_le hE⟩
  · intro m hm hm'
    have hx : X < m := by
      have h:=Finset.mem_Ico.mp hm
      have hh : ¬(1 ≤ m ∧ m < X+1) := by simpa only [Finset.mem_Ico] using hm'
      omega
    simp [Nat.div_eq_of_lt hx,hb]
theorem arithmeticCharacterSum_convolution_dyadic {q : ℕ} (X k : ℕ)
    (hk : X+1 ≤ 2^k) (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ j∈Finset.range k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution]
  have he : (∑ m∈Finset.Icc 1 X,(f m:ℂ)*χ (m:ZMod q)*
      ∑ n∈Finset.Icc 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
      hyperbolaBlock X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
    unfold hyperbolaBlock
    rw [show Finset.Ico 1 (X+1)=Finset.Icc 1 X by ext m; simp]
    apply Finset.sum_congr rfl
    intro m _
    rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
  exact sum_Ico_one_pow_two _ k
theorem vaughan_typeII_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ=
      ∑ j∈Finset.range k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution_dyadic X k hk]
  have hf : (fun m=>(((ArithmeticFunction.moebius-
        arithmeticCutoff V ArithmeticFunction.moebius):ArithmeticFunction ℝ) m:ℂ))=
      (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0) := by
    funext m
    change (((ArithmeticFunction.moebius m:ℝ)-
      (if m ≤ V then (ArithmeticFunction.moebius m:ℝ) else 0):ℝ):ℂ)=_
    by_cases hm:m ≤ V
    · simp [hm,not_lt_of_ge hm]
    · simp [hm,lt_of_not_ge hm]
  rw [hf]
end LargePrimeGaps
end OAI
-- DyadicMeans
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
theorem primitiveCharacterMean_sum {ι : Type*} (Q : ℕ) (s : Finset ι)
    (f : ι→(q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>∑ i∈s,f i q χ)=
      ∑ i∈s,primitiveCharacterMean Q (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [primitiveCharacterMean]
  | cons a s ha ih =>
    simp only [Finset.sum_cons,primitiveCharacterMean_add,ih]
theorem vaughan_hyperbolaBlock_zero_left {q : ℕ} (X U V D E : ℕ)
    (hE : E ≤ V+1) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply Finset.sum_eq_zero
  intro m hm
  have h:=Finset.mem_Ico.mp hm
  have hn:¬V < m:=by omega
  simp [hn]
theorem vaughan_hyperbolaBlock_zero_right {q : ℕ} (X U V D E : ℕ)
    (hD : 0 < D) (hU : X/D ≤ U) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply Finset.sum_eq_zero
  intro m hm
  have hmD: D ≤ m:=(Finset.mem_Ico.mp hm).1
  have hnU:X/m ≤ U:=(Nat.div_le_div_left hmD hD).trans hU
  have hz:(∑ n∈Finset.range (X/m+1),(vaughanSecondCoefficient U n:ℂ)*χ (n:ZMod q))=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnle:n ≤ U:=by have h:=Finset.mem_range.mp hn; omega
    simp [vaughanSecondCoefficient_zero_of_le hnle]
  rw [hz,mul_zero]
theorem vaughan_typeII_active_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ=
      ∑ j∈(Finset.range k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        hyperbolaBlock X (2^j) (2^(j+1))
          (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0)
          (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [vaughan_typeII_dyadic X U V k hk]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hj'
  have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j) := by
    simpa only [Finset.mem_filter,hj,true_and] using hj'
  by_cases hl:V+1 < 2^(j+1)
  · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
      (pow_pos (by omega) _) (by omega) χ
  · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
theorem vaughan_typeII_active_mean (Q X U V k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ‖) ≤
      ∑ j∈(Finset.range k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        ((k:ℝ)+1)*sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
          Real.sqrt ((2^(j+1):ℕ):ℝ)*
            (Real.sqrt ((X/2^j+1:ℕ):ℝ)*Real.log ((X/2^j+1:ℕ):ℝ)) := by
  have h:=primitiveCharacterMean_mono (Q:=Q)
    (f:=fun _ χ=>‖arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ‖)
    (g:=fun _ χ=>∑ j∈(Finset.range k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
      ‖hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) (fun _ χ=>by
          rw [vaughan_typeII_active_dyadic X U V k hk]
          exact norm_sum_le _ _)
  rw [primitiveCharacterMean_sum] at h
  apply h.trans
  apply Finset.sum_le_sum
  intro j _
  exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
    (pow_pos (by omega) _) ((Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans hk)
theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sqrt_nonneg a,Real.sqrt_nonneg b]
theorem sqrt_bilinear_expansion {m n z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hz : 0 ≤ z) :
    (Real.sqrt (m+z)*Real.sqrt (n+z))*Real.sqrt m*Real.sqrt n ≤
      m*n+Real.sqrt z*(m*Real.sqrt n+n*Real.sqrt m)+z*Real.sqrt m*Real.sqrt n := by
  have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
    (Real.sqrt_nonneg _) (by positivity : 0 ≤ Real.sqrt m+Real.sqrt z)
  calc
    _ ≤ ((Real.sqrt m+Real.sqrt z)*(Real.sqrt n+Real.sqrt z))*Real.sqrt m*Real.sqrt n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = (Real.sqrt m)^2*(Real.sqrt n)^2+
        Real.sqrt z*((Real.sqrt m)^2*Real.sqrt n+(Real.sqrt n)^2*Real.sqrt m)+
        (Real.sqrt z)^2*Real.sqrt m*Real.sqrt n := by ring
    _ = _ := by rw [Real.sq_sqrt hm,Real.sq_sqrt hn,Real.sq_sqrt hz]
theorem sqrt_product_le_twice {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hab : a*b ≤ 4*x) :
    Real.sqrt a*Real.sqrt b ≤ 2*Real.sqrt x := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hx]
  norm_num
  exact hab
theorem sqrt_bilinear_hyperbolic_bound {m n x t z : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hx : 0 ≤ x) (ht : 0 < t) (hz : 0 ≤ z)
    (hmn : m*n ≤ 4*x) (hmt : m*t ≤ 4*x) (hnt : n*t ≤ 4*x) :
    (Real.sqrt (m+z)*Real.sqrt (n+z))*Real.sqrt m*Real.sqrt n ≤
      4*x+Real.sqrt z*(8*x/Real.sqrt t)+z*(2*Real.sqrt x) := by
  have hmn' := sqrt_product_le_twice hm hn hx hmn
  have hmt' := sqrt_product_le_twice hm ht.le hx hmt
  have hnt' := sqrt_product_le_twice hn ht.le hx hnt
  have hcross : (m*Real.sqrt n+n*Real.sqrt m)*Real.sqrt t ≤ 8*x := by
    calc
      _ = (Real.sqrt m*Real.sqrt n)*
          (Real.sqrt m*Real.sqrt t+Real.sqrt n*Real.sqrt t) := by
        calc
          _ = ((Real.sqrt m)^2*Real.sqrt n+(Real.sqrt n)^2*Real.sqrt m)*Real.sqrt t := by
            rw [Real.sq_sqrt hm,Real.sq_sqrt hn]
          _ = _ := by ring
      _ ≤ (2*Real.sqrt x)*(4*Real.sqrt x) :=
        mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith [Real.sq_sqrt hx]
  have hc : m*Real.sqrt n+n*Real.sqrt m ≤ 8*x/Real.sqrt t :=
    (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
  apply (sqrt_bilinear_expansion hm hn hz).trans
  simpa only [mul_assoc] using
    (add_le_add (add_le_add hmn (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_left hmn' hz))
theorem vaughan_active_dimensions (X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
    (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X := by
  have hD : 0 < 2^j := pow_pos (by omega) _
  have hprod : (T+1)*2^j ≤ X := (Nat.le_div_iff_mul_le hD).mp (by omega)
  have hX : 2^j ≤ X := by nlinarith
  have hdiv := Nat.div_mul_le_self X (2^j)
  have hpow : 2^(j+1)=2*2^j := by rw [pow_succ]; omega
  have harea : (2^(j+1))*(X/2^j+1) ≤ 4*X := by rw [hpow]; nlinarith
  refine ⟨harea,?_,?_⟩
  · rw [hpow]
    nlinarith
  · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
noncomputable def vaughanBilinearBound (Q X T : ℕ) : ℝ :=
  let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
  4*(X:ℝ)+Real.sqrt z*(8*(X:ℝ)/Real.sqrt (T+1:ℕ))+z*(2*Real.sqrt X)
theorem harmonic_real_nonneg (n : ℕ) : 0 ≤ (harmonic n:ℝ) := by
  by_cases hn:n=0
  · simp [hn]
  · exact_mod_cast (harmonic_pos hn).le
theorem vaughanBilinearBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanBilinearBound Q X T := by
  have hh:=harmonic_real_nonneg (Q^2)
  unfold vaughanBilinearBound
  positivity
theorem vaughan_active_bilinear_bound (Q X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
      Real.sqrt ((2^(j+1):ℕ):ℝ)*Real.sqrt ((X/2^j+1:ℕ):ℝ) ≤
        vaughanBilinearBound Q X T := by
  obtain ⟨hmn,hmt,hnt⟩:=vaughan_active_dimensions X T j hleft hright
  apply sqrt_bilinear_hyperbolic_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _))
  · exact_mod_cast hmn
  · exact_mod_cast hmt
  · exact_mod_cast hnt
theorem vaughan_typeII_equal_cutoff_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff T ArithmeticFunction.moebius)*
        vaughanSecondCoefficient T) χ‖) ≤
      (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*Real.log (X+1:ℕ) := by
  apply (vaughan_typeII_active_mean Q X T T k hk).trans
  let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*Real.log (X+1:ℕ)
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X+1 by omega)))
  apply le_trans (b:=∑ _j∈(Finset.range k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
  · apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hj).2
    have hb:=vaughan_active_bilinear_bound Q X T j hl hr
    have hlog : Real.log ((X/2^j+1:ℕ):ℝ) ≤ Real.log (X+1:ℕ) :=
      log_nat_monotone (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
    have hlog0 : 0 ≤ Real.log ((X/2^j+1:ℕ):ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
    calc
      _ = ((k:ℝ)+1)*(sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
          Real.sqrt ((2^(j+1):ℕ):ℝ)*Real.sqrt ((X/2^j+1:ℕ):ℝ))*
            Real.log ((X/2^j+1:ℕ):ℝ) := by ring
      _ ≤ K := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hlog hlog0
        (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
  · rw [Finset.sum_const,nsmul_eq_mul]
    have hc : (((Finset.range k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k := by
      exact_mod_cast (Finset.card_filter_le (Finset.range k) _).trans_eq (Finset.card_range k)
    exact (mul_le_mul_of_nonneg_right hc hK).trans_eq (by dsimp [K]; ring)
theorem primitiveCharacterMean_mono_primitive {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
    primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro χ hχ
  exact h q χ (Finset.mem_filter.mp hχ).2
theorem primitiveCharacterMean_constant_le (Q : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    primitiveCharacterMean Q (fun _ _=>A) ≤ (Q:ℝ)^2*A := by
  classical
  calc
    _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A := by
      apply Finset.sum_le_sum
      intro q _
      let d:=q.val+1
      have hd:0 < d:=by dsimp [d]; omega
      let : NeZero d:=⟨by omega⟩
      have hphi:0 < (d.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hd
      have hcard:Fintype.card (DirichletCharacter ℂ d)=d.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      have hnum:(((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient := by
        exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ d)) _).trans_eq
          (by rw [Finset.card_univ,hcard])
      change (d:ℝ)/d.totient*(∑ _χ∈(Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,A) ≤ _
      rw [Finset.sum_const,nsmul_eq_mul]
      calc
        _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum hA) (by positivity)
        _ = (d:ℝ)*A := by field_simp
        _ ≤ (Q:ℝ)*A := mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
    _ = _ := by simp; ring
noncomputable def vaughanShortBound (Q X T : ℕ) : ℝ :=
  let K:=Real.sqrt Q*(1+Real.log Q)
  (T:ℝ)*Real.log T+(T:ℝ)*(2*Real.log (X+1:ℕ)*K)+
    ((T*T:ℕ)*Real.log (T*T:ℕ))*K
theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n:ℝ) := by
  simpa using log_nat_monotone (Nat.zero_le n)
theorem vaughanShortBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanShortBound Q X T := by
  have hQ:=log_nat_nonneg Q
  have hT:=log_nat_nonneg T
  have hX:=log_nat_nonneg (X+1)
  have hTT:=log_nat_nonneg (T*T)
  unfold vaughanShortBound
  positivity
theorem polya_constant_le {q Q : ℕ} (hqQ : q ≤ Q) :
    Real.sqrt q*(harmonic q:ℝ) ≤ Real.sqrt Q*(1+Real.log Q) := by
  apply mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hqQ))
    ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (log_nat_monotone hqQ)))
    (harmonic_real_nonneg _) (Real.sqrt_nonneg _)
theorem primitive_vaughan_bound_uniform {q Q : ℕ} (hq : 1 < q) (hqQ : q ≤ Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X T : ℕ) :
    ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ ≤
      vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((ArithmeticFunction.moebius-arithmeticCutoff T ArithmeticFunction.moebius)*
          vaughanSecondCoefficient T) χ‖ := by
  rw [vaughan_typeII_exact]
  apply (primitive_vaughan_bound hq hχ X T T).trans
  apply add_le_add_left
  unfold vaughanShortBound
  apply add_le_add
  · apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _))
theorem finite_vaughan_primitive_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
      ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ else 0) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*Real.log (X+1:ℕ) := by
  have h:=primitiveCharacterMean_mono_primitive (Q:=Q)
    (f:=fun q χ=>if 1 < q.val+1 then ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ else 0)
    (g:=fun _ χ=>vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((ArithmeticFunction.moebius-arithmeticCutoff T ArithmeticFunction.moebius)*
          vaughanSecondCoefficient T) χ‖) (fun q χ hχ=>by
      by_cases hq:1 < q.val+1
      · rw [if_pos hq]
        exact primitive_vaughan_bound_uniform hq (by omega) hχ X T
      · rw [if_neg hq]
        exact add_nonneg (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
  rw [primitiveCharacterMean_add] at h
  exact h.trans (add_le_add (primitiveCharacterMean_constant_le _ (vaughanShortBound_nonneg _ _ _))
    (vaughan_typeII_equal_cutoff_mean Q X T k hk))
theorem primitive_ne_one {q : ℕ} (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  let : NeZero q:=⟨by omega⟩
  intro he
  have hc:=hχ
  rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
  omega
theorem primeCharacterPrefix_nat {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) :
    primeCharacterPrefix (X:ℝ) χ=arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ := by
  have he : Finset.Ioc 0 X=Finset.Icc 1 X := by ext n; simp; omega
  simp only [primeCharacterPrefix,arithmeticCharacterSum,Nat.floor_natCast,he,mul_comm]
theorem primitiveErrorMass_eq_vonMangoldt_sum (X : ℕ) {q : ℕ} (hq : 1 < q) :
    primitiveErrorMass (X:ℝ) q=
      ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ := by
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [primeCharacterError,if_neg (primitive_ne_one hq (Finset.mem_filter.mp hχ).2),
    sub_zero,primeCharacterPrefix_nat]
theorem sum_Icc_one_eq_sum_fin {A : Type*} [AddCommMonoid A] (F : ℕ→A) (Q : ℕ) :
    (∑ d∈Finset.Icc 1 Q,F d)=∑ q:Fin Q,F (q.val+1) := by
  classical
  apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=Finset.mem_Icc.mp hd; omega⟩:Fin Q))
  · intro d hd
    exact Finset.mem_univ _
  · intro a ha b hb he
    have hh:=congrArg Fin.val he
    have h1:=Finset.mem_Icc.mp ha
    have h2:=Finset.mem_Icc.mp hb
    dsimp at hh
    omega
  · intro q _
    refine ⟨q.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    apply Fin.ext
    simp
  · intro d hd
    have h:=Finset.mem_Icc.mp hd
    simp only [show d-1+1=d by omega]

end LargePrimeGaps
end OAI

end

section

-- MellinSmoothing
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma hasMellin_rieszKernel {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh
lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1≤‖s+1‖ := by have h := Complex.re_le_norm (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith
lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]
lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring
lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring
lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n
noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have he : Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_Ioc] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,Finset.sum_union hd]
  have hs : (∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring
lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply Finset.sum_le_sum
      intro n hn'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)
lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp

end LargePrimeGaps
end OAI

end

-- (the embedded copy of reductions/Erdos820.erdos_820.variants.erdos_lower.R1.lean is dropped here: this file imports it)

section

-- Step Erdos820.erdos_820.variants.erdos_lower.R1.H2: hypothesis H2 of reduction Erdos820.erdos_820.variants.erdos_lower.R1
-- Credit: @ivillar

/-
# The primes `p` with `p - 1 ∣ n` multiply to less than `H n ^ 2`

Take `k < l = H n` with `k ^ n - 1` and `l ^ n - 1` coprime. A prime `p` with `p - 1 ∣ n` dividing
neither `k` nor `l` would divide both `k ^ n - 1` and `l ^ n - 1` by Fermat's little theorem. So
every such prime divides `k * l`, hence so does their product, and `k * l < l ^ 2`.
-/

namespace Erdos820ProdStep

theorem prod_lt : ∀ n : ℕ, 1 ≤ n →
    (∏ p ∈ (Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n), p) <
      Erdos820.H n ^ 2 := by
  intro n hn
  obtain ⟨k, hk2, hkl, hcop⟩ := Erdos820.H_spec hn
  have key : ∀ p ∈ (Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n),
      p ∣ k * Erdos820.H n := by
    intro p hp
    obtain ⟨-, hpp, hdvd⟩ := Finset.mem_filter.mp hp
    by_contra hnd
    have hk : ¬ p ∣ k := fun h => hnd (h.mul_right _)
    have hl : ¬ p ∣ Erdos820.H n := fun h => hnd (h.mul_left _)
    have aux : ∀ a : ℕ, ¬ p ∣ a → p ∣ a ^ n - 1 := by
      intro a ha
      have hc : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hpp).mpr ha).symm
      have h1 : a ^ (p - 1) ≡ 1 [MOD p] := by
        have h := Nat.ModEq.pow_totient hc
        rwa [Nat.totient_prime hpp] at h
      obtain ⟨m, hm⟩ := hdvd
      have h2 : a ^ n ≡ 1 [MOD p] := by
        rw [hm, pow_mul]
        simpa using h1.pow m
      have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact ha (dvd_zero p))
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha0)).mp h2.symm
    have h := Nat.dvd_gcd (aux k hk) (aux _ hl)
    rw [Nat.Coprime.gcd_eq_one hcop] at h
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h)
  have hdiv : (∏ p ∈ (Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n), p) ∣
      k * Erdos820.H n :=
    Finset.prod_primes_dvd (k * Erdos820.H n)
      (fun p hp => (Finset.mem_filter.mp hp).2.1.prime) key
  have hl0 : 0 < Erdos820.H n := by omega
  calc (∏ p ∈ (Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n), p)
      ≤ k * Erdos820.H n := Nat.le_of_dvd (Nat.mul_pos (by omega) hl0) hdiv
    _ < Erdos820.H n * Erdos820.H n := Nat.mul_lt_mul_of_pos_right hkl hl0
    _ = Erdos820.H n ^ 2 := (sq _).symm

end Erdos820ProdStep

end

section

namespace OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R2

open Finset Filter

/-- Finite averaging with a positive multiplier at most x. -/
def H2 : Prop := ∀ k x : ℕ, 0 < k → 0 < x → ∃ t ∈ Icc 1 x,
  (∑ d ∈ k.divisors, d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p-1)).card) ≤
    x * ((range (k*t+2)).filter (fun p => p.Prime ∧ p-1 ∣ k*t)).card

theorem weight_eq (k x : ℕ) (hk : 0 < k) :
    (∑ d ∈ k.divisors, d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p-1)).card) =
      ∑ p ∈ Nat.primesLE x, k.gcd (p-1) := by
  classical
  calc
    _ = ∑ d ∈ k.divisors, ∑ p ∈ Nat.primesLE x, if d ∣ p-1 then d.totient else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      simp [Nat.mul_comm]
    _ = ∑ p ∈ Nat.primesLE x, ∑ d ∈ k.divisors, if d ∣ p-1 then d.totient else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, ← Nat.sum_totient (k.gcd (p-1))]
      congr 1
      ext d
      simp [Nat.mem_divisors, hk.ne', (Nat.gcd_pos_of_pos_left (p-1) hk).ne', Nat.dvd_gcd_iff]

theorem manyMultipliers (k x p : ℕ) (hp : p ∈ Nat.primesLE x) :
    k.gcd (p-1) ≤ ((Icc 1 x).filter (fun t => p-1 ∣ k*t)).card := by
  obtain ⟨px, prime⟩ := mem_filter.mp hp
  have ple : p ≤ x := by simpa only [mem_range, Nat.lt_succ_iff] using px
  have pmpos : 0 < p-1 := by have := prime.two_le; omega
  let g := k.gcd (p-1)
  let q := (p-1)/g
  have divide : g ∣ p-1 := Nat.gcd_dvd_right ..
  have level : q*g = p-1 := Nat.div_mul_cancel divide
  have qpos : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at level; omega
  have gk : g ∣ k := Nat.gcd_dvd_left ..
  have incl : ∀ i ∈ Icc 1 g, q*i ∈ (Icc 1 x).filter (fun t => p-1 ∣ k*t) := by
    intro i hi
    obtain ⟨hi1,hig⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact Nat.mul_pos qpos hi1, ?_⟩, ?_⟩
    · have h := Nat.mul_le_mul_left q hig
      omega
    · obtain ⟨u,hu⟩ := gk
      refine ⟨u*i, ?_⟩
      rw [hu, ← level]
      ring
  have card := card_le_card_of_injOn (fun i : ℕ => q*i) incl
    (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left qpos h)
  simpa [Nat.card_Icc, g] using card

theorem finiteAverage : H2 := by
  let weight (k x : ℕ) := (∑ d ∈ k.divisors, d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p-1)).card)
  let shifted (n : ℕ) := (range (n+2)).filter (fun p => p.Prime ∧ p-1 ∣ n)
  classical
  intro k x hk hx
  let T := Icc 1 x
  have ne : T.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hx⟩⟩
  obtain ⟨t,ht,hmax⟩ := T.exists_max_image (fun u => (shifted (k*u)).card) ne
  refine ⟨t,ht,?_⟩
  calc
    weight k x = ∑ p ∈ Nat.primesLE x, k.gcd (p-1) := weight_eq k x hk
    _ ≤ ∑ p ∈ Nat.primesLE x, (T.filter (fun u => p-1 ∣ k*u)).card :=
      sum_le_sum (fun p hp => manyMultipliers k x p hp)
    _ = ∑ u ∈ T, ((Nat.primesLE x).filter (fun p => p-1 ∣ k*u)).card := by
      have count {s : Finset ℕ} (f : ℕ → Prop) [DecidablePred f] :
          (s.filter f).card = ∑ i ∈ s, if f i then 1 else 0 := by
        simp
      simp_rw [count]
      rw [sum_comm]
    _ ≤ ∑ u ∈ T, (shifted (k*t)).card := by
      apply sum_le_sum
      intro u hu
      apply le_trans _ (hmax u hu)
      apply card_le_card
      intro p hp
      obtain ⟨hp,div⟩ := mem_filter.mp hp
      have prime := (mem_filter.mp hp).2
      have ku : 0 < k*u := Nat.mul_pos hk (mem_Icc.mp hu).1
      have small := Nat.le_of_dvd ku div
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),prime,div⟩
    _ = x * (shifted (k*t)).card := by simp [T, Nat.card_Icc]

theorem ofMass : (∃ c : ℝ, 0 < c ∧ ∃ᶠ k : ℕ in atTop, ∃ x : ℕ,
    0 < x ∧ (x : ℝ) * ((k*x : ℕ) : ℝ) ^ (c / Real.log (Real.log (k : ℝ)) ^ 2) ≤
      (∑ d ∈ k.divisors, d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p-1)).card)) → H2 → OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1.H1 := by
  let weight (k x : ℕ) := (∑ d ∈ k.divisors, d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p-1)).card)
  let shifted (n : ℕ) := (range (n+2)).filter (fun p => p.Prime ∧ p-1 ∣ n)
  rintro ⟨c,hc,hmass⟩ havg
  refine ⟨c,hc,frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨k,hlarge,x,hx,hm⟩ := frequently_atTop.mp hmass (max N 16)
  have k16 : 16 ≤ k := le_trans (le_max_right ..) hlarge
  obtain ⟨t,ht,hcount⟩ := havg k x (by omega) hx
  obtain ⟨ht1,htx⟩ := mem_Icc.mp ht
  have kl : k ≤ k*t := by simpa using Nat.mul_le_mul_left k ht1
  have ku : k*t ≤ k*x := Nat.mul_le_mul_left k htx
  refine ⟨k*t,le_trans (le_trans (le_max_left ..) hlarge) kl,?_⟩
  have kr : (16 : ℝ) ≤ k := by exact_mod_cast k16
  have lr : (k : ℝ) ≤ ((k*t : ℕ) : ℝ) := by exact_mod_cast kl
  have ur : ((k*t : ℕ) : ℝ) ≤ ((k*x : ℕ) : ℝ) := by exact_mod_cast ku
  have lk : 1 < Real.log (k : ℝ) := (Real.lt_log_iff_exp_lt (by linarith)).mpr
    (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 16)) kr)
  have pos := Real.log_pos lk
  have mono := Real.log_le_log (by linarith : (0 : ℝ) < Real.log (k : ℝ))
    (Real.log_le_log (by linarith) lr)
  have frac : c / Real.log (Real.log ((k*t : ℕ) : ℝ)) ^ 2 ≤ c / Real.log (Real.log (k : ℝ)) ^ 2 :=
    div_le_div_of_nonneg_left hc.le (sq_pos_of_pos pos) (by nlinarith [sq_nonneg (Real.log (Real.log ((k*t : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))])
  have hcr : (weight k x : ℝ) ≤ (x : ℝ) * (shifted (k*t)).card := by exact_mod_cast hcount
  change ((k*t : ℕ) : ℝ) ^ _ ≤ ((shifted (k*t)).card : ℝ)
  calc
    _ ≤ ((k*t : ℕ) : ℝ) ^ (c / Real.log (Real.log (k : ℝ)) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) frac
    _ ≤ ((k*x : ℕ) : ℝ) ^ (c / Real.log (Real.log (k : ℝ)) ^ 2) :=
      Real.rpow_le_rpow (by positivity) ur (div_nonneg hc.le (sq_nonneg _))
    _ ≤ _ := (le_of_mul_le_mul_left (hm.trans hcr) (by exact_mod_cast hx : (0 : ℝ) < x))

theorem cube_le_two_pow (m : ℕ) (h : 10 ≤ m) : m^3 ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have a := Nat.mul_le_mul_right (m^2) (by omega : 5 ≤ m)
    have b := Nat.mul_le_mul_right m (by omega : 5 ≤ m)
    have step : (m+1)^3 ≤ 2*m^3 := by nlinarith only [a,b,hm]
    rw [pow_succ 2]; omega

/-- Chebyshev's explicit estimate at a power of two. -/
theorem dyadicPrimeCount (m : ℕ) (hm : 10 ≤ m) :
    2^m ≤ 2 * (Nat.primesLE (2^m)).card * m := by
  let y := 2^m
  have big : 1 < y := one_lt_pow₀ (by decide) (by omega)
  have hy : (1:ℝ) < y := by exact_mod_cast big
  have atY := (div_le_iff₀ (Real.log_pos hy)).mp (Chebyshev.pi_ge y)
  have logY : Real.log (y:ℝ) = (m:ℝ)*Real.log 2 := by simp [y,Real.log_pow]
  have up : Real.log ((y:ℝ)+1) ≤ ((m:ℝ)+1)*Real.log 2 := calc
    _ ≤ Real.log ((2:ℝ)^(m+1)) := by
      apply Real.log_le_log (by positivity)
      rw [pow_succ]
      have eqy : (y:ℝ)=(2:ℝ)^m := by simp [y]
      linarith [hy,eqy]
    _ = _ := by rw [Real.log_pow]; push_cast; rfl
  rw [logY] at atY
  have hr : (y:ℝ) ≤ (y.primeCounting:ℝ)*m+(m+1) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2))
    nlinarith only [atY,up]
  have hn : y ≤ y.primeCounting*m+(m+1) := by exact_mod_cast hr
  have cube := cube_le_two_pow m hm
  have tiny : 2*(m+1) ≤ m^3 := by nlinarith [sq_nonneg (m:ℤ), Nat.mul_le_mul_right (m^2) hm]
  change y ≤ 2 * (Nat.primesLE y).card * m
  rw [Nat.primesLE_card_eq_primeCounting]
  change m^3 ≤ y at cube
  rw [Nat.mul_assoc]
  omega

theorem dyadicScale {m y k x r : ℕ} (hm : 100 ≤ m) (hy : y=2^m) (y0 : 0 < y)
    (k0 : 0 < k) (x0 : 0 < x) (yr : y ≤ 6*m*r) (lower : 2^(2*y) ≤ k)
    (endpt : k*x ≤ 2^(44*y)) :
    ((k*x : ℕ):ℝ) ^ ((1/1000:ℝ)/Real.log (Real.log (k:ℝ))^2) ≤ (2:ℝ)^r := by
  have lr : (1/2:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have mR : (100:ℝ) ≤ m := by exact_mod_cast hm
  have yR : (y:ℝ) ≤ 6*(m:ℝ)*r := by exact_mod_cast yr
  have logY : Real.log (y:ℝ) = m*Real.log 2 := by rw [hy]; simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have lowR : (2:ℝ)^(2*y) ≤ k := by exact_mod_cast lower
  have logK := Real.log_le_log (by positivity) lowR
  rw [Real.log_pow] at logK
  push_cast at logK
  have yK : (y:ℝ) ≤ Real.log (k:ℝ) := by
    nlinarith only [logK,mul_nonneg (by positivity : (0:ℝ) ≤ y) (by linarith : 0 ≤ Real.log 2 - 1/2)]
  have ll := Real.log_le_log (by exact_mod_cast y0) yK
  rw [logY] at ll
  have half : (m:ℝ)/2 ≤ Real.log (Real.log (k:ℝ)) := by
    linarith only [ll,mul_le_mul_of_nonneg_left lr.le (by positivity : (0:ℝ) ≤ m)]
  have denom : (m:ℝ) ≤ Real.log (Real.log (k:ℝ))^2 := calc
    _ ≤ ((m:ℝ)/2)^2 := by nlinarith only [mR,mul_nonneg (by positivity : (0:ℝ) ≤ m) (by linarith : 0 ≤ (m:ℝ)-4)]
    _ ≤ _ := by gcongr
  have endR : ((k*x : ℕ):ℝ) ≤ (2:ℝ)^(44*y) := by exact_mod_cast endpt
  have leLog := Real.log_le_log (by exact_mod_cast Nat.mul_pos k0 x0) endR
  rw [Real.log_pow] at leLog
  push_cast at leLog
  have scale : ((k*x : ℕ):ℝ) ^ ((1/1000:ℝ)/Real.log (Real.log (k:ℝ))^2) ≤ (2:ℝ)^r := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.mul_pos k0 x0),
      ← Real.exp_log (show (0:ℝ)<2^r by positivity),Real.exp_le_exp,Real.log_pow,
      ← mul_div_assoc,div_le_iff₀ (by linarith : 0 < Real.log (Real.log (k:ℝ))^2)]
    have numer := mul_le_mul_of_nonneg_right yR (le_of_lt (Real.log_pos (by norm_num : (1:ℝ)<2)))
    have term := mul_le_mul_of_nonneg_left denom (mul_nonneg (Nat.cast_nonneg r) (by linarith : 0 ≤ Real.log 2))
    push_cast
    nlinarith only [leLog,numer,term, mul_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)*r) (le_of_lt (Real.log_pos (by norm_num : (1:ℝ)<2)))]
  exact scale

end OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R2

end

section

open Finset

namespace Erdos820Conductor

theorem squarefree_divisor_count {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors hn.ne_zero]
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p = 1 := by
    have hp' := Nat.mem_primeFactors.mp hp
    have hpos := hp'.1.factorization_pos_of_dvd hn.ne_zero hp'.2.1
    have hle := hn.natFactorization_le_one p
    omega
  calc
    (∏ p ∈ n.primeFactors, (n.factorization p + 1)) =
        ∏ _p ∈ n.primeFactors, 2 := prod_congr rfl (fun p hp => by simp [hfactor p hp])
    _ = _ := by simp

theorem divisor_multiplicity {k f : ℕ} (hk : Squarefree k) (hf : f ∈ k.divisors) :
    ((k.divisors.filter (f ∣ ·)).card : ℝ) / (k.divisors.card : ℝ) =
      1 / (2 : ℝ) ^ f.primeFactors.card := by
  classical
  have hfk := (Nat.mem_divisors.mp hf).1
  have hf' := Squarefree.squarefree_of_dvd hfk hk
  have hq0 : k / f ≠ 0 := by
    have he := Nat.div_mul_cancel hfk
    intro h
    exact hk.ne_zero (by simpa [h] using he.symm)
  have hq := Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hfk) hk
  have hmul : f * (k / f) = k := Nat.mul_div_cancel' hfk
  have hcop := Nat.coprime_of_squarefree_mul (hmul ▸ hk)
  have himage : k.divisors.filter (f ∣ ·) = (k / f).divisors.image (f * ·) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd, _⟩, e, rfl⟩
      rw [← hmul] at hd
      exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left hf'.ne_zero.bot_lt).mp hd, hq0⟩, rfl⟩
    · rintro ⟨e, ⟨he, _⟩, rfl⟩
      exact ⟨⟨hmul ▸ Nat.mul_dvd_mul_left f he, hk.ne_zero⟩, dvd_mul_right _ _⟩
  have hcard : k.divisors.card = f.divisors.card * (k / f).divisors.card := by
    rw [← hcop.card_divisors_mul, hmul]
  rw [himage, card_image_of_injective _ (mul_right_injective₀ hf'.ne_zero), hcard,
    squarefree_divisor_count hf', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : 0 < ((k / f).divisors.card : ℝ) := by
    rw [squarefree_divisor_count hq, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  field_simp

theorem average_by_conductor {k : ℕ} (hk : Squarefree k) (error : ℕ → ℝ) :
    (∑ d ∈ k.divisors, ∑ f ∈ d.divisors, error f) / (k.divisors.card : ℝ) =
      ∑ f ∈ k.divisors, error f / (2 : ℝ) ^ f.primeFactors.card := by
  classical
  have hfilter (d : ℕ) (hd : d ∈ k.divisors) :
      d.divisors = k.divisors.filter (· ∣ d) :=
    (Nat.divisors_filter_dvd_of_dvd hk.ne_zero (Nat.mem_divisors.mp hd).1).symm
  calc
    _ = (∑ d ∈ k.divisors, ∑ f ∈ k.divisors, if f ∣ d then error f else 0) /
          (k.divisors.card : ℝ) := by
      congr 1
      exact sum_congr rfl fun d hd => by rw [hfilter d hd, sum_filter]
    _ = ∑ f ∈ k.divisors, error f / (2 : ℝ) ^ f.primeFactors.card := by
      rw [sum_comm, sum_div]
      apply sum_congr rfl
      intro f hf
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc,
        divisor_multiplicity hk hf, mul_one_div]

theorem large_conductor_weight {k f y r : ℕ} (hk : Squarefree k) (hf : f ∈ k.divisors)
    (hy : 1 ≤ y) (hbounded : ∀ p ∈ k.primeFactors, p ≤ y)
    (hlarge : y ^ r < f) : (2 : ℝ) ^ r ≤ 2 ^ f.primeFactors.card := by
  have hfk := (Nat.mem_divisors.mp hf).1
  have hs := Squarefree.squarefree_of_dvd hfk hk
  have hle : f ≤ y ^ f.primeFactors.card := by
    calc
      f = ∏ p ∈ f.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
      _ ≤ ∏ _p ∈ f.primeFactors, y :=
        prod_le_prod' fun p hp => hbounded p (Nat.primeFactors_mono hfk hk.ne_zero hp)
      _ = _ := by simp
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  by_contra! h
  exact (hlarge.trans_le hle).not_ge (Nat.pow_le_pow_right hy h.le)

theorem split_average {k y r T : ℕ} (hk : Squarefree k) (hy : 1 ≤ y)
    (hbounded : ∀ p ∈ k.primeFactors, p ≤ y) (hcutoff : y ^ r ≤ T)
    (error : ℕ → ℝ) (hnn : ∀ f, 0 ≤ error f) {small total : ℝ}
    (hsmall : ∀ f ∈ k.divisors, f ≤ T → error f ≤ small)
    (htotal : ∑ f ∈ k.divisors, error f ≤ total) :
    (∑ d ∈ k.divisors, ∑ f ∈ d.divisors, error f) / (k.divisors.card : ℝ) ≤
      T * small + total / (2 : ℝ) ^ r := by
  classical
  rw [average_by_conductor hk, ← Finset.sum_filter_add_sum_filter_not _ (fun f => f ≤ T)]
  have hsmall0 := (hnn 1).trans (hsmall 1 (by simp [hk.ne_zero])
    (le_trans (Nat.one_le_pow r y hy) hcutoff))
  apply add_le_add
  · calc
      _ ≤ ∑ f ∈ k.divisors.filter (fun f => f ≤ T), small := by
        apply sum_le_sum
        intro f hf
        obtain ⟨hf, hfT⟩ := mem_filter.mp hf
        exact (div_le_self (hnn f) (one_le_pow₀ (by norm_num))).trans (hsmall f hf hfT)
      _ ≤ ∑ _f ∈ Icc 1 T, small := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro f hf
          obtain ⟨hf, hfT⟩ := mem_filter.mp hf
          exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hf).1 hk.ne_zero.bot_lt, hfT⟩
        · exact fun _ _ _ => hsmall0
      _ = _ := by simp [Nat.card_Icc]
  · calc
      _ ≤ ∑ f ∈ k.divisors.filter (fun f => ¬ f ≤ T), error f / (2 : ℝ) ^ r := by
        apply sum_le_sum
        intro f hf
        obtain ⟨hf, hfT⟩ := mem_filter.mp hf
        exact div_le_div_of_nonneg_left (hnn f) (by positivity)
          (large_conductor_weight hk hf hy hbounded (hcutoff.trans_lt (lt_of_not_ge hfT)))
      _ ≤ ∑ f ∈ k.divisors, error f / (2 : ℝ) ^ r :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ =>
          div_nonneg (hnn f) (by positivity)
      _ ≤ _ := by rw [← sum_div]; gcongr

end Erdos820Conductor

end

section

open Finset Filter

namespace Erdos820Mass

open OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R2

noncomputable def weight (q x : ℕ) : ℝ :=
  (∑ d ∈ q.divisors, d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card : ℕ)

def scaleMass : Prop :=
  ∀ᶠ m : ℕ in atTop, let y : ℕ := 2 ^ m; let x : ℕ := 2 ^ (40 * y)
    ∃ q : ℕ, 0 < q ∧ q ∣ primorial y ∧ 2 ^ ((Nat.primesLE y).card - 1) ≤ q.divisors.card ∧
      (x : ℝ) * q.divisors.card ≤ 8 * Real.log (x : ℝ) * weight q x

private theorem weight_mono {q k x : ℕ} (hqk : q ∣ k) (hk : 0 < k) :
    weight q x ≤ weight k x := by
  unfold weight
  have hsub : q.divisors ⊆ k.divisors := fun _ hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hqk, hk.ne'⟩
  exact_mod_cast (Finset.sum_le_sum_of_subset hsub :
      (∑ d ∈ q.divisors, d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card) ≤
        ∑ d ∈ k.divisors, d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card)

theorem target_of_scaleMass (hmass : scaleMass) : type_of% @Erdos820.erdos_820.variants.erdos_lower := by
  apply OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1.main _ Erdos820ProdStep.prod_lt
  apply ofMass _ finiteAverage
  refine ⟨1 / 1000, by norm_num, frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨m, ⟨q, hq0, hq, hcount, hweight⟩, hm⟩ :=
    (hmass.and (eventually_ge_atTop (max 100 N))).exists
  let y : ℕ := 2 ^ m
  let x : ℕ := 2 ^ (40 * y)
  let k := 4 ^ y * primorial y
  let P := (Nat.primesLE y).card
  let r := P / 2
  change (x : ℝ) * q.divisors.card ≤ 8 * Real.log x * weight q x at hweight
  change 2 ^ (P - 1) ≤ q.divisors.card at hcount
  have hm100 := (le_max_left 100 N).trans hm
  have hmN := (le_max_right 100 N).trans hm
  have hmy : m ≤ y := Nat.lt_two_pow_self.le
  have hy0 : 0 < y := pow_pos (by decide) _
  have hx0 : 0 < x := pow_pos (by decide) _
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (show 40 * y ≠ 0 by omega)))
  have hk0 : 0 < k := Nat.mul_pos (pow_pos (by decide) _) (primorial_pos _)
  have hklower : 2 ^ (2 * y) ≤ k := by
    rw [pow_mul]
    change 4 ^ y ≤ 4 ^ y * primorial y
    simpa using Nat.mul_le_mul_left (4 ^ y) (primorial_pos y)
  have hkN : N ≤ k := by
    have hyk := (Nat.lt_two_pow_self (n := 2 * y)).le.trans hklower
    omega
  have hkx : k * x ≤ 2 ^ (44 * y) := calc
    _ ≤ (4 ^ y * 4 ^ y) * x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow y))
    _ = _ := by
      rw [← mul_pow]
      change ((2 : ℕ) ^ 4) ^ y * 2 ^ (40 * y) = _
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
  have hpy : y ≤ 2 * P * m := dyadicPrimeCount m (by omega)
  have hP : 10 * m ≤ P := by
    have hc := cube_le_two_pow m (by omega)
    change m ^ 3 ≤ y at hc
    by_contra! hs
    have hs' := Nat.mul_le_mul_right m (show 2 * P ≤ 20 * m by omega)
    have hm' := Nat.mul_le_mul_right (m ^ 2) hm100
    nlinarith only [hc, hpy, hs', hm', hm100]
  have hyr : y ≤ 6 * m * r := by
    have hp : P ≤ 3 * r := by dsimp [r]; omega
    have h := Nat.mul_le_mul_right m hp
    nlinarith only [hpy, h]
  have hqk : q ∣ k := hq.trans (dvd_mul_left _ _)
  have hlog_le : Real.log (x : ℝ) ≤ 40 * y := by
    simp only [x, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hexp : (2 : ℝ) ^ r * (8 * Real.log (x : ℝ)) ≤ q.divisors.card := by
    have hpow : m + 9 + r ≤ P - 1 := by dsimp [r]; omega
    have hscale : 8 * Real.log (x : ℝ) ≤ ((2 : ℝ) ^ (m + 9)) := by
      rw [pow_add]
      norm_num
      simp only [y, Nat.cast_pow, Nat.cast_ofNat] at hlog_le
      linarith only [hlog_le, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    calc
      _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (m + 9) := by gcongr
      _ = (2 : ℝ) ^ (m + 9 + r) := by rw [pow_add (2 : ℝ) (m + 9) r, mul_comm]
      _ ≤ (2 : ℝ) ^ (P - 1) := pow_le_pow_right₀ (by norm_num) hpow
      _ ≤ _ := by exact_mod_cast hcount
  refine ⟨k, hkN, x, hx0, ?_⟩
  have htotal : (x : ℝ) * (2 : ℝ) ^ r ≤ weight k x := by
    apply le_of_mul_le_mul_right _ (show 0 < 8 * Real.log (x : ℝ) by positivity)
    calc
      _ = (x : ℝ) * ((2 : ℝ) ^ r * (8 * Real.log x)) := by ring
      _ ≤ (x : ℝ) * q.divisors.card := by gcongr
      _ ≤ 8 * Real.log (x : ℝ) * weight q x := hweight
      _ ≤ weight k x * (8 * Real.log (x : ℝ)) := by
        rw [mul_comm (weight k x)]
        exact mul_le_mul_of_nonneg_left (weight_mono hqk hk0) (by positivity)
  exact (mul_le_mul_of_nonneg_left (dyadicScale hm100 rfl hy0 hk0 hx0 hyr hklower hkx)
    (Nat.cast_nonneg x)).trans htotal


/-- The H1 part of `target_of_scaleMass` above, verbatim after its first `apply` (proverF2v). -/
theorem h1_of_scaleMass (hmass : scaleMass) : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1.H1 := by
  apply ofMass _ finiteAverage
  refine ⟨1 / 1000, by norm_num, frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨m, ⟨q, hq0, hq, hcount, hweight⟩, hm⟩ :=
    (hmass.and (eventually_ge_atTop (max 100 N))).exists
  let y : ℕ := 2 ^ m
  let x : ℕ := 2 ^ (40 * y)
  let k := 4 ^ y * primorial y
  let P := (Nat.primesLE y).card
  let r := P / 2
  change (x : ℝ) * q.divisors.card ≤ 8 * Real.log x * weight q x at hweight
  change 2 ^ (P - 1) ≤ q.divisors.card at hcount
  have hm100 := (le_max_left 100 N).trans hm
  have hmN := (le_max_right 100 N).trans hm
  have hmy : m ≤ y := Nat.lt_two_pow_self.le
  have hy0 : 0 < y := pow_pos (by decide) _
  have hx0 : 0 < x := pow_pos (by decide) _
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (show 40 * y ≠ 0 by omega)))
  have hk0 : 0 < k := Nat.mul_pos (pow_pos (by decide) _) (primorial_pos _)
  have hklower : 2 ^ (2 * y) ≤ k := by
    rw [pow_mul]
    change 4 ^ y ≤ 4 ^ y * primorial y
    simpa using Nat.mul_le_mul_left (4 ^ y) (primorial_pos y)
  have hkN : N ≤ k := by
    have hyk := (Nat.lt_two_pow_self (n := 2 * y)).le.trans hklower
    omega
  have hkx : k * x ≤ 2 ^ (44 * y) := calc
    _ ≤ (4 ^ y * 4 ^ y) * x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow y))
    _ = _ := by
      rw [← mul_pow]
      change ((2 : ℕ) ^ 4) ^ y * 2 ^ (40 * y) = _
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
  have hpy : y ≤ 2 * P * m := dyadicPrimeCount m (by omega)
  have hP : 10 * m ≤ P := by
    have hc := cube_le_two_pow m (by omega)
    change m ^ 3 ≤ y at hc
    by_contra! hs
    have hs' := Nat.mul_le_mul_right m (show 2 * P ≤ 20 * m by omega)
    have hm' := Nat.mul_le_mul_right (m ^ 2) hm100
    nlinarith only [hc, hpy, hs', hm', hm100]
  have hyr : y ≤ 6 * m * r := by
    have hp : P ≤ 3 * r := by dsimp [r]; omega
    have h := Nat.mul_le_mul_right m hp
    nlinarith only [hpy, h]
  have hqk : q ∣ k := hq.trans (dvd_mul_left _ _)
  have hlog_le : Real.log (x : ℝ) ≤ 40 * y := by
    simp only [x, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hexp : (2 : ℝ) ^ r * (8 * Real.log (x : ℝ)) ≤ q.divisors.card := by
    have hpow : m + 9 + r ≤ P - 1 := by dsimp [r]; omega
    have hscale : 8 * Real.log (x : ℝ) ≤ ((2 : ℝ) ^ (m + 9)) := by
      rw [pow_add]
      norm_num
      simp only [y, Nat.cast_pow, Nat.cast_ofNat] at hlog_le
      linarith only [hlog_le, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    calc
      _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (m + 9) := by gcongr
      _ = (2 : ℝ) ^ (m + 9 + r) := by rw [pow_add (2 : ℝ) (m + 9) r, mul_comm]
      _ ≤ (2 : ℝ) ^ (P - 1) := pow_le_pow_right₀ (by norm_num) hpow
      _ ≤ _ := by exact_mod_cast hcount
  refine ⟨k, hkN, x, hx0, ?_⟩
  have htotal : (x : ℝ) * (2 : ℝ) ^ r ≤ weight k x := by
    apply le_of_mul_le_mul_right _ (show 0 < 8 * Real.log (x : ℝ) by positivity)
    calc
      _ = (x : ℝ) * ((2 : ℝ) ^ r * (8 * Real.log x)) := by ring
      _ ≤ (x : ℝ) * q.divisors.card := by gcongr
      _ ≤ 8 * Real.log (x : ℝ) * weight q x := hweight
      _ ≤ weight k x * (8 * Real.log (x : ℝ)) := by
        rw [mul_comm (weight k x)]
        exact mul_le_mul_of_nonneg_left (weight_mono hqk hk0) (by positivity)
  exact (mul_le_mul_of_nonneg_left (dyadicScale hm100 rfl hy0 hk0 hx0 hyr hklower hkx)
    (Nat.cast_nonneg x)).trans htotal

end Erdos820Mass

end

section

open Finset Real
open OAI.LargePrimeGaps

namespace Erdos820Analysis

noncomputable def conductorError (x d : ℕ) : ℝ :=
  if 1 < d then primitiveErrorMass (x : ℝ) d else 0

theorem conductorError_nonneg (x d : ℕ) : 0 ≤ conductorError x d := by
  unfold conductorError
  split_ifs
  · exact primitiveErrorMass_nonneg _ _
  · rfl

theorem bound_total {x Q T j : ℕ} (hj : x + 1 ≤ 2 ^ j) :
    ∑ d ∈ Icc 1 Q, conductorError x d ≤
      (Q : ℝ) ^ 2 * vaughanShortBound Q x T +
        (j : ℝ) * ((j : ℝ) + 1) * vaughanBilinearBound Q x T * Real.log (x + 1 : ℕ) := by
  refine (le_trans ?_ (finite_vaughan_primitive_mean Q x T j hj))
  rw [sum_Icc_one_eq_sum_fin, primitiveCharacterMean]
  apply sum_le_sum
  intro d _
  have hpos : 0 < d.val + 1 := Nat.succ_pos _
  have hratio : (1 : ℝ) ≤ ((d.val + 1 : ℕ) : ℝ) / ((d.val + 1).totient : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hpos)).2 (by
      simpa using (show (((d.val + 1).totient : ℕ) : ℝ) ≤ ((d.val + 1 : ℕ) : ℝ) by
        exact_mod_cast Nat.totient_le (d.val + 1)))
  by_cases hd : 1 < d.val + 1
  · simp only [conductorError, if_pos hd, primitiveErrorMass_eq_vonMangoldt_sum x hd]
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ => norm_nonneg _) hratio
  · simp [conductorError, hd]

private theorem power_scale (y a : ℕ) : ((2 ^ (a * y) : ℕ) : ℝ) = ((2 : ℝ) ^ y) ^ a := by
  push_cast
  rw [← pow_mul, Nat.mul_comm]

private theorem short_budget {y Q : ℕ} (hy : 1 ≤ y) (hQ : Q ≤ 2 ^ (2 * y)) :
    (Q : ℝ) ^ 2 * vaughanShortBound Q (2 ^ (40 * y)) (2 ^ (10 * y)) ≤
      1000 * ((2 ^ (40 * y) : ℕ) : ℝ) * (y : ℝ) ^ 2 := by
  let A : ℝ := 2 ^ y
  let x : ℕ := 2 ^ (40 * y)
  let T : ℕ := 2 ^ (10 * y)
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hx : (x : ℝ) = A ^ 40 := power_scale y 40
  have hT : (T : ℝ) = A ^ 10 := power_scale y 10
  have hTT : ((T * T : ℕ) : ℝ) = A ^ 20 := by
    rw [Nat.cast_mul, hT, ← pow_add]
  have hQ' : (Q : ℝ) ≤ A ^ 2 := by
    rw [← power_scale]
    exact_mod_cast hQ
  have hsqrt : √(Q : ℝ) ≤ A := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ A)] using Real.sqrt_le_sqrt hQ'
  have hlog2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hloga : log A ≤ y := by
    rw [show A = (2 : ℝ) ^ y by rfl, log_pow]
    exact mul_le_of_le_one_right (by positivity) hlog2
  have hlogq : log (Q : ℝ) ≤ 2 * y := by
    calc
      _ ≤ log (A ^ 2) := (log_nat_monotone hQ).trans_eq (congrArg log (power_scale y 2))
      _ = 2 * log A := by rw [log_pow]; norm_num
      _ ≤ _ := by linarith
  have hlogt : log (T : ℝ) ≤ 10 * y := by rw [hT, log_pow]; norm_num; linarith
  have hlogtt : log (T * T : ℕ) ≤ 20 * y := by rw [hTT, log_pow]; norm_num; linarith
  have hlogx1 : log (x + 1 : ℕ) ≤ 41 * y := calc
    _ ≤ log (((2 ^ (40 * y + 1) : ℕ) : ℝ)) := log_nat_monotone (by
      have hx0 : 0 < x := pow_pos (by decide) _
      change x + 1 ≤ 2 ^ (40 * y + 1)
      rw [pow_succ]
      change x + 1 ≤ x * 2
      omega)
    _ = (40 * (y : ℝ) + 1) * log 2 := by push_cast; rw [log_pow]; push_cast; rfl
    _ ≤ _ := by
      have H := mul_le_of_le_one_right (a := 40 * (y : ℝ) + 1) (by positivity) hlog2
      linarith
  have hK : √(Q : ℝ) * (1 + log (Q : ℝ)) ≤ 3 * A * y := by
    have hlogq0 := Real.log_natCast_nonneg Q
    calc
      _ ≤ A * (3 * y) := by gcongr <;> linarith
      _ = _ := by ring
  have hQ2 : (Q : ℝ) ^ 2 ≤ A ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    gcongr
  have h₁ : (Q : ℝ) ^ 2 * ((T : ℝ) * log T) ≤ 10 * A ^ 40 * y := calc
    _ ≤ A ^ 4 * (A ^ 10 * (10 * y)) := by gcongr; exact hT.le
    _ = 10 * A ^ 14 * y := by ring
    _ ≤ _ := by gcongr <;> norm_num
  have h₂ : (Q : ℝ) ^ 2 * ((T : ℝ) * (2 * log (x + 1 : ℕ) * (√(Q : ℝ) * (1 + log Q)))) ≤
      246 * A ^ 40 * (y : ℝ) ^ 2 := calc
    _ ≤ A ^ 4 * (A ^ 10 * (2 * (41 * y) * (3 * A * y))) := by gcongr; exact hT.le
    _ = 246 * A ^ 15 * (y : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr <;> norm_num
  have h₃ : (Q : ℝ) ^ 2 * ((T * T : ℕ) * log (T * T : ℕ) * (√(Q : ℝ) * (1 + log Q))) ≤
      60 * A ^ 40 * (y : ℝ) ^ 2 := calc
    _ ≤ A ^ 4 * (A ^ 20 * (20 * y) * (3 * A * y)) := by gcongr; exact hTT.le
    _ = 60 * A ^ 25 * (y : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr <;> norm_num
  change (Q : ℝ) ^ 2 * vaughanShortBound Q x T ≤ 1000 * (x : ℝ) * (y : ℝ) ^ 2
  unfold vaughanShortBound
  rw [hx]
  dsimp only
  have hadd := add_le_add (add_le_add h₁ h₂) h₃
  apply (by simpa only [← mul_add] using hadd : _ ≤
    10 * A ^ 40 * y + 246 * A ^ 40 * (y : ℝ) ^ 2 + 60 * A ^ 40 * (y : ℝ) ^ 2).trans
  nlinarith only [mul_nonneg (show 0 ≤ A ^ 40 * (y : ℝ) by positivity)
    (sub_nonneg.mpr hy'), show 0 ≤ A ^ 40 * (y : ℝ) ^ 2 by positivity]

private theorem bilinear_budget {y Q : ℕ} (hy : 1 ≤ y) (hQ : Q ≤ 2 ^ (2 * y)) :
    vaughanBilinearBound Q (2 ^ (40 * y)) (2 ^ (10 * y)) ≤ 14 * ((2 ^ (40 * y) : ℕ) : ℝ) := by
  let A : ℝ := 2 ^ y
  let x : ℕ := 2 ^ (40 * y)
  let T : ℕ := 2 ^ (10 * y)
  let Z : ℝ := (Q : ℝ) ^ 2 * (harmonic (Q ^ 2) : ℝ)
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hA2 : 2 ≤ A := by
    simpa [A] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hy
  have hyA : (y : ℝ) ≤ A := by
    dsimp only [A]
    exact_mod_cast (Nat.lt_two_pow_self (n := y)).le
  have hx : (x : ℝ) = A ^ 40 := power_scale y 40
  have hT : (T : ℝ) = A ^ 10 := power_scale y 10
  have hQ' : (Q : ℝ) ≤ A ^ 2 := by
    rw [← power_scale]
    exact_mod_cast hQ
  have hlog2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hloga : log A ≤ y := by
    rw [show A = (2 : ℝ) ^ y by rfl, log_pow]
    exact mul_le_of_le_one_right (by positivity) hlog2
  have hlogq : log (Q : ℝ) ≤ 2 * y := by
    calc
      _ ≤ log (A ^ 2) := (log_nat_monotone hQ).trans_eq (congrArg log (power_scale y 2))
      _ = 2 * log A := by rw [log_pow]; norm_num
      _ ≤ _ := by linarith
  have hQ2 : (Q : ℝ) ^ 2 ≤ A ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    gcongr
  have hharm : (harmonic (Q ^ 2) : ℝ) ≤ 5 * y := calc
    _ ≤ 1 + log ((Q ^ 2 : ℕ) : ℝ) := harmonic_le_one_add_log _
    _ = 1 + 2 * log (Q : ℝ) := by rw [Nat.cast_pow, log_pow]; norm_num
    _ ≤ _ := by linarith
  have hcost : 5 * (y : ℝ) ≤ A ^ 4 := calc
    _ ≤ 5 * A := by gcongr
    _ ≤ A ^ 3 * A := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA2 3
      norm_num at hh
      gcongr <;> linarith
    _ = _ := by ring
  have hZ : Z ≤ A ^ 8 := calc
    _ ≤ A ^ 4 * A ^ 4 := mul_le_mul hQ2 (hharm.trans hcost) (harmonic_real_nonneg _) (by positivity)
    _ = _ := by ring
  have hZT : Z ≤ (T + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one, hT]
    exact (hZ.trans (pow_le_pow_right₀ hA (by decide))).trans (le_add_of_nonneg_right zero_le_one)
  have hXsqrt : √(x : ℝ) = A ^ 20 := by
    rw [hx, show (40 : ℕ) = 20 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
  have hZX : Z ≤ √(x : ℝ) := by rw [hXsqrt]; exact hZ.trans (pow_le_pow_right₀ hA (by decide))
  have hterm1 : √Z * (8 * (x : ℝ) / √(T + 1 : ℕ)) ≤ 8 * (x : ℝ) := by
    have hpos : 0 < √((T + 1 : ℕ) : ℝ) := by positivity
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hpos).2 (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hZT)
        (show 0 ≤ 8 * (x : ℝ) by positivity))
  have hterm2 : Z * (2 * √(x : ℝ)) ≤ 2 * (x : ℝ) := calc
    _ ≤ √(x : ℝ) * (2 * √(x : ℝ)) := by gcongr
    _ = 2 * (√(x : ℝ)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  change 4 * (x : ℝ) + √Z * (8 * (x : ℝ) / √(T + 1 : ℕ)) +
    Z * (2 * √(x : ℝ)) ≤ 14 * (x : ℝ)
  linarith only [hterm1, hterm2]

theorem dyadic_vaughan {y Q : ℕ} (hy : 1 ≤ y) (hQ : Q ≤ 2 ^ (2 * y)) :
    ∑ d ∈ Icc 1 Q, conductorError (2 ^ (40 * y)) d ≤
      10000000 * ((2 ^ (40 * y) : ℕ) : ℝ) * (y : ℝ) ^ 3 := by
  let x : ℕ := 2 ^ (40 * y)
  let j : ℕ := 40 * y + 1
  have hx0 : 0 < x := pow_pos (by decide) _
  have hj : x + 1 ≤ 2 ^ j := by
    rw [show j = 40 * y + 1 by rfl, pow_succ]
    change x + 1 ≤ x * 2
    omega
  have hj' : (j : ℝ) ≤ 41 * y := by
    have h : (1 : ℝ) ≤ y := by exact_mod_cast hy
    push_cast [j]
    linarith
  have hj'' : (j : ℝ) + 1 ≤ 42 * y := by
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  have hl : log (x + 1 : ℕ) ≤ 41 * y := calc
    _ ≤ log ((2 ^ j : ℕ) : ℝ) := log_nat_monotone hj
    _ = (j : ℝ) * log 2 := by rw [Nat.cast_pow, log_pow]; rfl
    _ ≤ (j : ℝ) := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    _ ≤ _ := hj'
  have htail : (j : ℝ) * ((j : ℝ) + 1) * vaughanBilinearBound Q x (2 ^ (10 * y)) * log (x + 1 : ℕ) ≤
      1000000 * (x : ℝ) * (y : ℝ) ^ 3 := calc
    _ ≤ (41 * (y : ℝ)) * (42 * (y : ℝ)) * (14 * (x : ℝ)) * (41 * (y : ℝ)) := by
      have := bilinear_budget hy hQ
      have := vaughanBilinearBound_nonneg Q x (2 ^ (10 * y))
      have := Real.log_natCast_nonneg (x + 1)
      gcongr
    _ ≤ _ := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (pow_nonneg (Nat.cast_nonneg (α := ℝ) y) 3)]
  have hshort := short_budget hy hQ
  have hmono : (y : ℝ) ^ 2 ≤ (y : ℝ) ^ 3 :=
    pow_le_pow_right₀ (by exact_mod_cast hy) (by decide)
  have hmono' := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 1000 * (x : ℝ) by positivity)
  calc
    _ ≤ _ := bound_total (T := 2 ^ (10 * y)) hj
    _ ≤ _ := by
      nlinarith only [hshort, htail, hmono', mul_nonneg (Nat.cast_nonneg (α := ℝ) x)
        (pow_nonneg (Nat.cast_nonneg (α := ℝ) y) 3)]

end Erdos820Analysis

end

section

open Finset Real
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped Classical

namespace Erdos820Analysis

private noncomputable def adjustedPrefix (x : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix (x : ℝ) χ - if χ = 1 then (Chebyshev.psi x : ℂ) else 0

private theorem principal_level_one (x : ℕ) :
    primeCharacterPrefix (x : ℝ) (1 : DirichletCharacter ℂ 1) = (Chebyshev.psi x : ℂ) := by
  unfold primeCharacterPrefix
  rw [Nat.floor_natCast, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Complex.ofReal_sum]
  have he : Ioc 0 x = Icc 1 x := by ext n; simp; omega
  have hi : Icc 0 x = insert 0 (Icc 1 x) := by ext n; simp; omega
  rw [he, hi, sum_insert (by simp), ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_add]
  apply sum_congr rfl
  intro n _
  have hu : IsUnit (n : ZMod 1) := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right _)
  rw [MulChar.one_apply hu, one_mul]

private theorem adjusted_primitive_difference (x : ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) :
    ‖adjustedPrefix x χ‖ ≤
      ‖adjustedPrefix x χ.primitiveCharacter‖ + (Nat.log 2 x : ℝ) * log (q : ℝ) := by
  have he :
      adjustedPrefix x χ - adjustedPrefix x χ.primitiveCharacter =
        primeCharacterPrefix (x : ℝ) χ - primeCharacterPrefix (x : ℝ) χ.primitiveCharacter := by
    simp only [adjustedPrefix, primitiveCharacter_eq_one_iff hq χ]
    ring
  have h := norm_add_le (adjustedPrefix x χ.primitiveCharacter)
    (adjustedPrefix x χ - adjustedPrefix x χ.primitiveCharacter)
  rw [add_sub_cancel, he] at h
  apply h.trans (add_le_add_right ?_ _)
  simpa using primeCharacterPrefix_primitive_difference (x : ℝ) hq χ

private theorem adjusted_sum (x : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q, ‖adjustedPrefix x χ.primitiveCharacter‖) ≤
      ∑ d ∈ q.divisors, conductorError x d := by
  classical
  let embed : DirichletCharacter ℂ q → Σ d : ℕ, DirichletCharacter ℂ d :=
    fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
  let lift : (Σ d : ℕ, DirichletCharacter ℂ d) → DirichletCharacter ℂ q :=
    fun p => if hd : p.1 ∣ q then DirichletCharacter.changeLevel hd p.2 else 1
  have hl (χ : DirichletCharacter ℂ q) : lift (embed χ) = χ := by
    dsimp [lift, embed]
    rw [dif_pos χ.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : Function.Injective embed := fun a b h => by simpa only [hl] using congrArg lift h
  let S := q.divisors.sigma (fun d =>
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hS : Finset.univ.image embed ⊆ S := by
    intro p hp
    obtain ⟨χ, _, rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  have heq (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ χ ∈ (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)),
        ‖adjustedPrefix x χ‖) = conductorError x d := by
    have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq
    by_cases hd1 : 1 < d
    · rw [conductorError, if_pos hd1]
      unfold primitiveErrorMass
      apply sum_congr rfl
      intro χ hχ
      have hn := primitive_ne_one hd1 (mem_filter.mp hχ).2
      simp [adjustedPrefix, primeCharacterError, hn]
    · have : d = 1 := by omega
      subst d
      rw [conductorError, if_neg (by omega)]
      apply sum_eq_zero
      intro χ _
      have hu : χ = 1 := Subsingleton.elim _ _
      rw [hu, adjustedPrefix, if_pos rfl, principal_level_one, sub_self, norm_zero]
  calc
    _ = ∑ p ∈ Finset.univ.image embed, ‖adjustedPrefix x p.2‖ := by
      rw [sum_image (fun _ _ _ _ h => hi h)]
    _ ≤ ∑ p ∈ S, ‖adjustedPrefix x p.2‖ :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)
    _ = _ := by
      rw [show S = q.divisors.sigma _ by rfl, sum_sigma]
      exact sum_congr rfl heq

theorem progression_discrepancy (x : ℕ) {q : ℕ} (hq : 0 < q) :
    |(q.totient : ℝ) * residuePrefix vonMangoldt x q (1 % q) - Chebyshev.psi x| ≤
      (∑ d ∈ q.divisors, conductorError x d) + (q.totient : ℝ) * ((Nat.log 2 x : ℝ) * log q) := by
  let c := 1 % q
  have hq0 : NeZero q := ⟨hq.ne'⟩
  have hc : c < q := Nat.mod_lt _ hq
  have hcop : c.Coprime q := by simp [c]
  have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have huinv : IsUnit (c : ZMod q)⁻¹ := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu, ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hsum := character_prefix_orthogonality (x : ℝ) hq hc hcop
  rw [Nat.floor_natCast] at hsum
  have he :
      (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * adjustedPrefix x χ) =
        ((q.totient : ℝ) * residuePrefix vonMangoldt x q c - Chebyshev.psi x : ℝ) := by
    simp only [adjustedPrefix, mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    rw [hsum]
    simp [MulChar.one_apply huinv]
  have hz : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  change |(q.totient : ℝ) * residuePrefix vonMangoldt x q c - Chebyshev.psi x| ≤ _
  calc
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * adjustedPrefix x χ‖ := by
      rw [he, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c : ZMod q)⁻¹ * adjustedPrefix x χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
        (‖adjustedPrefix x χ.primitiveCharacter‖ + (Nat.log 2 x : ℝ) * log q) := by
      apply sum_le_sum
      intro χ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (adjusted_primitive_difference x hq χ)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, hz, nsmul_eq_mul]
      exact add_le_add_left (adjusted_sum x hq) _

end Erdos820Analysis

end

section

open Finset Filter Real OAI.LargePrimeGaps
open scoped Classical

namespace Erdos820Analysis

def EndpointLandauStatement : Prop :=
  ∃ a b C : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ exp (a * √(log (x : ℝ))) → d.Coprime B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
          ‖∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            C * (x : ℝ) * exp (-b * √(log (x : ℝ)))

theorem dyadic_tendsto : Tendsto (fun m : ℕ => (2 : ℕ) ^ (40 * 2 ^ m)) atTop atTop := by
  refine tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono ?_
  intro m hm
  have hy : m < (2 : ℕ) ^ m := Nat.lt_two_pow_self
  have hx : 40 * 2 ^ m < (2 : ℕ) ^ (40 * 2 ^ m) := Nat.lt_two_pow_self
  omega

theorem dyadic_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      ((2 ^ (10 * m ^ 2) : ℕ) : ℝ) ≤ exp (δ * √(log ((2 ^ (40 * 2 ^ m) : ℕ) : ℝ))) := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hb : 0 < log 2 / 2 := by positivity
  have hsmall :=
    (isLittleO_pow_exp_pos_mul_atTop 2 hb).bound (div_pos hδ (mul_pos (by norm_num : (0 : ℝ) < 10) hlog))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall] with m hm
  have hm' : (m : ℝ) ^ 2 ≤ δ / (10 * log 2) * exp (log 2 / 2 * (m : ℝ)) := by
    simpa [Real.norm_of_nonneg, sq_nonneg] using hm
  have he : exp (log 2 / 2 * (m : ℝ)) = √((2 ^ m : ℕ) : ℝ) := by
    push_cast
    rw [show log 2 / 2 * (m : ℝ) = ((m : ℝ) * log 2) * (1 / 2) by ring, ← log_pow,
      ← Real.rpow_def_of_pos (by positivity), sqrt_eq_rpow]
  rw [he] at hm'
  have hL : ((2 ^ m : ℕ) : ℝ) ≤ log ((2 ^ (40 * 2 ^ m) : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul]
    have hloghalf : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    calc
      _ ≤ (40 * log 2) * (2 : ℝ) ^ m := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring
  have hpre : 10 * log 2 * (m : ℝ) ^ 2 ≤ δ * √((2 ^ m : ℕ) : ℝ) := by
    calc
      _ ≤ (10 * log 2) * (δ / (10 * log 2) * √((2 ^ m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (10 * log 2 : ℝ) ≠ 0)]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← exp_log (show 0 < (2 : ℝ) ^ (10 * m ^ 2) by positivity), exp_le_exp, log_pow]
  push_cast
  calc
    _ = 10 * log 2 * (m : ℝ) ^ 2 := by ring
    _ ≤ δ * √((2 ^ m : ℕ) : ℝ) := hpre
    _ ≤ _ := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) hδ.le

private theorem small_character_sum {x f : ℕ} (hf0 : 0 < f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ≠ 1 →
      ‖∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ M) :
    conductorError x f ≤ (f : ℝ) * M := by
  by_cases hf : 1 < f
  · letI : NeZero f := ⟨hf0.ne'⟩
    rw [conductorError, if_pos hf, primitiveErrorMass_eq_vonMangoldt_sum x hf]
    have hcard : Fintype.card (DirichletCharacter ℂ f) = f.totient := by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
    calc
      _ ≤ ∑ _χ ∈ (Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive)), M := by
        apply sum_le_sum
        intro χ hχ
        have hp := (mem_filter.mp hχ).2
        exact hbound χ hp (primitive_ne_one hf hp)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hM
        exact_mod_cast (card_filter_le _ _).trans (hcard ▸ Nat.totient_le f)
  · simp [conductorError, hf, mul_nonneg (Nat.cast_nonneg f) hM]

theorem error_budget (hLP : EndpointLandauStatement) :
    ∀ᶠ m : ℕ in atTop, let y : ℕ := 2 ^ m; let x : ℕ := 2 ^ (40 * y)
      ∃ q : ℕ, Squarefree q ∧ q ∣ primorial y ∧
        2 ^ ((Nat.primesLE y).card - 1) ≤ q.divisors.card ∧
        ((∑ d ∈ q.divisors, ∑ f ∈ d.divisors, conductorError x f) : ℝ) ≤
          (q.divisors.card : ℝ) * (x / 16 : ℝ) := by
  obtain ⟨a, b, C, ha, hab, hC, hLP⟩ := hLP
  let δ := min a (b / 4)
  have hb := ha.trans hab
  have hδ : 0 < δ := lt_min ha (by positivity)
  let X (m : ℕ) : ℕ := 2 ^ (40 * 2 ^ m)
  have hX : Tendsto (fun m : ℕ => (X m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp dyadic_tendsto
  have hL : Tendsto (fun m : ℕ => √(log (X m : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp hX)
  have hhead := (tendsto_exp_atTop.comp (hL.const_mul_atTop (show 0 < b / 2 by positivity))).eventually_ge_atTop
    (32 * C)
  have hyTop : Tendsto (fun m : ℕ => (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [dyadic_tendsto.eventually hLP, dyadic_cutoff hδ, hhead,
    hyTop.eventually_ge_atTop (320000000 : ℕ)] with m hm hcut hsmall hylarge
  let y : ℕ := 2 ^ m
  let x : ℕ := X m
  let T : ℕ := 2 ^ (10 * m ^ 2)
  let u := √(log (x : ℝ))
  change (T : ℝ) ≤ exp (δ * u) at hcut
  change 32 * C ≤ exp ((b / 2) * u) at hsmall
  change 320000000 ≤ y at hylarge
  obtain ⟨B, hB, hAP⟩ := hm
  let P := (Nat.primesLE y).erase B
  let q : ℕ := ∏ p ∈ P, p
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)
  have hqprimes : q.primeFactors = P := Nat.primeFactors_prod hp
  have hqpos : 0 < q := prod_pos fun p h => (hp p h).pos
  have hy1 : 1 ≤ y := by omega
  have hqk : q ∣ primorial y :=
    Finset.prod_dvd_prod_of_subset P (Nat.primesLE y) id (erase_subset ..)
  have hqs := Squarefree.squarefree_of_dvd hqk (squarefree_primorial y)
  have hqcap : q ≤ 2 ^ (2 * y) := by
    rw [pow_mul]
    exact (Nat.le_of_dvd (primorial_pos y) hqk).trans (primorial_le_four_pow y)
  have hqB : q.Coprime B := by
    rcases hB with rfl | hB
    · exact Nat.coprime_one_right q
    · apply Nat.Coprime.symm
      apply (hB.coprime_iff_not_dvd).mpr
      intro hd
      have hmem : B ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hB, hd, hqpos.ne'⟩
      rw [hqprimes] at hmem
      exact notMem_erase B _ hmem
  have hx0 : 0 < x := pow_pos (by decide) _
  have hcutEq : y ^ (10 * m) = T := by
    dsimp [y, T]
    rw [← pow_mul]
    congr 1
    ring
  have hhead : ∀ f ∈ q.divisors, f ≤ T →
      conductorError x f ≤ (T : ℝ) * (C * (x : ℝ) * exp (-b * u)) := by
    intro f hf hfT
    have hfq := (Nat.mem_divisors.mp hf).1
    have hfpos := Nat.pos_of_dvd_of_pos hfq hqpos
    have hfB := hqB.coprime_dvd_left hfq
    have hδa : δ ≤ a := min_le_left _ _
    have hfA : (f : ℝ) ≤ exp (a * u) := (by exact_mod_cast hfT : (f : ℝ) ≤ T).trans
      (hcut.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδa (sqrt_nonneg _))))
    have hh := small_character_sum hfpos (M := C * (x : ℝ) * exp (-b * u)) (by positivity)
      (fun χ hp hn => hAP f hfpos hfA hfB χ hp hn)
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hfT) (by positivity))
  have hdiv : q.divisors ⊆ Icc 1 q := by
    intro f hf
    have h := (Nat.mem_divisors.mp hf).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hqpos, Nat.le_of_dvd hqpos h⟩
  have htail : ∑ f ∈ q.divisors, conductorError x f ≤
      10000000 * (x : ℝ) * (y : ℝ) ^ 3 :=
    (sum_le_sum_of_subset_of_nonneg hdiv (fun d _ _ => conductorError_nonneg x d)).trans
      (dyadic_vaughan hy1 hqcap)
  have hbnd := Erdos820Conductor.split_average hqs hy1
    (fun p hp => (Nat.mem_primesLE.mp (mem_of_mem_erase (hqprimes ▸ hp))).1)
    hcutEq.le (conductorError x) (conductorError_nonneg x) hhead htail
  have smallCost : (T : ℝ) * ((T : ℝ) * (C * (x : ℝ) * exp (-b * u))) ≤ (x : ℝ) / 32 := by
    have he : exp ((b / 4) * u) * (exp ((b / 4) * u) * (C * (x : ℝ) * exp (-b * u))) =
        C * (x : ℝ) / exp ((b / 2) * u) := by
      rw [div_eq_mul_inv (C * (x : ℝ)) (exp ((b / 2) * u)), ← exp_neg]
      calc
        _ = C * (x : ℝ) * ((exp ((b / 4) * u) * exp ((b / 4) * u)) * exp (-b * u)) := by ring
        _ = _ := by
          rw [← exp_add, ← exp_add]
          congr 2
          ring
    have hT : (T : ℝ) ≤ exp ((b / 4) * u) := hcut.trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _)))
    calc
      _ ≤ exp ((b / 4) * u) * (exp ((b / 4) * u) * (C * (x : ℝ) * exp (-b * u))) := by gcongr
      _ = _ := he
      _ ≤ _ := by
        rw [div_le_iff₀ (exp_pos _)]
        nlinarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (x : ℝ) / 32 by positivity)]
  have largeCost : 10000000 * (x : ℝ) * (y : ℝ) ^ 3 / (2 : ℝ) ^ (10 * m) ≤ (x : ℝ) / 32 := by
    have hyR : (320000000 : ℝ) ≤ y := by exact_mod_cast hylarge
    have hY : (1 : ℝ) ≤ y := by exact_mod_cast hy1
    have he : (2 : ℝ) ^ (10 * m) = (y : ℝ) ^ 10 := by simp [y, ← pow_mul, Nat.mul_comm]
    rw [he, div_le_iff₀ (by positivity)]
    have h4 : 320000000 * (y : ℝ) ^ 3 ≤ (y : ℝ) ^ 10 := calc
      _ ≤ (y : ℝ) * (y : ℝ) ^ 3 := by gcongr
      _ = (y : ℝ) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hY (by decide)
    nlinarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ (x : ℝ) / 32 by positivity)]
  refine ⟨q, hqs, hqk, ?_, ?_⟩
  · rw [Erdos820Conductor.squarefree_divisor_count hqs, hqprimes]
    exact Nat.pow_le_pow_right (by decide) pred_card_le_card_erase
  · have hcard : (0 : ℝ) < q.divisors.card := by
      rw [Erdos820Conductor.squarefree_divisor_count hqs, Nat.cast_pow, Nat.cast_ofNat]
      positivity
    rw [mul_comm (q.divisors.card : ℝ)]
    exact (div_le_iff₀ hcard).mp (hbnd.trans (by linarith only [smallCost, largeCost]))

end Erdos820Analysis

end

section

open Complex Real Set MeasureTheory
open OAI.LargePrimeGaps
open RHDirect.Stage3ZeroFreeRegion
open scoped Interval

namespace Erdos820Analysis

noncomputable def rieszIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) (s : ℂ) : ℂ :=
  negLogDerivL χ s * (x : ℂ) ^ s / (s * (s + 1))

private theorem riesz_rectangle {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {x a b T M : ℝ} (hx : 1 ≤ x) (ha : 1 / 2 ≤ a)
    (hab : a ≤ b) (hT : 0 < T) (hM : 0 ≤ M)
    (hstrip : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ T →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖∫ t in (-T)..T, rieszIntegrand χ x (b + t * I)‖ ≤
      8 * T * M * x ^ a + 2 * (b - a) * (M * x ^ b / T ^ 2) := by
  let f := rieszIntegrand χ x
  have hTa : -T ≤ T := by linarith
  have hdx : NeZero (x : ℂ) := ⟨by exact_mod_cast (show x ≠ 0 by linarith)⟩
  have hz : RectangleIntegral f (a + (-T : ℝ) * I) (b + T * I) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) _ (Subset.rfl)
    intro s hs
    have hs' : s.re ∈ Set.Icc a b ∧ s.im ∈ Set.Icc (-T) T := by
      simp [Rectangle, uIcc_of_le, hab, hTa] at hs
      exact hs
    have hn := (hstrip s hs'.1.1 hs'.1.2 (abs_le.mpr hs'.2)).1
    have hsd : s * (s + 1) ≠ 0 := by
      apply mul_ne_zero
      · intro h
        have h' := congrArg Complex.re h
        simp at h'
        linarith [hs'.1.1]
      · intro h
        have h' := congrArg Complex.re h
        simp at h'
        linarith [hs'.1.1]
    have hd := DirichletCharacter.differentiable_LFunction hχ
    apply DifferentiableAt.differentiableWithinAt
    unfold f rieszIntegrand negLogDerivL
    exact (((hd.deriv s).neg.div (hd s) hn).mul
      (differentiableAt_const_cpow_of_neZero (x : ℂ) s)).div
      (by fun_prop) hsd
  simp [RectangleIntegral] at hz
  have he : VIntegral f b (-T) T = VIntegral f a (-T) T +
      HIntegral f a b T - HIntegral f a b (-T) := by linear_combination hz
  have hpoint (s : ℂ) (hs₁ : a ≤ s.re) (hs₂ : s.re ≤ b) (hs₃ : |s.im| ≤ T) :
      ‖f s‖ ≤ M * x ^ s.re / (‖s‖ * ‖s + 1‖) := by
    have := (hstrip s hs₁ hs₂ hs₃).2
    simp only [f, rieszIntegrand, negLogDerivL, norm_div, norm_mul, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < x by linarith)] at *
    gcongr
  have hhor (t : ℝ) (ht : |t| = T) :
      ‖HIntegral f a b t‖ ≤ (M * x ^ b / T ^ 2) * (b - a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * x ^ b / T ^ 2) ?_).trans_eq ?_
    · intro u hu
      rw [uIoc_of_le hab] at hu
      let z : ℂ := u + t * I
      have hre : z.re = u := by simp [z]
      have him : z.im = t := by simp [z]
      have hle := hpoint z (hre ▸ hu.1.le) (hre ▸ hu.2) (by rw [him, ht])
      have hn₁ : T ≤ ‖z‖ := by rw [← ht, ← him]; exact abs_im_le_norm z
      have hn₂ : T ≤ ‖z + 1‖ := by simpa [him, ht] using abs_im_le_norm (z + 1)
      apply hle.trans
      rw [hre, sq T]
      gcongr
      exact hu.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have hver : ‖VIntegral f a (-T) T‖ ≤ (4 * M * x ^ a) * (T - -T) := by
    rw [VIntegral, norm_smul, norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * M * x ^ a) ?_).trans_eq ?_
    · intro t ht
      rw [uIoc_of_le hTa] at ht
      let z : ℂ := a + t * I
      have hz₁ : z.re = a := by simp [z]
      have hz₂ : z.im = t := by simp [z]
      have hle := hpoint z hz₁.ge (hz₁.trans_le hab) (by rw [hz₂]; exact abs_le.mpr ⟨ht.1.le, ht.2⟩)
      have hn₁ : (1 / 2 : ℝ) ≤ ‖z‖ := ha.trans (hz₁ ▸ re_le_norm z)
      have hn₂ : (1 / 2 : ℝ) ≤ ‖z + 1‖ := by
        have h := re_le_norm (z + 1)
        simp [hz₁] at h
        linarith
      apply hle.trans
      rw [hz₁]
      calc
        _ ≤ M * x ^ a / ((1 / 2 : ℝ) * (1 / 2)) := by gcongr
        _ = _ := by ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hTa)]
  have h := norm_sub_le (VIntegral f a (-T) T + HIntegral f a b T) (HIntegral f a b (-T))
  have hadd := norm_add_le (VIntegral f a (-T) T) (HIntegral f a b T)
  rw [← he] at h
  have hleft : ‖VIntegral f b (-T) T‖ = ‖∫ t in (-T)..T, f (b + t * I)‖ := by
    simp [VIntegral, norm_I]
  change ‖∫ t in (-T)..T, f (b + t * I)‖ ≤ _
  rw [← hleft]
  nlinarith only [h, hadd, hver, hhor T (abs_of_pos hT), hhor (-T) (by simp [abs_of_pos hT])]

private theorem norm_riesz_tail {G : ℝ → ℂ} (hG : Integrable G) {T K : ℝ}
    (hT : 0 < T)
    (hbound : ∀ t : ℝ, T < |t| → ‖G t‖ ≤ K * |t| ^ (-2 : ℝ)) :
    ‖∫ t : ℝ, G t‖ ≤ ‖∫ t in (-T)..T, G t‖ + 2 * K / T := by
  have hbound_pos (F : ℝ → ℂ) (hF : Integrable F)
      (h : ∀ t ∈ Set.Ioi T, ‖F t‖ ≤ K * t ^ (-2 : ℝ)) :
      ‖∫ t in Set.Ioi T, F t‖ ≤ K / T := calc
    _ ≤ ∫ t in Set.Ioi T, ‖F t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi T, K * t ^ (-2 : ℝ) :=
      setIntegral_mono_on hF.norm.integrableOn
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul _)
        measurableSet_Ioi h
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
      norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hp := hbound_pos G hG (fun t ht => by
    simpa [abs_of_pos (hT.trans ht)] using hbound t (by rwa [abs_of_pos (hT.trans ht)]))
  have hn : ‖∫ t in Set.Iic (-T), G t‖ ≤ K / T := by
    rw [← integral_comp_neg_Ioi]
    apply hbound_pos (fun t => G (-t)) (hG.comp_neg)
    intro t ht
    simpa [abs_of_pos (hT.trans ht)] using hbound (-t)
      (by simpa [abs_of_pos (hT.trans ht)] using ht)
  have hcompl : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext t
    change ¬ (-T < t ∧ t ≤ T) ↔ t ≤ -T ∨ T < t
    rw [not_and_or, not_lt, not_le]
  rw [← integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hG, hcompl,
    setIntegral_union (Iic_disjoint_Ioi (by linarith)) measurableSet_Ioi hG.integrableOn hG.integrableOn,
    intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  refine (norm_add_le _ _).trans ?_
  rw [show 2 * K / T = K / T + K / T by ring]
  exact add_le_add_right ((norm_add_le _ _).trans (add_le_add hn hp)) _

theorem riesz_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {x a b T M : ℝ} (hx : 1 ≤ x) (ha : 1 / 2 ≤ a)
    (hab : a ≤ b) (hb : 1 < b) (hT : 0 < T) (hM : 0 ≤ M)
    (hstrip : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ T →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖rieszSum (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) x‖ ≤
      8 * T * M * x ^ a + 2 * (b - a) * (M * x ^ b / T ^ 2) +
        2 * ((1 / (b - 1) + 1) * x ^ b) / T := by
  let G (t : ℝ) := rieszIntegrand χ x (b + t * I)
  let K := (1 / (b - 1) + 1) * x ^ b
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hx0 : 0 < x := by linarith
  have hnorm (t : ℝ) :
      ‖G t‖ ≤ K * ‖1 / (((b : ℂ) + t * I) * ((b : ℂ) + t * I + 1))‖ := by
    have hb' := LandauPage.norm_negLogDerivL_le_of_one_lt_re χ hb t
    rw [mul_comm Complex.I (t : ℂ)] at hb'
    dsimp only [G, K, rieszIntegrand]
    rw [div_eq_mul_one_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_self, add_zero]
    gcongr
  have hInt : Integrable G := by
    have hD := rieszDenominator_verticalIntegrable hb.le
    apply (hD.norm.const_mul K).mono'
    · apply Measurable.aestronglyMeasurable
      unfold G rieszIntegrand negLogDerivL
      have hd := DirichletCharacter.differentiable_LFunction hχ
      have hder := hd.deriv.continuous.measurable
      have hf := hd.continuous.measurable
      fun_prop
    · exact ae_of_all _ hnorm
  have htail (t : ℝ) (ht : T < |t|) : ‖G t‖ ≤ K * |t| ^ (-2 : ℝ) := by
    apply (hnorm t).trans
    apply mul_le_mul_of_nonneg_left _ hK
    let z : ℂ := (b : ℂ) + t * I
    have h₁ : |t| ≤ ‖z‖ := by simpa [z] using abs_im_le_norm z
    have h₂ : |t| ≤ ‖z + 1‖ := by simpa [z] using abs_im_le_norm (z + 1)
    have ht0 := hT.trans ht
    change ‖1 / (z * (z + 1))‖ ≤ _
    rw [norm_div, norm_one, norm_mul, Real.rpow_neg (abs_nonneg _)]
    norm_num only [Real.rpow_two]
    have he : |t| ^ 2 ≤ ‖z‖ * ‖z + 1‖ := by rw [sq]; gcongr
    simpa only [one_div] using div_le_div_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)
      (show 0 < |t| ^ 2 by positivity) he
  have hrect := riesz_rectangle χ hχ hx ha hab hT hM hstrip
  have hglobal := norm_riesz_tail hInt hT htail
  have hsum := rieszSum_mellinInv hb.le hx0
    (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
    (χ.LSeriesSummable_twist_vonMangoldt (s := (b : ℂ)) (by simpa using hb))
  rw [← hsum, mellinInv]
  have he (t : ℝ) :
      ((1 / x : ℝ) : ℂ) ^ (-((b : ℂ) + t * I)) •
        (LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) ((b : ℂ) + t * I) /
          (((b : ℂ) + t * I) * ((b : ℂ) + t * I + 1))) = G t := by
    rw [← negLogDerivL_eq_LSeries χ (by simpa using hb)]
    rw [one_div, ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by positivity : 0 ≤ x), cpow_neg, inv_inv]
    simp only [G, rieszIntegrand, smul_eq_mul]
    ring
  simp_rw [he]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  apply (mul_le_of_le_one_left (norm_nonneg _) (show 1 / (2 * Real.pi) ≤ 1 by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three])).trans
  exact hglobal.trans (add_le_add_left hrect _)

end Erdos820Analysis

end

section

open Complex Real Filter
open OAI.LargePrimeGaps
open LandauPage
open scoped Topology

namespace Erdos820Analysis

private theorem riesz_endpoint_budget {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ ≠ 1) {x z C c u : ℝ} (hx : 1 ≤ x) (hu : 1 ≤ u) (hc : 0 < c) (hC : 0 ≤ C)
    (hcu : 8 * c ≤ u) (hL : Real.log x = u ^ 2) (hz : x ≤ z) (hZ : z ≤ 2 * x)
    (hstrip : ∀ s : ℂ, 1 - 4 * c / u ≤ s.re → s.re ≤ 1 + 1 / u ^ 2 →
      |s.im| ≤ Real.exp (c * u) →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ C * u ^ 2) :
    ‖rieszSum (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) z‖ ≤
      200 * (C + 1) * x * u ^ 2 * Real.exp (-(c * u)) := by
  let a := 1 - 4 * c / u
  let b := 1 + 1 / u ^ 2
  let T := Real.exp (c * u)
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < x := by linarith
  have hz1 : 1 ≤ z := hx.trans hz
  have hz0 : 0 < z := by linarith
  have hae : 4 * c / u ≤ 1 / 2 := (div_le_iff₀ hu0).2 (by linarith)
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
  have hb : 1 < b := lt_add_of_pos_right _ (by positivity)
  have hb2 : b ≤ 2 := by
    dsimp [b]
    have hh := (div_le_one (by positivity : 0 < u ^ 2)).2 (one_le_pow₀ hu)
    linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith [show 0 ≤ 4 * c / u by positivity,
    show 0 ≤ 1 / u ^ 2 by positivity]
  have hlu : Real.log z ≤ 2 * u ^ 2 := calc
    _ ≤ Real.log (2 * x) := Real.log_le_log hz0 hZ
    _ = Real.log 2 + u ^ 2 := by rw [Real.log_mul (by norm_num) hx0.ne', hL]
    _ ≤ _ := by
      linarith [Real.log_two_lt_d9, one_le_pow₀ (n := 2) hu]
  have hll : u ^ 2 ≤ Real.log z := hL ▸ (Real.log_le_log hx0 hz)
  have hza : z ^ a ≤ 2 * x * Real.exp (-(4 * c * u)) := by
    have hh : 4 * c * u ≤ 4 * c / u * Real.log z := calc
      _ = 4 * c / u * u ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hll (by positivity)
    calc
      z ^ a = z * Real.exp (-(4 * c / u * Real.log z)) := by
        rw [Real.rpow_def_of_pos hz0]
        rw [show z * Real.exp (-(4 * c / u * Real.log z)) =
          Real.exp (Real.log z - 4 * c / u * Real.log z) by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hz0]]
        congr 1
        dsimp [a]
        ring
      _ ≤ _ := mul_le_mul hZ (Real.exp_le_exp.mpr (neg_le_neg hh)) (Real.exp_pos _).le (by positivity)
  have hzb : z ^ b ≤ 18 * x := by
    have hh : Real.log z / u ^ 2 ≤ 2 := (div_le_iff₀ (by positivity)).2 hlu
    have he2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1, Real.exp_one_lt_three,
        mul_nonneg (show 0 ≤ 3 - Real.exp 1 by linarith [Real.exp_one_lt_three])
          (show 0 ≤ 3 + Real.exp 1 by positivity)]
    calc
      z ^ b = z * Real.exp (Real.log z / u ^ 2) := by
        rw [Real.rpow_def_of_pos hz0]
        rw [show z * Real.exp (Real.log z / u ^ 2) =
          Real.exp (Real.log z + Real.log z / u ^ 2) by rw [Real.exp_add, Real.exp_log hz0]]
        congr 1
        dsimp [b]
        ring
      _ ≤ (2 * x) * 9 := mul_le_mul hZ ((Real.exp_le_exp.mpr hh).trans he2)
        (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hxT : 0 < T := Real.exp_pos _
  have hT1 : 1 ≤ T := Real.one_le_exp_iff.mpr (by positivity)
  have hba : b - a ≤ 2 := by linarith
  have hTinv : T⁻¹ = Real.exp (-(c * u)) := (Real.exp_neg _).symm
  have hA :
      8 * T * (C * u ^ 2) * z ^ a ≤ 16 * C * x * u ^ 2 * Real.exp (-(c * u)) := calc
    _ ≤ 8 * T * (C * u ^ 2) * (2 * x * Real.exp (-(4 * c * u))) := by gcongr
    _ = 16 * C * x * u ^ 2 * Real.exp (-(3 * c * u)) := by
      dsimp only [T]
      rw [show 8 * Real.exp (c * u) * (C * u ^ 2) * (2 * x * Real.exp (-(4 * c * u))) =
          16 * C * x * u ^ 2 * (Real.exp (c * u) * Real.exp (-(4 * c * u))) by ring,
        ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg hc.le hu0.le]
  have hB :
      2 * (b - a) * (C * u ^ 2 * z ^ b / T ^ 2) ≤
        72 * C * x * u ^ 2 * Real.exp (-(c * u)) := calc
    _ ≤ 2 * 2 * (C * u ^ 2 * (18 * x) / T) := by
      gcongr
      simpa using pow_le_pow_right₀ hT1 (show 1 ≤ (2 : ℕ) by decide)
    _ = _ := by rw [div_eq_mul_inv, hTinv]; ring
  have hnB : 1 / (b - 1) + 1 ≤ 2 * u ^ 2 := by
    rw [show b - 1 = 1 / u ^ 2 by dsimp [b]; ring, one_div, one_div, inv_inv]
    linarith [one_le_pow₀ (n := 2) hu]
  have hD : 2 * ((1 / (b - 1) + 1) * z ^ b) / T ≤
      72 * x * u ^ 2 * Real.exp (-(c * u)) := calc
    _ ≤ 2 * ((2 * u ^ 2) * (18 * x)) / T := by
      have hh : 0 ≤ 1 / (b - 1) + 1 := by positivity
      gcongr
    _ = _ := by rw [div_eq_mul_inv, hTinv]; ring
  have hmain := riesz_shift χ hn hz1 ha hab hb hxT (by positivity : 0 ≤ C * u ^ 2) hstrip
  have hpos : 0 ≤ C * x * u ^ 2 * Real.exp (-(c * u)) := by positivity
  have hpos' : 0 ≤ x * u ^ 2 * Real.exp (-(c * u)) := by positivity
  nlinarith only [hmain, hA, hB, hD, hpos, hpos']

theorem landauPageEndpoint : EndpointLandauStatement := by
  let c := √lpC_zf / 4
  have hc : 0 < c := by dsimp [c]; have := lpC_zf_pos; positivity
  have hzc : lpC_zf = 16 * c ^ 2 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt lpC_zf_pos.le]
    ring
  let C := 9 * c ^ 2 * lpC_M
  have hC : 0 < C := by dsimp [C]; have := lpC_M_pos; positivity
  let A := 200 * (C + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨c / 32, c / 4, 1, by positivity, by linarith, by norm_num, ?_⟩
  let u (x : ℕ) := √(Real.log (x : ℝ))
  have hU : Tendsto u atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := Real.tendsto_exp_atTop.comp (hU.const_mul_atTop (show 0 < c / 32 by positivity))
  have hbudget := (isLittleO_pow_exp_pos_mul_atTop 2 (show 0 < c / 4 by positivity)).bound
    (show 0 < 1 / (4 * A + 4) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℕ), hU.eventually_ge_atTop 1,
    hU.eventually_ge_atTop (8 * c), he.eventually_ge_atTop 4, hU.eventually hbudget] with
      x hx hu1 huc hcap hcost
  let U := u x
  let X : ℝ := x
  let Q := ⌊Real.exp ((c / 32) * U)⌋₊
  let T := Real.exp (c * U)
  let L := Real.log ((Q : ℝ) * (T + 4))
  have hU0 : 0 < U := by exact lt_of_lt_of_le zero_lt_one hu1
  have hX : 1 ≤ X := by
    change (1 : ℝ) ≤ (x : ℝ)
    exact_mod_cast (show 1 ≤ x by omega)
  have hX0 : 0 < X := by linarith
  have hlogX : Real.log X = U ^ 2 := (Real.sq_sqrt (Real.log_nonneg hX)).symm
  have hQ : 2 ≤ Q := (Nat.le_floor_iff (by positivity)).2 (by
    change 4 ≤ Real.exp ((c / 32) * U) at hcap
    linarith)
  have hQreal : (Q : ℝ) ≤ Real.exp ((c / 32) * U) := Nat.floor_le (by positivity)
  have hEt : Real.exp ((c / 32) * U) ≤ T := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hU0.le
  have hT : 4 ≤ T := (show 4 ≤ Real.exp ((c / 32) * U) from hcap).trans hEt
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hLpos : 0 < L := by
    apply Real.log_pos
    have hh : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (Q : ℝ) - 2 by linarith)
      (show 0 ≤ T + 4 by linarith)]
  have hLupper : L ≤ 3 * c * U := calc
    _ ≤ Real.log (2 * T ^ 2) := by
      apply Real.log_le_log (by positivity)
      calc
        _ ≤ T * (2 * T) := mul_le_mul (hQreal.trans hEt) (by linarith) (by linarith) (by positivity)
        _ = _ := by ring
    _ = Real.log 2 + 2 * (c * U) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
      norm_num
    _ ≤ _ := by
      have hle : Real.log 2 ≤ c * U := by
        rw [← Real.log_exp (c * U)]
        exact Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ T)
      linarith
  obtain ⟨B, hB, _, hzero⟩ := LandauPage.landau_page_zeroFree hQ (show 2 ≤ T by linarith)
  refine ⟨B, hB, ?_⟩
  intro d hd hdR hcop χ hp hn
  let hd0 : NeZero d := ⟨by omega⟩
  have hdQ : d ≤ Q := (Nat.le_floor_iff (Real.exp_pos _).le).2 hdR
  have hbU : 1 + 1 / U ^ 2 ≤ 2 := by
    have hh := (div_le_one (by positivity : 0 < U ^ 2)).2 (one_le_pow₀ (show 1 ≤ U from hu1))
    linarith
  have hw : 4 * c / U ≤ lpC_zf / L := by
    apply (le_div_iff₀ hLpos).2
    calc
      _ ≤ (4 * c / U) * (3 * c * U) := by gcongr
      _ = 12 * c ^ 2 := by field_simp; ring
      _ ≤ _ := by rw [hzc]; nlinarith [sq_nonneg c]
  have hstrip (s : ℂ) (hlo : 1 - 4 * c / U ≤ s.re) (hhi : s.re ≤ 1 + 1 / U ^ 2)
      (him : |s.im| ≤ T) : χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ C * U ^ 2 := by
    obtain ⟨h₁, h₂⟩ := LandauPage.logDeriv_bound_of_zeroFree hQ hdQ χ hn
      (show 2 ≤ T by linarith) (hzero d hd hdQ hcop χ hp hn)
        (le_trans (sub_le_sub_left hw _) hlo) (hhi.trans hbU) him
    refine ⟨h₁, h₂.trans ?_⟩
    change lpC_M * L ^ 2 ≤ C * U ^ 2
    calc
      _ ≤ lpC_M * (3 * c * U) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos.le hLupper 2) lpC_M_pos.le
      _ = _ := by dsimp [C]; ring
  let f (n : ℕ) := χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hr (z : ℝ) (hz : X ≤ z) (hZ : z ≤ 2 * X) :
      ‖rieszSum f z‖ ≤ A * X * U ^ 2 * Real.exp (-(c * U)) :=
    riesz_endpoint_budget χ hn hX hu1 hc hC.le huc hlogX hz hZ hstrip
  let H := X * Real.exp (-(c * U / 2))
  have hHpos : 0 < H := by dsimp [H]; positivity
  have hHle : H ≤ X := by
    dsimp [H]
    exact mul_le_of_le_one_right hX0.le (Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hc.le hU0.le
      linarith))
  have hH1 : 1 ≤ H := by
    dsimp [H]
    rw [← Real.exp_log hX0, ← Real.exp_add, Real.one_le_exp_iff, hlogX]
    nlinarith only [show 8 * c ≤ U from huc, mul_nonneg hU0.le (show 0 ≤ U - 8 * c by linarith),
      mul_nonneg hc.le hU0.le]
  have hlog2X : Real.log (2 * X) ≤ 2 * U ^ 2 := by
    rw [Real.log_mul (by norm_num) hX0.ne', hlogX]
    linarith [Real.log_two_lt_d9, one_le_pow₀ (n := 2) (show 1 ≤ U from hu1)]
  have hY : X + H ≤ 2 * X := by linarith
  have hwp (z : ℝ) (hz : X ≤ z) (hZ : z ≤ 2 * X) :
      ‖weightedPrefix f z‖ ≤ 2 * X * (A * X * U ^ 2 * Real.exp (-(c * U))) := by
    have hz0 : 0 < z := hX0.trans_le hz
    rw [weightedPrefix_eq_mul_rieszSum _ hz0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
    exact mul_le_mul hZ (hr z hz hZ) (norm_nonneg _) (by positivity)
  have htriv (n : ℕ) (hn' : n ∈ Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊) : ‖f n‖ ≤ 2 * U ^ 2 := by
    have hnum : (n : ℝ) ≤ 2 * X :=
      ((Nat.le_floor_iff (by positivity)).1 (Finset.mem_Ioc.mp hn').2).trans hY
    have hnp : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn').1
    calc
      _ ≤ ArithmeticFunction.vonMangoldt n := by
        rw [show f n = χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) by rfl,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ _ := (Real.log_le_log (by exact_mod_cast hnp) hnum).trans hlog2X
  have hsharp := prefix_unsmoothing (x := X) hX0.le hHpos
    (show 0 ≤ 2 * U ^ 2 by positivity) f 0 htriv
  simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero] at hsharp
  have hblock :
      (‖weightedPrefix f (X + H)‖ + ‖weightedPrefix f X‖) / H ≤
        4 * A * X * U ^ 2 * Real.exp (-(c * U / 2)) := by
    apply (div_le_iff₀ hHpos).2
    calc
      _ ≤ 2 * X * (A * X * U ^ 2 * Real.exp (-(c * U))) +
          2 * X * (A * X * U ^ 2 * Real.exp (-(c * U))) :=
        add_le_add (hwp _ (by linarith) hY) (hwp _ le_rfl (by linarith))
      _ = _ := by
        dsimp [H]
        rw [show 4 * A * X * U ^ 2 * Real.exp (-(c * U / 2)) *
            (X * Real.exp (-(c * U / 2))) =
              4 * A * X ^ 2 * U ^ 2 * (Real.exp (-(c * U / 2)) * Real.exp (-(c * U / 2))) by ring,
          ← Real.exp_add, show -(c * U / 2) + -(c * U / 2) = -(c * U) by ring]
        ring
  have htail : (H + 1) * (2 * U ^ 2) ≤ 4 * X * U ^ 2 * Real.exp (-(c * U / 2)) := by
    calc
      _ ≤ (2 * H) * (2 * U ^ 2) := by gcongr; linarith
      _ = _ := by dsimp [H]; ring
  have hcost' : (4 * A + 4) * U ^ 2 ≤ Real.exp ((c / 4) * U) := by
    have hh : U ^ 2 ≤ 1 / (4 * A + 4) * Real.exp ((c / 4) * U) := by
      simpa [Real.norm_of_nonneg, sq_nonneg, U] using hcost
    have heq : (4 * A + 4) * (1 / (4 * A + 4) * Real.exp ((c / 4) * U)) =
        Real.exp ((c / 4) * U) := by field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hsum : Finset.Ioc 0 x = Finset.Icc 1 x := by
    ext n
    simp
    omega
  change ‖∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
    1 * X * Real.exp (-(c / 4) * U)
  rw [one_mul]
  calc
    _ = ‖∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, f n‖ := by
      rw [show ⌊X⌋₊ = x by exact Nat.floor_natCast _, hsum]
      simp [f, mul_comm]
    _ ≤ _ := hsharp
    _ ≤ 4 * A * X * U ^ 2 * Real.exp (-(c * U / 2)) +
        4 * X * U ^ 2 * Real.exp (-(c * U / 2)) := add_le_add hblock htail
    _ = X * Real.exp (-(c * U / 2)) * ((4 * A + 4) * U ^ 2) := by ring
    _ ≤ X * Real.exp (-(c * U / 2)) * Real.exp ((c / 4) * U) :=
      mul_le_mul_of_nonneg_left hcost' (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end Erdos820Analysis

end

section

open Finset Filter Real OAI.LargePrimeGaps
open ArithmeticFunction hiding log

namespace Erdos820Analysis

private theorem residue_prime_upper (x q : ℕ) :
    residuePrefix vonMangoldt x q (1 % q) ≤
      log (x : ℝ) * (((Nat.primesLE x).filter (fun p => q ∣ p - 1)).card : ℝ) +
        (Chebyshev.psi x - Chebyshev.theta x) := by
  classical
  let s := (Ioc 0 x).filter (fun n => n % q = 1 % q)
  have hqset : s.filter Nat.Prime = (Nat.primesLE x).filter (fun p => q ∣ p - 1) := by
    ext p
    simp only [s, mem_filter, mem_Ioc, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_, hpX⟩, hmod⟩, hp⟩
      exact ⟨⟨hpX, hp⟩, (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm⟩
    · rintro ⟨⟨hpX, hp⟩, hmod⟩
      exact ⟨⟨⟨hp.pos, hpX⟩, ((Nat.modEq_iff_dvd' hp.one_le).mpr hmod).symm⟩, hp⟩
  change ∑ n ∈ s, vonMangoldt n ≤ _
  rw [← sum_filter_add_sum_filter_not s Nat.Prime, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast]
  apply add_le_add
  · rw [← hqset, mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp', hprime⟩ := mem_filter.mp hp
    have hpX := (mem_Ioc.mp (mem_filter.mp hp').1).2
    rw [vonMangoldt_apply_prime hprime]
    exact log_nat_monotone hpX
  · exact sum_le_sum_of_subset_of_nonneg (fun n hn => by
      obtain ⟨hn, hnp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1, hnp⟩) fun _ _ _ => vonMangoldt_nonneg

private theorem dyadic_scales {y : ℕ} (hy : 1 ≤ y) {x : ℕ} (hx : x = 2 ^ (40 * y)) :
    (3 * (x : ℝ) / 8 ≤ Chebyshev.psi x) ∧
      ∀ q : ℕ, q ≤ 2 ^ (2 * y) →
        (q : ℝ) * (((Nat.log 2 x : ℕ) : ℝ) * log q + 2 * √(x : ℝ) * log x) ≤
          (x : ℝ) / 16 := by
  let A : ℝ := 2 ^ y
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hA2 : 2 ≤ A := by
    simpa [A] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hy
  have hyA : (y : ℝ) ≤ A := by
    dsimp only [A]
    exact_mod_cast (Nat.lt_two_pow_self (n := y)).le
  have hlog2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hlogA : log A ≤ y := by
    rw [show A = (2 : ℝ) ^ y by rfl, log_pow]
    exact mul_le_of_le_one_right (by positivity) hlog2
  have hxA : (x : ℝ) = A ^ 40 := by
    rw [hx, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 40 y, pow_mul]
  have hA8 : (328 : ℝ) ≤ A ^ 9 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA2 9
    norm_num at hh
    linarith
  have hXlog : log (x + 1 : ℕ) ≤ 41 * y := by
    have hx0 : 0 < x := hx ▸ pow_pos (by decide) _
    have h1 : x + 1 ≤ 2 ^ (40 * y + 1) := by
      rw [pow_succ, ← hx]
      omega
    have hlog := log_nat_monotone h1
    change log (x + 1 : ℕ) ≤ log ((2 ^ (40 * y + 1) : ℕ) : ℝ) at hlog
    rw [Nat.cast_pow, log_pow] at hlog
    push_cast at hlog ⊢
    have hh := mul_le_of_le_one_right (a := 40 * (y : ℝ) + 1) (by positivity) hlog2
    linarith [show (1 : ℝ) ≤ y by exact_mod_cast hy]
  constructor
  · have hcost : 328 * (y : ℝ) ≤ x := calc
      _ ≤ 328 * A := by gcongr
      _ ≤ A ^ 9 * A := by gcongr
      _ = A ^ 10 := by ring
      _ ≤ _ := by rw [hxA]; exact pow_le_pow_right₀ hA (by decide)
    have hp := Chebyshev.psi_ge x
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add] at hp
    have hh := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ log 2 by linarith [log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) x)
    linarith
  · intro q hq
    have hqA : (q : ℝ) ≤ A ^ 2 := by
      have h : ((2 ^ (2 * y) : ℕ) : ℝ) = A ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 2 y, pow_mul]
      exact (by exact_mod_cast hq : (q : ℝ) ≤ ((2 ^ (2 * y) : ℕ) : ℝ)).trans_eq h
    have hlogq : log (q : ℝ) ≤ 2 * (y : ℝ) := calc
      _ ≤ log (A ^ 2) := by
        by_cases h : q = 0
        · simpa [h] using log_nonneg hA
        · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) hqA
      _ = 2 * log A := by rw [log_pow]; norm_num
      _ ≤ _ := by linarith
    have hlogx : log (x : ℝ) ≤ 40 * (y : ℝ) := by rw [hxA, log_pow]; norm_num; linarith
    have hNat : Nat.log 2 x = 40 * y := by rw [hx, Nat.log_pow (by decide)]
    have hroot : √(x : ℝ) = A ^ 20 := by
      rw [hxA, show (40 : ℕ) = 20 * 2 by decide, pow_mul, sqrt_sq (by positivity)]
    have h₁ : (q : ℝ) * ((Nat.log 2 x : ℝ) * log q) ≤ 80 * A ^ 23 := calc
      _ ≤ A ^ 2 * ((40 * A) * (2 * A)) := by
        have hl : log (q : ℝ) ≤ 2 * A := hlogq.trans (by gcongr)
        have hm : (Nat.log 2 x : ℝ) ≤ 40 * A := by rw [hNat]; push_cast; gcongr
        have := log_natCast_nonneg q
        gcongr
      _ = 80 * A ^ 4 := by ring
      _ ≤ _ := by gcongr <;> norm_num
    have h₂ : (q : ℝ) * (2 * √(x : ℝ) * log x) ≤ 80 * A ^ 23 := calc
      _ ≤ A ^ 2 * (2 * A ^ 20 * (40 * A)) := by
        rw [hroot]
        have hl : log (x : ℝ) ≤ 40 * A := hlogx.trans (by gcongr)
        have := log_natCast_nonneg x
        gcongr
      _ = _ := by ring
    have h17 : (2560 : ℝ) ≤ A ^ 17 :=
      (by norm_num : (2560 : ℝ) ≤ 2 ^ (17 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hA2 17)
    have h90 : 2560 * A ^ 23 ≤ x := calc
      _ ≤ A ^ 17 * A ^ 23 := by gcongr
      _ = _ := by rw [hxA, ← pow_add]
    rw [mul_add]
    linarith

theorem mass_from_characters (hLP : EndpointLandauStatement) : Erdos820Mass.scaleMass := by
  filter_upwards [error_budget hLP] with m h
  let y : ℕ := 2 ^ m
  let x : ℕ := 2 ^ (40 * y)
  obtain ⟨q, hqs, hqk, hcount, herror⟩ := h
  have hq0 : 0 < q := hqs.ne_zero.bot_lt
  have hx1 : 1 ≤ x := one_le_pow₀ (by decide)
  have hy : 1 ≤ y := one_le_pow₀ (by decide)
  obtain ⟨hpsi, hloss⟩ := dyadic_scales hy (rfl : x = 2 ^ (40 * y))
  have hqcap : q ≤ 2 ^ (2 * y) := by
    rw [pow_mul]
    exact (Nat.le_of_dvd (primorial_pos y) hqk).trans (primorial_le_four_pow y)
  have hprimePower := Chebyshev.psi_sub_theta_le (x := x) (by exact_mod_cast hx1)
  have ht (d : ℕ) (hd : d ∈ q.divisors) :
      Chebyshev.psi x ≤
        log (x : ℝ) * ((d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card : ℕ) : ℝ) +
          ∑ f ∈ d.divisors, conductorError x f + (x : ℝ) / 16 := by
    have hdq := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdq hq0
    have hlarge := hloss d ((Nat.le_of_dvd hq0 hdq).trans hqcap)
    have hdisc := (abs_le.mp (progression_discrepancy x hd0)).1
    have hupper := mul_le_mul_of_nonneg_left ((residue_prime_upper x d).trans
      (add_le_add_right hprimePower _)) (Nat.cast_nonneg (α := ℝ) d.totient)
    have hcontrol : (d.totient : ℝ) * ((Nat.log 2 x : ℝ) * log d + 2 * √(x : ℝ) * log x) ≤
        (x : ℝ) / 16 := by
      have hnon : 0 ≤ (Nat.log 2 x : ℝ) * log d + 2 * √(x : ℝ) * log x := by
        have := log_natCast_nonneg d
        have := log_natCast_nonneg x
        positivity
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le d) hnon).trans hlarge
    push_cast
    linarith only [hdisc, hupper, hcontrol]
  have hsum := sum_le_sum ht
  have hbound : (q.divisors.card : ℝ) * Chebyshev.psi x ≤
      log (x : ℝ) * Erdos820Mass.weight q x +
        (∑ d ∈ q.divisors, ∑ f ∈ d.divisors, conductorError x f) +
          (q.divisors.card : ℝ) * ((x : ℝ) / 16) := by
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, Erdos820Mass.weight, Nat.cast_sum] using hsum
  have hpbig := mul_le_mul_of_nonneg_left hpsi (Nat.cast_nonneg (α := ℝ) q.divisors.card)
  have hxnon := mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (Nat.cast_nonneg (α := ℝ) q.divisors.card)
  refine ⟨q, hq0, hqk, hcount, ?_⟩
  change (x : ℝ) * q.divisors.card ≤ 8 * log (x : ℝ) * Erdos820Mass.weight q x
  change (∑ d ∈ q.divisors, ∑ f ∈ d.divisors, conductorError x f) ≤
    (q.divisors.card : ℝ) * ((x : ℝ) / 16) at herror
  linarith only [hbound, hpbig, herror, hxnon]

end Erdos820Analysis

end

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1.H1 :=
  Erdos820Mass.h1_of_scaleMass
    (Erdos820Analysis.mass_from_characters Erdos820Analysis.landauPageEndpoint)
-- retrigger check-proof resync 20261208T105957Z
