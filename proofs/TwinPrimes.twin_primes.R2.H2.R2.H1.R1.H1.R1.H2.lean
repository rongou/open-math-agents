import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1
import Mathlib

-- Step TwinPrimes.twin_primes.R2.H2.R2.H1.R1.H1.R1.H2
-- Credit: @mattdax

/-!
# Upper linear sieve with a well-factorable remainder for ordered prime products

This proves the sieve implication in the reduction by @ZJU-LAPUTA. It uses
the three stated inputs. In particular the distribution estimate beyond
level 1/2 is still needed. We construct a finite recursion directly for the
indicator of a sifted set. Here is a guide to the proof.

* Terminal weights. A simultaneous Buchstab recursion gives ordinary
  upper and lower weights of exponentially small relative loss at large
  relative levels. We only use them when their entire support fits in
  either larger half of a split of the logarithmic level. This part adapts
  the argument of the same author for TwinPrimes.twin_primes.R2.H1.R2.H1.
* Split, mark and cut. A test family is a rectangle on disjoint sets of
  primes for every split of the logarithmic budget. Appending one prime
  from a fresh band preserves this property when it fits on the larger
  side. Subtract the one-prime term with the opposite sieve direction.
  For an upper bound use a two-prime correction. A weighted cut keeps at
  least half the unordered pairs across its two colors. Both primes can
  now be appended without repeated factors or diagonal errors.
* Delay integrals. Use the odd-sum hypothesis only at 2. It gives a finite
  truncation with uniformly small final odd term. The two rational
  functions lead divided by s provide a strict margin in the coupled
  delay inequalities. Compactness permits a single positive mesh size.
  This yields the coefficient exp γ plus any prescribed positive error.
* Scale recursion. The prime band runs from log cutoff Ts/(s+h) to T.
  The main term has density V, and the ratio tends to (s+h)/s by Mertens.
  The bound stepCost includes the quadratic cost of the two-prime term.
  A small reserve in the level allows termination after a bounded number
  of bands. The discrepancy multiplier is independent of Y and the box.
* Arithmetic. Each rectangular family gives an exact convolution of
  signed arithmetic functions bounded by one. The difference between
  the coprime count and the whole box costs at most 6/(Y^0.09 V) per
  tuple. This follows by summing the model masses containing each of
  its three prime factors. Absorb the correction and the small reserve
  using the positive margin in the assumed product bound.

The final application is BlockSieve.finish_box. The imported analytic
estimates are included below with their original source notices.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos50.erdos_50_singular.lean (via LTS Wiki)

/-
Adapted for the pinned Lean and Mathlib versions from the Apache-2.0 project
https://github.com/ChironTheCentaur/rh-lab-erdos50/tree/5f908e5325b283e6449a224a197a42a35c9458fb
Copyright 2026 Sky (ChironTheCentaur). Mathematical result due to Paul Erdős.
The bundled Zeta23 development is Copyright 2026 Anthropic, PBC, Apache-2.0.
Its Euler–Maclaurin and Mertens modules derive from PrimeNumberTheoremAnd
and Mathlib under Apache-2.0 with original notices below.
License: https://www.apache.org/licenses/LICENSE-2.0
-/
-- Zeta23.FromPNTPlus.EulerMaclaurin
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/- We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}








end

-- Zeta23.FromPNTPlus.Mertens
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mertens.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Original authors per that project's blueprint (Euler–Maclaurin and Mertens
sections drawn from Leo Goldmakher, "A quick proof of Mertens' theorem",
https://web.williams.edu/Mathematics/lg5/mertens.pdf).

Declarations ported (source lines 1–371):
  Mertens.sum_Ioc_one_eq_sum_Ioc_zero, Mertens.sum_log_eq, Mertens.sum_log_le,
  Mertens.integral_log_le, Mertens.sum_log_ge, Mertens.sum_log_eq_log_factorial,
  Mertens.sum_log_eq_sum_mangoldt, Mertens.E₁Λ, Mertens.sum_mangoldt_div_eq,
  Mertens.E₁Λ.ge, Mertens.E₁Λ.le, Mertens.sum_mangoldt_div_eq_log,
  Mertens.E₁Λ.bounded'.

Local modifications:
  * the source's `section EulerMaclaurin` (B1 ... sum_eq_integral_add_integral_deriv)
    now lives in Zeta23/FromPNTPlus/EulerMaclaurin.lean (re-ported from upstream
    v4.32.2, where that section was split out of Mertens.lean into its own file),
    imported here;
  * dropped `import Architect` and all `@[blueprint ...]` attributes and
    `blueprint_comment` blocks (blueprint tooling we do not vendor); statement
    text retained as plain docstrings on the main theorems;
  * dropped three root-level helpers unused by the ported region (each is
    referenced only past our truncation point): Filter.EventuallyEq.iff_eventually,
    Real.inv_log_eq_o_one, Real.one_eq_o_log_log — nothing is injected into the
    Real or Filter namespaces by this file;
  * dropped a stray `#check ArithmeticFunction.vonMangoldt_sum`;
  * truncated after E₁Λ.bounded' (everything later — the unfinished E₁Λ.bounded,
    the prime-form/second/third theorems — is not ported; no placeholder enters);
  * added the closing `end Mertens`.
Modified 2026 by Anthropic PBC.
-/




namespace Mertens


open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log



/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≤ x log x`. -/
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≥ x log x - 2x`. -/
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]



/-- For any `x`, `∑ n ≤ x, log n = ∑ d ≤ x, Λ(d) ⌊x/d⌋`. -/
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

/-- The remainder term in Mertens' first theorem (von Mangoldt form): `E₁Λ x = ∑ d ≤ x, Λ(d)/d - log x`. -/
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x


/-- For any `x ≥ 1`, `E₁Λ x ≥ -2`. -/
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring


/-- For any `x ≥ 1`, `E₁Λ x ≤ log 4 + 4`. -/
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

/-- Mertens' first theorem (von Mangoldt form): for `x ≥ 1`, `|∑ d ≤ x, Λ(d)/d - log x| ≤ log 4 + 4`. -/
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]


end Mertens
end

-- Zeta23.Defs
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs.lean — fixed data of the paper.

Reference text: the paper "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line". Bracketed labels [eq:foo] below are the paper's own labels.

Design (ζ-free abstract layer): nothing in this file mentions
riemannZeta. The zeros enter only through the abstract structure ZeroConfig
("every locally finite multiset of points in the strip 0<β<1 that is invariant under ρ ↦ 1−ρ̄",
paper end of §4). Only Zeta23/Statement.lean instantiates ZeroConfig from Mathlib's ζ.
-/

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## 0. Fourier convention dictionary  [Notation], [subsec:weil]

Paper: "Fourier transforms are f̂(τ) := ∫_ℝ f(u) e^{iτu} du, so that ∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)
and (f∗g)^ = f̂ ĝ."  and  "For f ∈ C_c²(ℝ) put h_f(z) := f̂(z) = ∫ f(u) e^{izu} du, an entire
function".  Mathlib's Real.fourierIntegral 𝓕 is ∫ f(v) e^{−2πi v ξ} dv, so for real τ:
    paperFT f τ = 𝓕 f (−τ / (2π)).
All paper-side statements use paperFT; conversion to 𝓕 happens only inside proofs. -/


/- ## 1. Scalars depending on T only  [Notation], [eq:RvM], [eq:Fdef] -/









/- ## 2. The densities μ, Π_X, P_X, ν_X  [eq:mudef]–[eq:nudef]

Paper, verbatim: "Define, for τ ∈ ℝ and X = e^L > 1, s := 1/2 + iτ,
  μ(τ)   := (1/2π) Re Γ'/Γ(1/4 + iτ/2) − (log π)/(2π),                      [eq:mudef]
  Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π) Re (X^s − 1)/s,                           [eq:Pidef]
  P_X(τ) := −(1/π) Σ_{n≤X} Λ(n)/√n · cos(τ log n),                           [eq:Pdef]
  ν_X    := μ + Π_X + P_X."                                                   [eq:nudef]
-/





/- ## 3. Abstract zero configurations  [Results], [subsec:weil], §4 closing paragraph -/




namespace ZeroConfig

variable (Z : ZeroConfig)












end ZeroConfig

/- ## 4. The test family  [subsec:family] -/




namespace Params

variable (P : Params) (T : ℝ)





















/- ### The prime-side matrix (second expression in [eq:Gdef]) -/







end Params

/- ### The zero-side matrices  [eq:Gdef] first expression, [eq:AE], §4 Block structure -/

namespace ZeroConfig









end ZeroConfig

end Zeta23
end
end

-- Zeta23.Hypotheses
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Hypotheses.lean — the hypothesis ("axiom") boundary.

Canonical text: the paper.

PRINCIPLE: the fields of PaperInputs are PUBLISHED, CLASSICAL inputs,
stated in the paper's own form with the paper's equation labels. Everything the paper itself derives
(lem:poisson, prop:block, prop:tail, [eq:PiPfacts], [eq:Bdef], prop:trace, thm:traces, §6, taper facts
[eq:phinorms]–[eq:psiints], …) is a proof obligation and must NOT be added here. There are NO Lean
axiom declarations anywhere in this project: hypotheses are fields of the Prop-valued structure
PaperInputs, which every headline theorem takes as an explicit argument, so #print axioms stays at
{propext, Classical.choice, Quot.sound} and the trust boundary is exactly this file.

Every field below: docstring = paper label + verbatim paper statement + literature source + any
deviation in shape (∃-constant form unless the constant is load-bearing).
-/

open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## H-EF — Weil's explicit formula in the paper's spectral form  [prop:EF], [eq:EF], [eq:Wdef] -/


/- ## H-RvM — Riemann–von Mangoldt + local zero count  [eq:RvM], [prop:tail] first line -/


/- ## H-cheb — Chebyshev–Mertens  [lem:cheb], [eq:cheb1], [eq:cheb2] -/


/- ## H-MV — Montgomery–Vaughan weighted Hilbert inequality  [lem:MV] -/


/- ## H-Γ — Stirling-type facts for μ  [eq:mufacts], [eq:muints] -/


/- ## The bundle -/


end Zeta23
end
end

-- Zeta23.Chebyshev
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Chebyshev.lean — discharge of the Chebyshev-type hypothesis H-cheb.

Paper: "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line", Lemma [lem:cheb], displays [eq:cheb1]–[eq:cheb2]:

  "For x ≥ 2,
     Σ_{n≤x} Λ(n) ≪ x,   Σ_{n≤x} Λ(n)/√n ≤ 3√x  (x ≥ x₀),
     Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,   Σ_{n≤x} Λ(n)² ≪ x log x,    [eq:cheb1]
     Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),
     Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).       [eq:cheb2]"

H-cheb is classical [MV07 §2.2].  All sums here run over n ∈ Finset.Ioc 0 ⌊x⌋₊,
matching Mathlib's `Chebyshev.psi`.  The ≪-bounds are stated with explicit
existential constants; the paper's "≤ 3√x eventually" is provided in the robust
∃-constant form (the constant is not load-bearing downstream — [eq:Bdef] only
needs *some* B = l + C√X).

The two [eq:cheb2] asymptotics need Mertens' first theorem
Σ_{n≤x} Λ(n)/n = log x + O(1), which is not in Mathlib; it is supplied by
`mertensFirst` below, via Zeta23/FromPNTPlus/Mertens.lean.

Everything else comes from Mathlib (NumberTheory.Chebyshev ψ-bounds +
elementary induction/splitting arguments).
-/

namespace Zeta23
namespace Cheb

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

/- ## [eq:cheb1], first bound: Σ_{n≤x} Λ(n) ≪ x -/


/- ## [eq:cheb1], second bound: Σ_{n≤x} Λ(n)/√n ≪ √x -/


section Cheb1b

open MeasureTheory intervalIntegral





end Cheb1b





/- ## [eq:cheb1], third bound: Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x -/



/- ## [eq:cheb1], fourth bound: Σ_{n≤x} Λ(n)² ≪ x log x -/



/- ## [eq:cheb2]: the two Mertens-type asymptotics

Mertens' first theorem Σ_{n≤x} Λ(n)/n = log x + O(1) is supplied by
`Mertens.sum_mangoldt_div_eq_log` (see
Zeta23/FromPNTPlus/Mertens.lean), so both [eq:cheb2] bounds are unconditional. -/

section Cheb2

open MeasureTheory

/-- Mertens' first theorem (von Mangoldt form): |Σ_{n≤x} Λ(n)/n − log x| ≤ log 4 + 4
for x ≥ 1.  Paper [lem:cheb] cites it as "Mertens' formula"; classical [MV07 §2.2]. -/
theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ Real.log 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx
















/- ### The proper-prime-power defect

[lem:cheb] proof: "Σ_{n≤x} Λ(n)²/n = Σ_{n≤x} Λ(n) log n/n + O(1) (the two differ
only at proper prime powers)".  The defect Σ_{n≤x} Λ(n)(log n − Λ(n))/n is
supported on prime powers pᵏ with k ≥ 2, where its value is (k−1)log²p/pᵏ;
summing over all p, k bounds it by an absolute constant. -/















end Cheb2

end Cheb
end Zeta23
end

-- LeanClassics.MertensSecond
section
/-
Mertens' first and second theorems over primes:
  ∑_{p ≤ x} log p / p = log x + O(1),
  ∑_{p ≤ x} 1/p = log log x + B + O(1/log x) for a constant B.

Proof. zeta23 has the first theorem in von Mangoldt form, |∑_{n ≤ x} Λ(n)/n − log x| ≤ log 4 + 4
(`Zeta23.Cheb.mertensFirst`). Abel summation of e(n) = Λ(n) − 1_prime(n) log n against 1/t, whose partial sums
are ψ − θ = O(√t) (Mathlib's `Chebyshev.psi_sub_theta_le_mul_sqrt`), shows the prime powers p^k with
k ≥ 2 contribute O(1). Abel summation of c(p) = log p/p against 1/log t then gives
  ∑_{p ≤ x} 1/p = S(x)/log x + ∫₂ˣ S(t)/(t log²t) dt,  S(t) = ∑_{p ≤ t} log p/p = log t + R(t), |R| ≤ K,
and ∫₂ˣ dt/(t log t) = log log x − log log 2, while ∫ R(t)/(t log²t) converges on (2, ∞) with tail
≤ K/log x since ∫ₓ^∞ dt/(t log²t) = 1/log x.
-/

open Real Finset Filter Asymptotics MeasureTheory Set
open ArithmeticFunction hiding log

noncomputable section

namespace LeanClassics.MertensSecond

/-- `c(n) = log n / n` on primes, `0` otherwise. -/
def c (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

/-- `e(n) = Λ(n) − 1_prime(n) log n`. -/
def e (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log n else 0

/-- `S(t) = ∑_{p ≤ t} log p / p`. -/
def S (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

lemma e_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, e k = Chebyshev.psi t - Chebyshev.theta t := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rfl


/-- `0 ≤ ψ − θ ≤ C √t` with `C ≥ 0`. -/
lemma psi_sub_theta_bound : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    0 ≤ Chebyshev.psi t - Chebyshev.theta t ∧ Chebyshev.psi t - Chebyshev.theta t ≤ C * √t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun t ht => ⟨by linarith [Chebyshev.theta_le_psi t], ?_⟩⟩
  exact (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- Prime powers `p^k`, `k ≥ 2`, contribute `O(1)` to `∑ Λ(n)/n`. -/
lemma lambda_sub_S_bound : ∃ D, ∀ x : ℝ, 2 ≤ x →
    |(∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := psi_sub_theta_bound
  refine ⟨3 * C, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have habel := sum_mul_eq_sub_integral_mul₁ e (f := fun t : ℝ => t⁻¹)
    (by simp [e]) (by simp [e]) x
    (fun t ht => differentiableAt_inv (by linarith [ht.1]))
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      refine ContinuousAt.continuousWithinAt ?_
      have : deriv (fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := funext fun _ => deriv_inv
      rw [this]
      exact (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousAt).inv₀
        (pow_ne_zero 2 ht0)).neg)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ((k : ℝ)⁻¹) * e k
      = (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x := by
    rw [S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, c]
    split_ifs <;> ring
  rw [hlhs] at habel
  simp only [e_sum] at habel
  rw [habel]
  -- the boundary term
  have hb := hC x hx0.le
  have h1 : |x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x)| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) hb.1), inv_mul_le_iff₀ hx0]
    have hs : √x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith [hb.2, mul_le_mul_of_nonneg_left hs hC0]
  -- the integral term
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(3 : ℝ) / 2)) (Set.Ioc 2 x) := by
    have := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -(3 : ℝ) / 2) (a := 2) (b := x)
      (Or.inr (by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]))).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp this
  have h2 : ‖∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t
      * (Chebyshev.psi t - Chebyshev.theta t)‖ ≤ ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) := by
    refine norm_integral_le_of_norm_le hint ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    have hbt := hC t ht0.le
    rw [deriv_inv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_nonneg hbt.1]
    calc (t ^ 2)⁻¹ * (Chebyshev.psi t - Chebyshev.theta t) ≤ (t ^ 2)⁻¹ * (C * √t) :=
          mul_le_mul_of_nonneg_left hbt.2 (by positivity)
      _ = C * t ^ (-(3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show -(3 : ℝ) / 2 = 1 / 2 - 2 by norm_num,
            Real.rpow_sub ht0, Real.rpow_two]
          field_simp
  have h3 : ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) ≤ 2 * C := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]⟩)]
    have hx' : 0 ≤ x ^ (-(3 : ℝ) / 2 + 1) := Real.rpow_nonneg hx0.le _
    have h2' : (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have e : (x ^ (-(3 : ℝ) / 2 + 1) - 2 ^ (-(3 : ℝ) / 2 + 1)) / (-(3 : ℝ) / 2 + 1)
        = 2 * (2 ^ (-(3 : ℝ) / 2 + 1) - x ^ (-(3 : ℝ) / 2 + 1)) := by ring
    rw [e]
    nlinarith
  rw [Real.norm_eq_abs] at h2
  have := abs_sub (x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x))
    (∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t * (Chebyshev.psi t - Chebyshev.theta t))
  linarith

/-- **Mertens' first theorem over primes**: `∑_{p ≤ x} log p / p = log x + O(1)`. -/
theorem S_sub_log_bound : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K := by
  obtain ⟨D, hD⟩ := lambda_sub_S_bound
  refine ⟨Real.log 4 + 4 + |D|, by positivity, fun x hx => ?_⟩
  have h1 := Zeta23.Cheb.mertensFirst (x := x) (by linarith)
  have hIcc : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]; simp
  have h2 := hD x hx
  rw [hIcc] at h2
  have := abs_sub_le (S x) (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n)
    (Real.log x)
  rw [abs_sub_comm] at h2
  linarith [le_abs_self D]


/- ### Mertens' second theorem -/

lemma S_measurable : Measurable S := by
  have : S = (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, c k) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => -(Real.log t)⁻¹) (t⁻¹ / Real.log t ^ 2) t := by
  have hl := (Real.log_pos ht).ne'
  have := ((Real.hasDerivAt_log (by linarith)).inv hl).neg
  exact this.congr_deriv (by ring)

lemma tendsto_neg_inv_log : Tendsto (fun t => -(Real.log t)⁻¹) atTop (nhds 0) := by
  simpa using (tendsto_log_atTop.inv_tendsto_atTop).neg

lemma integrableOn_tail {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t => t⁻¹ / Real.log t ^ 2) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log

lemma integral_tail {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi x, t⁻¹ / Real.log t ^ 2 = (Real.log x)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log]
  ring

/-- `h(t) = R(t)/(t log²t)` with `R = S − log`. -/
def h (t : ℝ) : ℝ := t⁻¹ * (S t - Real.log t) / Real.log t ^ 2

lemma h_measurable : Measurable h :=
  (measurable_inv.mul (S_measurable.sub Real.measurable_log)).div (Real.measurable_log.pow_const 2)

lemma integrableOn_h {K : ℝ} (hK : ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn h (Ioi x) := by
  refine Integrable.mono' ((integrableOn_tail (by linarith)).const_mul K)
    h_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := by linarith [show x < t from ht]
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
    abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc', mul_comm K]
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hK t ht2) (by positivity)) (inv_nonneg.mpr (by linarith))

/-- Mertens' second theorem with an explicit error: `|∑_{p ≤ x} 1/p − log log x − B| ≤ K/log x`
for `x ≥ 2`. -/
theorem sum_inv_prime_explicit : ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x := by
  obtain ⟨K, hK0, hK⟩ := S_sub_log_bound
  set I := ∫ t in Ioi 2, h t with hI
  refine ⟨1 - Real.log (Real.log 2) + I, 2 * K, by positivity, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  -- Abel summation against 1/log t
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (Real.log t)⁻¹)
    (by simp [c]) (by simp [c]) x
    (fun z hz => by
      have hz1 : 1 < z := by linarith [hz.1]
      exact ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos hz1).ne').differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
        (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
      have : z ≠ 0 := by linarith
      have : Real.log z ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k
      = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]
    split_ifs with hk
    · have : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hk.pos)
        (by exact_mod_cast hk.ne_one)
      field_simp
    · simp
  rw [hlhs] at habel
  simp only [deriv_inv_log_apply,
    show ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S t from fun _ => rfl] at habel
  rw [habel]
  -- split the integral
  have hsplitfun : ∀ t ∈ Ioc (2 : ℝ) x, -t⁻¹ / Real.log t ^ 2 * S t = -(t⁻¹ / Real.log t + h t) := by
    intro t ht
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [h]; field_simp; ring
  have hA : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Ioc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
    have : t ≠ 0 := by linarith [ht.1]
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hH2 := integrableOn_h hK (le_refl 2)
  have hHx := integrableOn_h hK hx
  have hJ : ∫ t in Ioc 2 x, -t⁻¹ / Real.log t ^ 2 * S t
      = -((∫ t in Ioc 2 x, t⁻¹ / Real.log t) + ∫ t in Ioc 2 x, h t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hsplitfun, integral_neg,
      integral_add hA (hH2.mono_set Ioc_subset_Ioi_self)]
  have hLL : ∫ t in Ioc 2 x, t⁻¹ / Real.log t = Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t))
      (fun t ht => ?_) ?_
    · have ht1 : 1 < t := by
        rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
      have hl := (Real.log_pos ht1).ne'
      exact ((Real.hasDerivAt_log (by linarith)).log hl).congr_deriv (by field_simp)
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have : t ≠ 0 := by linarith [ht.1]
      have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hU : ∫ t in Ioi 2, h t = (∫ t in Ioc 2 x, h t) + ∫ t in Ioi x, h t := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hH2.mono_set Ioc_subset_Ioi_self) hHx]
  have hT : |∫ t in Ioi x, h t| ≤ K * (Real.log x)⁻¹ := by
    have hb : ‖∫ t in Ioi x, h t‖ ≤ ∫ t in Ioi x, K * (t⁻¹ / Real.log t ^ 2) := by
      refine norm_integral_le_of_norm_le ((integrableOn_tail hx1).const_mul K) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have hl : 0 < Real.log t := Real.log_pos (by linarith)
      rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
        abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc]
      calc t⁻¹ * (|S t - Real.log t| / Real.log t ^ 2) ≤ t⁻¹ * (K / Real.log t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK t ht2) (by positivity))
              (inv_nonneg.mpr (by linarith))
        _ = K * (t⁻¹ / Real.log t ^ 2) := by ring
    rw [integral_const_mul, integral_tail hx1, Real.norm_eq_abs] at hb
    exact hb
  have hR : |(Real.log x)⁻¹ * (S x - Real.log x)| ≤ K * (Real.log x)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x hx) (inv_nonneg.mpr hlx.le)
  have hSx : (Real.log x)⁻¹ * S x = 1 + (Real.log x)⁻¹ * (S x - Real.log x) := by
    field_simp; ring
  rw [hJ, hLL, hSx, div_eq_mul_inv]
  have key : 1 + (Real.log x)⁻¹ * (S x - Real.log x)
      - -((Real.log (Real.log x) - Real.log (Real.log 2)) + ∫ t in Ioc 2 x, h t)
      - Real.log (Real.log x) - (1 - Real.log (Real.log 2) + I)
      = (Real.log x)⁻¹ * (S x - Real.log x) - ∫ t in Ioi x, h t := by
    rw [hI, hU]; ring
  rw [key]
  have := abs_sub ((Real.log x)⁻¹ * (S x - Real.log x)) (∫ t in Ioi x, h t)
  linarith


end LeanClassics.MertensSecond
end
end

-- LeanClassics.MertensThird
section
/-
Mertens' third theorem: ∏_{p ≤ x} (1 − 1/p)⁻¹ ~ e^γ log x, and Mertens' constant
∑_{p ≤ x} 1/p − log log x → γ + ∑_p (log(1 − 1/p) + 1/p).

Proof. Mertens' second theorem (`MertensSecond.sum_inv_prime_explicit`) gives P(x) = ∑_{p ≤ x} 1/p =
log log x + B + r(x), |r(x)| ≤ K/log x. For σ = 1 + ε > 1, Abel summation gives
∑_p p^{−σ} = ε ∫₂^∞ t^{−σ} P(t) dt. Substituting t = e^u and u = v/ε,
  ε ∫₂^∞ t^{−σ}(P(t) − B) dt = ∫_{ε log 2}^∞ e^{−v}(log v − log ε + r(e^{v/ε})) dv
    = −γ − log ε + o(1),
using ∫₀^∞ e^{−v} log v dv = Γ′(1) = −γ (Mathlib's `eulerMascheroniConstant_eq_neg_deriv` and
`hasDerivAt_GammaIntegral`) and dominated convergence for the r-term. So ∑_p p^{−σ} = B − γ − log ε + o(1).
The Euler product gives log ζ(σ) = ∑_p p^{−σ} + ∑_p δ(p^{−σ}), δ(y) = −log(1 − y) − y, and
log ζ(σ) + log ε → 0 because (s − 1)ζ(s) → 1. With ∑_p δ(p^{−σ}) → E = ∑_p δ(1/p), B + E = γ.
Then ∑_{p ≤ x} −log(1 − 1/p) = P(x) + ∑_{p ≤ x} δ(1/p) → log log x + γ, and exponentiate.
-/

open Real Finset Filter Asymptotics MeasureTheory Set Topology

noncomputable section

namespace LeanClassics.MertensThird

/- ### `∫₀^∞ e^{−v} log v dv = −γ` -/

lemma integral_exp_neg_mul_log :
    ∫ v in Ioi (0 : ℝ), Real.exp (-v) * Real.log v = -Real.eulerMascheroniConstant := by
  have hD := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
  have hev : Complex.GammaIntegral =ᶠ[𝓝 (1 : ℂ)] Complex.Gamma := by
    have : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with s hs
    exact (Complex.Gamma_eq_integral hs).symm
  have hG := (hD.congr_of_eventuallyEq hev.symm)
  have hR : HasDerivAt Real.Gamma
      ((∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))).re) 1 := by
    exact hG.real_of_complex
  have hint : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t)))
      = ((∫ t : ℝ in Ioi 0, Real.exp (-t) * Real.log t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [sub_self, Complex.cpow_zero, one_mul]
    push_cast; ring
  rw [hint, Complex.ofReal_re] at hR
  rw [Real.eulerMascheroniConstant_eq_neg_deriv, hR.deriv, neg_neg]

/-- `f(v) = e^{−v} log v`. -/
def fγ (v : ℝ) : ℝ := Real.exp (-v) * Real.log v

lemma abs_log_le {v : ℝ} (hv : 0 < v) : |Real.log v| ≤ 2 * v ^ (-(1 : ℝ) / 2) + v := by
  have hw : 0 ≤ v ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hv.le _
  rcases le_or_gt 1 v with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [Real.log_le_sub_one_of_pos hv]
  · rw [abs_of_neg (Real.log_neg hv h1)]
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv (-(1 : ℝ) / 2))
    rw [Real.log_rpow hv] at h
    linarith

lemma integrableOn_fγ : IntegrableOn fγ (Ioi 0) := by
  have h1 := (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul 2
  have h2 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine Integrable.mono' (h1.add h2)
    (((Real.measurable_exp.comp measurable_neg).mul Real.measurable_log).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  have hv0 : 0 < v := hv
  have e1 : v ^ ((1 : ℝ) / 2 - 1) = v ^ (-(1 : ℝ) / 2) := by norm_num
  have e2 : v ^ ((2 : ℝ) - 1) = v := by norm_num
  simp only [Pi.add_apply, e1, e2]
  rw [fγ, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left (abs_log_le hv0) (Real.exp_pos (-v)).le
  linarith

lemma tendsto_integral_Ioi_fγ :
    Tendsto (fun c => ∫ v in Ioi c, fγ v) (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  rw [← integral_exp_neg_mul_log]
  have hI : Integrable fγ (volume.restrict (Ioi 0)) := integrableOn_fγ
  have key : (fun c => ∫ v in Ioi 0, (Ioi c).indicator fγ v) =ᶠ[𝓝[>] (0 : ℝ)]
      fun c => ∫ v in Ioi c, fγ v := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt (show (0 : ℝ) < c from hc)))]
  refine Tendsto.congr' key ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖fγ v‖)
    (Eventually.of_forall fun c => (hI.indicator measurableSet_Ioi).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall fun v => norm_indicator_le_norm_self _ _)
    hI.norm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < v from hv)] with c hc
  exact (Set.indicator_of_mem (show v ∈ Set.Ioi c from hc.2) fγ).symm

/- ### The Abelian limit -/

/-- `P(t) = ∑_{p ≤ t} 1/p`. -/
def P (t : ℝ) : ℝ := ∑ p ∈ Finset.Icc 0 ⌊t⌋₊ with p.Prime, (1 / p : ℝ)

lemma P_measurable : Measurable P := by
  have : P = (fun n : ℕ => ∑ p ∈ Finset.Icc 0 n with p.Prime, (1 / p : ℝ)) ∘ (fun t : ℝ => ⌊t⌋₊) :=
    rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma P_nonneg (t : ℝ) : 0 ≤ P t := Finset.sum_nonneg fun _ _ => by positivity

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

/-- `r(u) = P(e^u) − B − log u`. -/
def r (B : ℝ) (u : ℝ) : ℝ := P (Real.exp u) - B - Real.log u

lemma r_measurable (B : ℝ) : Measurable (r B) :=
  ((P_measurable.comp Real.measurable_exp).sub measurable_const).sub Real.measurable_log

include hBK in
lemma abs_r_le {u : ℝ} (hu : Real.log 2 ≤ u) : |r B u| ≤ K / u := by
  have h2 : 2 ≤ Real.exp u := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hu
  have := hBK (Real.exp u) h2
  rw [Real.log_exp] at this
  rw [r, show P (Real.exp u) - B - Real.log u = P (Real.exp u) - Real.log u - B by ring]
  exact this

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

include hK0 hBK in
/-- The substituted form: for `ε > 0`,
`ε ∫₂^∞ t^{−(1+ε)}(P(t) − B) dt + log ε = ∫_{c}^∞ e^{−v} log v dv + log ε (1 − e^{−c}) + R_ε`
with `c = ε log 2` and `R_ε = ∫_{c}^∞ e^{−v} r(v/ε) dv`. -/
lemma eps_identity {ε : ℝ} (hε : 0 < ε) :
    ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε
      = (∫ v in Ioi (ε * Real.log 2), fγ v)
        + Real.log ε * (1 - Real.exp (-(ε * Real.log 2)))
        + ∫ v in Ioi (ε * Real.log 2), Real.exp (-v) * r B (v / ε) := by
  set a := Real.log 2 with ha
  have ha0 : 0 < a := log_two_pos'
  set Q : ℝ → ℝ := fun u => P (Real.exp u) - B with hQ
  -- t = e^u
  have h1 : ∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)
      = ∫ u in Ioi a, Real.exp (-(ε * u)) * Q u := by
    rw [← integral_comp_log_Ioi (fun u => Real.exp (-(ε * u)) * Q u) (by norm_num : (0 : ℝ) < 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans (by norm_num) ht
    simp only [hQ, smul_eq_mul, Real.exp_log ht0]
    rw [show -(1 + ε) = -1 + -ε by ring, Real.rpow_add ht0, Real.rpow_neg_one,
      Real.rpow_def_of_pos ht0]
    ring_nf
  -- u = v/ε
  have h2 : ∫ u in Ioi a, Real.exp (-(ε * u)) * Q u
      = ε⁻¹ * ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε) := by
    rw [← smul_eq_mul, ← integral_comp_mul_left_Ioi (fun v => Real.exp (-v) * Q (v / ε)) a hε]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [mul_div_cancel_left₀ _ hε.ne']
  -- split
  have hint1 : IntegrableOn fγ (Ioi (ε * a)) :=
    integrableOn_fγ.mono_set (Set.Ioi_subset_Ioi (by positivity))
  have hint2 : IntegrableOn (fun v => Real.log ε * Real.exp (-v)) (Ioi (ε * a)) :=
    (integrableOn_exp_neg_Ioi _).const_mul _
  have hint3 : IntegrableOn (fun v => Real.exp (-v) * r B (v / ε)) (Ioi (ε * a)) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi (ε * a)).const_mul (K / a))
      ((Real.measurable_exp.comp measurable_neg).mul
        ((r_measurable B).comp (measurable_id.div_const ε))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    have hv' : a < v / ε := by rw [lt_div_iff₀ hε]; linarith [show ε * a < v from hv]
    have hr := abs_r_le hBK hv'.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right (hr.trans ?_) (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left hK0 ha0 hv'.le
  have h3 : ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε)
      = (∫ v in Ioi (ε * a), fγ v) - (∫ v in Ioi (ε * a), Real.log ε * Real.exp (-v))
        + ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε) := by
    have e : ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε)
        = ∫ v in Ioi (ε * a), ((fγ v - Real.log ε * Real.exp (-v))
          + Real.exp (-v) * r B (v / ε)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 < v := lt_trans (by positivity) hv
      simp only [hQ, r, fγ, Real.log_div hv0.ne' hε.ne']
      ring
    rw [e, integral_add (f := fun v => fγ v - Real.log ε * Real.exp (-v)) (hint1.sub hint2) hint3,
      integral_sub hint1 hint2]
  rw [h1, h2, h3, integral_const_mul, integral_exp_neg_Ioi, ← mul_assoc, mul_inv_cancel₀ hε.ne',
    one_mul]
  ring

include hK0 hBK in
theorem tendsto_eps_integral :
    Tendsto (fun ε => ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  set a := Real.log 2 with ha
  have ha0 : 0 < a := log_two_pos'
  have hid : (fun ε => (∫ v in Ioi (ε * a), fγ v) + Real.log ε * (1 - Real.exp (-(ε * a)))
      + ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (eps_identity hK0 hBK hε).symm
  refine Tendsto.congr' hid ?_
  rw [show -Real.eulerMascheroniConstant = -Real.eulerMascheroniConstant + 0 + 0 by ring]
  have hc : Tendsto (fun ε : ℝ => ε * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ε : ℝ => ε * a) (𝓝 0) (𝓝 (0 * a)) := tendsto_id.mul_const a
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε ha0
  refine ((tendsto_integral_Ioi_fγ.comp hc).add ?_).add ?_
  · -- log ε (1 − e^{−εa}) → 0
    have hml : Tendsto (fun ε : ℝ => a * |ε * Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
        Real.continuous_mul_log.tendsto 0
      rw [zero_mul] at h0
      simpa using (h0.abs.const_mul a).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hml
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hx : 0 ≤ ε * a := by positivity
    have e1 : 1 - Real.exp (-(ε * a)) ≤ ε * a := by linarith [Real.add_one_le_exp (-(ε * a))]
    have e2 : 0 ≤ 1 - Real.exp (-(ε * a)) := by
      have : Real.exp (-(ε * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg e2, abs_mul, abs_of_pos hε0]
    calc |Real.log ε| * (1 - Real.exp (-(ε * a))) ≤ |Real.log ε| * (ε * a) :=
          mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
      _ = a * (ε * |Real.log ε|) := by ring
  · -- dominated convergence for the remainder
    have hI : Integrable (fun v => K / a * Real.exp (-v)) (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have key : (fun ε => ∫ v in Ioi 0, (Ioi (ε * a)).indicator
        (fun v => Real.exp (-v) * r B (v / ε)) v) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by positivity))]
    refine Tendsto.congr' key ?_
    have hD := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun _ : ℝ => (0 : ℝ))
      (F := fun ε v => (Ioi (ε * a)).indicator (fun v => Real.exp (-v) * r B (v / ε)) v)
      (fun v => K / a * Real.exp (-v))
      (Eventually.of_forall fun ε => (Measurable.indicator
        ((Real.measurable_exp.comp measurable_neg).mul
          ((r_measurable B).comp (measurable_id.div_const ε))) measurableSet_Ioi).aestronglyMeasurable)
      ?_ hI ?_
    · rwa [integral_zero] at hD
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      refine Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ Ioi (ε * a)
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          mul_comm]
        have hv' : a < v / ε := by rw [lt_div_iff₀ hε0]; linarith [show ε * a < v from hv]
        refine mul_le_mul_of_nonneg_right ((abs_r_le hBK hv'.le).trans ?_) (Real.exp_pos _).le
        exact div_le_div_of_nonneg_left hK0 ha0 hv'.le
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
      have hv0 : 0 < v := hv
      have hlim : Tendsto (fun ε : ℝ => K * Real.exp (-v) / v * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => K * Real.exp (-v) / v * ε) (𝓝 0)
            (𝓝 (K * Real.exp (-v) / v * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      by_cases hvm : v ∈ Ioi (ε * a)
      · rw [Set.indicator_of_mem hvm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hv' : a < v / ε := by rw [lt_div_iff₀ hε0]; linarith [show ε * a < v from hvm]
        have hr := abs_r_le hBK hv'.le
        calc Real.exp (-v) * |r B (v / ε)| ≤ Real.exp (-v) * (K / (v / ε)) :=
              mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
          _ = K * Real.exp (-v) / v * ε := by field_simp
      · rw [Set.indicator_of_notMem hvm, norm_zero]; positivity

end

/- ### Abel summation to infinity -/

/-- `a_σ(n) = n^{−σ}` on primes. -/
def aσ (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then (n : ℝ) ^ (-σ) else 0

lemma summable_aσ {σ : ℝ} (hσ : 1 < σ) : Summable (aσ σ) := by
  refine (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).of_nonneg_of_le
    (fun n => by unfold aσ; split_ifs <;> positivity) (fun n => ?_)
  unfold aσ; split_ifs <;> [exact le_rfl; positivity]

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

include hK0 hBK in
lemma P_le_log {t : ℝ} (ht : 2 ≤ t) : P t ≤ Real.log t + (|B| + K / Real.log 2) := by
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have h1 := (abs_le.mp (hBK t ht)).2
  have h2 := Real.log_le_sub_one_of_pos hlt
  have h3 : K / Real.log t ≤ K / Real.log 2 :=
    div_le_div_of_nonneg_left hK0 log_two_pos' (Real.log_le_log (by norm_num) ht)
  linarith [le_abs_self B]

include hK0 hBK in
lemma integrableOn_rpow_mul_P {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => t ^ (-(1 + ε)) * P t) (Ioi 2) := by
  set C0 := |B| + K / Real.log 2
  have hC0 : 0 ≤ C0 := by have := log_two_pos'; positivity
  have hi1 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε / 2) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul (2 / ε)
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul C0
  refine Integrable.mono' (hi1.add hi2)
    (((measurable_id.pow_const _).mul P_measurable).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := le_of_lt ht
  have ht0 : 0 < t := by linarith
  have hP := P_le_log hK0 hBK ht2
  have hlog := Real.log_le_rpow_div ht0.le (by positivity : 0 < ε / 2)
  have hw : 0 < t ^ (-(1 + ε)) := Real.rpow_pos_of_pos ht0 _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw, abs_of_nonneg (P_nonneg t)]
  have e : t ^ (-(1 + ε)) * (t ^ (ε / 2) / (ε / 2)) = 2 / ε * t ^ (-(1 + ε / 2)) := by
    rw [mul_div_assoc', ← Real.rpow_add ht0]
    field_simp
    ring_nf
  calc t ^ (-(1 + ε)) * P t ≤ t ^ (-(1 + ε)) * (t ^ (ε / 2) / (ε / 2) + C0) :=
        mul_le_mul_of_nonneg_left (by linarith) hw.le
    _ = 2 / ε * t ^ (-(1 + ε / 2)) + C0 * t ^ (-(1 + ε)) := by rw [mul_add, e]; ring

include hK0 hBK in
/-- `∑_p p^{−(1+ε)} = ε ∫₂^∞ t^{−(1+ε)} P(t) dt`. -/
lemma tsum_aσ_eq {ε : ℝ} (hε : 0 < ε) :
    ∑' n, aσ (1 + ε) n = ε * ∫ t in Ioi 2, t ^ (-(1 + ε)) * P t := by
  set c₁ : ℕ → ℝ := fun n => if n.Prime then 1 / n else 0 with hc₁
  have hPsum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c₁ k = P t := fun t => by
    rw [P, Finset.sum_filter]
  have hderiv : deriv (fun t : ℝ => t ^ (-ε)) = fun t => -ε * t ^ (-ε - 1) := Real.deriv_rpow_const' _
  have habel : ∀ N : ℕ, 2 ≤ N → ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k
      = (N : ℝ) ^ (-ε) * P N + ε * ∫ t in (2 : ℝ)..N, t ^ (-(1 + ε)) * P t := by
    intro N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h := sum_mul_eq_sub_integral_mul₁ c₁ (f := fun t : ℝ => t ^ (-ε))
      (by simp [hc₁]) (by simp [hc₁, Nat.not_prime_one]) (N : ℝ)
      (fun t ht => Real.differentiableAt_rpow_const_of_ne _ (by linarith [ht.1]))
      (by
        rw [hderiv]
        refine ContinuousOn.integrableOn_Icc fun t ht => ?_
        exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
          (Or.inl (by linarith [ht.1])))).continuousWithinAt)
    simp only [hPsum, hderiv] at h
    rw [Nat.floor_natCast] at h
    have hl : ∑ k ∈ Finset.Icc 0 N, (k : ℝ) ^ (-ε) * c₁ k = ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hc₁, aσ]
      split_ifs with hk
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
        rw [show -(1 + ε) = -ε + -1 by ring, Real.rpow_add hk0, Real.rpow_neg_one, one_div]
      · simp
    rw [hl] at h
    rw [h, intervalIntegral.integral_of_le hN', ← integral_const_mul, sub_eq_add_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    rw [show -ε - 1 = -(1 + ε) by ring]
    ring
  -- limits along N → ∞
  have hsum := (summable_aσ (by linarith : 1 < 1 + ε)).hasSum.tendsto_sum_nat
  have hL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k) atTop
      (𝓝 (∑' n, aσ (1 + ε) n)) := by
    have := hsum.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp [Function.comp, Nat.range_succ_eq_Icc_zero]
  have hint := integrableOn_rpow_mul_P hK0 hBK hε
  have hI := intervalIntegral_tendsto_integral_Ioi 2 hint tendsto_natCast_atTop_atTop
  have hB0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε) * P N) atTop (𝓝 0) := by
    set C0 := |B| + K / Real.log 2
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    have h2 := tendsto_rpow_neg_atTop hε
    have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ ε + C0 * x ^ (-ε)) atTop (𝓝 0) := by
      simpa using h1.add (h2.const_mul C0)
    refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity) (P_nonneg _))
      ?_ (h3.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hP := P_le_log hK0 hBK hN'
    simp only [Function.comp]
    rw [Real.rpow_neg hN0.le, div_eq_mul_inv, mul_comm (Real.log N)]
    have : 0 ≤ ((N : ℝ) ^ ε)⁻¹ := by positivity
    nlinarith
  have hR : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε) * P N + ε * ∫ t in (2 : ℝ)..N, t ^ (-(1 + ε)) * P t)
      atTop (𝓝 (0 + ε * ∫ t in Ioi 2, t ^ (-(1 + ε)) * P t)) := hB0.add (hI.const_mul ε)
  rw [zero_add] at hR
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (habel N hN).symm

end


/-- `−log(1 − p^{−σ})` on primes. -/
def lt (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n : ℝ) ^ (-σ)) else 0

/-- `δ(p^{−σ}) = −log(1 − p^{−σ}) − p^{−σ}` on primes. -/
def dd (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n : ℝ) ^ (-σ)) - (n : ℝ) ^ (-σ) else 0

lemma rpow_neg_le_inv {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 ≤ σ) :
    0 ≤ (n : ℝ) ^ (-σ) ∧ (n : ℝ) ^ (-σ) ≤ 1 / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨by positivity, ?_⟩
  calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    _ = 1 / n := by rw [Real.rpow_neg_one, one_div]

lemma abs_delta_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    |-Real.log (1 - y) - y| ≤ 2 * y ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_nonneg h0]; linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  rw [abs_of_nonneg h0] at h
  rw [show -Real.log (1 - y) - y = -(y + Real.log (1 - y)) by ring, abs_neg]
  refine h.trans ?_
  rw [show y ^ (1 + 1) = y ^ 2 by ring, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 - 2 * y)]

lemma abs_dd_le {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) : ‖dd σ n‖ ≤ 2 / (n : ℝ) ^ 2 := by
  unfold dd
  split_ifs with hp
  · obtain ⟨h0, h1⟩ := rpow_neg_le_inv hp.two_le hσ
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    rw [Real.norm_eq_abs]
    refine (abs_delta_le h0 (h1.trans h12)).trans ?_
    have : ((n : ℝ) ^ (-σ)) ^ 2 ≤ (1 / n) ^ 2 := pow_le_pow_left₀ h0 h1 2
    rw [div_pow, one_pow] at this
    calc 2 * ((n : ℝ) ^ (-σ)) ^ 2 ≤ 2 * (1 / (n : ℝ) ^ 2) := by linarith
      _ = 2 / (n : ℝ) ^ 2 := by ring
  · simp only [norm_zero]; positivity

lemma summable_bound : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
  have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2
  simpa [div_eq_mul_inv] using this

lemma summable_dd {σ : ℝ} (hσ : 1 ≤ σ) : Summable (dd σ) :=
  Summable.of_norm_bounded summable_bound (abs_dd_le hσ)

lemma lt_eq (σ : ℝ) : lt σ = fun n => aσ σ n + dd σ n := by
  funext n; unfold lt aσ dd; split_ifs <;> ring

/-- `ζ(σ) = exp(∑_p −log(1 − p^{−σ}))` for real `σ > 1`. -/
lemma zeta_eq_exp {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta σ = ((Real.exp (∑' n, lt σ n) : ℝ) : ℂ) := by
  rw [← riemannZeta_eulerProduct_exp_log (s := σ) (by simpa using hσ), Complex.ofReal_exp,
    Complex.ofReal_tsum]
  congr 1
  have := tsum_subtype {p : ℕ | p.Prime} (fun n : ℕ => -Complex.log (1 - (n : ℂ) ^ (-(σ : ℂ))))
  refine this.trans (tsum_congr fun n => ?_)
  by_cases hp : n.Prime
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    obtain ⟨h0, h1⟩ := rpow_neg_le_inv hp.two_le hσ.le
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp), lt, if_pos hp,
      Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hp), lt, if_neg hp,
      Complex.ofReal_zero]

lemma tendsto_one_add : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
  have : Tendsto (fun ε : ℝ => 1 + ε) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
  rw [add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `log ζ(1 + ε) + log ε → 0`. -/
lemma tendsto_L_add_log :
    Tendsto (fun ε => (∑' n, lt (1 + ε) n) + Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have hg : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 1).comp tendsto_one_add
      rw [Complex.ofReal_one] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  have h1 := (Complex.continuous_re.tendsto _).comp (riemannZeta_residue_one.comp hg)
  simp only [Complex.one_re] at h1
  have h2 := h1.log one_ne_zero
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp]
  rw [zeta_eq_exp (by linarith), show (((1 + ε : ℝ) : ℂ) - 1) = ((ε : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- `∑_p δ(p^{−(1+ε)}) → ∑_p δ(1/p)`. -/
lemma tendsto_tsum_dd :
    Tendsto (fun ε => ∑' n, dd (1 + ε) n) (𝓝[>] 0) (𝓝 (∑' n, dd 1 n)) := by
  refine tendsto_tsum_of_dominated_convergence summable_bound (fun k => ?_) ?_
  · unfold dd
    split_ifs with hp
    · have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      obtain ⟨_, h1⟩ := rpow_neg_le_inv hp.two_le le_rfl
      have hn2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.two_le
      have h12 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      have hc : ContinuousAt (fun σ : ℝ => (k : ℝ) ^ (-σ)) 1 :=
        continuousAt_const.rpow continuousAt_neg (Or.inl hk)
      have hc2 : ContinuousAt (fun σ : ℝ => -Real.log (1 - (k : ℝ) ^ (-σ)) - (k : ℝ) ^ (-σ)) 1 :=
        ((continuousAt_const.sub hc).log (by
          intro h; change (1 : ℝ) - (k : ℝ) ^ (-(1 : ℝ)) = 0 at h; linarith)).neg.sub hc
      exact hc2.tendsto.comp tendsto_one_add
    · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact abs_dd_le (by linarith)


/- ### The constant -/

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

include hK0 hBK in
/-- `∑_p p^{−(1+ε)} + log ε → B − γ`. -/
lemma tendsto_tsum_aσ_add_log :
    Tendsto (fun ε => (∑' n, aσ (1 + ε) n) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant + B)) := by
  have h2 : Tendsto (fun ε : ℝ => B * (2 : ℝ) ^ (-ε)) (𝓝[>] 0) (𝓝 B) := by
    have hc : Continuous (fun ε : ℝ => (2 : ℝ) ^ (-ε)) :=
      continuous_const.rpow continuous_neg (fun _ => Or.inl two_ne_zero)
    have := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul B
    simpa using this
  refine ((tendsto_eps_integral hK0 hBK).add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [tsum_aσ_eq hK0 hBK hε]
  have hi1 := integrableOn_rpow_mul_P hK0 hBK hε
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul B
  have hsplit : ∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)
      = (∫ t in Ioi 2, t ^ (-(1 + ε)) * P t) - ∫ t in Ioi 2, B * t ^ (-(1 + ε)) := by
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  rw [hsplit, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num),
    show -(1 + ε) + 1 = -ε by ring]
  field_simp
  ring

include hK0 hBK in
/-- Mertens' constant: `B = γ − ∑_p δ(1/p)`. -/
lemma B_eq : B = Real.eulerMascheroniConstant - ∑' n, dd 1 n := by
  have h := (tendsto_tsum_aσ_add_log hK0 hBK).add tendsto_tsum_dd
  have h' : Tendsto (fun ε => (∑' n, lt (1 + ε) n) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant + B + ∑' n, dd 1 n)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [lt_eq, (summable_aσ (by linarith)).tsum_add (summable_dd (by linarith))]
    ring
  have := tendsto_nhds_unique h' tendsto_L_add_log
  linarith

end

lemma dd_one (n : ℕ) : dd 1 n = if n.Prime then -Real.log (1 - 1 / n) - 1 / n else 0 := by
  unfold dd; rw [Real.rpow_neg_one, one_div]

/-- **Mertens' constant**: `∑_{p ≤ x} 1/p − log log x → γ + ∑_p (log(1 − 1/p) + 1/p)`. -/
theorem tendsto_sum_inv_prime_sub_log_log :
    Tendsto (fun x : ℝ => (∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x))
      atTop (𝓝 (Real.eulerMascheroniConstant
        + ∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0)) := by
  obtain ⟨B, K, hK0, hBK⟩ := MertensSecond.sum_inv_prime_explicit
  have hB := B_eq (B := B) hK0 hBK
  have hD : (∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0) = -∑' n, dd 1 n := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [dd_one]; split_ifs <;> ring
  rw [hD, ← sub_eq_add_neg, ← hB]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hK : Tendsto (fun x : ℝ => K / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact hBK x hx

/-- **Mertens' third theorem**: `∏_{p ≤ x} (1 − 1/p)⁻¹ / log x → e^γ`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos50.erdos_50_singular.lean#L1393-L1432 (via LTS Wiki)
theorem tendsto_prod_div_log :
    Tendsto (fun x : ℝ => (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹) / Real.log x)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  obtain ⟨B, K, hK0, hBK⟩ := MertensSecond.sum_inv_prime_explicit
  have hB := B_eq (B := B) hK0 hBK
  have hM := tendsto_sum_inv_prime_sub_log_log
  have hD : (∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0) = -∑' n, dd 1 n := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [dd_one]; split_ifs <;> ring
  rw [hD] at hM
  have hpart : Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n) atTop (𝓝 (∑' n, dd 1 n)) := by
    have h0 := (summable_dd le_rfl).hasSum.tendsto_sum_nat
    have h1 := h0.comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
    refine h1.congr fun x => ?_
    simp [Function.comp, Nat.range_succ_eq_Icc_zero]
  have hsum := hM.add hpart
  rw [show Real.eulerMascheroniConstant + -∑' n, dd 1 n + ∑' n, dd 1 n
    = Real.eulerMascheroniConstant by ring] at hsum
  refine ((Real.continuous_exp.tendsto _).comp hsum).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hfac : ∀ p ∈ Finset.filter (fun p => p.Prime) (Finset.Icc 0 ⌊x⌋₊), 0 < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have : 0 < 1 - 1 / (p : ℝ) := by linarith
    positivity
  have hprod := Finset.prod_pos hfac
  have hlog : Real.log (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹)
      = (∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) + ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n := by
    have hdd : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n
        = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (-Real.log (1 - 1 / (p : ℝ)) - 1 / p) := by
      simp only [dd_one]; rw [Finset.sum_filter]
    rw [Real.log_prod fun p hp => (hfac p hp).ne', hdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_inv]; ring
  simp only [Function.comp]
  rw [show ∀ a b c : ℝ, a - b + c = (a + c) - b from fun a b c => by ring, ← hlog, Real.exp_sub,
    Real.exp_log hprod, Real.exp_log hlx]

end LeanClassics.MertensThird
end
end

-- Gamma estimate from the proof by @senamakel, with local names changed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-338593.R1.H2.lean (via LTS Wiki)
section
open Real Filter Topology
namespace EulerEstimate
lemma log_lower {a : ℝ} (ha : 0 < a) :
    2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 ≤ log (1 + a⁻¹) := by
  have h := hasSum_log_one_add_inv ha
  have hle := sum_le_hasSum (Finset.range 2) (fun k _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hle
  norm_num at hle
  simpa [one_div, inv_pow] using hle
lemma difference_bound {a : ℝ} (ha : 0 < a) :
    1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2)
      ≤ log (1 + a⁻¹) := by
  refine le_trans ?_ (log_lower ha)
  rw [← sub_nonneg]
  have e : 2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 -
      (1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2))
      = (4 * a ^ 2 + 2 * a + 1) * (4 * a ^ 2 + 6 * a + 3) /
        (24 * a ^ 2 * (a + 1) ^ 2 * (2 * a + 1) ^ 3) := by
    field_simp
    ring
  rw [e]
  positivity
noncomputable def upperSequence (m : ℕ) : ℝ :=
  (harmonic (m + 1) : ℝ) - log ((m + 1 : ℕ) : ℝ) - (1 / 2) / ((m + 1 : ℕ) : ℝ)
    + (1 / 8) / ((m + 1 : ℕ) : ℝ) ^ 2
lemma upper_antitone : Antitone upperSequence := by
  refine antitone_nat_of_succ_le (fun m => ?_)
  have ha : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have key := difference_bound ha
  have hlog : log (((m + 1 + 1 : ℕ) : ℝ)) =
      log ((m + 1 : ℕ) : ℝ) + log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) := by
    rw [← log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
    push_cast
    ring
  simp only [upperSequence]
  rw [hlog, harmonic_succ (m + 1)]
  push_cast at key ⊢
  have : (1 : ℝ) / (2 * (m + 1)) + 1 / (2 * (m + 1 + 1)) + 1 / (8 * (m + 1 + 1) ^ 2)
      - 1 / (8 * (m + 1) ^ 2) =
      ((m : ℝ) + 1 + 1)⁻¹ + 1 / 2 / (m + 1) - 1 / 2 / (m + 1 + 1)
        + 1 / 8 / (m + 1 + 1) ^ 2 - 1 / 8 / (m + 1) ^ 2 := by
    field_simp; ring
  linarith
lemma upper_limit : Tendsto upperSequence atTop (𝓝 eulerMascheroniConstant) := by
  have h1 : Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n - (1 / 2) / n + (1 / 8) / (n : ℝ) ^ 2)
      atTop (𝓝 (eulerMascheroniConstant - 0 + 0)) := by
    refine (tendsto_harmonic_sub_log.sub (tendsto_const_div_atTop_nhds_zero_nat _)).add ?_
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 8 : ℝ)).comp
      (tendsto_pow_atTop (α := ℕ) (n := 2) (by norm_num))
    refine this.congr (fun n => ?_)
    simp
  rw [sub_zero, add_zero] at h1
  exact (tendsto_add_atTop_iff_nat 1).mpr h1
lemma gamma_upper (m : ℕ) : eulerMascheroniConstant ≤ upperSequence m :=
  upper_antitone.le_of_tendsto upper_limit m
lemma gamma_bound : eulerMascheroniConstant < 0.5774 := by
  refine lt_of_le_of_lt (gamma_upper 15) ?_
  have hH : (harmonic 16 : ℝ) = 2436559 / 720720 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hl : log ((16 : ℕ) : ℝ) = 4 * log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  simp only [upperSequence]
  norm_num only [Nat.reduceAdd] at hH hl ⊢
  rw [hH, hl]
  linarith [log_two_gt_d9]

lemma exp_gamma : exp eulerMascheroniConstant < 1783/1000 := by
  refine (exp_lt_exp.mpr gamma_bound).trans_le ?_
  have h := exp_bound' (x := 0.5774) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

end EulerEstimate
end

namespace CrossSieve

/-- Integer numerators for the short range. True denotes the lower weight. -/
def numerator (lo : Bool) (i : ℕ) : ℕ :=
  (if lo then [
    1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000,
    1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000,
    1000000000, 1018939729, 829198254, 677323125, 554545073, 454500607, 372469260, 304883593,
    249004124, 202697730, 164283027, 132420273, 106031578, 84242149, 66336424, 51724896,
    39918735, 30510174, 23157201, 17592444, 13372086, 10167744, 7734231, 5887109,
    4486793, 3427129, 2627085, 2024638, 1572237, 1233403, 980165, 791114,
    649915, 544165, 464509, 403961, 357372, 321026, 292230, 269029] else [
    0, 0, 0, 0, 0, 0, 0, 0,
    2814818997, 2390611158, 2051244917, 1773581657, 1542195632, 1346407481, 1178589087, 1033146499,
    905884254, 793594056, 693780563, 604473770, 524097671, 451376453, 385266269, 324904810,
    269573485, 218668678, 170949365, 133810559, 104763290, 81964867, 64030831, 49907945,
    38786342, 30037514, 23169773, 17795770, 13608499, 10363343, 7864514, 5954696,
    4507083, 3419192, 2608038, 2006330, 1558988, 1225726, 976927, 790730,
    650954, 545598, 465754, 404806, 357847, 321240, 292297, 269036]).getD i 0

def errQ (lo : Bool) (i : ℕ) : ℚ :=
  if i < 56 then (numerator lo i : ℚ) / 1000000000
  else (1/4000) * (7/8 : ℚ)^(i - 56)

def rhoQ (i : ℕ) : ℚ :=
  (10001/10000) * (((min i 56 : ℕ) : ℚ) + 1) / (min i 56 : ℕ)

noncomputable def loss (lo : Bool) (i : ℕ) : ℝ := errQ lo i
noncomputable def rho (i : ℕ) : ℝ := rhoQ i

lemma loss_nonneg (lo : Bool) (i : ℕ) : 0 ≤ loss lo i := by
  unfold loss errQ
  split <;> positivity

lemma rho_formula (i : ℕ) : rho i =
    (10001/10000) * (((min i 56 : ℕ) : ℝ) + 1) / (min i 56 : ℕ) := by
  unfold rho rhoQ
  push_cast
  rfl

lemma tail_eq (lo : Bool) {i : ℕ} (hi : 56 ≤ i) :
    loss lo (i+1) = loss lo i * (7/8) := by
  unfold loss errQ
  rw [if_neg (show ¬ i+1 < 56 by omega), if_neg (show ¬ i < 56 by omega),
    show i + 1 - 56 = (i - 56) + 1 by omega, pow_succ]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem short_check : ∀ i : Fin 65, ∀ lo : Bool, 8 ≤ i.val →
    (lo = true → 16 < i.val) →
    rhoQ i.val * errQ lo (i.val + 1) +
      (rhoQ i.val - 1) * errQ (!lo) (i.val-8) ≤ errQ lo i.val := by
  decide +kernel

lemma step_bound (lo : Bool) (i : ℕ) (hi : 8 ≤ i) (hl : lo = true → 16 < i) :
    rho i * loss lo (i+1) + (rho i - 1) * loss (!lo) (i-8) ≤ loss lo i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i < 65
    · have h := short_check ⟨i, hsmall⟩ lo hi hl
      unfold rho loss
      exact_mod_cast h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hj : 64 ≤ j := by omega
    have h := ih j (by omega) (by omega) (by omega)
    have he : rho (j+1) = rho j := by
      simp only [rho_formula, min_eq_right (show 56 ≤ j+1 by omega),
        min_eq_right (show 56 ≤ j by omega)]
    rw [he, tail_eq lo (i:=j+1) (by omega), show j+1-8 = j-8+1 by omega,
      tail_eq (!lo) (i:=j-8) (by omega), tail_eq lo (i:=j) (by omega)]
    rw [tail_eq lo (i:=j) (by omega)] at h
    linarith only [h]

lemma initial_loss {i : ℕ} (hi : i ≤ 16) : loss true i = 1 := by
  unfold loss
  have h : ∀ j : Fin 17, errQ true j.val = 1 := by decide +kernel
  exact_mod_cast (show errQ true i = 1 from h ⟨i, by omega⟩)

lemma final_loss : loss true 38 ≤ 8/1000 := by
  unfold loss
  have h : ((errQ true 38 : ℚ) : ℝ) ≤ ((8/1000 : ℚ) : ℝ) := by
    exact_mod_cast (show errQ true 38 ≤ 8/1000 by decide +kernel)
  push_cast at h
  exact h

end CrossSieve

open Finset Real
namespace CrossSieve
noncomputable section

-- Signed evaluations and the prime model use the conventions of the Brun sieve in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-511808.R1.H1.lean (via LTS Wiki)
def signedProd (g : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  (-1) ^ t.card * ∏ p ∈ t, g p

def evaluate (s : Finset ℕ) (u : Finset ℕ → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, u t * signedProd g t

def density (s : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∏ p ∈ s, (1 - g p)

def frequency (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

lemma frequency_mem {p : ℕ} (hp : 2 < p) : frequency p ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hh : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨div_nonneg zero_le_one hh.le, (div_le_iff₀ hh).mpr (by linarith)⟩

def V (s : Finset ℕ) := density s frequency

lemma V_nonneg {s : Finset ℕ} (h : ∀ p ∈ s, 2 < p) : 0 ≤ V s :=
  prod_nonneg fun p hp => sub_nonneg.mpr (frequency_mem (h p hp)).2

def gap (lo : Bool) (x y : ℝ) := if lo then y-x else x-y

lemma gap_insert (lo : Bool) (x y u z : ℝ) :
    gap lo (x-z*u) ((1-z)*y) =
      gap lo x y + z * gap (!lo) u y := by
  cases lo <;> simp [gap] <;> ring

/-- Pointwise lower (lo=true) or upper (lo=false) bound, with additive
error E at the probabilistic model and logarithmic support B. -/
structure Weight (lo : Bool) (s : Finset ℕ) (B E : ℝ) where
  coeff : Finset ℕ → ℝ
  binary : ∀ t ⊆ s, coeff t = 0 ∨ coeff t = 1
  level : ∀ t ⊆ s, coeff t ≠ 0 → ∑ p ∈ t, log (p : ℝ) ≤ B
  bound : ∀ g : ℕ → ℝ, (∀ p ∈ s, g p ∈ Set.Icc (0 : ℝ) 1) →
    0 ≤ gap lo (evaluate s coeff g) (density s g)
  err : gap lo (evaluate s coeff frequency) (V s) ≤ E

def Weight.weaken {lo : Bool} {s : Finset ℕ} {B E B' E' : ℝ}
    (w : Weight lo s B E) (hB : B ≤ B') (he : E ≤ E') : Weight lo s B' E' where
  coeff := w.coeff
  binary := w.binary
  level t ht hn := (w.level t ht hn).trans hB
  bound := w.bound
  err := w.err.trans he

def exactWeight (lo : Bool) (s : Finset ℕ) (B : ℝ)
    (hb : ∑ p ∈ s, log (p : ℝ) ≤ B) : Weight lo s B 0 where
  coeff := fun _ => 1
  binary := by simp
  level t ht _ := (sum_le_sum_of_subset_of_nonneg ht
    fun p _ _ => log_natCast_nonneg p).trans hb
  bound g _ := by
    have h := Finset.prod_sub (fun _ => (1 : ℝ)) g s
    simp [gap, density, evaluate, signedProd, h]
  err := by
    have h := Finset.prod_sub (fun _ => (1 : ℝ)) frequency s
    simp [gap, V, density, evaluate, signedProd, h]

def zeroLower (s : Finset ℕ) (B : ℝ) : Weight true s B (V s) where
  coeff := fun _ => 0
  binary := by simp
  level := by simp
  bound g hg := by
    simp only [gap, if_true, evaluate, zero_mul, sum_const_zero, sub_zero]
    exact prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2
  err := by simp [gap, evaluate]

def joinAt (a : ℕ) (u v : Finset ℕ → ℝ) (t : Finset ℕ) :=
  if a ∈ t then v (t.erase a) else u t

lemma evaluate_joinAt {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (u v : Finset ℕ → ℝ)
    (g : ℕ → ℝ) :
    evaluate (insert a s) (joinAt a u v) g = evaluate s u g - g a * evaluate s v g := by
  unfold evaluate
  rw [sum_powerset_insert ha, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    simp only [joinAt, if_neg hat]
  · apply sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    simp only [joinAt, mem_insert_self, if_true, erase_insert hat, signedProd,
      card_insert_of_notMem hat, prod_insert hat, pow_succ]
    ring

def appendPrime {lo : Bool} {s : Finset ℕ} {a : ℕ} {B B' E E' : ℝ}
    (ha : a ∉ s) (ha2 : 2 < a) (hb : log a + B' ≤ B)
    (u : Weight lo s B E) (v : Weight (!lo) s B' E') :
    Weight lo (insert a s) B (E + frequency a * E') where
  coeff := joinAt a u.coeff v.coeff
  binary t ht := by
    unfold joinAt
    split
    · exact v.binary _ (subset_insert_iff.mp ht)
    · exact u.binary _ ((subset_insert_iff_of_notMem (by assumption)).mp ht)
  level t ht hn := by
    by_cases hat : a ∈ t
    · rw [joinAt, if_pos hat] at hn
      have hv := v.level _ (subset_insert_iff.mp ht) hn
      rw [← add_sum_erase t _ hat]
      exact (add_le_add le_rfl hv).trans hb
    · rw [joinAt, if_neg hat] at hn
      exact u.level _ ((subset_insert_iff_of_notMem hat).mp ht) hn
  bound g hg := by
    have hs : ∀ p ∈ s, g p ∈ Set.Icc (0:ℝ) 1 :=
      fun p hp => hg p (mem_insert_of_mem hp)
    have hd : density (insert a s) g = (1-g a) * density s g := prod_insert ha
    rw [evaluate_joinAt ha, hd, gap_insert]
    exact add_nonneg (u.bound g hs)
      (mul_nonneg (hg a (mem_insert_self ..)).1 (v.bound g hs))
  err := by
    have hd : V (insert a s) = (1-frequency a) * V s := prod_insert ha
    rw [evaluate_joinAt ha, hd, gap_insert]
    exact add_le_add u.err (mul_le_mul_of_nonneg_left v.err (frequency_mem ha2).1)

end
end CrossSieve

open Filter Finset Real Topology
namespace CrossSieve
noncomputable section

def localTerm (p : ℕ) : ℝ := 1 - 1 / ((p:ℝ)-1)^2
def product (n : ℕ) := ∏ p ∈ (Ioc 2 n).filter Nat.Prime, localTerm p

lemma localTerm_pos {p : ℕ} (hp : 2 < p) : 0 < localTerm p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have h1 : 1 < ((p:ℝ)-1)^2 := by nlinarith
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < ((p:ℝ)-1)^2)).mpr (by linarith))

lemma product_nonneg (n : ℕ) : 0 ≤ product n :=
  prod_nonneg fun _ hp => (localTerm_pos (mem_Ioc.mp (mem_filter.mp hp).1).1).le

lemma product_anti : Antitone product := by
  intro n m h
  apply prod_le_prod_of_subset_of_le_one
  · exact filter_subset_filter _ (Ioc_subset_Ioc_right h)
  · intro p hp
    exact (localTerm_pos (mem_Ioc.mp (mem_filter.mp hp).1).1).le
  · intro p _ _
    exact sub_le_self _ (by positivity)

lemma product_base : 654/1000 * ((100:ℕ) : ℝ) / (((100:ℕ) : ℝ) - 1) ≤ product 100 := by
  have h : (Ioc 2 100).filter Nat.Prime =
      {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97} := by
    decide +kernel
  rw [product, h]
  norm_num [localTerm]

/-- The estimate telescopes even if all integers above 100 are included. -/
lemma product_telescope (n : ℕ) (hn : 100 ≤ n) :
    654/1000 * (n : ℝ) / ((n : ℝ)-1) ≤ product n := by
  induction n, hn using Nat.le_induction with
  | base => exact product_base
  | succ n hn ih =>
    have hn0 : (100:ℝ) ≤ n := by exact_mod_cast hn
    have haux : (Ioc 2 (n+1)).filter Nat.Prime =
        if (n+1).Prime then insert (n+1) ((Ioc 2 n).filter Nat.Prime)
        else (Ioc 2 n).filter Nat.Prime := by
      have hI : Ioc 2 (n+1) = insert (n+1) (Ioc 2 n) := by
        ext p
        simp only [mem_insert, mem_Ioc]
        omega
      rw [hI, filter_insert]
    have hstep : product n * localTerm (n+1) ≤ product (n+1) := by
      unfold product
      rw [haux]
      split
      · rw [prod_insert (by simp), mul_comm]
      · exact mul_le_of_le_one_right (product_nonneg n) (sub_le_self _ (by positivity))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right ih
      (localTerm_pos (by omega : 2 < n+1)).le).trans hstep)
    have h1 : 0 < (n:ℝ)-1 := by linarith
    have h2 : 0 < (n:ℝ) := by linarith
    apply le_of_eq
    unfold localTerm
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

lemma product_lower (n : ℕ) (hn : 100 ≤ n) : 654/1000 ≤ product n := by
  have hn0 : (100:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (product_telescope n hn)
  rw [le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)]
  linarith

/-- Primes in (2, exp T]. -/
def logPrimes (T : ℝ) : Finset ℕ := (Ioc 2 ⌊exp T⌋₊).filter Nat.Prime

lemma logPrimes_mono : Monotone logPrimes := fun _ _ h =>
  filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono (exp_le_exp.mpr h)))

lemma mem_logPrimes {p : ℕ} {T : ℝ} :
    p ∈ logPrimes T ↔ p.Prime ∧ 2 < p ∧ log (p : ℝ) ≤ T := by
  simp only [logPrimes, mem_filter, mem_Ioc]
  constructor
  · intro ⟨⟨hp, hpl⟩, hpr⟩
    exact ⟨hpr, hp, (log_le_iff_le_exp (by positivity : 0 < (p : ℝ))).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp hpl)⟩
  · intro ⟨hpr, hp, hpl⟩
    exact ⟨⟨hp, (Nat.le_floor_iff (exp_pos _).le).mpr
      ((log_le_iff_le_exp (by positivity : 0 < (p : ℝ))).mp hpl)⟩, hpr⟩

def invM (x : ℝ) :=
  ∏ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹

lemma prod_identity {T : ℝ} (h : 2 ≤ exp T) :
    V (logPrimes T) * invM (exp T) = 2 * product ⌊exp T⌋₊ := by
  have hh : 2 ≤ ⌊exp T⌋₊ := (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using h)
  have he : (Icc 0 ⌊exp T⌋₊).filter Nat.Prime = insert 2 (logPrimes T) := by
    ext p
    simp only [logPrimes, mem_insert, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      have := hp.two_le
      rcases eq_or_lt_of_le this with h'|h'
      · exact Or.inl h'.symm
      exact Or.inr ⟨⟨h', hle⟩, hp⟩
    · rintro (rfl|⟨⟨_, hle⟩, hp⟩)
      · exact ⟨⟨by decide, hh⟩, Nat.prime_two⟩
      exact ⟨⟨Nat.zero_le _, hle⟩, hp⟩
  rw [invM, he, prod_insert (by simp [logPrimes]), mul_left_comm]
  have h2 : ((1:ℝ) - 1 / ((2 : ℕ):ℝ))⁻¹ = 2 := by norm_num
  rw [h2, V, density, ← prod_mul_distrib]
  apply congrArg (fun x : ℝ => 2*x)
  apply prod_congr rfl
  intro p hp
  have h2p : (2:ℝ) < p := by exact_mod_cast (mem_logPrimes.mp hp).2.1
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have hi : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_iff₀ h0).mpr (by linarith))
  unfold localTerm frequency
  field_simp
  ring

lemma scaled_limit :
    ∃ c : ℝ, 73/100 < c ∧ Tendsto (fun T : ℝ => T * V (logPrimes T)) atTop (𝓝 c) := by
  have hb : BddBelow (Set.range product) := ⟨0, by rintro _ ⟨n, rfl⟩; exact product_nonneg n⟩
  have hlim := tendsto_atTop_ciInf product_anti hb
  have hlow : 654/1000 ≤ ⨅ n, product n :=
    ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 100] with n hn using product_lower n hn)
  have hM : Tendsto (fun T : ℝ => invM (exp T) / T) atTop (𝓝 (exp eulerMascheroniConstant)) := by
    simpa only [Function.comp_def, log_exp, invM] using
      LeanClassics.MertensThird.tendsto_prod_div_log.comp tendsto_exp_atTop
  have hlim' := hlim.comp ((tendsto_nat_floor_atTop (α := ℝ)).comp tendsto_exp_atTop)
  refine ⟨2 * (⨅ n, product n) / exp eulerMascheroniConstant, ?_, ?_⟩
  · rw [lt_div_iff₀ (exp_pos _)]
    linarith only [hlow, EulerEstimate.exp_gamma]
  · refine ((hlim'.const_mul 2).div hM (exp_pos _).ne').congr' ?_
    filter_upwards [tendsto_exp_atTop.eventually_ge_atTop 2] with T hT
    simp only [Pi.div_apply, Function.comp_apply, ← prod_identity hT]
    have hpos : 0 < invM (exp T) := by
      apply prod_pos
      intro p hp
      have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      exact inv_pos.mpr (sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hp' |>.trans_eq
        (one_div_one : (1:ℝ)/1 = 1)))
    rw [div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ hpos.ne', mul_comm]

lemma product_scale :
    ∃ A : ℝ, 100 ≤ A ∧ ∀ T : ℝ, A ≤ T → 73/100 ≤ T * V (logPrimes T) ∧
      ∀ U : ℝ, A ≤ U → U * V (logPrimes U) ≤ 10001/10000 * (T * V (logPrimes T)) := by
  obtain ⟨c, hc, h⟩ := scaled_limit
  have h0 : ∀ᶠ T : ℝ in atTop, 73/100 < T * V (logPrimes T) ∧
      99999/100000*c < T * V (logPrimes T) ∧ T * V (logPrimes T) < 100001/100000*c :=
    (h.eventually (lt_mem_nhds hc)).and ((h.eventually (lt_mem_nhds (by linarith :
      99999/100000*c < c))).and (h.eventually (gt_mem_nhds (by linarith : c < 100001/100000*c))))
  obtain ⟨A,hA⟩ := eventually_atTop.mp h0
  refine ⟨max 100 A, le_max_left .., fun T hT => ?_⟩
  have ht := hA T ((le_max_right ..).trans hT)
  refine ⟨ht.1.le, fun U hU => ?_⟩
  have hu := hA U ((le_max_right ..).trans hU)
  linarith only [hu.2.2, ht.2.1, hc]

end
end CrossSieve

open Finset Real
namespace CrossSieve
noncomputable section

/-- Sweep a band of primes by one-step Buchstab substitutions. The error
from the opposite weights telescopes against the decrease of the density. -/
lemma sweep {s base : Finset ℕ} (hbase : base ⊆ s) (hs : ∀ p ∈ s, 2 < p)
    {B B' : ℝ} (hlev : ∀ p ∈ s, log (p:ℝ) + B' ≤ B)
    {E e : ℝ} {lo : Bool}
    (start : Nonempty (Weight lo base B E))
    (child : ∀ t ⊆ s, t.card < s.card → Nonempty (Weight (!lo) t B' (e * V t))) :
    Nonempty (Weight lo s B (E + e * (V base - V s))) := by
  suffices h : ∀ t ⊆ s, base ⊆ t →
      Nonempty (Weight lo t B (E + e * (V base - V t))) from h s Subset.rfl hbase
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro hts hbt
    by_cases h : t ⊆ base
    · rw [Subset.antisymm h hbt, sub_self, mul_zero, add_zero]
      exact start
    obtain ⟨a, hat, ha⟩ := not_subset.mp h
    have he := erase_ssubset hat
    have hes := (erase_subset a t).trans hts
    have hbe : base ⊆ t.erase a := by
      intro p hp
      exact mem_erase.mpr ⟨by rintro rfl; exact ha hp, hbt hp⟩
    obtain ⟨u⟩ := ih (t.erase a) he hes hbe
    obtain ⟨v⟩ := child (t.erase a) hes
      (lt_of_lt_of_le (card_lt_card he) (card_le_card hts))
    have z := appendPrime (notMem_erase a t) (hs a (hts hat)) (hlev a (hts hat)) u v
    have hv : V t = (1 - frequency a) * V (t.erase a) := by
      exact (mul_prod_erase t (fun p => 1 - frequency p) hat).symm
    rw [insert_erase hat] at z
    exact ⟨z.weaken le_rfl (by rw [hv]; exact le_of_eq (by ring))⟩

def widthIndex (i : ℕ) : ℝ := min i 56
def shorten (i : ℕ) (T : ℝ) := widthIndex i * T / (widthIndex i + 1)
def capacity (C T : ℝ) (i : ℕ) := (i:ℝ) / 8 * T + C

lemma index_bounds {i : ℕ} (hi : 8 ≤ i) :
    8 ≤ widthIndex i ∧ widthIndex i ≤ 56 ∧ widthIndex i ≤ i := by
  unfold widthIndex
  exact_mod_cast (show 8 ≤ min i 56 ∧ min i 56 ≤ 56 ∧ min i 56 ≤ i by omega)

lemma shorten_bounds {i : ℕ} (hi : 8 ≤ i) {T : ℝ} (hT : 100 ≤ T) :
    T/2 ≤ shorten i T ∧ shorten i T ≤ T - 1 := by
  obtain ⟨h1,h2,_⟩ := index_bounds hi
  have h : 0 < widthIndex i + 1 := by linarith
  unfold shorten
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> nlinarith

lemma start_level {i : ℕ} (hi : 8 ≤ i) {T C : ℝ} (hT : 0 ≤ T) :
    capacity C (shorten i T) (i+1) ≤ capacity C T i := by
  obtain ⟨h1,_,h3⟩ := index_bounds hi
  unfold capacity shorten
  push_cast
  have h : 0 < widthIndex i + 1 := by linarith
  rw [add_le_add_iff_right, ← mul_div_assoc, div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right h3 hT]

lemma child_level {i : ℕ} (hi : 8 ≤ i) {T C : ℝ} {p : ℕ} (hp : log (p:ℝ) ≤ T) :
    log (p:ℝ) + capacity C T (i-8) ≤ capacity C T i := by
  unfold capacity
  push_cast [Nat.cast_sub hi]
  linarith

lemma promote {i : ℕ} {lo : Bool} (hi : 8 ≤ i) (hl : lo = true → 16 < i)
    {s base : Finset ℕ} (hb : base ⊆ s) (hs : ∀ p ∈ s, 2 < p)
    {C T : ℝ} (hT : 0 ≤ T) (hlog : ∀ p ∈ s, log (p:ℝ) ≤ T)
    (hr : V base ≤ rho i * V s)
    (start : Nonempty (Weight lo base (capacity C (shorten i T) (i+1))
      (loss lo (i+1) * V base)))
    (child : ∀ t ⊆ s, t.card < s.card → Nonempty
      (Weight (!lo) t (capacity C T (i-8)) (loss (!lo) (i-8) * V t))) :
    Nonempty (Weight lo s (capacity C T i) (loss lo i * V s)) := by
  obtain ⟨w⟩ := start
  obtain ⟨u⟩ := sweep hb hs (fun p hp => child_level (C := C) hi (hlog p hp))
    ⟨w.weaken (start_level hi hT) le_rfl⟩ child
  refine ⟨u.weaken le_rfl ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hr (add_nonneg (loss_nonneg lo (i+1))
    (loss_nonneg (!lo) (i-8)))
  have h2 := mul_le_mul_of_nonneg_right (step_bound lo i hi hl) (V_nonneg hs)
  linarith only [h1,h2]

end
end CrossSieve

open Finset Real
namespace BlockSieve
noncomputable section

abbrev Family := Finset (Finset ℕ)

def rectangle (L R : Family) : Family :=
  (L ×ˢ R).image fun p => p.1 ∪ p.2

def mark (P : Finset ℕ) (C : Family) : Family :=
  (P ×ˢ C).image fun p => insert p.1 p.2

lemma mem_rectangle {t : Finset ℕ} {L R : Family} : t ∈ rectangle L R ↔
    ∃ a ∈ L, ∃ b ∈ R, a ∪ b = t := by
  simp [rectangle,and_assoc,exists_and_left]

lemma mem_mark {t P : Finset ℕ} {C : Family} : t ∈ mark P C ↔
    ∃ p ∈ P, ∃ u ∈ C, insert p u = t := by
  simp [mark,and_assoc,exists_and_left]

lemma rectangle_comm (L R : Family) : rectangle L R = rectangle R L := by
  suffices hh : ∀ A B : Family, rectangle A B ⊆ rectangle B A by
    exact Subset.antisymm (hh L R) (hh R L)
  intro A B t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_rectangle.mp ht
  exact mem_rectangle.mpr ⟨b,hb,a,ha,union_comm ..⟩

lemma mark_rectangle (P : Finset ℕ) (L R : Family) :
    mark P (rectangle L R) = rectangle (mark P L) R := by
  ext t
  constructor
  · intro h
    obtain ⟨p,hp,u,hu,rfl⟩ := mem_mark.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_rectangle.mp hu
    exact mem_rectangle.mpr
      ⟨insert p a,mem_mark.mpr ⟨p,hp,a,ha,rfl⟩,b,hb,insert_union ..⟩
  · intro h
    obtain ⟨u,hu,b,hb,rfl⟩ := mem_rectangle.mp h
    obtain ⟨p,hp,a,ha,rfl⟩ := mem_mark.mp hu
    exact mem_mark.mpr
      ⟨p,hp,a ∪ b,mem_rectangle.mpr ⟨a,ha,b,hb,rfl⟩,(insert_union ..).symm⟩

def bounded (s : Finset ℕ) (B : ℝ) (A : Family) : Prop :=
  ∀ t ∈ A, t ⊆ s ∧ ∑ p ∈ t, log (p:ℝ) ≤ B

lemma bounded_mark {P s : Finset ℕ} {A : Family} {T x : ℝ}
    (h : Disjoint P s) (hP : ∀ p ∈ P, log (p:ℝ) ≤ T)
    (ha : bounded s (x-T) A) :
    bounded (P ∪ s) x (mark P A) := by
  intro t ht
  obtain ⟨p,hp,u,hu,rfl⟩ := mem_mark.mp ht
  obtain ⟨hu',hl⟩ := ha u hu
  refine ⟨insert_subset (mem_union_left _ hp) (hu'.trans subset_union_right), ?_⟩
  have hnu : p ∉ u := fun hpu => disjoint_left.mp h hp (hu' hpu)
  rw [sum_insert hnu]
  linarith only [hl,hP p hp]

/-- Each assignment of the available logarithmic level to two sides
permits a rectangular decomposition on disjoint sets of primes. -/
def splitAt (s : Finset ℕ) (x y : ℝ) (C : Family) : Prop :=
  ∃ a b : Finset ℕ, ∃ L R : Family, a ⊆ s ∧ b ⊆ s ∧ Disjoint a b ∧
    bounded a x L ∧ bounded b y R ∧ C = rectangle L R

def splits (s : Finset ℕ) (B : ℝ) (C : Family) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → B ≤ x+y → splitAt s x y C

lemma splitAt.flip {s : Finset ℕ} {x y : ℝ} {C : Family} (h : splitAt s x y C) :
    splitAt s y x C := by
  obtain ⟨a,b,L,R,ha,hb,hd,hl,hr,hc⟩ := h
  exact ⟨b,a,R,L,hb,ha,hd.symm,hr,hl,hc.trans (rectangle_comm ..)⟩

lemma splitAt.mark_left {P s : Finset ℕ} {x y T : ℝ} {C : Family}
    (h : splitAt s (x-T) y C) (hd : Disjoint P s) (hp : ∀ p ∈ P, log (p:ℝ) ≤ T) :
    splitAt (P ∪ s) x y (mark P C) := by
  obtain ⟨a,b,L,R,ha,hb,hab,hl,hr,rfl⟩ := h
  refine ⟨P ∪ a,b, mark P L,R, union_subset_union (Subset.refl _) ha, hb.trans subset_union_right,
    disjoint_union_left.mpr ⟨hd.mono_right hb,hab⟩, ?_,hr,mark_rectangle ..⟩
  exact bounded_mark (hd.mono_right ha) hp hl

lemma splits.mark {s P : Finset ℕ} {B T : ℝ} {C : Family}
    (h : splits s (B-T) C) (hd : Disjoint P s)
    (hp : ∀ p ∈ P, log (p:ℝ) ≤ T) (ht : 2*T ≤ B) :
    splits (P ∪ s) B (BlockSieve.mark P C) := by
  intro x y hx hy hxy
  rcases le_total T x with htx|htx
  · exact (h (x-T) y (by linarith) hy (by linarith)).mark_left hd hp
  · exact ((h (y-T) x (by linarith) hx (by linarith)).mark_left hd hp).flip

lemma splits.mono {s u : Finset ℕ} {B D : ℝ} {C : Family} (h : splits s B C)
    (hs : s ⊆ u) (hb : B ≤ D) : splits u D C := by
  intro x y hx hy hxy
  obtain ⟨a,b,L,R,ha,hb,hh,hl,hr,he⟩ := h x y hx hy (hb.trans hxy)
  exact ⟨a,b,L,R,ha.trans hs,hb.trans hs,hh,hl,hr,he⟩

lemma splitAt.empty {s : Finset ℕ} {x y : ℝ} {C : Family}
    (h : bounded s x C) (hy : 0 ≤ y) : splitAt s x y C := by
  refine ⟨s,∅,C,{∅},Subset.rfl,empty_subset _,disjoint_empty_right _,h,?_,?_⟩
  · simpa [bounded] using hy
  · ext t
    simp [mem_rectangle]

lemma splits_half {s : Finset ℕ} {B : ℝ} {C : Family} (h : bounded s (B/2) C) :
    splits s B C := by
  intro x y hx hy hxy
  rcases le_total (B/2) x with h1|h1
  · exact splitAt.empty (fun t ht => ⟨(h t ht).1, (h t ht).2.trans h1⟩) hy
  · exact (splitAt.empty (C:=C) (s:=s) (x:=y)
      (fun t ht => ⟨(h t ht).1, (h t ht).2.trans (by linarith)⟩) hx).flip

lemma mark_inj {P s : Finset ℕ} {C : Family} (hd : Disjoint P s)
    (hs : ∀ t ∈ C, t ⊆ s) :
    Set.InjOn (fun p : ℕ × Finset ℕ => insert p.1 p.2) ↑(P ×ˢ C) := by
  rintro ⟨p,t⟩ hpt ⟨q,u⟩ hqu he
  obtain ⟨hp,ht⟩ := mem_product.mp (mem_coe.mp hpt)
  obtain ⟨hq,hu⟩ := mem_product.mp (mem_coe.mp hqu)
  change insert p t = insert q u at he
  have hpu : p ∉ u := fun h => disjoint_left.mp hd hp (hs _ hu h)
  have hpt' : p ∉ t := fun h => disjoint_left.mp hd hp (hs _ ht h)
  have hpeq := (mem_insert.mp (he ▸ mem_insert_self p t : p ∈ insert q u)).resolve_right hpu
  subst q
  have htu : t = u := by simpa [hpt',hpu] using congrArg (fun z => z.erase p) he
  rw [htu]

end
end BlockSieve

open Finset Real CrossSieve
namespace BlockSieve
noncomputable section

/-- A finite collection of objects and binary tests, one per prime. -/
structure Sample (ι : Type) where
  pool : Finset ι
  event : ι → ℕ → ℝ
  binary : ∀ i p, event i p = 0 ∨ event i p = 1

namespace Sample
variable {ι : Type} (d : Sample ι)

def hits (P : Finset ℕ) (i : ι) := ∑ p ∈ P, d.event i p

def tag (P : Finset ℕ) (w : ι → ℝ) (i : ι) := w i * d.hits P i

def sift (s : Finset ℕ) (w : ι → ℝ) := ∑ i ∈ d.pool, w i * density s (d.event i)

lemma event_mem (i : ι) (p : ℕ) : d.event i p ∈ Set.Icc (0:ℝ) 1 := by
  rcases d.binary i p with h|h <;> simp [h]

lemma tag_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (P : Finset ℕ) (i : ι) :
    0 ≤ d.tag P w i :=
  mul_nonneg (hw i) (sum_nonneg fun p _ => (d.event_mem i p).1)

lemma hits_insert {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (i : ι) :
    d.hits (insert p P) i = d.event i p + d.hits P i := sum_insert hp

lemma event_sq (i : ι) (p : ℕ) : d.event i p ^ 2 = d.event i p := by
  rcases d.binary i p with h|h <;> simp [h]

lemma density_nonneg (s : Finset ℕ) (i : ι) : 0 ≤ density s (d.event i) :=
  prod_nonneg fun p _ => sub_nonneg.mpr (d.event_mem i p).2

lemma density_le_one (s : Finset ℕ) (i : ι) : density s (d.event i) ≤ 1 :=
  prod_le_one (fun p _ => sub_nonneg.mpr (d.event_mem i p).2)
    (fun p _ => sub_le_self _ (d.event_mem i p).1)

/-- The first two Bonferroni inequalities, written in terms of the hit count. -/
lemma couple (P : Finset ℕ) (i : ι) :
    1 - d.hits P i ≤ density P (d.event i) ∧
    density P (d.event i) ≤ 1 - d.hits P i + d.hits P i * (d.hits P i - 1) / 2 := by
  induction P using Finset.induction_on with
  | empty => simp [hits,density]
  | @insert p P hp ih =>
    rw [hits_insert _ hp, density, prod_insert hp, ← density]
    rcases d.binary i p with h|h
    · simpa [h] using ih
    · rw [h]
      have hh : d.hits P i = 0 ∨ 1 ≤ d.hits P i := by
        by_cases hz : ∀ q ∈ P, d.event i q = 0
        · exact Or.inl (sum_eq_zero hz)
        push Not at hz
        obtain ⟨q,hq,hne⟩ := hz
        exact Or.inr (le_trans (d.binary i q |>.resolve_left hne).ge
          (single_le_sum (f:=d.event i) (fun r _ => (d.event_mem i r).1) hq))
      rcases hh with hh|hh
      · norm_num [hh]
      constructor <;> nlinarith

lemma cut_insert (P A B : Finset ℕ) (w : ι → ℝ) {p : ℕ}
    (hp : p ∉ P) (ha : Disjoint A B) (hab : A ∪ B = P)
    (ih : ∑ i ∈ d.pool, w i * (d.hits P i * (d.hits P i-1)) ≤
      4 * ∑ i ∈ d.pool, w i * d.hits A i * d.hits B i)
    (hle : ∑ i ∈ d.pool, w i * d.event i p * d.hits A i ≤
      ∑ i ∈ d.pool, w i * d.event i p * d.hits B i) :
    ∑ i ∈ d.pool, w i * (d.hits (insert p P) i * (d.hits (insert p P) i-1)) ≤
      4 * ∑ i ∈ d.pool, w i * d.hits (insert p A) i * d.hits B i := by
  have hn : p ∉ A := fun h => hp (hab ▸ mem_union_left _ h)
  have hs (i : ι) : d.hits P i = d.hits A i + d.hits B i := by
    rw [← hab, hits, sum_union ha]
    rfl
  have hnew :
      ∑ i ∈ d.pool, w i * (d.hits (insert p P) i * (d.hits (insert p P) i-1)) =
      ∑ i ∈ d.pool, w i * (d.hits P i * (d.hits P i-1)) +
      2 * (∑ i ∈ d.pool, w i * d.event i p * d.hits A i) +
      2 * (∑ i ∈ d.pool, w i * d.event i p * d.hits B i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hits_insert _ hp,hs]
    linear_combination w i * d.event_sq i p
  have hcross : ∑ i ∈ d.pool, w i * d.hits (insert p A) i * d.hits B i =
      ∑ i ∈ d.pool, w i * d.hits A i * d.hits B i +
      ∑ i ∈ d.pool, w i * d.event i p * d.hits B i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hits_insert _ hn]
    ring
  rw [hnew,hcross]
  linarith only [ih,hle]

/-- A weighted cut keeps at least half of the unordered pairs. This lets us
use two disjoint sets of primes even when two factors fall in the same band. -/
lemma cut (P : Finset ℕ) (w : ι → ℝ) :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = P ∧
      ∑ i ∈ d.pool, w i * (d.hits P i * (d.hits P i-1)) ≤
        4 * ∑ i ∈ d.pool, w i * d.hits A i * d.hits B i := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp [hits]⟩
  | @insert p P hp ih =>
    obtain ⟨A,B,ha,hab,hi⟩ := ih
    have hna : p ∉ A := fun h => hp (hab ▸ mem_union_left _ h)
    have hnb : p ∉ B := fun h => hp (hab ▸ mem_union_right _ h)
    rcases le_total (∑ i ∈ d.pool, w i * d.event i p * d.hits A i)
      (∑ i ∈ d.pool, w i * d.event i p * d.hits B i) with h|h
    · exact ⟨insert p A,B,disjoint_insert_left.mpr ⟨hnb,ha⟩,
        by rw [insert_union,hab],d.cut_insert P A B w hp ha hab hi h⟩
    · have hba := (union_comm B A).trans hab
      refine ⟨insert p B,A,disjoint_insert_left.mpr ⟨hna,ha.symm⟩, by rw [insert_union,hba],
        d.cut_insert P B A w hp ha.symm hba ?_ h⟩
      simpa only [mul_right_comm (w _) (d.hits A _) (d.hits B _)] using hi

lemma sift_band {P u : Finset ℕ} (h : Disjoint P u) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    d.sift u w - d.sift u (d.tag P w) ≤ d.sift (P ∪ u) w ∧
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = P ∧
      d.sift (P ∪ u) w ≤ d.sift u w - d.sift u (d.tag P w) +
        2 * d.sift u (d.tag B (d.tag A w)) := by
  have hden (i : ι) : density (P ∪ u) (d.event i) =
      density P (d.event i) * density u (d.event i) := prod_union h
  constructor
  · unfold sift tag
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [hden]
    linarith only [mul_le_mul_of_nonneg_left (d.couple P i).1
      (mul_nonneg (hw i) (d.density_nonneg u i))]
  · let v := fun i => w i * density u (d.event i)
    obtain ⟨A,B,hd,he,hc⟩ := d.cut P v
    refine ⟨A,B,hd,he,?_⟩
    have hb : d.sift (P ∪ u) w ≤ d.sift u w - d.sift u (d.tag P w) +
        (∑ i ∈ d.pool, v i * (d.hits P i * (d.hits P i-1)))/2 := by
      unfold sift tag
      rw [← sum_sub_distrib,sum_div,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [hden]
      unfold v
      linarith only [mul_le_mul_of_nonneg_left (d.couple P i).2
        (mul_nonneg (hw i) (d.density_nonneg u i))]
    have hr : ∑ i ∈ d.pool, v i * d.hits A i * d.hits B i = d.sift u (d.tag B (d.tag A w)) := by
      apply sum_congr rfl
      intro i _
      unfold tag v
      ring
    rw [hr] at hc
    linarith only [hb,hc]

end Sample
end
end BlockSieve

open Finset Real CrossSieve
namespace BlockSieve
noncomputable section

def total (P : Finset ℕ) := ∑ p ∈ P, frequency p

lemma splits.subsets {s : Finset ℕ} {D : ℝ} {C : Family} (h : splits s D C) :
    ∀ t ∈ C, t ⊆ s := by
  obtain ⟨a,b,L,R,ha,hb,_,hl,hr,rfl⟩ := h (max D 0) 0
    (le_max_right ..) le_rfl (by rw [add_zero]; exact le_max_left ..)
  intro t ht
  obtain ⟨t,ht1,u,hu,rfl⟩ := mem_rectangle.mp ht
  exact union_subset ((hl t ht1).1.trans ha) ((hr u hu).1.trans hb)

lemma mark_sum {P s : Finset ℕ} {C : Family} (hd : Disjoint P s)
    (hs : ∀ t ∈ C, t ⊆ s) (g : ℕ → ℝ) :
    ∑ t ∈ mark P C, signedProd g t = -(∑ p ∈ P, g p) * ∑ t ∈ C, signedProd g t := by
  rw [mark, sum_image (mark_inj hd hs),sum_product,neg_mul, sum_mul,← sum_neg_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  rw [mul_sum,← sum_neg_distrib]
  refine sum_congr rfl (fun t ht => ?_)
  have hn : p ∉ t := fun h => disjoint_left.mp hd hp (hs t ht h)
  simp only [signedProd,card_insert_of_notMem hn,prod_insert hn,pow_succ]
  ring

namespace Sample
variable {ι : Type} (d : Sample ι)

def defect (w : ι → ℝ) (M : ℝ) (t : Finset ℕ) :=
  (∑ i ∈ d.pool, w i * signedProd (d.event i) t) - M * signedProd frequency t

def disc (s : Finset ℕ) (D : ℝ) (w : ι → ℝ) (M e : ℝ) : Prop :=
  ∀ C : Family, splits s D C → |∑ t ∈ C, d.defect w M t| ≤ e

lemma mark_defect {P s : Finset ℕ} {C : Family} (hd : Disjoint P s)
    (hs : ∀ t ∈ C, t ⊆ s) (w : ι → ℝ) (M : ℝ) :
    ∑ t ∈ mark P C, d.defect w M t =
      -∑ t ∈ C, d.defect (d.tag P w) (M*total P) t := by
  unfold defect
  rw [sum_sub_distrib,sum_sub_distrib,sum_comm (s:=mark P C),sum_comm (s:=C),
    ← mul_sum, ← mul_sum, mark_sum hd hs]
  simp_rw [← mul_sum,mark_sum hd hs]
  have he : ∑ i ∈ d.pool, w i * (-(∑ p ∈ P, d.event i p) * ∑ t ∈ C, signedProd (d.event i) t) =
      -∑ i ∈ d.pool, d.tag P w i * ∑ t ∈ C, signedProd (d.event i) t := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold tag hits
    ring
  rw [he]
  unfold total
  ring

variable {d} {s u P : Finset ℕ} {B D T M e : ℝ} {w : ι → ℝ}

lemma disc.restrict (h : d.disc s D w M e) (hu : u ⊆ s) (hb : B ≤ D) :
    d.disc u B w M e :=
  fun C hc => h C (hc.mono hu hb)

lemma disc.tag (h : d.disc s D w M e) (hu : P ∪ u ⊆ s) (hd : Disjoint P u)
    (hp : ∀ p ∈ P, log (p:ℝ) ≤ T) (ht : 2*T ≤ D) (hb : B ≤ D-T) :
    d.disc u B (d.tag P w) (M*total P) e := by
  intro C hc
  have hc' := (hc.mono Subset.rfl hb).mark hd hp ht
  have h' := h _ (hc'.mono hu le_rfl)
  rwa [d.mark_defect hd hc.subsets, abs_neg] at h'

lemma disc.two_tags {A B' : Finset ℕ} (h : d.disc s D w M e)
    (hu : P ∪ u ⊆ s) (hd : Disjoint P u) (hp : ∀ p ∈ P, log (p:ℝ) ≤ T)
    (ht : 3*T ≤ D) (hT : 0 ≤ T) (hb : B ≤ D-2*T)
    (hab : Disjoint A B') (he : A ∪ B' = P) :
    d.disc u B (d.tag B' (d.tag A w)) (M*total A*total B') e := by
  subst P
  rw [union_assoc] at hu
  obtain ⟨h1,h2⟩ := disjoint_union_left.mp hd
  have h' := h.tag hu (disjoint_union_right.mpr ⟨hab,h1⟩)
    (fun p hv => hp p (mem_union_left _ hv)) (by linarith) le_rfl
  exact h'.tag Subset.rfl h2 (fun p hv => hp p (mem_union_right _ hv))
    (by linarith) (by linarith)

lemma disc.finish {lo : Bool} {E L : ℝ}
    (hd : d.disc s D w M e) (hw : ∀ i, 0 ≤ w i) (hM : 0 ≤ M)
    (z : Weight lo s L (E * V s)) (hl : L ≤ D/2) :
    gap lo (d.sift s w) (M * V s) ≤ E * (M * V s) + e := by
  classical
  let C := s.powerset.filter fun t => z.coeff t ≠ 0
  have hb : bounded s (D/2) C := by
    intro t ht
    obtain ⟨hu,hn⟩ := mem_filter.mp ht
    have hs := mem_powerset.mp hu
    exact ⟨hs,(z.level t hs hn).trans hl⟩
  have he (g : ℕ → ℝ) : ∑ t ∈ C, signedProd g t = evaluate s z.coeff g := by
    rw [sum_filter, evaluate]
    apply sum_congr rfl
    intro t ht
    rcases z.binary t (mem_powerset.mp ht) with h|h <;> simp [h]
  have hr := hd C (splits_half hb)
  unfold defect at hr
  rw [sum_sub_distrib, sum_comm, ← mul_sum, he] at hr
  simp_rw [← mul_sum, he] at hr
  have hp : 0 ≤ ∑ i ∈ d.pool, w i *
      gap lo (evaluate s z.coeff (d.event i)) (density s (d.event i)) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (z.bound _ fun p _ => d.event_mem i p)
  have hz := mul_le_mul_of_nonneg_left z.err hM
  have hr' := abs_le.mp hr
  unfold sift
  cases lo <;> simp only [gap, if_true, Bool.false_eq_true, if_false, mul_sub, sum_sub_distrib] at hp hz ⊢ <;>
    linarith only [hp,hz,hr'.1,hr'.2]

end Sample
end
end BlockSieve

open Finset Real CrossSieve
namespace BlockSieve
noncomputable section

lemma total_nn {P : Finset ℕ} (hp : ∀ p ∈ P, 2 < p) : 0 ≤ total P :=
  sum_nonneg fun p h => (frequency_mem (hp p h)).1

lemma total_le {A P : Finset ℕ} (hp : ∀ p ∈ P, 2 < p) (ha : A ⊆ P) : total A ≤ total P :=
  sum_le_sum_of_subset_of_nonneg ha fun p h _ => (frequency_mem (hp p h)).1

lemma vpos {s : Finset ℕ} (hs : ∀ p ∈ s, 2 < p) : 0 < V s := by
  apply prod_pos
  intro p hp
  have hh : (2:ℝ) < p := by exact_mod_cast hs p hp
  unfold frequency
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith))

lemma block_density (P : Finset ℕ) (hp : ∀ q ∈ P, 2 < q) :
    V P ≤ 1 ∧ 1 ≤ V P + total P ∧ V P * (1 + total P) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp [V, density, total]
  | @insert p P hn ih =>
    have h : ∀ q ∈ P, 2 < q := fun q hq => hp q (mem_insert_of_mem hq)
    have h0 := (frequency_mem (hp p (mem_insert_self ..))).1
    have hv : V (insert p P) = (1-frequency p)*V P := prod_insert hn
    have hu : total (insert p P) = frequency p + total P := sum_insert hn
    obtain ⟨ha,hb,hc⟩ := ih h
    have hd := mul_nonneg h0 (vpos h).le
    rw [hv,hu]
    refine ⟨by linarith,by nlinarith,?_⟩
    linarith only [hc,mul_nonneg hd (add_nonneg h0 (total_nn h))]

lemma ratio_bounds {P u s : Finset ℕ} (hd : Disjoint P u)
    (he : P ∪ u = s) (hs : ∀ p ∈ s, 2 < p) {R : ℝ} (hr : R = V u / V s) :
    1 ≤ R ∧ total P ≤ R-1 ∧ R-1 ≤ R*total P := by
  have hp := fun p h => hs p (he ▸ mem_union_left _ (show p ∈ P from h))
  have hu := fun p h => hs p (he ▸ mem_union_right _ (show p ∈ u from h))
  obtain ⟨ha,hb,hc⟩ := block_density P hp
  have hv : V s = V P * V u := he ▸ (show V (P ∪ u) = V P * V u from prod_union hd)
  have hR : 0 ≤ R := hr.symm ▸ div_nonneg (vpos hu).le (vpos hs).le
  have h1 : R * V P = 1 := by
    apply (mul_right_cancel₀ (vpos hu).ne')
    rw [one_mul,mul_assoc,← hv,hr,div_mul_cancel₀ _ (vpos hs).ne']
  have hh := mul_le_mul_of_nonneg_left hc hR
  rw [← mul_assoc,h1,one_mul,mul_one] at hh
  refine ⟨?_,by linarith,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left ha hR,h1]
  · nlinarith only [mul_le_mul_of_nonneg_left hb hR,h1]

/-- Bounds all signed errors when adding one band. -/
def stepCost (R a b c : ℝ) := R*a + R*(R-1)*b + (R-1)^2*(1+2*R*(1+c))

lemma cost_lower {R a b c G : ℝ} (hr : 1 ≤ R) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg : G ≤ R-1) :
    1 - R*(1-a) + R*G*(1+b) ≤ stepCost R a b c := by
  have hR : 0 ≤ R := by linarith
  unfold stepCost
  linarith only [mul_le_mul_of_nonneg_right hg (mul_nonneg hR (by linarith : 0 ≤ 1+b)),
    mul_nonneg (sq_nonneg (R-1)) (mul_nonneg hR (by linarith : 0 ≤ 1+c))]

lemma cost_upper {R a b c G A D : ℝ} (hr : 1 ≤ R) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg : G ≤ R-1) (hg' : R-1 ≤ R*G) (had : A*D ≤ (R-1)^2) :
    R*(1+a) - R*G*(1-b) + 2*R*A*D*(1+c) - 1 ≤ stepCost R a b c := by
  have hR : 0 ≤ R := by linarith
  unfold stepCost
  linarith only [mul_le_mul_of_nonneg_right hg (mul_nonneg hR hb), hg',sq_nonneg (R-1),
    mul_le_mul_of_nonneg_right had (mul_nonneg hR (by linarith : 0 ≤ 1+c))]

def estimate (lo : Bool) (s : Finset ℕ) (D E K : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ (d : Sample ι) (w : ι → ℝ) (M e : ℝ),
    (∀ i, 0 ≤ w i) → 0 ≤ M → 0 ≤ e → d.disc s D w M e →
      gap lo (d.sift s w) (M*V s) ≤ E*(M*V s) + K*e

lemma estimate.relax {lo : Bool} {s : Finset ℕ} {B D E F J K : ℝ}
    (h : estimate lo s B E J) (hs : ∀ p ∈ s, 2 < p)
    (hb : B ≤ D) (he : E ≤ F) (hj : J ≤ K) :
    estimate lo s D F K := by
  intro ι d w M e hw hM hE hd
  exact (h d w M e hw hM hE (hd.restrict Subset.rfl hb)).trans
    (add_le_add (mul_le_mul_of_nonneg_right he (mul_nonneg hM (vpos hs).le))
      (mul_le_mul_of_nonneg_right hj hE))

lemma estimate.half {lo : Bool} {s : Finset ℕ} {D E L : ℝ}
    (z : Weight lo s L (E*V s)) (hl : L ≤ D/2) :
    estimate lo s D E 1 := by
  intro ι d w M e hw hM _ hd
  rw [one_mul]
  exact hd.finish hw hM z hl

lemma estimate.drop {s u : Finset ℕ} {D E K R : ℝ} (h : estimate false u D E K)
    (hs : ∀ p ∈ s, 2 < p) (hu : u ⊆ s) (hr : R = V u / V s) :
    estimate false s D (R*(1+E)-1) K := by
  intro ι d w M e hw hM he hd
  have hc : d.sift s w ≤ d.sift u w := by
    apply sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    exact prod_le_prod_of_subset_of_le_one hu
      (fun p _ => sub_nonneg.mpr (d.event_mem i p).2)
      (fun p _ _ => sub_le_self _ (d.event_mem i p).1)
  have hv : V u = R * V s := by rw [hr,div_mul_cancel₀ _ (vpos hs).ne']
  have hh := h d w M e hw hM he (hd.restrict hu le_rfl)
  rw [hv] at hh
  simp only [gap,Bool.false_eq_true, if_false] at hh ⊢
  linarith only [hh,hc]

end
end BlockSieve

open Finset Real CrossSieve
namespace BlockSieve
noncomputable section

lemma estimate.extend {lo : Bool} {s u P : Finset ℕ} {B D L T R a b c Ka Kb Kc : ℝ}
    (hs : ∀ p ∈ s, 2 < p) (hd : Disjoint P u) (he : P ∪ u = s)
    (hp : ∀ p ∈ P, log (p:ℝ) ≤ T) (hT : 0 ≤ T)
    (hr : R = V u / V s) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ Kc)
    (hlev : 2*T ≤ D) (hB : B ≤ D-T)
    (start : estimate lo u D a Ka) (once : estimate (!lo) u B b Kb)
    (twice : lo = false → 3*T ≤ D ∧ L ≤ D-2*T ∧ estimate false u L c Kc) :
    estimate lo s D (stepCost R a b c) (Ka+Kb+2*Kc) := by
  intro ι d w M e hw hM hE hdisc
  have hsub : P ∪ u ⊆ s := he.subset
  have hp' : ∀ p ∈ P, 2 < p := fun p h => hs p (hsub (mem_union_left _ h))
  have hG := total_nn hp'
  obtain ⟨hr1,hg,hg'⟩ := ratio_bounds hd he hs hr
  have hv : V u = R * V s := by rw [hr,div_mul_cancel₀ _ (vpos hs).ne']
  have hX := mul_nonneg hM (vpos hs).le
  have hz := start d w M e hw hM hE (hdisc.restrict (subset_union_right.trans hsub) le_rfl)
  have ho := once d (d.tag P w) (M*total P) e (d.tag_nonneg hw P) (mul_nonneg hM hG) hE
    (hdisc.tag hsub hd hp hlev hB)
  rw [hv] at hz ho
  obtain ⟨hlower,hupper⟩ := d.sift_band hd hw
  rw [he] at hlower hupper
  cases lo with
  | true =>
    have hcost := cost_lower (a:=a) hr1 hb hc hg
    simp only [Bool.not_true, gap, Bool.false_eq_true, if_true, if_false] at hz ho ⊢
    linarith only [hz,ho,hlower,mul_nonneg hk hE,mul_le_mul_of_nonneg_right hcost hX]
  | false =>
    obtain ⟨ht,hL,h₂⟩ := twice rfl
    obtain ⟨A,A',had,ha,hupper⟩ := hupper
    have hA : A ⊆ P := subset_union_left.trans ha.subset
    have hA' : A' ⊆ P := subset_union_right.trans ha.subset
    have h₁ := total_nn (P:=A) (fun p h => hp' p (hA h))
    have h₃ := total_nn (P:=A') (fun p h => hp' p (hA' h))
    have h₄ : total A * total A' ≤ (R-1)^2 := by
      rw [sq]
      exact mul_le_mul ((total_le hp' hA).trans hg) ((total_le hp' hA').trans hg)
        h₃ (by linarith)
    have htw := h₂ d (d.tag A' (d.tag A w)) (M*total A*total A') e
      (d.tag_nonneg (d.tag_nonneg hw A) A') (mul_nonneg (mul_nonneg hM h₁) h₃) hE
      (hdisc.two_tags hsub hd hp ht hT hL had ha)
    rw [hv] at htw
    have hcost := cost_upper (a:=a) hr1 hb hc hg hg' h₄
    simp only [Bool.not_false, gap, Bool.false_eq_true, if_true, if_false] at hz ho htw ⊢
    linarith only [hz,ho,htw,hupper,mul_le_mul_of_nonneg_right hcost hX]

end
end BlockSieve

open Filter Finset Real MeasureTheory
namespace BlockSieve
noncomputable section

/-- The delay integrals in the hypothesis, with the zero term retained. -/
def iter : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
  if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
    min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))

def threshold (k : ℕ) := 2 + ((k%2 : ℕ) : ℝ)
def cap (k : ℕ) := 2 + (k:ℝ)

lemma threshold_bounds (k : ℕ) : 2 ≤ threshold k ∧ threshold k ≤ cap k := by
  unfold threshold cap
  exact_mod_cast (show 2 ≤ 2+k%2 ∧ 2+k%2 ≤ 2+k by omega)

lemma iter_one (s : ℝ) : iter 1 s = s⁻¹*(3-min s 3) := rfl

lemma iter_succ {n : ℕ} (hn : 0 < n) (s : ℝ) :
    iter (n+1) s = s⁻¹ * ∫ x in
      min (max s (threshold (n+1))) (cap (n+1))..cap (n+1), iter n (x-1) := by
  change (if n=0 then s⁻¹*(3-min s 3) else s⁻¹ * ∫ x in
    min (max s (threshold (n+1))) (cap (n+1))..cap (n+1), iter n (x-1)) = _
  rw [if_neg hn.ne']

lemma iter_zero {n : ℕ} {s : ℝ} (h : cap n ≤ s) : iter n s = 0 := by
  rcases n with _|n
  · rfl
  by_cases hn : n = 0
  · subst n
    have hh : 3 ≤ s := by norm_num [cap] at h; exact h
    simp [iter_one, min_eq_right hh]
  rw [iter_succ (Nat.pos_of_ne_zero hn),min_eq_right (h.trans (le_max_left ..))]
  simp

lemma iter_nonneg (n : ℕ) {s : ℝ} (hs : 1 ≤ s) : 0 ≤ iter n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [iter_one]
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (sub_nonneg.mpr (min_le_right ..))
    rw [iter_succ (Nat.pos_of_ne_zero hn)]
    apply mul_nonneg (inv_nonneg.mpr (by linarith))
    apply intervalIntegral.integral_nonneg (min_le_right ..)
    intro x hx
    apply ih
    obtain ⟨ht,hc⟩ := threshold_bounds (n+1)
    have h := (le_min (le_max_right ..) hc).trans hx.1
    linarith

lemma iter_cont (n : ℕ) : ContinuousOn (iter n) (Set.Ici 1) := by
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ici 1) :=
    continuousOn_id.inv₀ (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact hinv.mul (continuous_const.sub (continuous_id.min continuous_const)).continuousOn
    let a := threshold (n+1)
    let b := cap (n+1)
    have hab : 2 ≤ a ∧ a ≤ b := threshold_bounds _
    have hc : ContinuousOn (fun x => iter n (x-1)) (Set.uIcc b a) := by
      rw [Set.uIcc_of_ge hab.2]
      refine ih.comp (continuous_id.sub continuous_const).continuousOn ?_
      intro x hx
      exact Set.mem_Ici.mpr (by dsimp; linarith [hx.1,hab.1])
    have hi := intervalIntegral.continuousOn_primitive_interval (μ:=volume) (hc.integrableOn_compact isCompact_uIcc)
    have hl : Continuous (fun x : ℝ => min (max x a) b) :=
      (continuous_id.max continuous_const).min continuous_const
    have hm : Set.MapsTo (fun x => min (max x a) b) (Set.Ici (1:ℝ)) (Set.uIcc b a) := by
      rw [Set.uIcc_of_ge hab.2]
      exact fun _ _ => ⟨le_min (le_max_right ..) hab.2, min_le_right ..⟩
    apply (hinv.mul (hi.comp hl.continuousOn hm).neg).congr
    intro x _
    rw [iter_succ (Nat.pos_of_ne_zero hn),intervalIntegral.integral_symm]
    rfl

lemma iter_shift {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n : ℕ) :
    IntervalIntegrable (fun t => iter n (t-1)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine (iter_cont n).comp (continuous_id.sub continuous_const).continuousOn ?_
  intro x hx
  have h : 2 ≤ x := (le_min ha hb).trans hx.1
  exact Set.mem_Ici.mpr (by show 1 ≤ x-1; linarith)

lemma iter_int {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : threshold (n+1) ≤ s) :
    s * iter (n+1) s = ∫ x in s..cap (n+1), iter n (x-1) := by
  obtain ⟨ht,hc⟩ := threshold_bounds (n+1)
  rw [iter_succ hn,max_eq_left hs,← mul_assoc,mul_inv_cancel₀ (by linarith : s ≠ 0),one_mul]
  rcases le_total s (cap (n+1)) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h, intervalIntegral.integral_same]
  refine Eq.trans (by simp : (0:ℝ) = ∫ _x in s..cap (n+1), (0:ℝ)) ?_
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_ge h] at hx
  symm
  apply iter_zero
  have he : cap (n+1) = cap n + 1 := by unfold cap; push_cast; ring
  linarith [hx.1]

lemma iter_diff {n : ℕ} (hn : 0 < n) {s t : ℝ}
    (hs : threshold (n+1) ≤ s) (hst : s ≤ t) :
    s * iter (n+1) s - t * iter (n+1) t = ∫ x in s..t, iter n (x-1) := by
  obtain ⟨ht,hc⟩ := threshold_bounds (n+1)
  rw [iter_int hn hs, iter_int hn (hs.trans hst),sub_eq_iff_eq_add]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (iter_shift (ht.trans hs) (ht.trans (hs.trans hst)) n)
    (iter_shift (ht.trans (hs.trans hst)) (ht.trans hc) n)).symm

lemma iter_plateau {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (h : s ≤ threshold (n+1)) :
    s * iter (n+1) s = threshold (n+1) * iter (n+1) (threshold (n+1)) := by
  have ht : 0 < threshold (n+1) := by linarith [(threshold_bounds (n+1)).1]
  rw [iter_succ hn,iter_succ hn,max_eq_right h,max_self,
    ← mul_assoc,mul_inv_cancel₀ hs.ne',← mul_assoc,mul_inv_cancel₀ ht.ne']

end
end BlockSieve

open Filter Finset Real MeasureTheory
namespace BlockSieve
noncomputable section

def oddLoss (m : ℕ) (s : ℝ) := ∑ k ∈ range (m+1), iter (2*k+1) s
def evenLoss (m : ℕ) (s : ℝ) := ∑ k ∈ range m, iter (2*k+2) s

def IntegralInput : Prop :=
  ∀ m : ℕ, ∀ s : ℝ, 2 ≤ s →
    (∑ n ∈ Icc 1 (2*m+1), if n%2=1 then iter n s else 0) ≤ exp eulerMascheroniConstant - 1

lemma odd_nonneg (m : ℕ) {s : ℝ} (hs : 1 ≤ s) : 0 ≤ oddLoss m s :=
  sum_nonneg fun _ _ => iter_nonneg _ hs

lemma even_nonneg (m : ℕ) {s : ℝ} (hs : 1 ≤ s) : 0 ≤ evenLoss m s :=
  sum_nonneg fun _ _ => iter_nonneg _ hs

lemma odd_cont (m : ℕ) : ContinuousOn (oddLoss m) (Set.Ici 1) :=
  continuousOn_finsetSum _ fun _ _ => iter_cont _

lemma even_cont (m : ℕ) : ContinuousOn (evenLoss m) (Set.Ici 1) :=
  continuousOn_finsetSum _ fun _ _ => iter_cont _

lemma odd_step (m : ℕ) (s : ℝ) :
    oddLoss (m+1) s = oddLoss m s + iter (2*(m+1)+1) s := sum_range_succ ..

lemma odd_eq (m : ℕ) (s : ℝ) :
    oddLoss m s = ∑ n ∈ Icc 1 (2*m+1), if n%2=1 then iter n s else 0 := by
  induction m with
  | zero => simp [oddLoss]
  | succ m ih =>
    rw [odd_step,ih,show 2*(m+1)+1 = 2*m+1+1+1 by omega,
      sum_Icc_succ_top (a:=1) (b:=2*m+1+1) (by omega),sum_Icc_succ_top (a:=1) (b:=2*m+1) (by omega),
      if_pos (by omega : (2*m+1+1+1)%2=1),if_neg (by omega : ¬ (2*m+1+1)%2=1),add_zero]

lemma odd_target (h : IntegralInput) (m : ℕ) : 1+oddLoss m 2 ≤ exp eulerMascheroniConstant := by
  rw [odd_eq]
  linarith only [h m 2 le_rfl]

lemma th_odd (k : ℕ) : threshold (2*k+1) = 3 := by
  norm_num [threshold,show (2*k+1)%2 = 1 by omega]

lemma th_even (k : ℕ) : threshold (2*k+2) = 2 := by
  norm_num [threshold,show (2*k+2)%2 = 0 by omega]

lemma plateau_odd {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 1 ≤ s) (hs3 : s ≤ 3) :
    s * iter (2*k+1) s = 3 * iter (2*k+1) 3 := by
  simpa only [th_odd] using iter_plateau (n:=2*k) (by omega)
    (show 0 < s by linarith) (by rw [th_odd]; exact hs3)

lemma odd_plateau (m : ℕ) {s : ℝ} (hs : 1 ≤ s) (hs3 : s ≤ 3) :
    s*(1+oddLoss m s) = 3*(1+oddLoss m 3) := by
  induction m with
  | zero =>
    have hs0 : s ≠ 0 := by linarith
    simp [oddLoss,iter_one,min_eq_left hs3]
    field_simp
    ring
  | succ m ih =>
    rw [odd_step,odd_step m 3]
    linarith only [ih,plateau_odd (Nat.succ_pos m) hs hs3]

lemma odd_diff (m : ℕ) {s t : ℝ} (hs : 3 ≤ s) (hst : s ≤ t) :
    s * oddLoss m s - t * oddLoss m t = ∫ x in s..t, evenLoss m (x-1) := by
  have hs2 : 2 ≤ s := by linarith
  have ht2 := hs2.trans hst
  unfold oddLoss evenLoss
  rw [sum_range_succ' _ m,sum_range_succ' _ m, Nat.mul_zero, Nat.zero_add, iter_zero
    (by norm_num [cap]; exact hs : cap 1 ≤ s), iter_zero (by norm_num [cap]; linarith : cap 1 ≤ t),
    add_zero,add_zero, mul_sum,mul_sum,← sum_sub_distrib]
  rw [intervalIntegral.integral_finsetSum (f:=fun i x => iter (2*i+2) (x-1))
    (fun i _ => iter_shift hs2 ht2 _)]
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_add,Nat.mul_one]
  exact iter_diff (by omega) (by rw [show 2*i+2+1 = 2*(i+1)+1 by omega,th_odd]; exact hs) hst

lemma even_diff (m : ℕ) {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    s * evenLoss (m+1) s - t * evenLoss (m+1) t = ∫ x in s..t, oddLoss m (x-1) := by
  unfold evenLoss oddLoss
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  rw [intervalIntegral.integral_finsetSum (f:=fun i x => iter (2*i+1) (x-1))
    (fun _ _ => iter_shift hs (hs.trans hst) _)]
  apply sum_congr rfl
  intro i _
  exact iter_diff (n:=2*i+1) (by omega) (by rw [show 2*i+1+1 = 2*i+2 by omega, th_even];exact hs) hst

lemma iter_tail_le (m : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    iter (2*(m+1)+1) s ≤ 2 * iter (2*(m+1)+1) 2 := by
  have ht := plateau_odd (Nat.succ_pos m) (by norm_num : (1:ℝ) ≤ 2) (by norm_num)
  rw [ht]
  refine le_trans (le_mul_of_one_le_left (iter_nonneg _ hs) hs) ?_
  rcases le_total s 3 with h|h
  · exact (plateau_odd (Nat.succ_pos m) hs h).le
  rw [← sub_nonneg,iter_diff (by omega) (by rw [th_odd]) h]
  exact intervalIntegral.integral_nonneg h fun x hx =>
    iter_nonneg _ (by linarith [hx.1])

/-- Only the hypothesis at s = 2 is used. A small last odd term there
is uniformly small for every argument of the truncated recurrence. -/
lemma small_tail (h : IntegralInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ s : ℝ, 1 ≤ s → oddLoss (m+1) s ≤ oddLoss m s + ε := by
  suffices hh : ∃ m : ℕ, 2 * iter (2*(m+1)+1) 2 ≤ ε by
    obtain ⟨m,hm⟩ := hh
    exact ⟨m,fun s hs => by rw [odd_step]; exact add_le_add_right ((iter_tail_le m hs).trans hm) _⟩
  by_contra! hn
  have hi (m : ℕ) : (m:ℝ) * (ε/2) ≤ oddLoss m 2 := by
    induction m with
    | zero => simpa using odd_nonneg 0 (by norm_num : (1:ℝ) ≤ 2)
    | succ m ih =>
      rw [odd_step,Nat.cast_succ]
      linarith [hn m]
  obtain ⟨m,hm⟩ := exists_nat_gt (exp eulerMascheroniConstant / (ε/2))
  linarith only [hi m,odd_target h m,(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hm]

end
end BlockSieve

open Filter Finset Real
namespace BlockSieve
noncomputable section

/-- Small positive corrections to the two truncated delay sums. Here
lead is the numerator (the error has an additional factor 1/s).
The two branches join at s=4 for lower and at s=3 for upper. -/
def lead (lo : Bool) (s : ℝ) : ℝ :=
  if lo then (8/7)*((1/(min (max s 2) 4 - 1) - 1/3)/9 + 1/(3*(max s 4 - 1)^3))
  else 1/(3*(max s 3 - 1)^3)

def slope (lo : Bool) (s : ℝ) : ℝ :=
  if lo then (8/7)/((max s 2 - 1)^2 * (max s 4 - 1)^2)
  else 1/(max s 3 - 1)^4

lemma lead_cont (lo : Bool) : Continuous (lead lo) := by
  have h1 (x : ℝ) : 0 < min (max x 2) 4 - 1 := sub_pos.mpr
    (lt_min (lt_of_lt_of_le (by norm_num) (le_max_right ..)) (by norm_num))
  have h2 (x : ℝ) : 0 < max x 4 - 1 := sub_pos.mpr
    (lt_of_lt_of_le (by norm_num) (le_max_right ..))
  have h3 (x : ℝ) : 0 < max x 3 - 1 := sub_pos.mpr
    (lt_of_lt_of_le (by norm_num) (le_max_right ..))
  cases lo <;> unfold lead <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    fun_prop (disch:=intro x; first | exact (h1 x).ne' | have := h2 x; positivity | have := h3 x; positivity)

lemma slope_cont (lo : Bool) : Continuous (slope lo) := by
  have h (k x : ℝ) (hk : 1 < k) : 0 < max x k - 1 := sub_pos.mpr
    (hk.trans_le (le_max_right ..))
  cases lo <;> unfold slope <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    fun_prop (disch:=intro x; have := h 2 x (by norm_num); have := h 3 x (by norm_num)
                     have := h 4 x (by norm_num); positivity)

lemma lead_upper {s : ℝ} (hs : 3 ≤ s) : lead false s = 1 / (3 * (s-1)^3) := by
  simp [lead,max_eq_left hs]

lemma lead_flat {s : ℝ} (hs : s ≤ 3) : lead false s = 1 / 24 := by
  norm_num [lead,max_eq_right hs]

lemma lead_lower {s : ℝ} (hs : 4 ≤ s) : lead true s = (8/7)*(1 / (3 * (s-1)^3)) := by
  simp only [lead, if_true, max_eq_left hs,max_eq_left (show 2 ≤ s by linarith),min_eq_right hs]
  norm_num

lemma lead_middle {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 4) :
    lead true s = (8/7)*((1/(s-1)-1/3)/9 + 1/81) := by
  norm_num [lead,max_eq_left hs, min_eq_left ht,max_eq_right ht]

lemma slope_upper {s : ℝ} (hs : 3 ≤ s) : slope false s = 1 / (s-1)^4 := by
  simp [slope,max_eq_left hs]

lemma slope_lower {s : ℝ} (hs : 4 ≤ s) : slope true s = (8/7)/(s-1)^4 := by
  simp only [slope,if_true,max_eq_left hs,max_eq_left (show 2 ≤ s by linarith)]
  ring

lemma slope_middle {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 4) :
    slope true s = (8/7)/(9*(s-1)^2) := by
  simp only [slope, if_true, max_eq_left hs,max_eq_right ht]
  ring

lemma lead_floor {s S : ℝ} (hS : 4 ≤ S) (hs : s ≤ S) (lo : Bool) :
    1/(3*S^3) ≤ lead lo s := by
  have hh (a : ℝ) (ha : 2 ≤ a) (ha' : a ≤ 4) :
      1/(3*S^3) ≤ 1/(3*(max s a-1)^3) := by
    have h : 0 < max s a-1 := by linarith [le_max_right s a]
    apply one_div_le_one_div_of_le (by positivity)
    have h' : max s a - 1 ≤ S := by
      linarith [max_le hs (ha'.trans hS)]
    gcongr
  cases lo with
  | false => exact hh 3 (by norm_num) (by norm_num)
  | true =>
    have ha := hh 4 (by norm_num) le_rfl
    have h1 : 0 < min (max s 2) 4 - 1 := sub_pos.mpr
      (lt_min (lt_of_lt_of_le (by norm_num) (le_max_right ..)) (by norm_num))
    have h2 : 1/3 ≤ 1/(min (max s 2) 4 - 1) :=
      one_div_le_one_div_of_le h1 (by linarith [min_le_right (max s 2) 4])
    have hS0 : 0 < S := by linarith
    have h3 : 0 ≤ 1/(3*S^3) := by positivity
    simp only [lead,if_true]
    linarith

lemma cube_drop {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b-a)*(1/b^4) ≤ 1/(3*a^3)-1/(3*b^3) := by
  have hb : 0 < b := ha.trans_le hab
  have hn := mul_nonneg (sq_nonneg (b-a))
    (show 0 ≤ b^2 + 2*a*b + 3*a^2 by positivity)
  field_simp
  linarith only [hn]

lemma slope_drop_large (lo : Bool) {s t : ℝ} (hst : s ≤ t)
    (hs : (if lo then (4:ℝ) else 3) ≤ s) :
    (t-s)*slope lo t ≤ lead lo s - lead lo t := by
  have hh : 3 ≤ s := by split at hs <;> linarith
  have h := cube_drop (a:=s-1) (b:=t-1) (by linarith) (by linarith)
  cases lo with
  | false =>
    rw [slope_upper (hh.trans hst),lead_upper hh,lead_upper (hh.trans hst)]
    linarith
  | true =>
    simp only [if_true] at hs
    rw [slope_lower (hs.trans hst),lead_lower hs,lead_lower (hs.trans hst)]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]

lemma slope_drop_middle {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 4) :
    (t-s)*slope true t ≤ lead true s - lead true t := by
  rw [slope_middle (hs.trans hst) ht,lead_middle hs (hst.trans ht),lead_middle (hs.trans hst) ht]
  have h1 : 0 < s-1 := by linarith
  have h2 : 0 < t-1 := by linarith
  field_simp
  linarith only [sq_nonneg (t-s)]

def startAt (lo : Bool) : ℝ := if lo then 2 else 3

lemma slope_drop (lo : Bool) {s t : ℝ} (hs : startAt lo ≤ s) (hst : s ≤ t) :
    (t-s)*slope lo t ≤ lead lo s - lead lo t := by
  cases lo with
  | false => exact slope_drop_large false hst hs
  | true =>
    change 2 ≤ s at hs
    rcases le_total 4 s with h|h
    · exact slope_drop_large true hst h
    rcases le_total t 4 with ht|ht
    · exact slope_drop_middle hs hst ht
    have h1 := slope_drop_middle hs h le_rfl
    have h2 := slope_drop_large true ht (by norm_num)
    have h3 : slope true t ≤ slope true 4 := by
      rw [slope_lower ht,slope_lower (by norm_num)]
      have h4 : (0:ℝ) < 4-1 := by norm_num
      gcongr
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h)]

end
end BlockSieve

open Filter Finset Real
namespace BlockSieve
noncomputable section

/-- Two short Bernstein expansions of the polynomial on [2,4]. -/
lemma small_poly {y : ℝ} (hy : 2 ≤ y) (hy' : y ≤ 4) :
    0 < 567*(y-1)-8*y^3*(11-2*y) := by
  rcases le_total y 3 with h|h
  · have ha : 0 ≤ y-2 := by linarith
    rcases lt_or_eq_of_le h with h|h
    · have hb : 0 < 3-y := by linarith
      have hpos : 0 < 119*(3-y)^4 + 499*(3-y)^3*(y-2) +
          639*(3-y)^2*(y-2)^2 + 297*(3-y)*(y-2)^3 + 54*(y-2)^4 := by positivity
      linarith only [hpos]
    · subst y; norm_num
  · have ha : 0 ≤ y-3 := by linarith
    rcases lt_or_eq_of_le hy' with h'|h'
    · have hb : 0 < 4-y := by linarith
      have hpos : 0 < 54*(4-y)^4 + 135*(4-y)^3*(y-3) +
          153*(4-y)^2*(y-3)^2 + 221*(4-y)*(y-3)^3 + 165*(y-3)^4 := by positivity
      linarith only [hpos]
    · subst y; norm_num

lemma slope_upper_gap {y : ℝ} (hy : 2 ≤ y) : lead true y / y < 1/y^4 := by
  have h : 0 < y := by linarith
  have h1 : 0 < y-1 := by linarith
  rcases le_total y 4 with hy'|hy'
  · rw [lead_middle hy hy']
    field_simp
    linarith only [small_poly hy hy']
  · rw [lead_lower hy']
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ 3*y)
      (by linarith : 3*y ≤ 4*(y-1)) 3
    field_simp
    linarith only [h3,show 0 < y^3 by positivity]

lemma slope_lower_gap {y : ℝ} (hy : 1 ≤ y) :
    lead false y / y < slope true (y+1) := by
  have h : 0 < y := by linarith
  rcases le_total y 3 with hy'|hy'
  · rw [lead_flat hy', slope_middle (by linarith) (by linarith), add_sub_cancel_right]
    field_simp
    linarith
  · rw [lead_upper hy', slope_lower (by linarith),add_sub_cancel_right]
    have h1 : 0 < y-1 := by linarith
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*y)
      (by linarith : 2*y ≤ 3*(y-1)) 3
    field_simp
    linarith only [h3,show 0 < y^3 by positivity]

lemma start_bounds (lo : Bool) : 2 ≤ startAt lo ∧ startAt lo ≤ 3 := by
  cases lo <;> norm_num [startAt]

lemma slope_gap (lo : Bool) {s : ℝ} (hs : startAt lo ≤ s) :
    lead (!lo) (s-1) / (s-1) < slope lo s := by
  cases lo with
  | false =>
    change 3 ≤ s at hs
    rw [slope_upper hs]
    exact slope_upper_gap (by linarith)
  | true =>
    change 2 ≤ s at hs
    simpa only [sub_add_cancel,Bool.not_true] using slope_lower_gap (show 1 ≤ s-1 by linarith)

lemma slope_uniform {S : ℝ} (hS : 4 ≤ S) (lo : Bool) :
    ∃ δ > (0:ℝ), ∀ s ∈ Set.Icc (startAt lo) S,
      lead (!lo) (s-1)/(s-1) + δ ≤ slope lo s := by
  let f := fun s => slope lo s - lead (!lo) (s-1)/(s-1)
  have hs : ∀ x ∈ Set.Icc (startAt lo) S, 1 < x := by
    intro x hx
    linarith [hx.1,(start_bounds lo).1]
  have hf : ContinuousOn f (Set.Icc (startAt lo) S) :=
    (slope_cont lo).continuousOn.sub (((lead_cont _).comp
      (continuous_id.sub continuous_const)).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn
      (fun x hx => sub_ne_zero.mpr (hs x hx).ne'))
  have hne : (Set.Icc (startAt lo) S).Nonempty :=
    ⟨S,by linarith [(start_bounds lo).2],le_rfl⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  refine ⟨f x,sub_pos.mpr (slope_gap lo hx.1),?_⟩
  intro s hs'
  have h := hmin hs'
  dsimp [f] at h ⊢
  linarith only [h]

end
end BlockSieve

open Filter Finset Real MeasureTheory
namespace BlockSieve
noncomputable section

def front (m : ℕ) (lo : Bool) :=
  if lo then evenLoss (m+1) else oddLoss (m+1)
def prev (m : ℕ) (lo : Bool) :=
  if lo then oddLoss m else evenLoss (m+1)
def errorFn (m : ℕ) (δ : ℝ) (lo : Bool) (s : ℝ) :=
  front m lo s + δ * (lead lo s / s)

lemma front_cont (m : ℕ) (lo : Bool) : ContinuousOn (front m lo) (Set.Ici 1) := by
  cases lo
  · exact odd_cont _
  · exact even_cont _

lemma prev_cont (m : ℕ) (lo : Bool) : ContinuousOn (prev m lo) (Set.Ici 1) := by
  cases lo
  · exact even_cont _
  · exact odd_cont _

lemma err_cont (m : ℕ) (δ : ℝ) (lo : Bool) :
    ContinuousOn (errorFn m δ lo) (Set.Ici 1) :=
  (front_cont m lo).add (continuousOn_const.mul
    ((lead_cont _).continuousOn.div continuousOn_id
      (fun _ hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx))))

lemma err_floor {S s δ : ℝ} (hδ : 0 < δ) (hS : 4 ≤ S) (hs : 1 ≤ s)
    (hs' : s ≤ S) (m : ℕ) (lo : Bool) :
    δ / (3*S^4) ≤ errorFn m δ lo s := by
  have h : 0 ≤ front m lo s := by
    cases lo
    · exact odd_nonneg _ hs
    · exact even_nonneg _ hs
  have hsp : 0 < s := by linarith
  have hS0 : 0 < S := by linarith
  have hp : 0 ≤ lead lo s := le_trans (by positivity) (lead_floor hS hs' lo)
  refine le_add_of_nonneg_of_le h ?_
  calc
    _ = δ * (1/(3*S^3) / S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div₀ hp (lead_floor hS hs' lo) hsp hs') hδ.le

lemma err_nn {s δ : ℝ} (hδ : 0 < δ) (hs : 1 ≤ s) (m : ℕ) (lo : Bool) :
    0 ≤ errorFn m δ lo s := by
  have h : 0 < max s 4 := lt_of_lt_of_le (by linarith) (le_max_left ..)
  exact le_trans (by positivity) (err_floor hδ (le_max_right ..) hs (le_max_left s 4) m lo)

lemma err_plateau {s : ℝ} (hs : 1 ≤ s) (hs3 : s ≤ 3) (m : ℕ) (δ : ℝ) :
    s*(1+errorFn m δ false s) = 3*(1+errorFn m δ false 3) := by
  have h : s ≠ 0 := by linarith
  simp only [errorFn,front,Bool.false_eq_true,if_false,lead_flat hs3,lead_flat (le_refl (3:ℝ))]
  have hi : s*(δ*(1/24/s)) = δ*(1/24) := by field_simp
  linarith only [hi,odd_plateau (m+1) hs hs3]

lemma front_diff (lo : Bool) (m : ℕ) {s t : ℝ} (hs : startAt lo ≤ s) (hst : s ≤ t) :
    s * front m lo s - t * front m lo t = ∫ x in s..t, prev m lo (x-1) := by
  cases lo
  · exact odd_diff _ hs hst
  · exact even_diff _ hs hst

lemma front_prev {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hm : ∀ s : ℝ, 1 ≤ s → oddLoss (m+1) s ≤ oddLoss m s + ε)
    (lo : Bool) {s : ℝ} (hs : 1 ≤ s) :
    front m (!lo) s ≤ prev m lo s + ε := by
  cases lo <;> simp only [front,prev,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false]
  · exact le_add_of_nonneg_right hε.le
  · exact hm s hs

lemma close_by {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 1)) (S : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ u > (0:ℝ), ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ S → y-x ≤ u →
      f x ≤ f y + η ∧ f y ≤ f x + η := by
  have hc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.mono (show Set.Icc 1 S ⊆ Set.Ici 1 from Set.Icc_subset_Ici_self))
  obtain ⟨u,hu,h⟩ := Metric.uniformContinuousOn_iff.mp hc η hη
  refine ⟨u/2,by positivity,?_⟩
  intro x y hx hxy hy h'
  have hdist : dist x y < u := by rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)];linarith
  have hh := h x ⟨hx,hxy.trans hy⟩ y ⟨hx.trans hxy,hy⟩ hdist
  rw [Real.dist_eq,abs_lt] at hh
  constructor <;> linarith

lemma front_drop {lo : Bool} {m : ℕ} {s t η : ℝ} (hs : startAt lo ≤ s) (hst : s ≤ t)
    (h : ∀ x ∈ Set.Icc s t, prev m lo (t-1) ≤ prev m lo (x-1)+η) :
    (t-s)*(prev m lo (t-1)-η) ≤ s * front m lo s - t * front m lo t := by
  rw [front_diff lo m hs hst]
  have hi : IntervalIntegrable (fun x => prev m lo (x-1)) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hst]
    refine (prev_cont m lo).comp (continuous_id.sub continuous_const).continuousOn ?_
    intro x hx
    exact Set.mem_Ici.mpr (by show 1 ≤ x-1; linarith [hx.1,(start_bounds lo).1])
  have hm := intervalIntegral.integral_mono_on hst
    (intervalIntegrable_const (c:=prev m lo (t-1)-η)) hi
    (fun x hx => sub_le_iff_le_add.mpr (h x hx))
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hm

/-- A fixed mesh works on the entire compact range of relative levels. -/
lemma err_drop {S δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (lo : Bool) (m : ℕ)
    (hm : ∀ s : ℝ, 1 ≤ s → oddLoss (m+1) s ≤ oddLoss m s + η)
    (hg : ∀ t ∈ Set.Icc (startAt lo) S, δ*(lead (!lo) (t-1)/(t-1)) + 4*η ≤ δ*slope lo t) :
    ∃ u > (0:ℝ), ∀ s t : ℝ, startAt lo ≤ s → s ≤ t → t ≤ S → t-s ≤ u →
      (t-s)*(errorFn m δ (!lo) (s-1)+η) ≤ s*errorFn m δ lo s - t*errorFn m δ lo t := by
  obtain ⟨a,ha,hp⟩ := close_by (prev_cont m lo) S hη
  obtain ⟨b,hb,he⟩ := close_by (err_cont m δ (!lo)) S hη
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro s t hs hst ht hu
  obtain ⟨h1,h2⟩ := le_min_iff.mp hu
  have hs2 : 2 ≤ s := (start_bounds lo).1.trans hs
  have ht2 := hs2.trans hst
  have h3 := front_drop (m:=m) (η:=η) hs hst (fun x hx =>
    (hp (x-1) (t-1) (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith) (by linarith [hx.1])).2)
  have h4 := (he (s-1) (t-1) (by linarith) (by linarith) (by linarith) (by linarith)).1
  have h5 : errorFn m δ (!lo) (s-1)+η ≤ prev m lo (t-1)-η + δ*slope lo t := by
    unfold errorFn at h4
    unfold errorFn
    linarith only [h4,front_prev hη hm lo (show 1 ≤ t-1 by linarith),hg t ⟨hs.trans hst,ht⟩]
  have heq (v : ℝ) (hv : 2 ≤ v) :
      v * errorFn m δ lo v = v * front m lo v + δ * lead lo v := by
    have hv0 : 0 < v := by linarith
    unfold errorFn
    field_simp
  rw [heq s hs2,heq t ht2]
  linarith only [h3,mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hst),
    mul_le_mul_of_nonneg_left (slope_drop lo hs hst) hδ.le]

end
end BlockSieve

open Finset Filter Real CrossSieve
namespace BlockSieve
noncomputable section

lemma mesh_cost {s h a b c e η M : ℝ} (hs : 2 ≤ s) (hh : 0 < h) (hh1 : h ≤ 1)
    (hM : 0 ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hc0 : 0 ≤ c)
    (hsmall : h*(5+5*M) ≤ η)
    (hd : h*(b+η) ≤ s*e-(s+h)*a) :
    stepCost ((s+h)/s) a b c ≤ e := by
  have hs0 : 0 < s := by linarith
  let R := (s+h)/s
  have hR : R ≤ 2 := (div_le_iff₀ hs0).mpr (by linarith)
  have hk : b + 1 + 2*R*(1+c) ≤ 5+5*M := by
    linarith only [hb,hc,mul_le_mul_of_nonneg_right hR (by linarith : 0 ≤ 1+c)]
  have he : h/s * (b+1+2*R*(1+c)) ≤ η := by
    refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ h/s)).trans ?_
    exact (mul_le_mul_of_nonneg_right (div_le_self hh.le (by linarith))
      (by positivity : 0 ≤ 5+5*M)).trans hsmall
  have heq : s * stepCost R a b c =
      (s+h)*a + h * (b + h/s*(b+1+2*R*(1+c))) := by
    unfold stepCost R
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hs0
  rw [heq]
  linarith only [hd,mul_le_mul_of_nonneg_left he hh.le]

lemma large_index {δ : ℝ} (hδ : 0 < δ) :
    ∃ i : ℕ, 56 ≤ i ∧ ∀ lo : Bool, loss lo i ≤ δ/(3*((i:ℝ)+1)^4) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num : (0:ℝ) ≤ 7/8)
      (by norm_num)
  have hh := h.eventually (gt_mem_nhds (show 0 < δ by exact hδ))
  obtain ⟨n,hn,h'⟩ := (eventually_ge_atTop 57 |>.and hh).exists
  refine ⟨n+56, by omega, ?_⟩
  intro lo
  have hn' : (57:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < ((n:ℝ)+56+1) := by positivity
  change (n:ℝ)^4 * (7/8:ℝ)^n < δ at h'
  unfold loss errQ
  rw [if_neg (by omega : ¬ n+56 < 56),Nat.add_sub_cancel]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  have hpow := pow_le_pow_left₀ hr.le (by linarith : (n:ℝ)+56+1 ≤ 2*n) 4
  linarith only [h',hδ,mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (7/8:ℝ)^n)]

end
end BlockSieve

open Finset Filter Real CrossSieve
namespace BlockSieve
noncomputable section

/-- All the real-variable information needed for a finite sieve. -/
structure Certificate (ε : ℝ) where
  i : ℕ
  E : Bool → ℝ → ℝ
  h : ℝ
  hi : 56 ≤ i
  hh : 0 < h
  hh1 : h ≤ 1
  target : 1 + E false 2 ≤ exp eulerMascheroniConstant + ε
  nn : ∀ lo s, 1 ≤ s → 0 ≤ E lo s
  floor : ∀ lo s, 1 ≤ s → s ≤ (i:ℝ)+1 → loss lo i ≤ E lo s
  drop : ∀ s, 1 ≤ s → s ≤ 3 → s * (1+E false s) = 3*(1+E false 3)
  step : ∀ lo s, startAt lo ≤ s → s ≤ i →
    stepCost ((s+h)/s) (E lo (s+h)) (E (!lo) (s-1)) (E false (max 1 (s-2))) ≤ E lo s

lemma large_bound {S : ℝ} (hS : 4 ≤ S) (m : ℕ) (δ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ lo s, 1 ≤ s → s ≤ S → errorFn m δ lo s ≤ M := by
  have hc (lo : Bool) := (err_cont m δ lo).mono
    (show Set.Icc 1 S ⊆ Set.Ici 1 from Set.Icc_subset_Ici_self)
  have hne : (Set.Icc (1:ℝ) S).Nonempty := ⟨S,by linarith,le_rfl⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn hne (hc true)
  obtain ⟨b,_,hb⟩ := isCompact_Icc.exists_isMaxOn hne (hc false)
  refine ⟨max (max (errorFn m δ true a) (errorFn m δ false b)) 0,le_max_right ..,?_⟩
  intro lo s hs ht
  cases lo
  · exact ((hb (show s ∈ Set.Icc 1 S from ⟨hs,ht⟩)).trans (le_max_right ..)).trans (le_max_left ..)
  · exact ((ha (show s ∈ Set.Icc 1 S from ⟨hs,ht⟩)).trans (le_max_left ..)).trans (le_max_left ..)

lemma select_slack {S δ : ℝ} (hS : 4 ≤ S) (hδ : 0 < δ) :
    ∃ η > (0:ℝ), ∀ lo, ∀ t ∈ Set.Icc (startAt lo) S,
      δ*(lead (!lo) (t-1)/(t-1)) + 4*η ≤ δ*slope lo t := by
  obtain ⟨a,ha,hu⟩ := slope_uniform hS false
  obtain ⟨b,hb,hl⟩ := slope_uniform hS true
  refine ⟨δ*min a b/4,by positivity,?_⟩
  intro lo t ht
  cases lo
  · linarith only [mul_le_mul_of_nonneg_left (hu t ht) hδ.le,
      mul_le_mul_of_nonneg_left (min_le_left a b) hδ.le]
  · linarith only [mul_le_mul_of_nonneg_left (hl t ht) hδ.le,
      mul_le_mul_of_nonneg_left (min_le_right a b) hδ.le]

lemma make_certificate (hL : IntegralInput) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Certificate ε) := by
  obtain ⟨i,hi,hi'⟩ := large_index hε
  let S := (i:ℝ)+1
  have hiR : (56:ℝ) ≤ i := by exact_mod_cast hi
  have hS : 4 ≤ S := by unfold S; linarith
  obtain ⟨η,hη,hsl⟩ := select_slack hS hε
  obtain ⟨m,hm⟩ := small_tail hL hη
  obtain ⟨a,ha,hup⟩ := err_drop hε hη false m hm (hsl false)
  obtain ⟨b,hb,hlo⟩ := err_drop hε hη true m hm (hsl true)
  obtain ⟨M,hM,hbnd⟩ := large_bound hS m ε
  let h := min (min a b) (min 1 (η/(5+5*M)))
  have hh : 0 < h := by unfold h; positivity
  have hh1 : h ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hsmall : h*(5+5*M) ≤ η := (le_div_iff₀ (by positivity : 0 < 5+5*M)).mp
    ((min_le_right ..).trans (min_le_right ..))
  refine ⟨⟨i,errorFn m ε,h,hi,hh,hh1,?_,fun lo s hs => err_nn hε hs m lo,
    fun lo s hs ht => (hi' lo).trans (err_floor hε hS hs ht m lo),
    fun s hs ht => err_plateau hs ht m ε,?_⟩⟩
  · change 1 + (oddLoss (m+1) 2 + ε * (lead false 2 / 2)) ≤ _
    rw [lead_flat (by norm_num)]
    linarith only [odd_target hL (m+1),hε]
  intro lo s hs hsi
  have hs2 : 2 ≤ s := (start_bounds lo).1.trans hs
  have hs' : s+h ≤ S := by unfold S; linarith
  have hsm : max 1 (s-2) ≤ S := max_le (by linarith) (by linarith)
  refine mesh_cost hs2 hh hh1 hM (hbnd _ (s-1) (by linarith) (by linarith))
    (hbnd false _ (le_max_left ..) hsm) (err_nn hε (le_max_left ..) m false) hsmall ?_
  have heq : s+h-s = h := by ring
  cases lo
  · have h' : h ≤ a := (min_le_left ..).trans (min_le_left ..)
    simpa only [heq] using hup s (s+h) hs (by linarith) hs' (by linarith)
  · have h' : h ≤ b := (min_le_left ..).trans (min_le_right ..)
    simpa only [heq] using hlo s (s+h) hs (by linarith) hs' (by linarith)

end
end BlockSieve

open Finset Real
namespace CrossSieve
noncomputable section

/-- Passing to a subset of primes can only reduce the density ratio. -/
lemma restrict_ratio {u v s : Finset ℕ} (hu : u ⊆ v) (hs : s ⊆ v)
    (hv : ∀ p ∈ v, 2 < p) {r : ℝ} (h : V u ≤ r * V v) :
    V (s ∩ u) ≤ r * V s := by
  have hsu : s ∪ u ⊆ v := union_subset hs hu
  have hv0 : 0 < V v := by
    apply prod_pos
    intro p hp
    have hp' : (2:ℝ) < p := by exact_mod_cast hv p hp
    unfold frequency
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith))
  have hle : V v ≤ V (s ∪ u) :=
    prod_le_prod_of_subset_of_le_one hsu
      (fun p hp => sub_nonneg.mpr (frequency_mem (hv p hp)).2)
      (fun p hp _ => sub_le_self _ (frequency_mem (hv p hp)).1)
  apply le_of_mul_le_mul_left _ hv0
  calc
    _ ≤ V (s ∪ u) * V (s ∩ u) := mul_le_mul_of_nonneg_right hle
      (V_nonneg fun p hp => hv p (hs (mem_inter.mp hp).1))
    _ = V s * V u := prod_union_inter
    _ ≤ V s * (r * V v) := mul_le_mul_of_nonneg_left h (V_nonneg fun p hp => hv p (hs hp))
    _ = _ := by ring

lemma main_ratio {i : ℕ} (hi : 8 ≤ i) {T : ℝ} (hT : 100 ≤ T)
    (h : shorten i T * V (logPrimes (shorten i T)) ≤ 10001/10000 * (T * V (logPrimes T))) :
    V (logPrimes (shorten i T)) ≤ rho i * V (logPrimes T) := by
  have hj : 0 < widthIndex i := lt_of_lt_of_le (by norm_num) (index_bounds hi).1
  have hx : 0 < shorten i T := by linarith [(shorten_bounds hi hT).1]
  apply le_of_mul_le_mul_left _ hx
  refine h.trans (le_of_eq ?_)
  rw [rho_formula, Nat.cast_min, Nat.cast_ofNat]
  change 10001/10000 * (T * V (logPrimes T)) =
    (widthIndex i * T / (widthIndex i + 1)) *
      (10001/10000 * (widthIndex i + 1) / widthIndex i * V (logPrimes T))
  field_simp

/-- Terminal weights at any index, with one constant independent of T. -/
theorem terminal_weights :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → ∀ lo i, 8 ≤ i →
      Nonempty (Weight lo (logPrimes T) (capacity C T i) (loss lo i * V (logPrimes T))) := by
  obtain ⟨A,hA,hscale⟩ := product_scale
  let C := ∑ p ∈ logPrimes (2*A), log (p:ℝ)
  have gen : ∀ n : ℕ, ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ s ⊆ logPrimes T, ∀ lo i,
      (lo = false → 8 ≤ i) →
      Nonempty (Weight lo s (capacity C T i) (loss lo i * V s)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T ht htn s
      induction s using Finset.strongInductionOn with
      | _ s inner =>
        intro hs lo i hi
        have hp : ∀ p ∈ s, 2 < p := fun p h => (mem_logPrimes.mp (hs h)).2.1
        have hpos := V_nonneg hp
        by_cases hsmall : T ≤ 2*A
        · have hsum : ∑ p ∈ s, log (p:ℝ) ≤ C :=
            sum_le_sum_of_subset_of_nonneg (hs.trans (logPrimes_mono hsmall))
              (fun p _ _ => log_natCast_nonneg p)
          have hcap : C ≤ capacity C T i := le_add_of_nonneg_left (by positivity)
          exact ⟨(exactWeight lo s _ (hsum.trans hcap)).weaken le_rfl
            (mul_nonneg (loss_nonneg lo i) hpos)⟩
        by_cases hzero : lo = true ∧ i ≤ 16
        · obtain ⟨rfl, hi'⟩ := hzero
          rw [initial_loss hi', one_mul]
          exact ⟨zeroLower s _⟩
        have hi' : 8 ≤ i := by
          cases lo with
          | false => exact hi rfl
          | true => have h : ¬ i ≤ 16 := fun h => hzero ⟨rfl, h⟩
                    omega
        have hl : lo = true → 16 < i := fun h => by
          by_contra! h'
          exact hzero ⟨h,h'⟩
        have hT : 100 ≤ T := by linarith
        have hu := shorten_bounds hi' hT
        let U := shorten i T
        have huA : A ≤ U := by unfold U; linarith [hu.1]
        have huT : U ≤ T := by unfold U; linarith [hu.2]
        have hn : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
        have hun : U ≤ ((n-1:ℕ):ℝ) := by
          rw [Nat.cast_sub hn, Nat.cast_one]
          unfold U; linarith [hu.2]
        have hbase := ih (n-1) (by omega) U (by linarith) hun (s ∩ logPrimes U)
          inter_subset_right lo (i+1) (by omega)
        have hr := main_ratio hi' hT ((hscale T (by linarith)).2 U huA)
        refine promote hi' hl inter_subset_left hp ht
          (fun p h => (mem_logPrimes.mp (hs h)).2.2)
          (restrict_ratio (logPrimes_mono huT) hs (fun p h => (mem_logPrimes.mp h).2.1) hr)
          hbase ?_
        intro t hts hcard
        have hlt : t ⊂ s := ⟨hts, fun h => (not_le.mpr hcard) (card_le_card h)⟩
        refine inner t hlt (hts.trans hs) (!lo) (i-8) ?_
        intro h
        have hlo : lo = true := by cases lo <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true]
        have := hl hlo
        omega
  refine ⟨C, sum_nonneg fun p _ => log_natCast_nonneg p, fun T ht lo i hi => ?_⟩
  exact gen ⌈T⌉₊ T ht (Nat.le_ceil T) (logPrimes T) Subset.rfl lo i (fun _ => hi)

end
end CrossSieve

open Finset Filter Real CrossSieve Topology
namespace BlockSieve
noncomputable section

lemma prime_large (T : ℝ) (p : ℕ) (hp : p ∈ logPrimes T) : 2 < p :=
  (mem_logPrimes.mp hp).2.1

lemma relative {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    Tendsto (fun x : ℝ => V (logPrimes (u*x)) / V (logPrimes (t*x))) atTop (𝓝 (t/u)) := by
  obtain ⟨c,hc,h⟩ := scaled_limit
  have hc0 : c ≠ 0 := by linarith
  have hlim (a : ℝ) (ha : 0 < a) :
      Tendsto (fun x : ℝ => (a*x)*V (logPrimes (a*x))) atTop (𝓝 c) :=
    h.comp (tendsto_id.const_mul_atTop ha)
  have hrat := ((hlim u hu).div (hlim t ht) hc0).mul_const (t/u)
  rw [div_self hc0,one_mul] at hrat
  refine hrat.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Pi.div_apply]
  have hV := vpos (prime_large (t*x))
  field_simp

lemma room {f : ℝ × ℝ → ℝ} (hf : Continuous f) {r E : ℝ} (hr : f (r,0) ≤ E)
    {R : ℝ → ℝ} (hR : Tendsto R atTop (𝓝 r)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η > (0:ℝ), ∀ᶠ x : ℝ in atTop, f (R x,η) ≤ E+ζ := by
  have h0 : Tendsto (fun z : ℝ => f (r,z)) (𝓝[>] (0:ℝ)) (𝓝 (f (r,0))) :=
    ((hf.comp (continuous_const.prodMk continuous_id)).continuousWithinAt)
  have he := h0.eventually (gt_mem_nhds (by linarith : f (r,0) < E+ζ))
  obtain ⟨η,hη,h⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and he).exists
  refine ⟨η,hη,?_⟩
  have h1 : Tendsto (fun x => f (R x,η)) atTop (𝓝 (f (r,η))) :=
    hf.continuousAt.tendsto.comp (hR.prodMk_nhds tendsto_const_nhds)
  exact h1.eventually (ge_mem_nhds h)

/-- The scale parameter x will be log Y. The constant b reserves space in
the modulus for the terminal weights. The error multiplier is independent
of the scale and of the input sample. -/
def valid (lo : Bool) (s t b E : ℝ) : Prop :=
  ∀ ζ > (0:ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
    estimate lo (logPrimes (t*x)) ((s*t+b)*x) (E+ζ) K

lemma terminal {ε b s t : ℝ} (c : Certificate ε) (lo : Bool)
    (hs : 1 ≤ s) (hs' : s ≤ (c.i:ℝ)+1) (ht : 0 < t)
    (h : (c.i:ℝ)/4*t < s*t+b) :
    valid lo s t b (c.E lo s) := by
  intro ζ hζ
  obtain ⟨C,hC,h⟩ := terminal_weights
  have h1 : 0 < s*t+b-(c.i:ℝ)/4*t := by linarith
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop h1).eventually_ge_atTop (2*C)] with x hx hX
  obtain ⟨w⟩ := h (t*x) (mul_nonneg ht.le hx) lo c.i (by have := c.hi; omega)
  have hb : capacity C (t*x) c.i ≤ (s*t+b)*x/2 := by
    unfold capacity
    change 2*C ≤ (s*t+b-(c.i:ℝ)/4*t)*x at hX
    linarith only [hX]
  exact estimate.relax (estimate.half w hb) (prime_large _) le_rfl
    ((c.floor lo s hs hs').trans (le_add_of_nonneg_right hζ.le)) le_rfl

lemma valid.drop {s t u b a E : ℝ} (ht : 0 < t) (hu : 0 < u) (hut : u ≤ t)
    (hst : 3*u = s*t) (h : valid false 3 u b a)
    (hE : (t/u)*(1+a)-1 ≤ E) :
    valid false s t b E := by
  intro ζ hζ
  obtain ⟨η,hη,hcost⟩ := room (f:=fun p => p.1*(1+(a+p.2))-1)
    (by fun_prop) (by simpa only [add_zero] using hE) (relative hu ht) hζ
  obtain ⟨K,hK,he⟩ := h η hη
  refine ⟨K,hK,?_⟩
  filter_upwards [he,hcost,eventually_gt_atTop (0:ℝ)] with x hx hx' hx0
  rw [hst] at hx
  exact estimate.relax (hx.drop (prime_large (t*x)) (logPrimes_mono (mul_le_mul_of_nonneg_right hut hx0.le)) rfl)
    (prime_large _) le_rfl hx' le_rfl

end
end BlockSieve

open Finset Filter Real CrossSieve Topology
namespace BlockSieve
noncomputable section

lemma valid.band {lo : Bool} {t u b s s' a d c E : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hut : u ≤ t) (hb : 0 < b)
    (hs : startAt lo ≤ s) (hst : s'*u = s*t) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (base : valid lo s' u b a)
    (one : valid (!lo) (s-1) u b d)
    (two : valid false (max 1 (s-2)) u b c)
    (cost : stepCost (t/u) a d c ≤ E) :
    valid lo s t b E := by
  intro ζ hζ
  let f := fun p : ℝ × ℝ => stepCost p.1 (a+p.2) (d+p.2) (c+p.2)
  have hf : Continuous f := by unfold f stepCost; fun_prop
  obtain ⟨η,hη,he⟩ := room hf (by simpa only [f,add_zero] using cost) (relative hu ht) hζ
  obtain ⟨Ka,hKa,ha⟩ := base η hη
  obtain ⟨Kb,hKb,ho⟩ := one η hη
  obtain ⟨Kc,hKc,h₂⟩ := two η hη
  refine ⟨Ka+Kb+2*Kc,by positivity,?_⟩
  filter_upwards [ha,ho,h₂,he,eventually_gt_atTop (0:ℝ)] with x hxa hxo hxt hxe hx
  rw [hst] at hxa
  let v := logPrimes (t*x)
  let w := logPrimes (u*x)
  let P := v \ w
  have hw : w ⊆ v := logPrimes_mono (mul_le_mul_of_nonneg_right hut hx.le)
  have heq : P ∪ w = v := sdiff_union_of_subset hw
  have hdis : Disjoint P w := sdiff_disjoint
  have hp : ∀ p ∈ P, log (p:ℝ) ≤ t*x :=
    fun p h => (mem_logPrimes.mp (mem_sdiff.mp h).1).2.2
  have hs2 := (start_bounds lo).1.trans hs
  have hlev : 2*(t*x) ≤ (s*t+b)*x := by
    linarith only [mul_le_mul_of_nonneg_right hs2 (mul_pos ht hx).le, mul_pos hb hx]
  have hB : ((s-1)*u+b)*x ≤ (s*t+b)*x-t*x := by
    linarith only [mul_le_mul_of_nonneg_left hut (mul_nonneg
      (by linarith : 0 ≤ s-1) hx.le)]
  refine estimate.relax (B:=(s*t+b)*x) ?_ (prime_large _) le_rfl hxe le_rfl
  refine estimate.extend (prime_large _) hdis heq hp (mul_pos ht hx).le rfl
    (add_nonneg hd hη.le) (add_nonneg hc hη.le) hKc hlev hB hxa hxo
    (L:=(max 1 (s-2)*u+b)*x) ?_
  intro hlo
  have hs3 : 3 ≤ s := by rw [hlo] at hs; exact hs
  refine ⟨?_,?_,hxt⟩
  · linarith only [mul_le_mul_of_nonneg_right hs3 (mul_pos ht hx).le, mul_pos hb hx]
  · rw [max_eq_right (by linarith : 1 ≤ s-2)]
    linarith only [mul_le_mul_of_nonneg_left hut (mul_nonneg
      (by linarith : 0 ≤ s-2) hx.le)]

end
end BlockSieve

open Finset Filter Real CrossSieve Topology
namespace BlockSieve
noncomputable section

def initial (lo : Bool) : ℝ := if lo then 2 else 1

lemma init_lower {s : ℝ} {lo : Bool} (hs : initial lo ≤ s) : 1 ≤ s := by
  cases lo <;> norm_num [initial] at hs <;> linarith

lemma init_child (lo : Bool) : initial (!lo) = startAt lo - 1 := by
  cases lo <;> norm_num [initial,startAt]

namespace Certificate
variable {ε b : ℝ} (c : Certificate ε)

def covered (b L : ℝ) : Prop :=
  ∀ lo s t, initial lo ≤ s → s ≤ (c.i:ℝ)+1 → 0 < t → t ≤ L → valid lo s t b (c.E lo s)

lemma extend_below {L : ℝ} (h : ∀ lo s t, startAt lo ≤ s → s ≤ (c.i:ℝ)+1 →
    0 < t → t ≤ L → valid lo s t b (c.E lo s)) :
    c.covered b L := by
  intro lo s t hs hsi ht htL
  by_cases hact : startAt lo ≤ s
  · exact h lo s t hact hsi ht htL
  have hfalse : lo = false := by cases lo <;> simp_all only [initial,startAt,if_true,
    Bool.false_eq_true,if_false,not_true_eq_false]
  subst lo
  have hs1 := init_lower hs
  have hs3 : s ≤ 3 := le_of_not_ge hact
  let u := s*t/3
  have hu : 0 < u := by unfold u; have : 0 < s := by linarith
                        positivity
  have hut : u ≤ t := by unfold u; nlinarith
  have hu3 : 3*u = s*t := by unfold u; ring
  have hi : 56 ≤ (c.i:ℝ) := by exact_mod_cast c.hi
  have ha := h false 3 u le_rfl (by linarith) hu (hut.trans htL)
  apply valid.drop ht hu hut hu3 ha
  have hr : t/u = 3/s := by
    have hs0 : 0 < s := by linarith
    unfold u
    field_simp
  rw [hr,sub_le_iff_le_add,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < s)]
  linarith only [c.drop s hs1 hs3]

lemma next {L : ℝ} (hb : 0 < b) (hl : 0 < L) (hprev : c.covered b L) :
    c.covered b (L * (1+c.h/c.i)) := by
  apply c.extend_below
  intro lo s t hs hsi ht htL
  have hs2 := (start_bounds lo).1.trans hs
  have hs0 : 0 < s := by linarith
  have hh := c.hh
  have hi : 56 ≤ (c.i:ℝ) := by exact_mod_cast c.hi
  have hi0 : 0 < (c.i:ℝ) := by linarith
  rcases le_total (c.i:ℝ) s with hs'|hs'
  · apply terminal c lo (by linarith) hsi ht
    linarith only [hb,mul_le_mul_of_nonneg_right hs' ht.le,mul_pos hi0 ht]
  let u := s*t/(s+c.h)
  have hu : 0 < u := by unfold u; positivity
  have hut : u ≤ t := by
    unfold u
    rw [div_le_iff₀ (by positivity : 0 < s+c.h)]
    nlinarith
  have huL : u ≤ L := by
    have hv : c.h/(c.i:ℝ) ≤ c.h/s := div_le_div_of_nonneg_left hh.le hs0 hs'
    have ht' := htL.trans (mul_le_mul_of_nonneg_left (add_le_add_right hv 1) hl.le)
    unfold u
    rw [div_le_iff₀ (by positivity : 0 < s+c.h)]
    calc
      _ ≤ s*(L*(1+c.h/s)) := mul_le_mul_of_nonneg_left ht' hs0.le
      _ = _ := by field_simp
  have ha := hprev lo (s+c.h) u
    (by cases lo <;> norm_num [initial] <;> linarith)
    (by linarith [c.hh1]) hu huL
  have ho := hprev (!lo) (s-1) u (by rw [init_child]; linarith) (by linarith) hu huL
  have hc := hprev false (max 1 (s-2)) u (le_max_left ..)
    (max_le (by linarith) (by linarith)) hu huL
  have hst : (s+c.h)*u = s*t := by unfold u; field_simp
  have hr : t/u = (s+c.h)/s := by unfold u; field_simp
  refine valid.band ht hu hut hb hs hst (c.nn _ _ (by linarith)) (c.nn _ _ (le_max_left ..))
    ha ho hc ?_
  rw [hr]
  exact c.step lo s hs hs'

/-- Start from the range in which the entire remaining support fits on
either side of a split. Each induction step enlarges that range by a
fixed factor strictly greater than one. -/
lemma all (hb : 0 < b) (lo : Bool) {s t : ℝ} (hs : initial lo ≤ s)
    (hsi : s ≤ (c.i:ℝ)+1) (ht : 0 < t) : valid lo s t b (c.E lo s) := by
  let r := 1+c.h/c.i
  have hi : (56:ℝ) ≤ c.i := by exact_mod_cast c.hi
  have hi0 : 0 < (c.i:ℝ) := by linarith
  have hr : 1 < r := by
    have h1 := div_pos c.hh hi0
    unfold r
    linarith
  have hr0 : 0 < r := by linarith
  have h0 : 0 < b/c.i := by positivity
  have gen (n : ℕ) : c.covered b (b/c.i*r^n) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      intro dir y a hy hy' ha he
      have hy1 := init_lower hy
      apply terminal c dir hy1 hy' ha
      have hle := (le_div_iff₀ hi0).mp he
      linarith only [hle,hb,mul_pos ha (show 0 < y by linarith)]
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      exact c.next hb (by positivity) ih
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/(b/c.i)) hr
  exact gen n lo s t hs hsi ht (by
    rw [mul_comm]
    exact ((div_lt_iff₀ h0).mp hn).le)

end Certificate

theorem block_sieve (hL : IntegralInput) {t b ε : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
      estimate false (logPrimes (t*x)) ((2*t+b)*x)
        (exp eulerMascheroniConstant + ε - 1) K := by
  obtain ⟨c⟩ := make_certificate hL (half_pos hε)
  have hi : (56:ℝ) ≤ c.i := by exact_mod_cast c.hi
  obtain ⟨K,hK,h⟩ := c.all hb false (s:=2) (by norm_num [initial]) (by linarith)
    ht (ε/2) (half_pos hε)
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with x hx
  exact estimate.relax hx (prime_large _) le_rfl (by linarith only [c.target]) le_rfl

end
end BlockSieve

open Filter Finset Real
namespace CrossSieve
noncomputable section

-- Transfer to prime counts adapted from the Brun sieve in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-511808.R1.H1.lean (via LTS Wiki)
def modulus (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

lemma modulus_factors {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (modulus t).primeFactors = t :=
  Nat.primeFactors_prod ht

lemma modulus_squarefree {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    Squarefree (modulus t) := by
  refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (ht p hp).squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (ht p hp) (ht q hq)).mpr hpq

lemma modulus_odd {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime ∧ 2 < p) :
    Odd (modulus t) := by
  have hn := (modulus_squarefree (fun p hp => (ht p hp).1)).ne_zero
  have he := modulus_factors (fun p hp => (ht p hp).1)
  apply Nat.not_even_iff_odd.mp
  rw [even_iff_two_dvd]
  intro hd
  have hh : 2 ∈ (modulus t).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩
  rw [he] at hh
  exact (lt_irrefl 2) (ht 2 hh).2

lemma modulus_dvd_iff {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    modulus t ∣ m ↔ ∀ p ∈ t, p ∣ m := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q => q) hp).trans h
  · intro h
    have hh : t ⊆ m.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨ht p hp, h p hp, hm⟩
    exact (prod_dvd_prod_of_subset _ _ (fun p => p) hh).trans (Nat.prod_primeFactors_dvd m)

lemma modulus_totient {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, frequency p = 1 / ((modulus t).totient : ℝ) := by
  have hs := modulus_squarefree ht
  have hφ : (modulus t).totient = ∏ p ∈ t, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, modulus_factors ht]
  rw [hφ, Nat.cast_prod]
  calc
    _ = ∏ p ∈ t, 1 / (((p - 1 : ℕ) : ℝ)) := by
      exact prod_congr rfl fun p hp => by
        simp [frequency, Nat.cast_sub (ht p hp).one_lt.le]
    _ = _ := by rw [prod_div_distrib]; simp

lemma modulus_log {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    log (modulus t : ℝ) = ∑ p ∈ t, log (p : ℝ) := by
  unfold modulus
  rw [Nat.cast_prod, log_prod]
  exact fun p hp => by exact_mod_cast (ht p hp).ne_zero

end
end CrossSieve

open Finset Real CrossSieve
namespace BlockSieve
noncomputable section

/-- The signed indicator of the product of a single set of primes. -/
def term (t : Finset ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d => if d = modulus t ∧ d ≠ 0 then (-1:ℂ)^t.card else 0, by simp⟩

def packet (C : Family) : ArithmeticFunction ℂ := ∑ t ∈ C, term t

lemma term_apply (t : Finset ℕ) (d : ℕ) :
    term t d = if d = modulus t ∧ d ≠ 0 then (-1:ℂ)^t.card else 0 := rfl

lemma packet_apply (C : Family) (d : ℕ) : packet C d = ∑ t ∈ C, term t d := by
  unfold packet
  induction C using Finset.induction_on with
  | empty => simp
  | insert t C ht ih => rw [sum_insert ht,sum_insert ht,ArithmeticFunction.add_apply,ih]

lemma term_mul {u v : Finset ℕ} (h : Disjoint u v) :
    term (u ∪ v) = term u * term v := by
  have he : modulus (u ∪ v) = modulus u * modulus v := prod_union h
  ext n
  rw [ArithmeticFunction.mul_apply, term_apply, he, card_union_of_disjoint h]
  by_cases hn : n = modulus u * modulus v ∧ n ≠ 0
  · have hm : (modulus u,modulus v) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨hn.1.symm,hn.2⟩
    have hu : modulus u ≠ 0 := by
      intro hh
      exact hn.2 (by rw [hn.1,hh,zero_mul])
    have hv : modulus v ≠ 0 := by
      intro hh
      exact hn.2 (by rw [hn.1,hh,mul_zero])
    rw [if_pos hn, sum_eq_single_of_mem _ hm, pow_add]
    · simp [term_apply,hu,hv]
    · rintro ⟨a,b⟩ _ hn'
      simp only [term_apply]
      split_ifs with ha hb
      · exact (hn' (Prod.ext ha.1 hb.1)).elim
      all_goals simp
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    rintro ⟨a,b⟩ hm
    obtain ⟨he',hne⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    simp only [term_apply]
    split_ifs with ha hb
    · exact (hn ⟨he'.symm.trans (congrArg₂ (· * ·) ha.1 hb.1),hne⟩).elim
    all_goals simp

lemma rectangle_inj {a b : Finset ℕ} {L R : Family} {x y : ℝ}
    (hd : Disjoint a b) (hl : bounded a x L) (hr : bounded b y R) :
    Set.InjOn (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) ↑(L ×ˢ R) := by
  have hl' (u v : Finset ℕ) (hu : u ∈ L) (hv : v ∈ R) :
      a ∩ (u ∪ v) = u := by
    rw [inter_union_distrib_left, inter_eq_right.mpr (hl u hu).1,
      disjoint_iff_inter_eq_empty.mp (hd.mono_right (hr v hv).1), union_empty]
  have hr' (u v : Finset ℕ) (hu : u ∈ L) (hv : v ∈ R) :
      b ∩ (u ∪ v) = v := by
    rw [inter_union_distrib_left, inter_eq_right.mpr (hr v hv).1,
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_right (hl u hu).1),empty_union]
  rintro ⟨u,v⟩ huv ⟨m,n⟩ hmn he
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_coe.mp huv)
  obtain ⟨hm,hn⟩ := mem_product.mp (mem_coe.mp hmn)
  change u ∪ v = m ∪ n at he
  exact Prod.ext (show u = m by rw [← hl' u v hu hv,he,hl' m n hm hn])
    (show v = n by rw [← hr' u v hu hv,he,hr' m n hm hn])

lemma packet_mul {a b : Finset ℕ} {L R : Family} {x y : ℝ}
    (hd : Disjoint a b) (hl : bounded a x L) (hr : bounded b y R) :
    packet (rectangle L R) = packet L * packet R := by
  rw [packet,rectangle,sum_image (rectangle_inj hd hl hr), sum_product,
    packet,packet,sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  exact sum_congr rfl fun v hv => term_mul (hd.mono (hl u hu).1 (hr v hv).1)

def one (Q : ℝ) (w : ArithmeticFunction ℂ) : Prop :=
  (∀ n : ℕ, Q < n → w n = 0) ∧ ∀ n : ℕ, ‖w n‖ ≤ 1

def factorable (Q : ℝ) (w : ArithmeticFunction ℂ) : Prop :=
  one Q w ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → Q=A*B →
    ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g

def good (s : Finset ℕ) : Prop := ∀ p ∈ s, p.Prime ∧ 2 < p

lemma modulus_size {Q : ℝ} (hq : 0 < Q) {t : Finset ℕ} (ht : good t)
    (hl : ∑ p ∈ t, log (p:ℝ) ≤ log Q) : (modulus t:ℝ) ≤ Q := by
  have hp := fun p h => (ht p h).1
  have hm : 0 < (modulus t:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (modulus_squarefree hp).ne_zero
  rw [← log_le_log_iff hm hq,modulus_log hp]
  exact hl

lemma packet_one {s : Finset ℕ} (hs : good s) {C : Family} {Q : ℝ}
    (hQ : 0 < Q) (h : bounded s (log Q) C) : one Q (packet C) := by
  have hg (t : Finset ℕ) (ht : t ∈ C) : good t := fun p hp => hs p ((h t ht).1 hp)
  constructor
  · intro n hn
    rw [packet_apply]
    apply sum_eq_zero
    intro t ht
    have hne : n ≠ modulus t := by
      rintro rfl
      exact hn.not_ge (modulus_size hQ (hg _ ht) (h t ht).2)
    simp [term_apply,hne]
  · intro n
    rw [packet_apply]
    have hsingle : ∑ t ∈ C, term t n = if n.primeFactors ∈ C then term n.primeFactors n else 0 := by
      rw [← sum_ite_eq C n.primeFactors (fun t => term t n)]
      apply sum_congr rfl
      intro t ht
      split
      · rfl
      · rename_i hne
        have hne' : n ≠ modulus t := by
          rintro rfl
          exact hne (modulus_factors fun p h => (hg t ht p h).1)
        simp [term_apply,hne']
    rw [hsingle]
    simp only [term_apply]
    split_ifs <;> simp

lemma full_bound {s : Finset ℕ} {D : ℝ} {C : Family} (hd : 0 ≤ D)
    (h : splits s D C) : bounded s D C := by
  obtain ⟨a,b,L,R,ha,hb,hab,hl,hr,rfl⟩ := h D 0 hd le_rfl (by linarith)
  intro t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_rectangle.mp ht
  obtain ⟨hua,hlu⟩ := hl u hu
  obtain ⟨hvb,hlv⟩ := hr v hv
  refine ⟨union_subset (hua.trans ha) (hvb.trans hb),?_⟩
  rw [sum_union (hab.mono hua hvb)]
  linarith

lemma packet_factorable {s : Finset ℕ} (hs : good s) {Q : ℝ} (hq : 1 ≤ Q)
    {C : Family} (h : splits s (log Q) C) : factorable Q (packet C) := by
  refine ⟨packet_one hs (by linarith) (full_bound (log_nonneg hq) h),?_⟩
  intro A B ha hb he
  have ha0 : 0 < A := by linarith
  have hb0 : 0 < B := by linarith
  obtain ⟨a,b,L,R,ha',hb',hd,hl,hr,rfl⟩ := h (log A) (log B) (log_nonneg ha)
    (log_nonneg hb) (by rw [he,log_mul ha0.ne' hb0.ne'])
  exact ⟨packet L,packet R, packet_one (fun p hp => hs p (ha' hp)) ha0 hl,
    packet_one (fun p hp => hs p (hb' hp)) hb0 hr,packet_mul hd hl hr⟩

end
end BlockSieve

open Filter Finset Real CrossSieve
namespace BlockSieve
noncomputable section

def mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter fun d : ℕ => d.Coprime 2

lemma packet_sum {s : Finset ℕ} (hs : good s) {Q : ℝ} (hq : 1 ≤ Q)
    {C : Family} (h : splits s (log Q) C) (f : ℕ → ℂ) :
    ∑ d ∈ mods Q, packet C d * f d = ∑ t ∈ C, (-1:ℂ)^t.card * f (modulus t) := by
  have hb := full_bound (log_nonneg hq) h
  simp_rw [packet_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun t ht => ?_)
  have hg : good t := fun p h => hs p ((hb t ht).1 h)
  have hn := (modulus_squarefree fun p hp => (hg p hp).1).ne_zero
  have hm : modulus t ∈ mods Q :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,
      Nat.le_floor (modulus_size (by linarith) hg (hb t ht).2)⟩,
      Nat.coprime_two_right.mpr (modulus_odd hg)⟩
  rw [sum_eq_single_of_mem (modulus t) hm]
  · simp [term_apply, hn]
  · intro d _ hne
    simp [term_apply,hne]

lemma mass_nn {s t : Finset ℕ} (hs : good s) (ht : t ⊆ s) :
    0 ≤ ∏ p ∈ t, frequency p :=
  prod_nonneg fun p hp => (frequency_mem (hs p (ht hp)).2).1

lemma full_mass {s : Finset ℕ} (hs : good s) :
    (∑ t ∈ s.powerset, ∏ p ∈ t, frequency p) * V s ≤ 1 := by
  rw [← prod_one_add, V,density,← prod_mul_distrib]
  apply prod_le_one
  · intro p hp
    have h := frequency_mem (hs p hp).2
    exact mul_nonneg (add_nonneg zero_le_one h.1) (sub_nonneg.mpr h.2)
  · intro p _
    nlinarith [sq_nonneg (frequency p)]

lemma mass_one {s : Finset ℕ} (hs : good s) {p : ℕ} (hp : p ∈ s) :
    (∑ t ∈ s.powerset with p ∈ t, ∏ q ∈ t, frequency q) * V s ≤ frequency p := by
  have hsub : (s.powerset.filter (fun t => p ∈ t)) ⊆ (s.erase p).powerset.image (insert p) := by
    intro t ht
    obtain ⟨ht,hpt⟩ := mem_filter.mp ht
    exact mem_image.mpr ⟨t.erase p,mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp ht)),
      insert_erase hpt⟩
  have hne : ∀ t ∈ (s.erase p).powerset, p ∉ t :=
    fun t ht hpt => notMem_erase p s (mem_powerset.mp ht hpt)
  have hinj : Set.InjOn (insert p) (↑((s.erase p).powerset) : Set (Finset ℕ)) := by
    intro t ht u hu h
    simpa [hne _ ht,hne _ hu] using congrArg (fun z : Finset ℕ => z.erase p) h
  have h₂ : (∑ t ∈ s.powerset with p ∈ t, ∏ q ∈ t, frequency q) ≤
      frequency p * (∑ t ∈ s.powerset, ∏ q ∈ t, frequency q) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
    · intro t ht _
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact mass_nn hs (insert_subset hp ((mem_powerset.mp hu).trans (erase_subset _ _)))
    rw [sum_image hinj,mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl ?_))
      (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset p s))
        (fun t ht _ => mul_nonneg (frequency_mem (hs p hp).2).1 (mass_nn hs (mem_powerset.mp ht))))
    intro t ht
    exact prod_insert (hne t ht)
  have hV := (vpos fun p hp => (hs p hp).2).le
  refine (mul_le_mul_of_nonneg_right h₂ hV).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (frequency_mem (hs p hp).2).1 (full_mass hs)

end
end BlockSieve

open Finset Real CrossSieve
namespace BlockSieve
noncomputable section

abbrev Trip := ℕ × ℕ × ℕ
def primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
def box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
def angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
def prod3 (t : Trip) := t.1*t.2.1*t.2.2

def sample (z : Finset Trip) : Sample Trip where
  pool := z
  event t p := if p ∣ prod3 t - 2 then 1 else 0
  binary := by intros; split <;> simp

def big (Y : ℝ) (t : Trip) : Prop :=
  t.1.Prime ∧ Y^(9/100:ℝ) < (t.1:ℝ) ∧ t.2.1.Prime ∧ Y^(9/100:ℝ) < (t.2.1:ℝ) ∧
  t.2.2.Prime ∧ Y^(9/100:ℝ) < (t.2.2:ℝ) ∧ Y < (prod3 t:ℝ)

lemma box_big {Y a b c : ℝ} (hY : 1 < Y) (h : angles a b c) (t : Trip)
    (ht : t ∈ box Y a b c) : big Y t := by
  obtain ⟨ha,_,hb,hc,he⟩ := h
  obtain ⟨hu,hv⟩ := mem_product.mp ht
  obtain ⟨hv,hw⟩ := mem_product.mp hv
  obtain ⟨h₁,hp⟩ := (mem_filter.mp hu).2
  obtain ⟨h₂,hq⟩ := (mem_filter.mp hv).2
  obtain ⟨h₃,hr⟩ := (mem_filter.mp hw).2
  have hY0 : 0 < Y := by linarith
  refine ⟨hp,(rpow_le_rpow_of_exponent_le hY.le ha).trans_lt h₁,
    hq,(rpow_le_rpow_of_exponent_le hY.le (by linarith : 9/100 ≤ b)).trans_lt h₂,
    hr,(rpow_le_rpow_of_exponent_le hY.le (by linarith : 9/100 ≤ c)).trans_lt h₃,?_⟩
  have h1' : 0 < (t.1:ℝ) := by exact_mod_cast hp.pos
  have h2' : 0 < (t.2.1:ℝ) := by exact_mod_cast hq.pos
  have h3' : 0 < (t.2.2:ℝ) := by exact_mod_cast hr.pos
  unfold prod3
  push_cast
  calc
    _ = Y^a * Y^b * Y^c := by rw [← rpow_add hY0, ← rpow_add hY0, he,rpow_one]
    _ < _ := by gcongr

def congrCount (z : Finset Trip) (d : ℕ) : ℝ :=
  ((z.filter (fun t => prod3 t % d = 2 % d)).card:ℝ)
def unitCount (z : Finset Trip) (d : ℕ) : ℝ :=
  ((z.filter (fun t => (prod3 t).Coprime d)).card:ℝ)
def err (z : Finset Trip) (d : ℕ) : ℂ :=
  ((z.filter (fun t => prod3 t % d = 2 % d)).card:ℂ) -
    ((z.filter (fun t => (prod3 t).Coprime d)).card:ℂ)/(d.totient:ℂ)

lemma congr_count (z : Finset Trip) (hz : ∀ t ∈ z, 2 < prod3 t)
    {u : Finset ℕ} (hu : good u) :
    (∑ t ∈ z, ∏ p ∈ u, (sample z).event t p) = congrCount z (modulus u) := by
  unfold congrCount
  rw [← sum_boole]
  apply sum_congr rfl
  intro t ht
  have h := hz t ht
  have he : prod3 t % modulus u = 2 % modulus u ↔ ∀ p ∈ u, p ∣ prod3 t-2 :=
    eq_comm.trans ((Nat.modEq_iff_dvd' h.le).trans
      (modulus_dvd_iff (fun p hp => (hu p hp).1) (by omega)))
  simp only [sample,prod_boole,he]

lemma defect_eq {z : Finset Trip} (hz : ∀ t ∈ z, 2 < prod3 t)
    {u : Finset ℕ} (hu : good u) :
    (sample z).defect (fun _ => 1) z.card u =
      (-1:ℝ)^u.card * (congrCount z (modulus u) - (z.card:ℝ) * ∏ p ∈ u, frequency p) := by
  unfold Sample.defect signedProd
  simp only [one_mul]
  change (∑ t ∈ z, (-1:ℝ)^u.card * ∏ p ∈ u, (sample z).event t p) - _ = _
  rw [← mul_sum,congr_count z hz hu]
  ring

lemma prime_sift {s : Finset ℕ} (hs : good s) {z : Finset Trip}
    (hz : ∀ t ∈ z, ∀ p ∈ s, p < prod3 t-2) :
    ((z.filter (fun t => (prod3 t-2).Prime)).card:ℝ) ≤
      (sample z).sift s (fun _ => 1) := by
  rw [← sum_boole]
  unfold Sample.sift
  change _ ≤ ∑ t ∈ z, (1:ℝ) * density s ((sample z).event t)
  apply sum_le_sum
  intro t ht
  rw [one_mul]
  split_ifs with h
  · apply le_of_eq
    symm
    apply prod_eq_one
    intro p hp
    have hne : ¬ p ∣ prod3 t-2 := by
      intro hd
      have h1 := h.eq_one_or_self_of_dvd p hd
      have h2 := hz t ht p hp
      have h3 := (hs p hp).2
      omega
    simp [sample,hne]
  · exact (sample z).density_nonneg s t

end
end BlockSieve

open Finset Real CrossSieve
namespace BlockSieve
noncomputable section

def mass (u : Finset ℕ) := ∏ p ∈ u, frequency p
def share (p : ℕ) (u : Finset ℕ) := if p ∈ u then mass u else 0
def debit (t : Trip) (u : Finset ℕ) := if (prod3 t).Coprime (modulus u) then 0 else mass u

lemma one_share {N : ℝ} (hN : 0 < N) {p : ℕ} (hp : p.Prime) (hpN : N < p)
    {s : Finset ℕ} (hs : good s) {C : Family} (hC : ∀ u ∈ C, u ⊆ s) :
    (∑ u ∈ C, share p u) * V s ≤ 2/N := by
  have hv := (vpos (fun p h => (hs p h).2)).le
  unfold share mass
  rw [← sum_filter]
  by_cases h : p ∈ s
  · have hsub : (C.filter fun t => p ∈ t) ⊆ (s.powerset.filter fun t => p ∈ t) := by
      intro t ht
      obtain ⟨ht,hp⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_powerset.mpr (hC _ ht),hp⟩
    have hfreq : frequency p ≤ 2/N := by
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      unfold frequency
      rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) hN]
      linarith
    exact (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub
      (fun t ht _ => mass_nn hs (mem_powerset.mp (mem_filter.mp ht).1))) hv).trans
      ((mass_one hs h).trans hfreq)
  · have he : (C.filter fun t => p ∈ t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h ((hC t (mem_filter.mp ht).1) (mem_filter.mp ht).2)
    rw [he,sum_empty,zero_mul]
    positivity

lemma share_nn {u : Finset ℕ} (hu : good u) (p : ℕ) : 0 ≤ share p u := by
  unfold share
  split
  · exact mass_nn hu Subset.rfl
  · exact le_rfl

lemma debit_le {Y : ℝ} {t : Trip} (ht : big Y t) {u : Finset ℕ} (hu : good u) :
    debit t u ≤ share t.1 u + share t.2.1 u + share t.2.2 u := by
  obtain ⟨hp,_,hq,_,hr,_,_⟩ := ht
  have h1 := share_nn hu t.1
  have h2 := share_nn hu t.2.1
  have h3 := share_nn hu t.2.2
  unfold debit
  split_ifs with h
  · exact add_nonneg (add_nonneg h1 h2) h3
  have hg : ∀ p ∈ u, p.Prime := fun p hp => (hu p hp).1
  have hunit (p : ℕ) (hp : p.Prime) (hn : p ∉ u) : p.Coprime (modulus u) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,(modulus_squarefree hg).ne_zero⟩
    rw [modulus_factors hg] at hmem
    exact hn hmem
  by_cases hA : t.1 ∈ u
  · rw [show share t.1 u = mass u by simp [share,hA]]
    linarith
  by_cases hB : t.2.1 ∈ u
  · rw [show share t.2.1 u = mass u by simp [share,hB]]
    linarith
  by_cases hC : t.2.2 ∈ u
  · rw [show share t.2.2 u = mass u by simp [share,hC]]
    linarith
  exact (h (((hunit _ hp hA).mul_left (hunit _ hq hB)).mul_left (hunit _ hr hC))).elim

lemma total_debit {Y : ℝ} (hY : 0 < Y) {s : Finset ℕ} (hs : good s)
    {C : Family} (hC : ∀ u ∈ C, u ⊆ s) {t : Trip} (ht : big Y t) :
    ∑ u ∈ C, debit t u ≤ 6 / (Y^(9/100:ℝ) * V s) := by
  have hN : 0 < Y^(9/100:ℝ) := by positivity
  have hv := vpos fun p h => (hs p h).2
  refine le_trans (sum_le_sum (fun u hu => debit_le ht
    (show good u from fun p hp => hs p ((hC u hu) hp)))) ?_
  rw [sum_add_distrib,sum_add_distrib,div_mul_eq_div_div,le_div_iff₀ hv]
  obtain ⟨h₁,h₁',h₂,h₂',h₃,h₃',_⟩ := ht
  rw [add_mul,add_mul]
  refine (add_le_add (add_le_add (one_share hN h₁ h₁' hs hC)
    (one_share hN h₂ h₂' hs hC)) (one_share hN h₃ h₃' hs hC)).trans_eq ?_
  ring

lemma unit_debit (z : Finset Trip) (u : Finset ℕ) :
    ((z.card:ℝ)-unitCount z (modulus u)) * mass u = ∑ t ∈ z, debit t u := by
  rw [unitCount,← sum_boole]
  have he : (z.card:ℝ) = ∑ _t ∈ z, (1:ℝ) := by simp
  rw [he,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro t ht
  unfold debit
  split_ifs <;> simp

def trueError (z : Finset Trip) (u : Finset ℕ) :=
  (-1:ℝ)^u.card * (congrCount z (modulus u) - unitCount z (modulus u)*mass u)

lemma error_cast (z : Finset Trip) {u : Finset ℕ} (hu : good u) :
    (trueError z u : ℂ) = (-1:ℂ)^u.card * err z (modulus u) := by
  unfold trueError congrCount unitCount err mass
  rw [modulus_totient (fun p hp => (hu p hp).1)]
  push_cast
  ring

lemma error_diff {z : Finset Trip} (hz : ∀ t ∈ z, 2 < prod3 t)
    {u : Finset ℕ} (hu : good u) :
    |(sample z).defect (fun _ => 1) z.card u - trueError z u| ≤ ∑ t ∈ z, debit t u := by
  rw [defect_eq hz hu,trueError,← unit_debit]
  have hn : 0 ≤ ((z.card:ℝ)-unitCount z (modulus u)) * mass u := by
    apply mul_nonneg (sub_nonneg.mpr ?_) (mass_nn hu Subset.rfl)
    exact Nat.cast_le.mpr (card_filter_le ..)
  change |(-1:ℝ)^u.card * (congrCount z (modulus u) - (z.card:ℝ)*mass u) - _| ≤ _
  rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_le]
  constructor <;> linarith only [hn]

lemma input_disc {Y Q : ℝ} (hY : 2 ≤ Y) (hQ : 1 ≤ Q)
    {z : Finset Trip} (hz : ∀ t ∈ z, big Y t)
    {s : Finset ℕ} (hs : good s) {e : ℝ}
    (hd : ∀ w : ArithmeticFunction ℂ, factorable Q w →
      ‖∑ d ∈ mods Q, w d * err z d‖ ≤ e) :
    (sample z).disc s (log Q) (fun _ => 1) z.card
      (e+z.card*(6/(Y^(9/100:ℝ)*V s))) := by
  intro C hC
  have hg : ∀ u ∈ C, good u := fun u hu p hp => hs p (hC.subsets u hu hp)
  have hzt : ∀ t ∈ z, 2 < prod3 t := by
    intro t ht
    have h := (hz t ht).2.2.2.2.2.2
    exact_mod_cast (lt_of_le_of_lt hY h : (2:ℝ) < prod3 t)
  have ht := hd (packet C) (packet_factorable hs hQ hC)
  rw [packet_sum hs hQ hC] at ht
  have ht' : |∑ u ∈ C, trueError z u| ≤ e := by
    have hh : ((∑ u ∈ C, trueError z u : ℝ):ℂ) =
        ∑ u ∈ C, (-1:ℂ)^u.card * err z (modulus u) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun u hu => error_cast _ (hg u hu)
    rwa [← hh,Complex.norm_real,Real.norm_eq_abs] at ht
  have hc : |(∑ u ∈ C, (sample z).defect (fun _ => 1) z.card u) -
      ∑ u ∈ C, trueError z u| ≤ z.card*(6/(Y^(9/100:ℝ)*V s)) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine (sum_le_sum (fun u hu => error_diff hzt (hg u hu))).trans ?_
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun t ht => total_debit (by linarith : 0 < Y) hs hC.subsets (hz t ht)
  have h := abs_add_le ((∑ u ∈ C, (sample z).defect (fun _ => 1) z.card u) -
      ∑ u ∈ C, trueError z u) (∑ u ∈ C, trueError z u)
  rw [sub_add_cancel] at h
  linarith only [h,hc,ht']

end
end BlockSieve

open Filter Finset Real Topology CrossSieve
namespace BlockSieve
noncomputable section

def exponent : ℝ := 541/1000
def allowance : ℝ := 4*(6603/10000:ℝ)/exponent + 1/10000
def gammaFactor := exp eulerMascheroniConstant

def ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
def strictV (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))

def ProductInput : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ Y : ℝ in atTop, strictV (√(Y^exponent)) *
    (gammaFactor+τ) ≤ allowance / log Y

lemma v_strict {Y : ℝ} (hY : 0 < Y) :
    V (logPrimes (exponent/2 * log Y)) ≤ strictV (√(Y^exponent)) := by
  have he : exp (exponent/2 * log Y) = √(Y^exponent) := by
    rw [sqrt_eq_rpow,← rpow_mul hY.le, rpow_def_of_pos hY]
    congr 1
    ring
  have hs : ps (√(Y^exponent)) ⊆ logPrimes (exponent/2 * log Y) := by
    intro p hp
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hp
    refine mem_logPrimes.mpr ⟨h₁,h₂,?_⟩
    rw [log_le_iff_le_exp (by exact_mod_cast h₁.pos),he]
    exact h₃.le
  exact prod_le_prod_of_subset_of_le_one hs
    (fun p hp => sub_nonneg.mpr (frequency_mem (mem_logPrimes.mp hp).2.1).2)
    (fun p hp _ => sub_le_self _ (frequency_mem (mem_logPrimes.mp hp).2.1).1)

lemma select_scale (h : ProductInput) :
    ∃ t ε : ℝ, 0 < t ∧ 2*t < exponent ∧ 0 < ε ∧ ∀ᶠ Y : ℝ in atTop,
      V (logPrimes (t*log Y)) * (gammaFactor+2*ε) ≤ allowance / log Y := by
  obtain ⟨τ,hτ,h⟩ := h
  let r := exponent/2
  let t := r*(gammaFactor+3*τ/4)/(gammaFactor+τ)
  have hr : 0 < r := by norm_num [r,exponent]
  have hg : 0 < gammaFactor := exp_pos _
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < r := by
    unfold t
    rw [div_lt_iff₀ (by positivity : 0 < gammaFactor+τ)]
    linarith only [mul_pos hr hτ]
  have hl : r/t*(gammaFactor+2*(τ/4)) < gammaFactor+τ := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ ht]
    have he : (gammaFactor+τ)*t = r*(gammaFactor+3*τ/4) := by unfold t; field_simp
    linarith only [mul_pos hr hτ,he]
  have hr' := ((relative ht hr).comp tendsto_log_atTop).mul_const (gammaFactor+2*(τ/4))
  refine ⟨t,τ/4,ht, by unfold r at ht'; linarith,by positivity, ?_⟩
  filter_upwards [h,hr'.eventually (gt_mem_nhds hl),eventually_gt_atTop (0:ℝ)] with Y hy h' hY
  have hv := vpos (prime_large (r*log Y))
  change V (logPrimes (t*log Y))/V (logPrimes (r*log Y)) *
    (gammaFactor+2*(τ/4)) < gammaFactor+τ at h'
  rw [div_mul_eq_mul_div,div_lt_iff₀ hv,mul_comm (gammaFactor+τ)] at h'
  exact h'.le.trans ((mul_le_mul_of_nonneg_right (v_strict hY) (by positivity)).trans hy)

lemma large_enough {t : ℝ} (ht : 2*t < exponent) {Y : ℝ} (hY : 16 ≤ Y)
    {z : Trip} (hz : big Y z) (p : ℕ) (hp : p ∈ logPrimes (t*log Y)) :
    p < prod3 z-2 := by
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hp' := (mem_logPrimes.mp hp).2.2
  have ht' : t ≤ 1/2 := by unfold exponent at ht; linarith
  rw [log_le_iff_le_exp (by exact_mod_cast (mem_logPrimes.mp hp).1.pos),mul_comm t,
    ← rpow_def_of_pos hY0] at hp'
  have hs : (p:ℝ) ≤ √Y :=
    hp'.trans ((rpow_le_rpow_of_exponent_le hY1.le ht').trans_eq (sqrt_eq_rpow _).symm)
  have hsm : √Y + 2 ≤ Y := by nlinarith [sq_sqrt hY0.le]
  have hh := hz.2.2.2.2.2.2
  have hp2 : (p:ℝ)+2 < prod3 z := by linarith
  have : p+2 < prod3 z := by exact_mod_cast hp2
  omega

lemma absorb {K ε t : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (ht : 0 < t) (ht' : 2*t < exponent) :
    ∀ᶠ Y : ℝ in atTop, K * (6 / (Y^(9/100:ℝ) * V (logPrimes (t*log Y)))) ≤
      ε * V (logPrimes (t*log Y)) := by
  obtain ⟨A,_,hv⟩ := product_scale
  have hY := (tendsto_log_atTop.const_mul_atTop ht).eventually_ge_atTop A
  have hc : 0 < ε/(24*(K+1)) := by positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 9/100 by norm_num)).def hc
  filter_upwards [hY,hlog,eventually_gt_atTop (1:ℝ)] with Y hy hl hy1
  have hY0 : 0 < Y := by linarith
  have hL := log_pos hy1
  have hB := rpow_pos_of_pos hY0 (9/100)
  let v := V (logPrimes (t*log Y))
  have hv0 : 0 < v := vpos (prime_large _)
  have hm : 73/100 ≤ (t*log Y)*v := (hv _ hy).1
  have hk : 1 ≤ 2*(log Y*v) := by
    have ht1 : t ≤ 1 := by unfold exponent at ht'; linarith
    linarith only [hm,mul_le_mul_of_nonneg_right ht1 (mul_pos hL hv0).le]
  rw [Real.norm_of_nonneg (rpow_nonneg hL.le _),Real.norm_of_nonneg hB.le,
    Real.rpow_two,div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 24*(K+1))] at hl
  change K * (6 / (Y^(9/100:ℝ) * v)) ≤ ε * v
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hp := pow_le_pow_left₀ zero_le_one hk 2
  have h1 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 6*(K+1))
  have h2 := mul_le_mul_of_nonneg_right hl (sq_nonneg v)
  linarith only [h1,h2]

end
end BlockSieve

open Filter Finset Real Topology CrossSieve
namespace BlockSieve
noncomputable section

def BoxInput : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
    ∀ w : ArithmeticFunction ℂ, factorable (Y^exponent) w →
      ‖∑ d ∈ mods (Y^exponent), w d * err (box Y a b c) d‖ ≤ C*Y/(log Y)^30

def boxGoal : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
    (((box Y a b c).filter (fun t => (prod3 t-2).Prime)).card:ℝ) ≤
      ((box Y a b c).card:ℝ) * (allowance/log Y) + R*Y/(log Y)^6

lemma finish_box (hL : IntegralInput) (hV : ProductInput) (hD : BoxInput) : boxGoal := by
  obtain ⟨t,ε,ht,ht',hε,hm⟩ := select_scale hV
  obtain ⟨K,hK,h⟩ := block_sieve hL ht (sub_pos.mpr ht') hε
  obtain ⟨C,hC,hd⟩ := hD
  refine ⟨K*C,mul_nonneg hK hC,?_⟩
  filter_upwards [hm,hd,absorb hK hε ht ht',tendsto_log_atTop.eventually h,
    eventually_ge_atTop 16, tendsto_log_atTop.eventually_ge_atTop 1]
    with Y hm hd he hs hY hl
  intro a b c habc
  let z := box Y a b c
  let s := logPrimes (t*log Y)
  let Q := Y^exponent
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hgood : good s := fun p hp => ⟨(mem_logPrimes.mp hp).1,prime_large _ _ hp⟩
  have hq : 1 ≤ Q := one_le_rpow hY1.le (by norm_num [exponent])
  have hz : ∀ u ∈ z, big Y u := box_big hY1 habc
  have hq' : (2*t+(exponent-2*t))*log Y = log Q := by
    rw [show 2*t+(exponent-2*t) = exponent by ring,log_rpow hY0]
  have hc := input_disc (by linarith : 2 ≤ Y) hq hz hgood (hd a b c habc)
  rw [hq'] at hs
  have he' := hs (sample z) (fun _ => 1) z.card
    (C*Y/log Y^30+z.card*(6/(Y^(9/100:ℝ)*V s))) (fun _ => zero_le_one)
    (Nat.cast_nonneg _) (by
      have h0 : 0 < V s := vpos (prime_large _)
      positivity) hc
  have hp := prime_sift hgood (z:=z) (fun u hu => large_enough ht' hY (hz u hu))
  simp only [gap,Bool.false_eq_true,if_false] at he'
  have h1 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) z.card)
  have h2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) z.card)
  have h3 : K*(C*Y/log Y^30) ≤ K*C*Y/log Y^6 := by
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by norm_num))
  change ((z.filter (fun t => (prod3 t-2).Prime)).card:ℝ) ≤
    (z.card:ℝ)*(allowance/log Y) + K*C*Y/log Y^6
  change (z.card:ℝ)*(K*(6/(Y^(9/100:ℝ)*V s))) ≤ _ at h1
  change (z.card:ℝ)*(V s*(gammaFactor+2*ε)) ≤ _ at h2
  unfold gammaFactor at h2
  unfold s at *
  linarith only [hp,he',h1,h2,h3]

end
end BlockSieve

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1.H2 := by
  exact BlockSieve.finish_box
