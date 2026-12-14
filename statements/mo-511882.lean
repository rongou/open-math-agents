import Mathlib

/-!
# Accuracy of the boundary log derivative for a perturbed Whittaker equation

Alexander Pigazzini asks whether the postulated Laurent expansion, shrinking
interval and perturbation size determine a log derivative to absolute error
of order a^(-3). He also asks how to certify a single correction to a known
reference solution. The exact rational potential and the condition selecting
the solution at the small endpoint are not specified in the question.
Source: https://mathoverflow.net/questions/511882/

Take l=1/a^3 and d=1/(4a). Our two rational potentials have exactly the
displayed pole, constant and linear coefficients. Their remainders beyond
the linear term are respectively zero and a^3*x^2. Both perturbations have
size comparable to 1/a at l and their integrals stay between 1/64 and 1.
Give both equations the same fixed data u(d)=1, u'(d)=0. At l their
one-sided log derivatives differ by at least 1/(128*a^2). Hence an estimate
based on the posted coefficients, interval scales and these same data cannot
have uniform error C/a^3 over this class for any constant C.

For specified data we give a constructive criterion. Use a reference basis
with unit Wronskian, in the direction starting at the known boundary. The
third conjunct gives the two scalar Green kernels from that basis, both
including the actual perturbation. The fourth bounds the error after one
iteration by N*M*Z*x^2/2, with Z bounding the exact solution and M,N
bounding the inner and outer kernels. The final conjunct converts numerator
and denominator bounds to a log-derivative error. These give a certificate
when the resulting quotient bound is at most the desired tolerance. The
counterexample shows why more control than the displayed data is needed.
A specified Robin condition at the very endpoint of evaluation directly
gives the quotient whenever its denominator is nonzero.
-/

noncomputable section
namespace OMA.S_mo_511882

section
open Set MeasureTheory intervalIntegral

noncomputable def reference (a x : ℝ) : ℝ :=
  5 / (16*x^2) + 5/(8*x) - 3*a^2/4 - 5/8

noncomputable def remainderTerm (a e x : ℝ) : ℝ :=
  (17*a^2/8+15/32)*x + e*a^3*x^2

noncomputable def potential (a e x : ℝ) : ℝ := reference a x + remainderTerm a e x

end

section
open Set MeasureTheory intervalIntegral Filter
open scoped Topology

structure NormalizedPair (Q : ℝ → ℝ) (l d : ℝ) (u v : ℝ → ℝ) : Prop where
  uc : ContinuousOn u (Icc l d)
  vc : ContinuousOn v (Icc l d)
  du : ∀ x ∈ Ioo l d, HasDerivAt u (v x) x
  dv : ∀ x ∈ Ioo l d, HasDerivAt v (Q x * u x) x
  ud : u d = 1
  vd : v d = 0
  positive : ∀ x ∈ Icc l d, 1 ≤ u x

end

section
open Set MeasureTheory intervalIntegral

structure SolvesODE (Q u v : ℝ → ℝ) (D : ℝ) : Prop where
  uc : ContinuousOn u (Icc 0 D)
  vc : ContinuousOn v (Icc 0 D)
  du : ∀ x ∈ Ioo 0 D, HasDerivAt u (v x) x
  dv : ∀ x ∈ Ioo 0 D, HasDerivAt v (Q x*u x) x

end

section
open Set MeasureTheory intervalIntegral

noncomputable def jetConditions (a e : ℝ) : Prop :=
  (∀ x : ℝ, |remainderTerm a e x-(17*a^2/8+15/32)*x| ≤ a^4*x^2) ∧
  (1/a ≤ remainderTerm a e (1/a^3) ∧ remainderTerm a e (1/a^3) ≤ 4/a) ∧
  (1/64 ≤ ∫ x in 1/a^3..1/(4*a), remainderTerm a e x) ∧
  (∫ x in 1/a^3..1/(4*a), remainderTerm a e x) ≤ 1

end

open Set MeasureTheory intervalIntegral
open scoped Topology

theorem main :
    (∀ a : ℝ, 8 ≤ a →
      jetConditions a 0 ∧ jetConditions a 1 ∧ ∃ u v U V : ℝ → ℝ,
        NormalizedPair (potential a 0) (1/a^3) (1/(4*a)) u v ∧
        NormalizedPair (potential a 1) (1/a^3) (1/(4*a)) U V ∧
        HasDerivWithinAt u (v (1/a^3)) (Icc (1/a^3) (1/(4*a))) (1/a^3) ∧
        HasDerivWithinAt U (V (1/a^3)) (Icc (1/a^3) (1/(4*a))) (1/a^3) ∧
        1/(128*a^2) ≤ v (1/a^3)/u (1/a^3)-V (1/a^3)/U (1/a^3)) ∧
    (∀ C : ℝ, 0 ≤ C → ∃ a : ℝ, 8 ≤ a ∧ ∃ u v U V : ℝ → ℝ,
      NormalizedPair (potential a 0) (1/a^3) (1/(4*a)) u v ∧
      NormalizedPair (potential a 1) (1/a^3) (1/(4*a)) U V ∧
      ∀ estimate : ℝ, C/a^3 < |v (1/a^3)/u (1/a^3)-estimate| ∨
        C/a^3 < |V (1/a^3)/U (1/a^3)-estimate|) ∧
    (∀ {q r y v h j k m : ℝ → ℝ} {D x : ℝ}, x ∈ Icc 0 D →
      ContinuousOn r (Icc 0 D) → SolvesODE (fun t => q t+r t) y v D →
      SolvesODE q h j D → SolvesODE q k m D → h x*m x-j x*k x=1 →
      let A := y 0*m 0-v 0*k 0
      let B := h 0*v 0-j 0*y 0
      (y x=h x*A+k x*B+∫ t in 0..x, ((k x*h t-h x*k t)*r t)*y t) ∧
      (v x=j x*A+m x*B+∫ t in 0..x, ((m x*h t-j x*k t)*r t)*y t)) ∧
    (∀ {K J : ℝ → ℝ → ℝ} {y f : ℝ → ℝ} {x M N Z : ℝ},
      0 ≤ x → 0 ≤ M → 0 ≤ N → 0 ≤ Z → ContinuousOn y (Icc 0 x) →
      ContinuousOn f (Icc 0 x) → (∀ s ∈ Icc 0 x, ContinuousOn (K s) (Icc 0 s)) →
      ContinuousOn (J x) (Icc 0 x) → (∀ s ∈ Icc 0 x, ∀ t ∈ Icc 0 s, |K s t| ≤ M) →
      (∀ t ∈ Icc 0 x, |J x t| ≤ N) → (∀ t ∈ Icc 0 x, |y t| ≤ Z) →
      (∀ s ∈ Icc 0 x, y s=f s+∫ t in 0..s, K s t*y t) →
      |(∫ t in 0..x, J x t*y t)-(∫ t in 0..x, J x t*f t)| ≤ N*M*Z*x^2/2) ∧
    (∀ {u v U V δ ε : ℝ}, |u-U| ≤ δ → |v-V| ≤ ε → δ < |U| →
      |v/u-V/U| ≤ (ε+|V/U| * δ)/(|U|-δ)) := by
  sorry

end OMA.S_mo_511882
