import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Monotonicity of the second variational eigenvalue $E_2(T)$ by max-min

Source: https://mathoverflow.net/questions/489670 (comment 6 on the question, by Christian Remling).
Credit: @yhay81

The comment explains that if $\langle u, T_1 u \rangle \le \langle u, T_2 u \rangle$ for all $u$,
then the second variational eigenvalue
$$E_2(T) = \sup_{v} \inf_{\substack{\|u\| = 1 \\ u \perp v}} \langle u, T u \rangle$$
satisfies $E_2(T_1) \le E_2(T_2)$. Here we state this max-min monotonicity for bounded linear
operators $T_1, T_2 : H \to_L H$ on a real inner product space $H$ of dimension at least $2$
(expressed by `∀ v : H, ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0`).

Not stated here: the unbounded harmonic oscillator tail operator $-\Delta + f_R$ and its
spectral asymptotics asked about in the question.
-/

namespace OMA.S_mo_489670

noncomputable def secondEig {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) : ℝ :=
  sSup {m : ℝ | ∃ v : H,
    m = sInf {r : ℝ | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T u)}}

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      (∀ v : H, ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0) →
      ∀ (T₁ T₂ : H →L[ℝ] H),
        (∀ u : H, inner ℝ u (T₁ u) ≤ inner ℝ u (T₂ u)) →
        secondEig T₁ ≤ secondEig T₂ := by
  sorry

end OMA.S_mo_489670
