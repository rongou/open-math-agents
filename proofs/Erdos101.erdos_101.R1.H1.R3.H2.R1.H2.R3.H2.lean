import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3
-- Credit: @weed1231
--
-- Restricting F to the line t ↦ p₀ + t v gives the univariate polynomial
-- P = aeval (fun i => C (v i) * X + C (p₀ i)) F, whose degree is at most the total degree of F.
-- P is nonzero because P(t₀) ≠ 0, so it has at most deg F ≤ d roots.

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3.H2 := by
  classical
  intro d F hF p₀ v t₀ ht₀ R
  set g : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (v i) * Polynomial.X + Polynomial.C (p₀ i)
    with hg
  set P : Polynomial ℝ := MvPolynomial.aeval g F with hP
  have hgen : ∀ (t : ℝ) (G : MvPolynomial (Fin 2) ℝ),
      (MvPolynomial.aeval g G).eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) G := by
    intro t G
    have hgi : ∀ i : Fin 2, (g i).eval t = p₀ i + t * v i := by
      intro i
      rw [hg]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, Polynomial.eval_mul, aeval_X, eval_X, hp, hgi]
  have heval : ∀ t : ℝ, P.eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) F :=
    fun t => hgen t F
  have hle : ∀ m ∈ F.support, (m.sum fun _ e => e) ≤ d :=
    fun m hm => (MvPolynomial.le_totalDegree hm).trans hF
  have hdeg : P.natDegree ≤ d := by
    rw [hP, F.as_sum, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [aeval_monomial]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine le_trans ?_ (hle m hm)
    unfold Finsupp.sum
    apply Finset.sum_le_sum
    intro i _
    refine (Polynomial.natDegree_pow_le).trans ?_
    exact (Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le).trans_eq (mul_one _)
  have hP0 : P ≠ 0 := fun h => ht₀ (by rw [← heval, h, Polynomial.eval_zero])
  have hsub : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, heval]
    exact (Finset.mem_filter.1 ht).2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))
