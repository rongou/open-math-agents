-- mo-385605: proof. The error second-moment matrix of ANY estimator g(Y) built from the observations Y
-- (linear or not, biased or not) is at least that of the conditional expectation given Y, in the positive
-- semidefinite order; not only in trace. For the linear Gaussian system the conditional expectation is
-- what the Kalman filter computes, so the Kalman filter is optimal in every direction.
-- Idea: the error of the conditional expectation is orthogonal to every function of the observations, so
-- the difference of the two error matrices is the second-moment (Gram) matrix of E[x | Y] - g(Y), and a
-- Gram matrix is positive semidefinite (Mathlib: Matrix.posSemidef_gram, in L2).
-- Prior work: this is a known fact. Kar and Moura, arXiv:1004.0381, inequality (116), use it for the Kalman
-- filter against a generic estimator; S. E. Cohn, NASA DAO Office Note 97-01 (1997), Section 3.2, citing
-- Jazwinski (1970), Theorem 5.3, states that the conditional mean minimizes every positive definite
-- quadratic form of the error. What is new here is only the machine-checked proof.
-- Scope: the statement represents the Kalman estimate by the conditional expectation; the Kalman recursion
-- and the Gaussian model are not formalized.
import OMAStatements.S_mo_385605
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P _ x Y g hx hY hg ht
  set m : MeasurableSpace Ω := .comap Y inferInstance
  have hm : m ≤ mΩ := hY.comap_le
  have c i : MemLp (P[x i | m]) 2 P := (hx i).condExp one_le_two
  have d i : MemLp (fun ω => x i ω - (P[x i | m]) ω) 2 P := (hx i).sub (c i)
  have h i : MemLp (fun ω => (P[x i | m]) ω - g i (Y ω)) 2 P := (c i).sub (ht i)
  have q i : MemLp (fun ω => x i ω - g i (Y ω)) 2 P := (hx i).sub (ht i)
  have I (f h : Ω → ℝ) (a : MemLp f 2 P) (b : MemLp h 2 P) : Integrable (fun ω => f ω * h ω) P :=
    a.integrable_mul b
  have o i j : ∫ ω, (x i ω - (P[x i | m]) ω) * ((P[x j | m]) ω - g j (Y ω)) ∂P = 0 :=
    (integral_condExp hm).symm.trans <| (integral_congr_ae <|
      (condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_condExp.sub ((hg j).comp (comap_measurable Y)).stronglyMeasurable)
      (I _ _ (d i) (h j)) ((d i).integrable one_le_two)).trans
      (((condExp_sub ((hx i).integrable one_le_two) integrable_condExp m).trans (by
        rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp])).mul .rfl)).trans
      (by simp)
  refine (congrArg _ (Matrix.ext fun i j => ?_)).mp (Matrix.posSemidef_gram ℝ fun i => (h i).toLp _)
  simp only [Matrix.gram, Matrix.sub_apply, Matrix.of_apply, L2.inner_def]
  rw [← integral_sub (I _ _ (q i) (q j)) (I _ _ (d i) (d j)),
    show (fun ω => (x i ω - g i (Y ω)) * (x j ω - g j (Y ω))
        - (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω)) = fun ω =>
        ((P[x i | m]) ω - g i (Y ω)) * ((P[x j | m]) ω - g j (Y ω))
        + ((x i ω - (P[x i | m]) ω) * ((P[x j | m]) ω - g j (Y ω))
          + (x j ω - (P[x j | m]) ω) * ((P[x i | m]) ω - g i (Y ω))) from funext fun ω => by ring,
    integral_add (I _ _ (h i) (h j)) ((I _ _ (d i) (h j)).add (I _ _ (d j) (h i)) : Integrable (fun ω => _ + _) P),
    integral_add (I _ _ (d i) (h j)) (I _ _ (d j) (h i)), o, o, add_zero, add_zero]
  exact integral_congr_ae (by
    filter_upwards [(h i).coeFn_toLp, (h j).coeFn_toLp] with ω a b; simp [a, b, mul_comm])
