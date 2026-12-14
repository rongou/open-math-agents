import OMAStatements.S_mo_62581
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Homotopy.Lifting

namespace OMA.QuadraticCircle

open Complex Matrix MvPolynomial

/-- A continuous map fixing the unit circle must vanish somewhere in the plane. -/
private theorem circle_extension {f : ℂ → ℂ} (hf : Continuous f)
    (hcircle : ∀ z, normSq z = 1 → f z = z) (hne : ∀ z, f z ≠ 0) : False := by
  let F : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨f z, hne z⟩, hf.subtype_mk _⟩
  have hbase : (⟨exp 0, exp_ne_zero 0⟩ : {z : ℂ // z ≠ 0}) = F 1 := by
    apply Subtype.ext
    change exp 0 = f 1
    simp [hcircle 1 (by simp)]
  obtain ⟨L, ⟨hLone, hL⟩, _⟩ :=
    isCoveringMap_exp.existsUnique_continuousMap_lifts F 1 0 hbase
  let angle : ℝ → ℂ := fun t => (t : ℂ) * I
  have hangle : Continuous angle := continuous_ofReal.mul continuous_const
  have hLift : (fun t : ℝ => L (exp (angle t))) = angle := by
    refine isCoveringMap_exp.eq_of_comp_eq
      (L.continuous.comp (continuous_exp.comp hangle)) hangle ?_ 0 ?_
    · funext t
      apply Subtype.ext
      have ht := congrArg Subtype.val (congrFun hL (exp (angle t)))
      change exp (L (exp (angle t))) = f (exp (angle t)) at ht
      exact ht.trans (hcircle _ (by
        simp [angle, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]))
    · simpa [angle] using hLone
  have hperiod : exp (angle (2 * Real.pi)) = 1 := by
    simp [angle, exp_two_pi_mul_I]
  have h := congrFun hLift (2 * Real.pi)
  change L (exp (angle (2 * Real.pi))) = angle (2 * Real.pi) at h
  rw [hperiod, hLone] at h
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by positivity)
  apply hpi
  simpa [angle, mul_im] using (congrArg im h).symm

private abbrev A := MvPolynomial (Fin 2) ℝ

private noncomputable def circleRel : A :=
  X 0 * X 0 + X 1 * X 1 - 1

private noncomputable def J : Ideal A := Ideal.span {circleRel}

private noncomputable def evalAt (z : ℂ) : A →+* ℝ :=
  MvPolynomial.eval ![z.re, z.im]

private theorem eval_circleRel (z : ℂ) :
    evalAt z circleRel = normSq z - 1 := by
  simp [evalAt, circleRel, normSq_apply]

private theorem J_le_ker (z : ℂ) (hz : normSq z = 1) :
    J ≤ RingHom.ker (evalAt z) := by
  apply Ideal.span_le.mpr
  simp [RingHom.mem_ker, eval_circleRel, hz]

private theorem continuous_evalAt (p : A) : Continuous fun z => evalAt z p := by
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_re
  · exact continuous_im

-- adapted from `sldet` in proofs/arxiv-2511.10422.lean
private theorem det_entries {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.property
  rw [Matrix.det_fin_two] at h
  exact h

private theorem counterexample :
    J ≠ ⊥ ∧ J ≠ ⊤ ∧
      ¬ Function.Surjective (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk J)) := by
  have hmem : circleRel ∈ J := Ideal.subset_span (Set.mem_singleton _)
  have hzero : J ≠ ⊥ := by
    intro h
    have hd : circleRel = 0 := by simpa [h] using hmem
    have he := congrArg (evalAt 0) hd
    simp [eval_circleRel] at he
  have hproper : J ≠ ⊤ := by
    intro h
    have hmemOne : (1 : A) ∈ J := by simp [h]
    have hker := J_le_ker 1 (by simp) hmemOne
    simp [RingHom.mem_ker] at hker
  refine ⟨hzero, hproper, ?_⟩
  let q := Ideal.Quotient.mk J
  have hrel : q (X 0) * q (X 0) + q (X 1) * q (X 1) = 1 := by
    have hz := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hmem
    apply sub_eq_zero.mp
    simpa only [circleRel, map_sub, map_add, map_mul, map_one] using hz
  let M : SpecialLinearGroup (Fin 2) (A ⧸ J) :=
    ⟨!![q (X 0), -q (X 1); q (X 1), q (X 0)], by
      rw [Matrix.det_fin_two]
      change q (X 0) * q (X 0) - (-q (X 1)) * q (X 1) = 1
      calc
        _ = q (X 0) * q (X 0) + q (X 1) * q (X 1) := by ring
        _ = 1 := hrel⟩
  intro hsurj
  obtain ⟨N, hN⟩ := hsurj M
  let f : ℂ → ℂ := fun z =>
    (evalAt z (N 0 0) : ℂ) + (evalAt z (N 1 0) : ℂ) * I
  apply circle_extension (f := f)
  · exact (continuous_ofReal.comp (continuous_evalAt _)).add
      ((continuous_ofReal.comp (continuous_evalAt _)).mul continuous_const)
  · intro z hz
    let e := Ideal.Quotient.lift J (evalAt z) (J_le_ker z hz)
    have hentry (i : Fin 2) : q (N i 0) = q (X i) := by
      have hi := congrArg (fun S : SpecialLinearGroup (Fin 2) (A ⧸ J) => S i 0) hN
      fin_cases i <;> exact hi
    have hx : evalAt z (N 0 0) = z.re := by
      simpa [e, q, evalAt] using congrArg e (hentry 0)
    have hy : evalAt z (N 1 0) = z.im := by
      simpa [e, q, evalAt] using congrArg e (hentry 1)
    change (evalAt z (N 0 0) : ℂ) + (evalAt z (N 1 0) : ℂ) * I = z
    rw [hx, hy]
    exact re_add_im z
  · intro z hz
    have hx : evalAt z (N 0 0) = 0 := by
      simpa [f, mul_re] using congrArg re hz
    have hy : evalAt z (N 1 0) = 0 := by
      simpa [f, mul_im] using congrArg im hz
    have hd := congrArg (evalAt z) (det_entries N)
    simp [hx, hy] at hd

end OMA.QuadraticCircle

theorem OMA.solution : type_of% @OMA.S_mo_62581.main := by
  exact ⟨OMA.QuadraticCircle.A, inferInstance, OMA.QuadraticCircle.J, 2,
    OMA.QuadraticCircle.counterexample⟩
