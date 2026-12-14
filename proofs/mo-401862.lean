import OMAStatements.S_mo_401862
import Mathlib

/-!
Pointwise, det (X Xᴴ) = |det X|^2 and det X = det A * det (phase) * det C with |det (phase)| = 1,
so the Gram determinant is the product of the two squared moduli. Both parts then follow from
`Measure.map_map` and, under independence, from `indepFun_iff_map_prod_eq_prod_map_map`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401862.main := by
  intro n Ω _ μ _ A C θ hA hC a c mul
  have key : ∀ (A C : Fin n → Fin n → ℂ) (θ : Fin n → ℝ),
      OMA.S_mo_401862.gramDeterminant A C θ =
        OMA.S_mo_401862.determinantMagnitude A * OMA.S_mo_401862.determinantMagnitude C := by
    intro A C θ
    have hph : Complex.normSq (OMA.S_mo_401862.phaseMatrix θ).det = 1 := by
      unfold OMA.S_mo_401862.phaseMatrix
      rw [Matrix.det_diagonal, map_prod]
      refine Finset.prod_eq_one (fun i _ => ?_)
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow]
    have h1 : ∀ X : Matrix (Fin n) (Fin n) ℂ, (X * X.conjTranspose).det.re = Complex.normSq X.det := by
      intro X
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re]
    unfold OMA.S_mo_401862.gramDeterminant OMA.S_mo_401862.determinantMagnitude
    rw [h1, Matrix.det_mul, Matrix.det_mul, Complex.normSq_mul, Complex.normSq_mul, hph, mul_one]
  have hcont : Continuous (OMA.S_mo_401862.determinantMagnitude (n := n)) := by
    have hid : Continuous (fun x : Fin n → Fin n → ℂ => Matrix.of x) := continuous_id
    exact Complex.continuous_normSq.comp hid.matrix_det
  have hdm : Measurable (OMA.S_mo_401862.determinantMagnitude (n := n)) := hcont.measurable
  have ha : Measurable a := hdm.comp hA
  have hc : Measurable c := hdm.comp hC
  have hpair : Measurable (fun ω => (a ω, c ω)) := ha.prodMk hc
  have hmul : Measurable mul := measurable_fst.mul measurable_snd
  have hfun : (fun ω => OMA.S_mo_401862.gramDeterminant (A ω) (C ω) (θ ω)) =
      mul ∘ (fun ω => (a ω, c ω)) := by
    funext ω
    exact key (A ω) (C ω) (θ ω)
  have part1 : MeasureTheory.Measure.map
      (fun ω => OMA.S_mo_401862.gramDeterminant (A ω) (C ω) (θ ω)) μ =
      MeasureTheory.Measure.map mul (MeasureTheory.Measure.map (fun ω => (a ω, c ω)) μ) := by
    rw [MeasureTheory.Measure.map_map hmul hpair, hfun]
  refine ⟨part1, fun hind => ?_⟩
  have hac : ProbabilityTheory.IndepFun a c μ := hind.comp hdm hdm
  rw [part1, (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable
    hc.aemeasurable).mp hac]
