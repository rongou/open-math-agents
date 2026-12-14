import OMAStatements.S_mo_451247

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_451247.main := by
  intro n hn A
  dsimp only
  set T : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun q => ((A⁻¹ : Matrix (Fin n) (Fin n) ℝ).mulVec q.1,
              (A : Matrix (Fin n) (Fin n) ℝ).transpose.mulVec q.2)
  let φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q => dotProduct q.1 q.2
  have hφ_cont : Continuous φ := by
    unfold φ dotProduct
    fun_prop
  refine ⟨{q | 0 < φ q}, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const hφ_cont).measurableSet
  · ext q
    simp only [Set.mem_preimage, Set.mem_setOf_eq, φ, T]
    have hdot : dotProduct ((A⁻¹ : Matrix (Fin n) (Fin n) ℝ).mulVec q.1)
        ((A : Matrix (Fin n) (Fin n) ℝ).transpose.mulVec q.2) = dotProduct q.1 q.2 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec]
      have hmul : (A : Matrix (Fin n) (Fin n) ℝ) * (A⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        exact_mod_cast Units.mul_inv A
      rw [hmul, Matrix.one_mulVec]
    rw [hdot]
  · have hopen : IsOpen {q | 0 < φ q} := isOpen_lt continuous_const hφ_cont
    have hne : ({q | 0 < φ q}).Nonempty := by
      refine ⟨(fun _ => 1, fun _ => 1), ?_⟩
      simp only [Set.mem_setOf_eq, φ, dotProduct, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      positivity
    exact hopen.measure_ne_zero volume hne
  · have hopen : IsOpen {q | φ q < 0} := isOpen_lt hφ_cont continuous_const
    have hne : ({q | φ q < 0}).Nonempty := by
      refine ⟨(fun _ => 1, fun _ => -1), ?_⟩
      simp only [Set.mem_setOf_eq, φ, dotProduct, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one, Left.neg_neg_iff]
      positivity
    have hsub : {q | φ q < 0} ⊆ ({q | 0 < φ q})ᶜ := by
      intro q hq
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hq ⊢
      linarith
    intro hzero
    exact hopen.measure_ne_zero volume hne (measure_mono_null hsub hzero)
