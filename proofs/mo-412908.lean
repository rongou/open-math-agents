import OMAStatements.S_mo_412908

open OMA.S_mo_412908

namespace OMA.P_mo_412908

open Matrix MeasureTheory

lemma allInv_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    AllInvertible A B ↔ ∀ v : ℝ × ℝ, ‖v‖ = 1 → (v.1 • A + v.2 • B).det ≠ 0 := by
  constructor
  · intro h v hv
    apply h
    intro hv0
    have : v = 0 := by
      rw [← Prod.mk.eta (p := v), hv0]; rfl
    rw [this, norm_zero] at hv
    exact zero_ne_one hv
  · intro h a b hab hdet
    have hr : ‖((a, b) : ℝ × ℝ)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; simpa using hab
    have hv : ‖‖((a, b) : ℝ × ℝ)‖⁻¹ • ((a, b) : ℝ × ℝ)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr]
    apply h _ hv
    have : (‖((a, b) : ℝ × ℝ)‖⁻¹ • ((a, b) : ℝ × ℝ)).1 • A
        + (‖((a, b) : ℝ × ℝ)‖⁻¹ • ((a, b) : ℝ × ℝ)).2 • B
        = ‖((a, b) : ℝ × ℝ)‖⁻¹ • (a • A + b • B) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul]
    rw [this, det_smul, hdet, mul_zero]

lemma allInv_of_sq {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J * J = -1) :
    AllInvertible 1 J := by
  intro a b hab hdet
  have hprod : (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • J) * (a • 1 - b • J)
      = (a ^ 2 + b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [add_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, hJ]
    simp only [one_mul, mul_one]
    module
  have hpos : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    apply hab
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [pow_eq_zero_iff two_ne_zero |>.mp ha, pow_eq_zero_iff two_ne_zero |>.mp hb]
  have := congrArg Matrix.det hprod
  rw [det_mul, hdet, zero_mul, det_smul, det_one, mul_one] at this
  exact pow_ne_zero _ hpos this.symm

def K (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := fromBlocks 0 (-1) 1 0

def J (m : ℕ) : Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  (K m).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma J_sq (m : ℕ) : J m * J m = -1 := by
  unfold J
  rw [submatrix_mul_equiv]
  have : K m * K m = -1 := by
    unfold K
    rw [fromBlocks_multiply]
    simp
    rw [← fromBlocks_one, fromBlocks_neg]
    simp
  rw [this]
  ext i j
  simp [Matrix.one_apply]

lemma not_allInv_odd {n : ℕ} (hn : Odd n) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ¬ AllInvertible A B := by
  intro h
  have hA : A.det ≠ 0 := by
    have := h 1 0 (by simp)
    simpa using this
  let f : ℝ → ℝ := fun t => (Real.cos t • A + Real.sin t • B).det
  have hf : Continuous f :=
    ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)).matrix_det
  have h0 : f 0 = A.det := by simp [f]
  have hpi : f Real.pi = - A.det := by
    simp [f, det_neg, hn.neg_one_pow]
  have hmem : (0:ℝ) ∈ Set.uIcc (f 0) (f Real.pi) := by
    rw [h0, hpi, Set.mem_uIcc]
    rcases lt_or_gt_of_ne hA with h1 | h1
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hf.continuousOn hmem
  apply h (Real.cos t) (Real.sin t) _ ht
  intro hcs
  simp only [Prod.mk.injEq] at hcs
  have := Real.cos_sq_add_sin_sq t
  rw [hcs.1, hcs.2] at this
  norm_num at this

lemma notAll_of_signs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.det < 0)
    (hB : 0 < B.det) : ¬ AllInvertible A B := by
  intro h
  let f : ℝ → ℝ := fun s => ((1 - s) • A + s • B).det
  have hf : Continuous f :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).matrix_det
  have h0 : f 0 = A.det := by simp [f]
  have h1 : f 1 = B.det := by simp [f]
  have hmem : (0:ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rw [h0, h1, Set.mem_uIcc]
    left; exact ⟨hA.le, hB.le⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hf.continuousOn hmem
  apply h (1 - s) s _ hs
  intro hcs
  simp only [Prod.mk.injEq] at hcs
  linarith [hcs.1, hcs.2]

lemma cont_of (n : ℕ) (k : Fin 2) :
    Continuous (fun p : Fin 2 → Fin n → Fin n → ℝ => Matrix.of (p k)) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  simp only [of_apply]
  exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))

lemma isOpen_allInv (n : ℕ) :
    IsOpen {p : Fin 2 → Fin n → Fin n → ℝ | AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))} := by
  have hc : IsClosed ((fun q : (Fin 2 → Fin n → Fin n → ℝ) × Metric.sphere (0 : ℝ × ℝ) 1 => q.1) ''
      {q | ((q.2 : ℝ × ℝ).1 • Matrix.of (q.1 0) + (q.2 : ℝ × ℝ).2 • Matrix.of (q.1 1)).det = 0}) := by
    apply isClosedMap_fst_of_compactSpace
    apply isClosed_eq _ continuous_const
    apply Continuous.matrix_det
    apply Continuous.add
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).smul
        ((cont_of n 0).comp continuous_fst)
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).smul
        ((cont_of n 1).comp continuous_fst)
  have : {p : Fin 2 → Fin n → Fin n → ℝ | AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))}
      = ((fun q : (Fin 2 → Fin n → Fin n → ℝ) × Metric.sphere (0 : ℝ × ℝ) 1 => q.1) ''
      {q | ((q.2 : ℝ × ℝ).1 • Matrix.of (q.1 0) + (q.2 : ℝ × ℝ).2 • Matrix.of (q.1 1)).det = 0})ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, allInv_iff]
    constructor
    · rintro h ⟨q, hq, rfl⟩
      exact h q.2 (mem_sphere_zero_iff_norm.mp q.2.2) hq
    · intro h v hv hdet
      exact h ⟨(p, ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩), hdet, rfl⟩
  rw [this]
  exact hc.isOpen_compl

lemma posMeas (n : ℕ) :
    Measure.IsOpenPosMeasure (volume : Measure (Fin 2 → Fin n → Fin n → ℝ)) := by
  have : Measure.IsOpenPosMeasure (volume : Measure (Fin n → Fin n → ℝ)) := inferInstance
  have : SigmaFinite (volume : Measure (Fin n → Fin n → ℝ)) := inferInstance
  exact Measure.pi.isOpenPosMeasure _

end OMA.P_mo_412908

open OMA.P_mo_412908 in
theorem OMA.solution : type_of% @OMA.S_mo_412908.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    constructor
    · rintro ⟨A, B, h⟩
      by_contra hne
      exact not_allInv_odd (Nat.not_even_iff_odd.mp hne) A B h
    · rintro ⟨m, rfl⟩
      exact ⟨1, J m, allInv_of_sq _ (J_sq m)⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := hn
    have := posMeas (m + m)
    apply (isOpen_allInv _).measure_pos MeasureTheory.volume
    refine ⟨![Matrix.of.symm 1, Matrix.of.symm (J m)], ?_⟩
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Equiv.apply_symm_apply]
    exact allInv_of_sq _ (J_sq m)
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := posMeas (k + 1)
    have hU : IsOpen {p : Fin 2 → Fin (k + 1) → Fin (k + 1) → ℝ |
        (Matrix.of (p 0)).det < 0 ∧ 0 < (Matrix.of (p 1)).det} :=
      (isOpen_lt (cont_of _ 0).matrix_det continuous_const).inter
        (isOpen_lt continuous_const (cont_of _ 1).matrix_det)
    have hpos := hU.measure_pos MeasureTheory.volume
      ⟨![Matrix.of.symm (Matrix.diagonal (fun i : Fin (k + 1) => if i = 0 then (-1 : ℝ) else 1)),
        Matrix.of.symm 1], by
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Equiv.apply_symm_apply, Matrix.det_diagonal, Matrix.det_one]
        refine ⟨?_, one_pos⟩
        rw [Fin.prod_univ_succ]
        simp [Fin.succ_ne_zero]⟩
    refine lt_of_lt_of_le hpos (MeasureTheory.measure_mono ?_)
    rintro p ⟨h0, h1⟩
    exact notAll_of_signs _ _ h0 h1
