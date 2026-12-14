import OMAStatements.S_arxiv_2605_27086

open OMA.S_arxiv_2605_27086

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_27086.main := by
  intro d hd r hr A hA hdet
  have hH : A.IsHermitian := hA.1
  set L := hH.eigenvalues with hL
  have hLpos : ∀ i, 0 < L i := fun i => hA.eigenvalues_pos i
  have hprod : ∏ i, L i = r ^ 2 := by
    rw [← hdet, hH.det_eq_prod_eigenvalues]
    simp [hL]
  have htr : A.trace = ∑ i, L i := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp [hL]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set c := r ^ (2 / (d : ℝ)) with hc
  set w : Fin d → ℝ := fun _ => 1 / (d : ℝ) with hw
  have hwpos : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 < w i := fun i _ => by
    simp [hw, hdR]
  have hwsum : ∑ i ∈ (Finset.univ : Finset (Fin d)), w i = 1 := by
    simp [hw]
    field_simp
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ L i := fun i _ => (hLpos i).le
  have hG : ∏ i ∈ (Finset.univ : Finset (Fin d)), L i ^ w i = c := by
    simp only [hw]
    rw [Real.finsetProd_rpow _ _ (fun i _ => (hLpos i).le), hprod, hc]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have hA' : ∑ i ∈ (Finset.univ : Finset (Fin d)), w i * L i = A.trace / d := by
    rw [htr, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hw]
    ring
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w L
    (fun i hi => (hwpos i hi).le) hwsum hz
  rw [hG, hA'] at hamgm
  have hle : (d : ℝ) * c ≤ A.trace := by
    rw [le_div_iff₀ hdR] at hamgm
    linarith
  refine ⟨hle, ?_, ?_⟩
  · intro heq
    have heq' : ∏ i ∈ (Finset.univ : Finset (Fin d)), L i ^ w i =
        ∑ i ∈ (Finset.univ : Finset (Fin d)), w i * L i := by
      rw [hG, hA', heq]
      field_simp
    have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w L hwpos hwsum
      hz).1 heq'
    have hLc : ∀ i, L i = c := by
      intro i
      have h1 : ∑ j ∈ (Finset.univ : Finset (Fin d)), w j * L j = L i := by
        rw [Finset.sum_congr rfl (fun j _ => by rw [hall j (Finset.mem_univ _) i (Finset.mem_univ _)])]
        rw [← Finset.sum_mul, hwsum, one_mul]
      rw [← h1, hA', heq]
      field_simp
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
        algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) c := by
      rw [Matrix.algebraMap_eq_diagonal]
      congr 1
      funext i
      simp [← hL, hLc i]
    rw [hH.spectral_theorem, hdiag, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
  · intro h
    rw [h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
