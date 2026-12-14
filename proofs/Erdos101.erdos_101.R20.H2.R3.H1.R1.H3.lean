import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H1_R1

open Module Submodule in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1.H3 := by
  classical
  intro I J _ A D hyp
  obtain ⟨f, hfS, hfspan, hfli⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range A)
  generalize finrank ℝ (span ℝ (Set.range A)) = k at f hfS hfspan hfli
  choose r hr using hfS
  let B : Matrix (Fin k) J ℝ := A.submatrix r id
  have hBrow : B.row = f := by
    funext s j; simp [B, Matrix.row, hr s]
  have hBrank : B.rank = k := by
    have := LinearIndependent.rank_matrix (M := B) (by rw [hBrow]; exact hfli)
    simpa using this
  -- dimension bound
  let φ := B.mulVecLin
  have hker : ∀ v ∈ LinearMap.ker φ, ∀ i, ∑ p, A i p * v p = 0 := by
    intro v hv i
    have hv' : ∀ s, f s ⬝ᵥ v = 0 := by
      intro s
      have := congrFun (LinearMap.mem_ker.mp hv) s
      simpa [φ, Matrix.mulVec, B, hr s] using this
    have hmem : A i ∈ span ℝ (Set.range f) := by
      rw [hfspan]; exact subset_span ⟨i, rfl⟩
    have : ∀ w ∈ span ℝ (Set.range f), w ⬝ᵥ v = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hv' s
      | zero => simp
      | add x y _ _ hx hy => simp [add_dotProduct, hx, hy]
      | smul a x _ hx => simp [smul_dotProduct, hx]
    simpa [dotProduct] using this _ hmem
  have hkerD : (finrank ℝ (LinearMap.ker φ) : ℝ) ≤ D := by
    by_contra hlt
    push Not at hlt
    let b := Module.finBasis ℝ (LinearMap.ker φ)
    obtain ⟨a, ha, hsum⟩ := hyp _ (fun j => (b j : J → ℝ))
      (fun j i => hker _ (b j).property i) hlt
    apply ha
    have hli : LinearIndependent ℝ ((LinearMap.ker φ).subtype ∘ b) :=
      LinearIndependent.map' b.linearIndependent _ (Submodule.ker_subtype _)
    have h0 : ∑ j, a j • ((LinearMap.ker φ).subtype ∘ b) j = 0 := by
      funext p; simpa using hsum p
    funext j
    exact Fintype.linearIndependent_iff.mp hli a h0 j
  have hcard : (Fintype.card J : ℝ) ≤ k + D := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : finrank ℝ (LinearMap.range φ) ≤ k := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have : (Fintype.card J : ℝ) = (finrank ℝ (LinearMap.range φ) : ℝ) +
        (finrank ℝ (LinearMap.ker φ) : ℝ) := by exact_mod_cast h1.symm
    rw [this]
    have : (finrank ℝ (LinearMap.range φ) : ℝ) ≤ k := by exact_mod_cast h2
    linarith
  -- columns
  have hTk : finrank ℝ (span ℝ (Set.range B.col)) = k := by
    have := Matrix.rank_eq_finrank_span_row B.transpose
    rw [Matrix.rank_transpose, hBrank] at this
    exact this.symm
  obtain ⟨g, hgT, -, hgli⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range B.col)
  generalize finrank ℝ (span ℝ (Set.range B.col)) = k' at g hgT hgli hTk
  subst hTk
  choose c hc using hgT
  refine ⟨_, r, c, hcard, ?_, ?_⟩
  · intro t t' h
    apply hgli.injective
    rw [← hc t, ← hc t', h]
  · have hM : (A.submatrix r c).transpose = Matrix.of g := by
      funext t s
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply]
      rw [← hc t]; simp [B, Matrix.col]
    have hrows : LinearIndependent ℝ ((A.submatrix r c).transpose).row := by
      rw [hM]; exact hgli
    have := Matrix.linearIndependent_rows_iff_isUnit.mp hrows
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] at this
    exact this.ne_zero
