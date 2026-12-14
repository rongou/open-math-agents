import OMAStatements.S_mo_154605

open OMA.S_mo_154605

private lemma stiefel_isCompact (n k : ℕ) :
    IsCompact { A : Matrix (Fin n) (Fin k) ℂ | A.conjTranspose * A = 1 } := by
  have hclosed : IsClosed { A : Matrix (Fin n) (Fin k) ℂ | A.conjTranspose * A = 1 } := by
    have hcont : Continuous (fun A : Matrix (Fin n) (Fin k) ℂ => A.conjTranspose * A) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ fun l _ => ?_
      exact (Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply l))).mul
        ((continuous_apply j).comp (continuous_apply l))
    exact isClosed_eq hcont continuous_const
  have hsub : { A : Matrix (Fin n) (Fin k) ℂ | A.conjTranspose * A = 1 } ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin k => Metric.closedBall (0 : ℂ) 1)) := by
    intro A hA p _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hjj : (A.conjTranspose * A) j j = 1 := by rw [hA]; simp
    have hsum : ∑ i : Fin n, ‖A i j‖ ^ 2 = 1 := by
      have hre := congr_arg Complex.re hjj
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
        Complex.one_re] at hre
      have hterm : ∀ i : Fin n, (starRingEnd ℂ (A i j) * A i j).re = ‖A i j‖ ^ 2 := by
        intro i
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simpa [hterm] using hre
    have hle : ‖A p j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun i _ => sq_nonneg ‖A i j‖) (Finset.mem_univ p)
    nlinarith [norm_nonneg (A p j)]
  have hcomp_box : IsCompact
      (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin k => Metric.closedBall (0 : ℂ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  exact hcomp_box.of_isClosed_subset hclosed hsub

private def embedC (n k : ℕ) (hk : 1 ≤ k) (A : Stiefel n k) : Fin k × Fin n × Fin n → ℂ :=
  fun ⟨j, p, q⟩ => A.1 p j * starRingEnd ℂ (A.1 q ⟨0, hk⟩)

private lemma embedC_respect (n k : ℕ) (hk : 1 ≤ k) (A B : Stiefel n k)
    (h : (stiefelSetoid n k).r A B) : embedC n k hk A = embedC n k hk B := by
  rcases h with ⟨z, hz, hB⟩
  ext ⟨j, p, q⟩
  simp only [embedC, hB, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  calc
    A.1 p j * starRingEnd ℂ (A.1 q ⟨0, hk⟩)
        = (z * starRingEnd ℂ z) * (A.1 p j * starRingEnd ℂ (A.1 q ⟨0, hk⟩)) := by rw [hzz, one_mul]
    _ = z * A.1 p j * (starRingEnd ℂ z * starRingEnd ℂ (A.1 q ⟨0, hk⟩)) := by ring

private lemma embedC_injective (n k : ℕ) (hk : 1 ≤ k) (A B : Stiefel n k)
    (h : embedC n k hk A = embedC n k hk B) : (stiefelSetoid n k).r A B := by
  let i0 : Fin k := ⟨0, hk⟩
  let z : ℂ := ∑ q : Fin n, starRingEnd ℂ (A.1 q i0) * B.1 q i0
  have hBA : B.1 = z • A.1 := by
    ext p j
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hB00 : ∑ q : Fin n, starRingEnd ℂ (B.1 q i0) * B.1 q i0 = 1 := by
      have h1 : (B.1.conjTranspose * B.1) i0 i0 = 1 := by rw [B.2]; simp
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
    have h1 : B.1 p j = ∑ q : Fin n, (B.1 p j * starRingEnd ℂ (B.1 q i0)) * B.1 q i0 := by
      calc
        B.1 p j = B.1 p j * 1 := (mul_one _).symm
        _ = B.1 p j * ∑ q : Fin n, starRingEnd ℂ (B.1 q i0) * B.1 q i0 := by rw [hB00]
        _ = ∑ q : Fin n, (B.1 p j * starRingEnd ℂ (B.1 q i0)) * B.1 q i0 := by
          rw [Finset.mul_sum]; congr 1; ext q; ring
    have h2 : ∀ q : Fin n, B.1 p j * starRingEnd ℂ (B.1 q i0) =
        A.1 p j * starRingEnd ℂ (A.1 q i0) := by
      intro q
      exact (congr_fun h ⟨j, p, q⟩).symm
    rw [h1]
    simp_rw [h2]
    calc
      ∑ q : Fin n, (A.1 p j * starRingEnd ℂ (A.1 q i0)) * B.1 q i0
          = A.1 p j * ∑ q : Fin n, starRingEnd ℂ (A.1 q i0) * B.1 q i0 := by
            rw [Finset.mul_sum]; congr 1; ext q; ring
      _ = z * A.1 p j := by rw [mul_comm]
  have hz : ‖z‖ = 1 := by
    have hA00 : ∑ q : Fin n, starRingEnd ℂ (A.1 q i0) * A.1 q i0 = 1 := by
      have h1 : (A.1.conjTranspose * A.1) i0 i0 = 1 := by rw [A.2]; simp
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
    have hB00 : ∑ q : Fin n, starRingEnd ℂ (B.1 q i0) * B.1 q i0 = 1 := by
      have h1 : (B.1.conjTranspose * B.1) i0 i0 = 1 := by rw [B.2]; simp
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
    have hzz : starRingEnd ℂ z * z = 1 := by
      calc
        starRingEnd ℂ z * z = (starRingEnd ℂ z * z) * 1 := (mul_one _).symm
        _ = (starRingEnd ℂ z * z) * ∑ q : Fin n, starRingEnd ℂ (A.1 q i0) * A.1 q i0 := by
          rw [hA00]
        _ = ∑ q : Fin n, starRingEnd ℂ (z * A.1 q i0) * (z * A.1 q i0) := by
          rw [Finset.mul_sum]; congr 1; ext q; simp [map_mul]; ring
        _ = ∑ q : Fin n, starRingEnd ℂ (B.1 q i0) * B.1 q i0 := by
          congr 1; ext q; simp [hBA, Matrix.smul_apply]
        _ = 1 := hB00
    have hre := congr_arg Complex.re hzz
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hre
    nlinarith [norm_nonneg z]
  exact ⟨z, hz, hBA⟩

theorem OMA.solution : type_of% @OMA.S_mo_154605.main := by
  intro n k hk _hkn
  have : CompactSpace (Stiefel n k) := isCompact_iff_compactSpace.mp (stiefel_isCompact n k)
  have : CompactSpace (ProjStiefel n k) := Quotient.compactSpace
  let qMap : ProjStiefel n k → (Fin k × Fin n × Fin n → ℂ) :=
    Quotient.lift (embedC n k hk) (embedC_respect n k hk)
  have hqCont : Continuous qMap := by
    refine continuous_quot_lift _ ?_
    refine continuous_pi fun ⟨j, p, q⟩ => ?_
    have hA : Continuous (fun A : Stiefel n k => A.1) := continuous_subtype_val
    exact (((continuous_apply j).comp ((continuous_apply p).comp hA)).mul
      (Complex.continuous_conj.comp
        ((continuous_apply (⟨0, hk⟩ : Fin k)).comp ((continuous_apply q).comp hA))))
  have hqInj : Function.Injective qMap := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun A B h => ?_) hxy
    exact Quotient.sound (embedC_injective n k hk A B h)
  -- Convert `(Fin k × Fin n × Fin n → ℂ)` to `Fin (2 * k * n ^ 2) → ℝ`
  let e : (Fin k × Fin n × Fin n) × Bool ≃ Fin (2 * k * n ^ 2) :=
    (Fintype.equivFin _).trans (finCongr (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring))
  let toReal : (Fin k × Fin n × Fin n → ℂ) → (Fin (2 * k * n ^ 2) → ℝ) :=
    fun g idx =>
      let ⟨x, b⟩ := e.symm idx
      if b then (g x).re else (g x).im
  have htoRealCont : Continuous toReal := by
    refine continuous_pi fun idx => ?_
    dsimp [toReal]
    cases (e.symm idx).2
    · exact Complex.continuous_im.comp (continuous_apply _)
    · exact Complex.continuous_re.comp (continuous_apply _)
  have htoRealInj : Function.Injective toReal := by
    intro g₁ g₂ h
    funext x
    apply Complex.ext
    · have h1 := congr_fun h (e (x, true))
      simpa [toReal, Equiv.symm_apply_apply] using h1
    · have h2 := congr_fun h (e (x, false))
      simpa [toReal, Equiv.symm_apply_apply] using h2
  refine ⟨toReal ∘ qMap, ?_⟩
  exact (htoRealCont.comp hqCont).isClosedEmbedding (htoRealInj.comp hqInj) |>.isEmbedding
