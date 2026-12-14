import OMAReductions.R_mo_139635_R1

/-!
# Two-sided unitary equivalence from the Gram spectrum

Credit: @gearashi

Diagonalize the Gram matrix and match its eigenvalues, including multiplicities,
with those of the diagonal matrix of squared singular values. In the resulting
coordinates the columns are orthogonal. Normalizing the nonzero columns and
extending them to an orthonormal basis handles matrices with a kernel.
-/

open Matrix
open scoped InnerProductSpace

private theorem gramDiagonalBasis {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (m : Fin n → ℝ)
    (hs : ∀ x : ℂ, (x^2 • (1 : Matrix (Fin n) (Fin n) ℂ) - T.conjTranspose * T).det =
        ∏ i, (x^2 - (m i : ℂ)^2)) :
    ∃ Q : Matrix.unitaryGroup (Fin n) ℂ,
      (T * (Q : Matrix (Fin n) (Fin n) ℂ)).conjTranspose * (T * Q) =
        diagonal (fun i => (m i : ℂ)^2) := by
  classical
  let G := T.conjTranspose * T
  let D := diagonal (fun i => (m i : ℂ)^2)
  have hG : G.IsHermitian := isHermitian_conjTranspose_mul_self T
  have hD : D.IsHermitian := isHermitian_diagonal_iff.mpr (by
    intro i
    simp [IsSelfAdjoint])
  have hchar : G.charpoly = D.charpoly := by
    apply Polynomial.funext
    intro z
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
    rw [Matrix.eval_charpoly, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    simpa [G, Matrix.smul_one_eq_diagonal, Matrix.scalar, Pi.algebraMap_def] using hs x
  have heig := hG.eigenvalues_eq_eigenvalues_iff hD |>.2 hchar
  let Q := hG.eigenvectorUnitary * star hD.eigenvectorUnitary
  have hh : G = Unitary.conjStarAlgAut ℂ _ Q D := by
    rw [Unitary.conjStarAlgAut_mul_apply, hD.conjStarAlgAut_star_eigenvectorUnitary,
      ← heig, ← hG.spectral_theorem]
  refine ⟨Q, ?_⟩
  change (T * (Q : Matrix (Fin n) (Fin n) ℂ)).conjTranspose * (T * Q) = D
  rw [Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc _ T.conjTranspose]
  change (star Q : Matrix (Fin n) (Fin n) ℂ) * G * Q = D
  rw [hh, Unitary.conjStarAlgAut_apply]
  rw [← mul_assoc, ← mul_assoc]
  simp
  rw [mul_assoc, Unitary.star_mul_self_of_mem Q.property, mul_one]

private theorem normalizedColumns {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (m : Fin n → ℝ)
    (he : E.conjTranspose * E = diagonal (fun i => (m i : ℂ)^2)) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i => (m i : ℂ)) = E := by
  classical
  let v (i : Fin n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => E j i)
  have cols (i j : Fin n) : ⟪v i, v j⟫_ℂ = (diagonal (fun k => (m k : ℂ)^2)) i j := by
    rw [← he]
    simp [v, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, dotProduct, mul_comm]
  let s : Set (Fin n) := {i | m i ≠ 0}
  let w (i : Fin n) := (m i : ℂ)⁻¹ • v i
  have orth : Orthonormal ℂ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(m i : ℂ)⁻¹ • v i, (m j : ℂ)⁻¹ • v j⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, cols]
    by_cases hij : i = j
    · subst j
      have hi : (m i : ℂ) ≠ 0 := by exact_mod_cast i.property
      simp [hi, sq]
    · have hne : (i : Fin n) ≠ (j : Fin n) := fun eq => hij (Subtype.ext eq)
      simp [hij, hne]
  obtain ⟨B, hB⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => B j i
  have hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change M.conjTranspose * M = 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    simpa [M, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      using (orthonormal_iff_ite.mp B.orthonormal i j)
  refine ⟨⟨M, hM⟩, ?_⟩
  ext i j
  change (M * diagonal (fun k => (m k : ℂ))) i j = E i j
  rw [Matrix.mul_diagonal]
  change B j i * (m j : ℂ) = E i j
  by_cases hj : m j = 0
  · have hv : v j = 0 := by simpa [hj] using cols j j
    have hzero := congrArg (fun f : EuclideanSpace ℂ (Fin n) => f i) hv
    simpa [hj, v] using hzero.symm
  · rw [hB j hj]
    have hz : (m j : ℂ) ≠ 0 := by exact_mod_cast hj
    simp [w, v, hz, mul_comm]

theorem OMA.solution : OMA.R_mo_139635_R1.H2 := by
  intro n m _ T hs
  obtain ⟨Q, hQ⟩ := gramDiagonalBasis T m hs
  obtain ⟨U, hU⟩ := normalizedColumns (T * (Q : Matrix (Fin n) (Fin n) ℂ)) m hQ
  exact ⟨U, star Q, by rw [hU, mul_assoc]; simp⟩
