import OMAStatements.S_wpc_generalized_ramanujan

-- Credit: @bigdegenenergy
namespace OMA.R_wpc_generalized_ramanujan_R2

open OMA.S_wpc_generalized_ramanujan NumberField IsDedekindDomain

/-- Projectively periodic unramified parameters, in any rank. The local data are
    a characteristic polynomial and a matrix whose determinant has modulus one;
    only a *power* of the matrix is required to be scalar. This includes local
    factors coming from finite-image Artin parameters and their unitary twists,
    whenever their normalized local factor is identified with the Satake factor. -/
def H1 : Prop :=
  ∀ (n q : ℕ), 1 ≤ n → ∀ (c : ℕ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
    (∀ X : ℂ, satakePolynomialEval n q c X = A.charpoly.eval X) →
    ‖A.det‖ = 1 → ∀ (m : ℕ) (z : ℂ), 0 < m → A ^ m = z • 1 →
    ∀ α : ℂ, satakePolynomialEval n q c α = 0 → ‖α‖ = 1

/-- Unramified local factors for which no projectively periodic matrix with
    unit-modulus determinant realizes the normalized Hecke polynomial. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ (ω : (Adeles K)ˣ → ℂ)
    (φ : GLA K n → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
    (¬ ∃ (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (z : ℂ),
      (∀ X : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c X = A.charpoly.eval X) ∧
      ‖A.det‖ = 1 ∧ 0 < m ∧ A ^ m = z • 1) →
    ∀ α : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c α = 0 → ‖α‖ = 1

/-- The matrix coefficient estimates at infinity. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ (ω : (Adeles K)ˣ → ℂ)
    (v : InfinitePlace K), IsTemperedAt (n := n)
      (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v) ω

/-- The matrix coefficient estimates at finite places, including ramified ones.
    No implication from a polynomial identity to these estimates is assumed. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ (ω : (Adeles K)ˣ → ℂ)
    (v : HeightOneSpectrum (𝓞 K)), IsTemperedAt (n := n)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω

lemma projectively_periodic_case : H1 := by
  intro n q hn c A hpoly hdet m z hm hpow α hα
  haveI : NeZero n := ⟨by omega⟩
  -- Taking determinants gives |z|^n = |det A|^m, fixing the scalar's modulus.
  have hd := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => ‖B.det‖) hpow
  have hzpow : ‖z‖ ^ n = 1 := by
    simpa [Matrix.det_pow, Matrix.det_smul, norm_pow, hdet] using hd.symm
  have hz := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne n)).mp hzpow
  -- Spectral mapping sends each Satake root to a spectral value of the scalar matrix.
  have hroot : A.charpoly.IsRoot α := (hpoly α).symm.trans hα
  have hmem := spectrum.pow_mem_pow A m (Matrix.mem_spectrum_of_isRoot_charpoly hroot)
  rw [hpow, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq] at hmem
  have hval : α ^ m = z := hmem
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg α) (Nat.ne_of_gt hm)).mp
  simpa [norm_pow, hz] using congrArg norm hval

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_generalized_ramanujan.main := by
  intro periodic remaining arch fin K _ _ n hn ω
  refine ⟨?_, arch K n hn ω, fin K n hn ω⟩
  intro φ hφ v c hc
  by_cases h : ∃ (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (z : ℂ),
      (∀ X : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c X = A.charpoly.eval X) ∧
      ‖A.det‖ = 1 ∧ 0 < m ∧ A ^ m = z • 1
  · obtain ⟨A, m, z, hp, hd, hm, hz⟩ := h
    exact periodic n _ hn c A hp hd m z hm hz
  · exact remaining K n hn ω φ hφ v c hc h

end OMA.R_wpc_generalized_ramanujan_R2
