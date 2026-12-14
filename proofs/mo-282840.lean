import OMAStatements.S_mo_282840
import Mathlib
-- Credit: @Oceanswave
-- Diagonalize the Hermitian generator, then compare its real eigenvalues
-- with the arguments of the unitary phases modulo full turns.
open OMA.S_mo_282840 Matrix Complex

private lemma phase {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) :
    exp (((z.arg + 2*Real.pi*(k:ℝ) : ℝ):ℂ)*I) = z := by
  have h : exp ((z.arg : ℂ)*I) = z := by
    simpa [hz] using norm_mul_exp_arg_mul_I z
  exact (exp_eq_exp_iff_exists_int.mpr ⟨k,by push_cast; ring⟩).trans h

private lemma conjugate_exp {n} (Q : Mat n) (hq : Qᴴ * Q = 1) (t : Fin n → ℝ) :
    NormedSpace.exp (I • (Q * diagonal (fun j => (t j:ℂ)) * Qᴴ)) =
    Q * diagonal (fun j => exp ((t j:ℂ)*I)) * Qᴴ := by
  have qu : IsUnit Q := isUnit_iff_exists_inv'.mpr ⟨_,hq⟩
  have eq : I • (Q * diagonal (fun j => (t j:ℂ)) * Qᴴ) =
      Q * diagonal (fun j => I * (t j:ℂ)) * Qᴴ := by
    rw [← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
    rfl
  rw [eq,← Matrix.inv_eq_left_inv hq,Matrix.exp_conj _ _ qu,Matrix.exp_diagonal]
  congr 2
  congr 1
  funext j
  simp [mul_comm,Complex.exp_eq_exp_ℂ]

theorem OMA.solution : type_of% @OMA.S_mo_282840.main := by
  intro n m U g hU hg
  constructor
  · rintro ⟨c,hc⟩
    let A := ∑ j, (c j:ℂ) • g j
    have ha : A.IsHermitian := by
      change (∑ j, (c j:ℂ) • g j)ᴴ = _
      simp [A,conjTranspose_sum,conjTranspose_smul,(hg _).eq]
    let Q : Mat n := ha.eigenvectorUnitary
    let t := ha.eigenvalues
    have hq : Qᴴ*Q=1 := (Matrix.mem_unitaryGroup_iff').mp ha.eigenvectorUnitary.prop
    have spec : A = Q * diagonal (fun j => (t j:ℂ)) * Qᴴ := ha.spectral_theorem
    let z := fun j => exp ((t j : ℂ)*I)
    -- The canonical reduction to (-π,π] gives the branch integer directly.
    let k (j) := toIocDiv Real.two_pi_pos (-Real.pi) (t j)
    have hk (j) : t j = (z j).arg + 2*Real.pi*(k j:ℝ) := by
      change t j = (exp ((t j : ℂ)*I)).arg + _
      rw [arg_exp_mul_I, toIocMod]
      simp only [k,zsmul_eq_mul]
      ring
    refine ⟨Q,z,k,c,hq,?_,?_⟩
    · change NormedSpace.exp (I • A) = U at hc
      rw [← hc,spec]
      exact conjugate_exp Q hq t
    · simpa only [← hk] using spec
  · rintro ⟨Q,z,k,c,hq,hz,ha⟩
    have Qunit : Q ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hq
    have hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
    have dunit : diagonal z ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      have h := mul_mem (mul_mem (Unitary.star_mem Qunit) hu) Qunit
      change Qᴴ * U * Q ∈ Matrix.unitaryGroup (Fin n) ℂ at h
      rw [hz,← Matrix.mul_assoc Qᴴ,← Matrix.mul_assoc Qᴴ,hq,Matrix.one_mul,Matrix.mul_assoc,hq,Matrix.mul_one] at h
      exact h
    have modulus (j) : ‖z j‖ = 1 := by
      have e := congrArg (fun M : Mat n => M j j) (Matrix.mem_unitaryGroup_iff'.mp dunit)
      change ((diagonal z)ᴴ * diagonal z) j j = _ at e
      simp [Matrix.conjTranspose, diagonal_transpose, diagonal_map] at e
      have sq := congrArg norm e
      simp at sq
      nlinarith [norm_nonneg (z j)]
    refine ⟨c,?_⟩
    rw [ha,conjugate_exp Q hq,hz]
    simp only [phase (modulus _) _]
