import OMAStatements.S_mo_454235

open Matrix
open scoped ComplexOrder

namespace OMA.P_mo_454235

private theorem outer_factor {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (hr : P.rank ≤ 1) :
    ∃ v : Fin n → ℂ, P = vecMulVec v (star v) := by
  classical
  let e := hP.isHermitian.eigenvalues
  have hc : Fintype.card {i // e i ≠ 0} ≤ 1 :=
    hP.isHermitian.rank_eq_card_non_zero_eigs ▸ hr
  let x : Fin n → ℂ := fun i => (Real.sqrt (e i) : ℂ)
  have hd : diagonal (RCLike.ofReal ∘ e : Fin n → ℂ) = vecMulVec x (star x) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq, vecMulVec_apply]
      change (e i : ℂ) = (Real.sqrt (e i) : ℂ) * star (Real.sqrt (e i) : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hP.eigenvalues_nonneg i)]
    · rw [diagonal_apply_ne _ hij, vecMulVec_apply]
      by_cases hi : e i = 0
      · simp [x, hi]
      · have hj : e j = 0 := by
          by_contra hn
          exact hij (congrArg Subtype.val
            (Fintype.card_le_one_iff.mp hc ⟨i, hi⟩ ⟨j, hn⟩))
        simp [x, hj]
  let V : Matrix (Fin n) (Fin n) ℂ := hP.isHermitian.eigenvectorUnitary
  refine ⟨V *ᵥ x, ?_⟩
  calc
    P = V * diagonal (RCLike.ofReal ∘ e : Fin n → ℂ) * Vᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose]
        using hP.isHermitian.spectral_theorem
    _ = vecMulVec (V *ᵥ x) (star (V *ᵥ x)) := by
      rw [hd, mul_vecMulVec, vecMulVec_mul, star_mulVec]

private theorem row_gram {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Uᴴ * U = ∑ i, vecMulVec (star (U i)) (U i) := by
  ext j k
  simp [mul_apply, Matrix.sum_apply, vecMulVec_apply]

end OMA.P_mo_454235

open OMA.P_mo_454235 in
theorem OMA.solution : type_of% @OMA.S_mo_454235.main := by
  classical
  intro n A
  constructor
  · rintro ⟨U, hU, hA⟩
    refine ⟨fun i => vecMulVec (star (U i)) (U i), fun i => ⟨?_, ?_, ?_⟩,
      (row_gram U).symm.trans hU⟩
    · exact posSemidef_vecMulVec_star_self _
    · exact rank_vecMulVec_le _ _
    · rw [vecMulVec_mul, hA i, vecMulVec_zero]
  · rintro ⟨P, hP, hsum⟩
    choose v hv using fun i => outer_factor (hP i).1 (hP i).2.1
    let U : Matrix (Fin n) (Fin n) ℂ := of fun i => star (v i)
    have hrow (i : Fin n) : P i = vecMulVec (star (U i)) (U i) := by
      change P i = vecMulVec (star (star (v i))) (star (v i))
      rw [star_star]
      exact hv i
    refine ⟨U, ?_, ?_⟩
    · rw [row_gram, ← hsum]
      exact Finset.sum_congr rfl fun i _ => (hrow i).symm
    · intro i
      have hi := (hP i).2.2
      rw [hrow i, vecMulVec_mul, vecMulVec_eq_zero] at hi
      rcases hi with hi | hi
      · have hz : U i = 0 := by simpa using congrArg star hi
        simp [hz]
      · exact hi
