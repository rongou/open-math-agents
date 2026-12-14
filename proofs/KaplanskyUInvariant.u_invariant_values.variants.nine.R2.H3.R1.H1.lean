import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H3_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-!
# The eight-square composition law

The matrix of octonion left multiplication and the matrix of multiplication by the
conjugate are adjoints for the diagonal norm pairing. Their product is the norm
times the identity, which gives the two norm identities over any field.
-/

namespace PfisterOctonion

variable {F I : Type} [Field F] [Fintype I]

private def dot (w x y : I → F) : F := ∑ i, w i * x i * y i

private def weights (a b c : F) : Fin 8 → F := ![1, a, b, a*b, c, a*c, b*c, a*b*c]

private def unitVec (F : Type) [Field F] : Fin 8 → F := Pi.single 0 1

/-- Left multiplication in the basis obtained by three Cayley–Dickson doublings,
with successive generator squares `-a`, `-b`, `-c`. -/
private def leftMatrix (a b c : F) (z : Fin 8 → F) : Matrix (Fin 8) (Fin 8) F :=
  !![z 0, -a*z 1, -b*z 2, -a*b*z 3, -c*z 4, -a*c*z 5, -b*c*z 6, -a*b*c*z 7;
     z 1, z 0, -b*z 3, b*z 2, -c*z 5, c*z 4, b*c*z 7, -b*c*z 6;
     z 2, a*z 3, z 0, -a*z 1, -c*z 6, -a*c*z 7, c*z 4, a*c*z 5;
     z 3, -z 2, z 1, z 0, -c*z 7, c*z 6, -c*z 5, c*z 4;
     z 4, a*z 5, b*z 6, a*b*z 7, z 0, -a*z 1, -b*z 2, -a*b*z 3;
     z 5, -z 4, b*z 7, -b*z 6, z 1, z 0, b*z 3, -b*z 2;
     z 6, -a*z 7, -z 4, a*z 5, z 2, -a*z 3, z 0, a*z 1;
     z 7, z 6, -z 5, -z 4, z 3, z 2, -z 1, z 0]

private def conjugate (z : Fin 8 → F) : Fin 8 → F :=
  ![z 0, -z 1, -z 2, -z 3, -z 4, -z 5, -z 6, -z 7]

private def leftMul (a b c : F) (z : Fin 8 → F) := (leftMatrix a b c z).mulVecLin

private lemma conjugate_norm (a b c : F) (z : Fin 8 → F) :
    dot (weights a b c) (conjugate z) (conjugate z) = dot (weights a b c) z z := by
  simp [dot, conjugate, Fin.sum_univ_succ]

private lemma left_unit (a b c : F) (z : Fin 8 → F) :
    leftMul a b c z (unitVec F) = z := by
  change (leftMatrix a b c z).mulVec (Pi.single 0 1) = z
  rw [Matrix.mulVec_single_one]
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 3200000 in
private lemma adjoint (a b c : F) (z x y : Fin 8 → F) :
    dot (weights a b c) x (leftMul a b c (conjugate z) y) =
      dot (weights a b c) (leftMul a b c z x) y := by
  simp [leftMul, Matrix.mulVec, dotProduct, dot,
    weights, leftMatrix, conjugate, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 4800000 in
private lemma conj_left_cancel (a b c : F) (z x : Fin 8 → F) :
    leftMul a b c (conjugate z) (leftMul a b c z x) = dot (weights a b c) z z • x := by
  funext i
  fin_cases i <;>
    simp [leftMul, Matrix.mulVec, dotProduct, dot,
      weights, leftMatrix, conjugate, Fin.sum_univ_succ] <;> ring

private lemma norm_left (a b c : F) (z x : Fin 8 → F) :
    dot (weights a b c) (leftMul a b c z x) (leftMul a b c z x) =
      dot (weights a b c) z z * dot (weights a b c) x x := by
  rw [← adjoint, conj_left_cancel]
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PfisterOctonion

open PfisterOctonion in
theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H3_R1.H1 := by
  dsimp only [OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H3_R1.H1]
  intro F _ a b c z
  refine ⟨leftMul a b c z, leftMul a b c (conjugate z), left_unit a b c z,
    ?_, norm_left a b c z, ?_, adjoint a b c z⟩
  · have h := conj_left_cancel a b c z (unitVec F)
    rw [left_unit] at h
    simpa only [dot, weights, unitVec] using h
  · intro x
    exact (norm_left a b c (conjugate z) x).trans (by rw [conjugate_norm]; rfl)
