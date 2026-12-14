import OMAStatements.S_arxiv_2309_01785
import Mathlib

private lemma invRel {K R : Type} [Field K] [Ring R] [Algebra K R] (a : Rˣ) (p c : K) (h : (a:R)^2 + p • (a:R) + c • 1 = 0) : c • (↑a⁻¹ : R) = -((a:R) + p • 1) := by
  have t := congrArg (fun x : R => x * (↑a⁻¹ : R)) h
  simp only [add_mul, smul_mul_assoc, one_mul, pow_two, mul_assoc, Units.mul_inv, mul_one, zero_mul] at t
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact t)

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d _ ha hb
  let A := (a : Module.End K V)
  let B := (b : Module.End K V)
  let I := (↑a⁻¹ : Module.End K V)
  let J := (↑b⁻¹ : Module.End K V)
  have hA : c • I = -(A + p • 1) := invRel a p c ha
  have hB : d • J = -(B + q • 1) := invRel b q d hb
  have swap : A * B + (c*d) • (J*I) = B*A + (c*d) • (I*J) := by
    have x : (c*d) • (J*I) = (d • J)*(c • I) := by simp [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c d]
    have y : (c*d) • (I*J) = (c • I)*(d • J) := by
      simp [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c d]
    rw [x,y,hA,hB]
    simp only [neg_mul_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul, smul_add, mul_comm q p]
    abel
  have h1 : A*I = 1 := Units.mul_inv a
  have h2 : I*A = 1 := Units.inv_mul a
  have h3 : B*J = 1 := Units.mul_inv b
  have h4 : J*B = 1 := Units.inv_mul b
  constructor
  · change A * (A*B + (c*d) • (J*I)) = (A*B + (c*d) • (J*I))*A
    nth_rw 1 [swap]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, h2, mul_one]
    rw [← mul_assoc A I J,h1,one_mul]
  · change B * (A*B + (c*d) • (J*I)) = (A*B + (c*d) • (J*I))*B
    nth_rw 2 [swap]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, h4, mul_one]
    rw [← mul_assoc B J I,h3,one_mul]
