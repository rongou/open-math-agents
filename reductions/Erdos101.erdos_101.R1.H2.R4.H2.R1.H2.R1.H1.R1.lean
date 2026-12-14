import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial

/-- Taking real and imaginary parts of a complex irreducible factor
expresses the real polynomial as a scalar multiple of a norm. -/
def H1 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G →
    ¬ Irreducible (G.map (algebraMap ℝ ℂ)) →
    ∃ (c : ℝ) (A B : MvPolynomial (Fin 2) ℝ),
      c ≠ 0 ∧ G = C c * (A ^ 2 + B ^ 2) ∧ IsRelPrime A B ∧
      2 * A.totalDegree ≤ G.totalDegree ∧ 2 * B.totalDegree ≤ G.totalDegree

/-- The affine plane Bézout bound for relatively prime real polynomials. -/
def H2 : Prop :=
  ∀ A B : MvPolynomial (Fin 2) ℝ, IsRelPrime A B →
    ∀ U : Finset ℝ², (∀ p ∈ U,
      eval (fun i => p i) A = 0 ∧ eval (fun i => p i) B = 0) →
      U.card ≤ A.totalDegree * B.totalDegree

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1.H1 := by
  intro hnorm hbez G hir hsplit U hU
  obtain ⟨c, A, B, hc, heq, hrel, hA, hB⟩ := hnorm G hir hsplit
  have hcommon := hbez A B hrel U (by
    intro p hp
    have hz := hU p hp
    rw [heq] at hz
    simp only [map_mul, eval_C, map_add, map_pow] at hz
    have hs := (mul_eq_zero.mp hz).resolve_left hc
    constructor <;> nlinarith [sq_nonneg (eval (fun i => p i) A),
      sq_nonneg (eval (fun i => p i) B)])
  rw [pow_two]
  exact hcommon.trans (Nat.mul_le_mul (by omega) (by omega))

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H1_R1
