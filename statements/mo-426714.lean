import Mathlib

namespace OMA.S_mo_426714

/-- The Lie algebra $\mathfrak{u}(n)$ of $U(n)$, consisting of skew-Hermitian $n \times n$
complex matrices, as a real vector space. -/
def skewHermitianSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | A.conjTranspose = -A}
  add_mem' {A B} hA hB := by
    change A.conjTranspose = -A at hA
    change B.conjTranspose = -B at hB
    change (A + B).conjTranspose = -(A + B)
    rw [Matrix.conjTranspose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' c {A} hA := by
    change A.conjTranspose = -A at hA
    change (c • A).conjTranspose = -(c • A)
    rw [Matrix.conjTranspose_smul, star_trivial, hA, smul_neg]

/-- The realification of the complex representation $\lambda_1 \otimes \overline{\lambda_1}
\cong M_n(\mathbb{C})$ of $U(n)$ (acting by conjugation) is isomorphic as a real
$U(n)$-representation to two copies of the adjoint representation $\mathrm{Ad}(U(n))$
on $\mathfrak{u}(n)$. -/
theorem main : ∀ (n : ℕ),
    ∃ e : (skewHermitianSubspace n × skewHermitianSubspace n) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ,
      ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (X Y : skewHermitianSubspace n),
        e (⟨U.1 * X.1 * U.1.conjTranspose, by
            have hX : X.1.conjTranspose = -X.1 := X.2
            change (U.1 * X.1 * U.1.conjTranspose).conjTranspose =
              -(U.1 * X.1 * U.1.conjTranspose)
            simp [Matrix.conjTranspose_mul, hX, Matrix.mul_assoc]⟩,
           ⟨U.1 * Y.1 * U.1.conjTranspose, by
            have hY : Y.1.conjTranspose = -Y.1 := Y.2
            change (U.1 * Y.1 * U.1.conjTranspose).conjTranspose =
              -(U.1 * Y.1 * U.1.conjTranspose)
            simp [Matrix.conjTranspose_mul, hY, Matrix.mul_assoc]⟩) =
        U.1 * e (X, Y) * U.1.conjTranspose := by
  sorry

end OMA.S_mo_426714
