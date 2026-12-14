import Mathlib

/-!
# Set of orthogonal complements to open set in $Gr(k,\mathbb{C}^n)$ open in $Gr(n-k,\mathbb{C}^n)$?

Source: https://mathoverflow.net/questions/352727
Credit: @marcusbuffett

On the complex Grassmannian, taking the Hermitian orthogonal complement
carries Zariski open dense sets to Zariski open dense sets. We use the
standard affine graph charts for coordinate splittings of the ambient
space. In opposite charts the map is negative conjugate transpose,
which preserves polynomial zero loci by conjugating their coefficients.
-/

namespace OMA.S_mo_352727

open Set Module
open scoped Matrix InnerProductSpace

abbrev Grass (n k : ℕ) :=
  {V : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // finrank ℂ V = k}

noncomputable def graphMap {n k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n)
    (A : Matrix (Fin l) (Fin k) ℂ) :
    (Fin k → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 (Sum.elim x (A.mulVec x) ∘ e.symm)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, Function.comp_apply]
    cases e.symm i <;> simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, Function.comp_apply]
    cases e.symm i <;> simp [Matrix.mulVec_smul]

noncomputable def graphChart {n k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n)
    (A : Matrix (Fin l) (Fin k) ℂ) : Grass n k :=
  ⟨(graphMap e A).range, by
    have hinj : Function.Injective (graphMap e A) := by
      intro x y h
      funext i
      simpa [graphMap] using congrArg (fun v : EuclideanSpace ℂ (Fin n) => v (e (Sum.inl i))) h
    simpa using (LinearEquiv.ofInjective (graphMap e A) hinj).finrank_eq.symm⟩

def chartClosed {n k l : ℕ} (Z : Set (Grass n k)) : Prop :=
  ∀ e : Fin k ⊕ Fin l ≃ Fin n,
    ∃ equations : Set (MvPolynomial (Fin l × Fin k) ℂ), ∀ A,
      graphChart e A ∈ Z ↔
        ∀ p ∈ equations, MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0

def chartOpenDense {n k l : ℕ} (U : Set (Grass n k)) : Prop :=
  chartClosed (l := l) Uᶜ ∧
    ∀ Z, chartClosed (l := l) Z → U ⊆ Z → Z = univ

noncomputable def perp {n k l : ℕ} (h : k + l = n) (V : Grass n k) : Grass n l :=
  ⟨V.1ᗮ, by
    have hd := V.1.finrank_add_finrank_orthogonal
    rw [V.2] at hd
    have ha : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by
      rw [(EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).toLinearEquiv.finrank_eq]
      simp
    rw [ha] at hd
    omega⟩

theorem main :
  ∀ (n k l : ℕ) (h : k + l = n) (U : Set (Grass n k)),
    chartOpenDense (l := l) U → chartOpenDense (l := k) (perp h '' U) := by
  sorry

end OMA.S_mo_352727
