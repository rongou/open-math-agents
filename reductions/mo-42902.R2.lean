import OMAStatements.S_mo_42902

/-!
# Reduction R2 for mo-42902 (Marcus–de Oliveira conjecture)

Credit: @bigdegenenergy

Split by matrix size:
* H1 (provable now): the case `n ≤ 2`. For `n = 2` we have
  `det(A+B) = det A + det B + tr(adj(A) B)`. Expanding this in the unitary frames gives
  `det(A+B) = t·(α₁+β₁)(α₂+β₂) + (1-t)·(α₁+β₂)(α₂+β₁)` with `t = |⟨u₁,v₁⟩|² ∈ [0,1]`.
  The cases `n = 0, 1` are immediate.
* H2 (open remainder): the full conjecture for `n ≥ 3`.
Combination: case split on `n ≤ 2`.
-/

namespace OMA.R_mo_42902_R2

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 2 → ∀ (α β : Fin n → ℂ) (U V : Matrix.unitaryGroup (Fin n) ℂ),
    let A : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal α * star (U : Matrix (Fin n) (Fin n) ℂ)
    let B : Matrix (Fin n) (Fin n) ℂ := (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal β * star (V : Matrix (Fin n) (Fin n) ℂ)
    (A + B).det ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i)))

def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (α β : Fin n → ℂ) (U V : Matrix.unitaryGroup (Fin n) ℂ),
    let A : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal α * star (U : Matrix (Fin n) (Fin n) ℂ)
    let B : Matrix (Fin n) (Fin n) ℂ := (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal β * star (V : Matrix (Fin n) (Fin n) ℂ)
    (A + B).det ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_42902.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 2
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_mo_42902_R2
