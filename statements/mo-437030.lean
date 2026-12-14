import Mathlib

/-!
# The Gassmann pair of Klein four groups in the question is conjugate in SO(6)

Source: https://mathoverflow.net/questions/437030
Credit: @t1c1

The question gives two subgroups H1, H2 of SO(6), each made of the identity and three 6 x 6
permutation matrices (copied below from the question), and states that they are almost conjugate
but not conjugate in SO(6). `main` is that claim: some bijection from H1 to H2 sends each element
to an SO(6)-conjugate of it, and no g in SO(6) has g H1 g⁻¹ = H2. SO(6) is
`Matrix.specialOrthogonalGroup (Fin 6) ℝ`; conjugation by g acts on sets of matrices by h ↦ g h g⁻¹.
-/

namespace OMA.S_mo_437030

/-- `H₁`: the identity and the permutation matrices of (12)(34), (13)(24), (14)(23). -/
def H₁ : Set (Matrix (Fin 6) (Fin 6) ℝ) :=
  {1,
   !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0;
      0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1],
   !![0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1],
   !![0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]}

/-- `H₂`: the identity and the permutation matrices of (12)(34), (12)(56), (34)(56). -/
def H₂ : Set (Matrix (Fin 6) (Fin 6) ℝ) :=
  {1,
   !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0;
      0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1],
   !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
      0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0],
   !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0;
      0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0]}

theorem main :
    (∃ φ : H₁ ≃ H₂, ∀ h : H₁, ∃ g ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ,
      g * (h : Matrix (Fin 6) (Fin 6) ℝ) * g⁻¹ = φ h) ∧
    ¬ ∃ g ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ, (fun h => g * h * g⁻¹) '' H₁ = H₂ := by
  sorry

end OMA.S_mo_437030
