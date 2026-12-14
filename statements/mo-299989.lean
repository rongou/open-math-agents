import Mathlib

namespace OMA.S_mo_299989

/-- A symmetric negative-definite intersection matrix `M` of a connected exceptional divisor
`C = ⋃ E_i` on a smooth surface: off-diagonal entries `E_i · E_j ≥ 0`, negative definite over `ℚ`,
and the dual graph (edges where `M i j > 0`) is connected. -/
structure IntersectionMatrix (n : ℕ) where
  mat : Fin n → Fin n → ℤ
  symm : ∀ i j, mat i j = mat j i
  nonneg_off_diag : ∀ i j, i ≠ j → 0 ≤ mat i j
  neg_def : ∀ v : Fin n → ℚ, v ≠ 0 →
    (∑ i, ∑ j, v i * (mat i j : ℚ) * v j) < 0
  connected : ∀ i j : Fin n, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < mat a b) i j

/-- An effective cycle `z : Fin n → ℕ` (representing `Z = ∑ z_i E_i`) is anti-nef (admissible) if
it is nonzero and `Z · E_j ≤ 0` for every component `E_j`. -/
def IsAntiNef {n : ℕ} (M : IntersectionMatrix n) (z : Fin n → ℕ) : Prop :=
  (∃ i, 0 < z i) ∧ ∀ j, (∑ i, M.mat j i * (z i : ℤ)) ≤ 0

/-- Artin's Fundamental Cycle Theorem (mo-299989): for any connected negative-definite
intersection matrix of a surface singularity resolution, there exists a unique componentwise-minimal
anti-nef cycle `z*` (the fundamental cycle), and every component of `z*` has multiplicity `≥ 1`. -/
theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (M : IntersectionMatrix n),
      ∃! z : Fin n → ℕ,
        IsAntiNef M z ∧ (∀ i, 1 ≤ z i) ∧
        ∀ w : Fin n → ℕ, IsAntiNef M w → ∀ i, z i ≤ w i := by
  sorry

end OMA.S_mo_299989
