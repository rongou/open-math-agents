import OMAReductions.R_oeis_a228143_R1
import Mathlib

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-!
For the two quaternionic residue classes, separate the arithmetic of the Apéry
moments from the structure of a symmetric form admitting a split quaternion
action. The two off-diagonal matrix units square to zero and their
anticommutator is the identity. Skew-adjointness is taken with respect to the
Hankel pairing, which may be degenerate.
-/

namespace OMA.R_oeis_a228143_R1_H4_R1

open OMA.S_oeis_a228143
open scoped Kronecker Matrix

/-- The arithmetic input asks for skew-adjoint split quaternion generators. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], (p % 40 = 11 ∨ p % 40 = 19) →
  let K := AlgebraicClosure (ZMod p)
  let d := (p - 1) / 2 + 1
  let H : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => (apery' (i.val + j.val) : K)
  ∃ u v : Module.End K (Fin d → K),
    (∀ x, u (u x) = 0) ∧ (∀ x, v (v x) = 0) ∧ (∀ x, u (v x) + v (u x) = x) ∧
    (∀ x y, H.toBilin' (u x) y = -H.toBilin' x (u y)) ∧
    (∀ x y, H.toBilin' (v x) y = -H.toBilin' x (v y))

/-- The module of a split quaternion action has a basis in which its symmetric
pairing is the standard two-dimensional alternating form tensored with a skew form. -/
def H2 : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (r : ℕ), Module.finrank K V = r + r →
    ∀ B : LinearMap.BilinForm K V, B.IsSymm → ∀ u v : Module.End K V,
    (∀ x, u (u x) = 0) → (∀ x, v (v x) = 0) → (∀ x, u (v x) + v (u x) = x) →
    (∀ x y, B (u x) y = -B x (u y)) → (∀ x y, B (v x) y = -B x (v y)) →
    ∃ (b : Module.Basis (Fin 2 × Fin r) K V) (C : Matrix (Fin r) (Fin r) K),
      Cᵀ = -C ∧ B.toMatrix b = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K) ⊗ₖ C

theorem main : H1 → H2 → OMA.R_oeis_a228143_R1.H4 := by
  classical
  intro arithmetic splitForm p hp hres
  let K := AlgebraicClosure (ZMod p)
  let d := (p - 1) / 2 + 1
  let r := (p + 1) / 4
  let H : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => (apery' (i.val + j.val) : K)
  have hd : d = r + r := by dsimp [d, r]; omega
  have hsym : H.IsSymm := by
    ext i j
    simp [H, Matrix.transpose_apply, Nat.add_comm]
  obtain ⟨u, v, hu, hv, huv, hBu, hBv⟩ := arithmetic p hres
  obtain ⟨b, C, hC, hgram⟩ := splitForm K (Fin d → K) r (by simpa using hd)
    H.toBilin' (Matrix.isSymm_toBilin'_iff_isSymm.mpr hsym) u v hu hv huv hBu hBv
  let e : Fin d ≃ Fin 2 × Fin r := (finCongr (show d = 2 * r by omega)).trans finProdFinEquiv.symm
  let b' := b.reindex e.symm
  let std := Pi.basisFun K (Fin d)
  let U := std.toMatrix b'
  refine ⟨e, U, !![0, 1; -1, 0], C, ?_, hC, ?_⟩
  · exact (std.isUnit_det b').ne_zero
  have changeBasis : Uᵀ * H * U = H.toBilin'.toMatrix b' := by
    simpa [U, std, LinearMap.BilinForm.toMatrix_basisFun] using
      LinearMap.BilinForm.toMatrix_mul_basis_toMatrix std b' H.toBilin'
  rw [changeBasis, ← hgram]
  ext i j
  simp [Matrix.reindex_apply, LinearMap.BilinForm.toMatrix_apply, b']

end OMA.R_oeis_a228143_R1_H4_R1
