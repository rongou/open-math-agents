import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cominuscule Property of Nilpotent Orbits (MO 151904)

A parabolic subgroup `P` of a complex reductive Lie group `G` is cominuscule (so `G/P` is a
compact Hermitian symmetric space) precisely when the Levi grading of `g = Lie(G)` is a
3-grading `g = g_{-1} ⊕ g_0 ⊕ g_1`, equivalently the nilradical `u = g_1` of `p = g_0 ⊕ g_1`
is abelian (`[u, u] = 0`).

The moment map image `Φ(T^*(G/P)) = G · u` is the closure of the Richardson orbit `O_P`.
We formalize the structural characterization of these cominuscule (abelian-radical / height ≤ 2
/ spherical) nilpotent orbits:
1. For any 3-graded Lie algebra `L = g_{-1} ⊕ g_0 ⊕ g_1`, every `e ∈ g_1` (and hence every
   orbit element `α(e)` under any Lie automorphism `α`) satisfies the Panyushev/spherical
   height-2 bound `ad(e)^3 = 0` on `L`, and `g_1` carries the symmetric Jordan triple product
   `[[x, y], z] = [[z, y], x]` for `x, z ∈ g_1`, `y ∈ g_{-1}`.
2. In Type `A_{n-1}` (`gl_n`), the moment-map image `GL_n(K) · u_{n, k}` of `T^* Gr(k, n)` is
   EXACTLY the variety of square-zero matrices of rank at most `min k (n - k)`. Consequently,
   `P_k` and `P_{n-k}` yield the same orbit closure, and for every `n ≥ 3` the 3-block Jordan
   nilpotent matrix `J_3 ⊕ 0` (`J^3 = 0`, `trace = 0`, `J^2 ≠ 0`) lies outside `GL_n(K) · u_{n, k}`
   for all `k`.
3. In classical Types `C_n` (`sp_{2n}`, Lagrangian Grassmannian) and `D_n` (`so_{2n}`,
   orthogonal Grassmannian), the cominuscule nilradicals `{[[0, S], [0, 0]] : S.transpose = S}` and
   `{[[0, A], [0, 0]] : A.transpose = -A}` lie in `sp_{2n}` and `so_{2n}` respectively, satisfy `X Y = 0`
   (abelian and square-zero), and satisfy `ad(X)^3 = 0` on `Mat_{2n×2n}(K)`.
-/

namespace OMA.S_mo_151904

/-- A 3-grading `L = g_{-1} ⊕ g_0 ⊕ g_1` of a Lie algebra `L` over `K`, characterizing
cominuscule parabolic subalgebras `p = g_0 ⊕ g_1` with abelian nilradical `u = g_1`. -/
structure CominusculeThreeGrading (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] where
  gNeg : Submodule K L
  gZero : Submodule K L
  gPos : Submodule K L
  span_eq_top : gNeg ⊔ gZero ⊔ gPos = ⊤
  bracket_pos_pos : ∀ x ∈ gPos, ∀ y ∈ gPos, ⁅x, y⁆ = 0
  bracket_neg_neg : ∀ x ∈ gNeg, ∀ y ∈ gNeg, ⁅x, y⁆ = 0
  bracket_zero_pos : ∀ x ∈ gZero, ∀ y ∈ gPos, ⁅x, y⁆ ∈ gPos
  bracket_zero_neg : ∀ x ∈ gZero, ∀ y ∈ gNeg, ⁅x, y⁆ ∈ gNeg
  bracket_pos_neg : ∀ x ∈ gPos, ∀ y ∈ gNeg, ⁅x, y⁆ ∈ gZero

/-- The nilradical `u_{n, k} ⊆ Mat_{n×n}(K)` of the standard maximal (cominuscule) parabolic
subgroup `P_k ⊆ GL_n(K)` stabilizing `span(e_0, ..., e_{k-1})`: matrices supported strictly in
the upper-right `k × (n - k)` block. -/
def IsTypeACominusculeNilradical {K : Type*} [Zero K] (n k : ℕ)
    (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, ¬ (i.val < k ∧ k ≤ j.val) → A i j = 0

/-- The `3 × 3` nilpotent Jordan block padded by zeros to size `n × n`. -/
def jordan3Matrix (K : Type*) [Zero K] [One K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0

/-- The block strictly-upper-triangular `2n × 2n` matrix `[[0, B], [0, 0]]`. -/
def blockUpperMatrix {K : Type*} [Zero K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 B 0 0

/-- The standard symplectic form matrix `Ω = [[0, I_n], [-I_n, 0]]` defining `sp_{2n}(K)`. -/
def symplecticFormMatrix (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The split symmetric bilinear form matrix `J = [[0, I_n], [I_n, 0]]` defining `so_{2n}(K)`. -/
def splitOrthogonalFormMatrix (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 1 1 0

/-- Main theorem for MO 151904:
1. General cominuscule 3-grading: `ad(α e)^3 = 0` on the entire orbit `Aut(L) · g_1`, plus
   Jordan triple symmetry `[[x, y], z] = [[z, y], x]` on `g_1 × g_{-1} × g_1`.
2. Type `A_{n-1}` exact classification of the moment-map image `GL_n(K) · u_{n, k}` as
   `{X | X^2 = 0 ∧ rank(X) ≤ min k (n - k)}`, `P_k ↔ P_{n-k}` duality, and `J_3` non-membership.
3. Classical Types `C_n` and `D_n` cominuscule nilradicals inside `sp_{2n}` and `so_{2n}` with
   `X Y = 0` and `ad(X)^3 = 0`. -/
theorem main :
    (∀ (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L]
      (G : CominusculeThreeGrading K L),
      (∀ (α : L ≃ₗ⁅K⁆ L) (e : L), e ∈ G.gPos → ∀ z : L,
        ⁅α e, ⁅α e, ⁅α e, z⁆⁆⁆ = 0) ∧
      (∀ x ∈ G.gPos, ∀ z ∈ G.gPos, ∀ y ∈ G.gNeg,
        ⁅⁅x, y⁆, z⁆ = ⁅⁅z, y⁆, x⁆)) ∧
    (∀ (K : Type) [Field K] (n k : ℕ) (_hk : k ≤ n),
      (∀ A B : Matrix (Fin n) (Fin n) K,
        IsTypeACominusculeNilradical n k A → IsTypeACominusculeNilradical n k B →
        A * B = 0) ∧
      (∀ X : Matrix (Fin n) (Fin n) K,
        (∃ g : Matrix.GeneralLinearGroup (Fin n) K,
          IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * X *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))) ↔
        X * X = 0 ∧ Module.finrank K (LinearMap.range X.mulVecLin) ≤ min k (n - k)) ∧
      (∀ X : Matrix (Fin n) (Fin n) K,
        (∃ g : Matrix.GeneralLinearGroup (Fin n) K,
          IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * X *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))) ↔
        (∃ g : Matrix.GeneralLinearGroup (Fin n) K,
          IsTypeACominusculeNilradical n (n - k) ((g : Matrix (Fin n) (Fin n) K) * X *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))))) ∧
    (∀ (K : Type) [Field K] (n : ℕ), 3 ≤ n →
      (jordan3Matrix K n) ^ 3 = 0 ∧
      Matrix.trace (jordan3Matrix K n) = 0 ∧
      (jordan3Matrix K n) * (jordan3Matrix K n) ≠ 0 ∧
      ∀ k : ℕ, k ≤ n →
        ¬ ∃ g : Matrix.GeneralLinearGroup (Fin n) K,
          IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * jordan3Matrix K n *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))) ∧
    (∀ (K : Type) [CommRing K] (n : ℕ) (S₁ S₂ A₁ A₂ : Matrix (Fin n) (Fin n) K),
      S₁.transpose = S₁ → S₂.transpose = S₂ → A₁.transpose = -A₁ → A₂.transpose = -A₂ →
      ((blockUpperMatrix S₁).transpose * symplecticFormMatrix K n +
        symplecticFormMatrix K n * blockUpperMatrix S₁ = 0 ∧
       blockUpperMatrix S₁ * blockUpperMatrix S₂ = 0 ∧
       ∀ Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K,
         let X := blockUpperMatrix S₁
         X * (X * (X * Z - Z * X) - (X * Z - Z * X) * X) -
           (X * (X * Z - Z * X) - (X * Z - Z * X) * X) * X = 0) ∧
      ((blockUpperMatrix A₁).transpose * splitOrthogonalFormMatrix K n +
        splitOrthogonalFormMatrix K n * blockUpperMatrix A₁ = 0 ∧
       blockUpperMatrix A₁ * blockUpperMatrix A₂ = 0 ∧
       ∀ Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K,
         let X := blockUpperMatrix A₁
         X * (X * (X * Z - Z * X) - (X * Z - Z * X) * X) -
           (X * (X * Z - Z * X) - (X * Z - Z * X) * X) * X = 0)) := by
  sorry

end OMA.S_mo_151904
