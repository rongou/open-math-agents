import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Veronese Surface in `P^5`: Secant Hypersurface, Isomorphic Projection to `P^4`, and Severi-Russo Characterization

This file formalizes the projective geometry of the Veronese surface `v_2(P^2) subset P^5`
and the key geometric mechanism in Severi's theorem (Russo, *Tangents and Secants of Algebraic
Varieties*, Theorem 3.2.5) over any field `K` with `char K != 2`:

1. **Secant hypersurface equation**: Identifying `P^5` with `P(Sym_3(K))`, a symmetric
   `3 x 3` matrix `M` lies on the secant variety `Sec(v_2(P^2))` (i.e. is a linear combination
   of at most two Veronese points `c_1 v_2(u) + c_2 v_2(v)`) if and only if `det(M) = 0`.
2. **Isomorphic projection to `P^4`**: The identity matrix `I_3` satisfies `det(I_3) = 1 != 0`,
   so `I_3` lies outside `Sec(v_2(P^2))` and outside every tangent plane `T_{[u]} v_2(P^2)`.
   Hence linear projection from `[I_3]` embeds `v_2(P^2)` isomorphically into `P^4`.
3. **Entry-locus conics `Sigma_z` and unique intersection `Sigma_z cap Sigma_u`**:
   - If a rank-2 secant point `M = c_1 v_2(u) + c_2 v_2(v)` (`c_1, c_2 != 0`, `u, v` linearly
     independent) has kernel vector `w`, then `u . w = 0` and `v . w = 0`, so every entry-locus
     point lies on the Veronese conic `v_2(L_w)` in the plane `{N : N w = 0}`.
   - For any two linearly independent kernel vectors `w_1, w_2`, the intersection of the two
     conics `v_2(L_{w_1}) cap v_2(L_{w_2})` is a single projective point `[v_2(w_1 x w_2)]`.
4. **Russo-Severi projective equivalence theorem**: Any map `psi : K^3 -> K^6` whose six
   coordinates are quadratic forms (homogeneous of degree 2 with bilinear polarization, so
   every line in `P^2` maps to a conic in `P^5`) with nondegenerate image in `P^5` is
   projectively equivalent to the Veronese embedding `v_2 : P^2 -> P^5` via an invertible
   linear transformation `A : (Fin 6 -> K) equiv_K (Fin 6 -> K)`.
-/

namespace OMA.S_mo_234425

/-- A symmetric `3 x 3` matrix over `K`, giving homogeneous coordinates on `P^5 = P(Sym_3(K))`. -/
structure Sym3 (K : Type) where
  a00 : K
  a11 : K
  a22 : K
  a01 : K
  a02 : K
  a12 : K

/-- Identity symmetric `3 x 3` matrix `I_3`. -/
def sym3One {K : Type} [Zero K] [One K] : Sym3 K :=
  ⟨1, 1, 1, 0, 0, 0⟩

/-- Addition of symmetric `3 x 3` matrices. -/
def sym3Add {K : Type} [Add K] (M N : Sym3 K) : Sym3 K :=
  ⟨M.a00 + N.a00, M.a11 + N.a11, M.a22 + N.a22,
   M.a01 + N.a01, M.a02 + N.a02, M.a12 + N.a12⟩

/-- Scalar multiplication of a symmetric `3 x 3` matrix. -/
def sym3Smul {K : Type} [Mul K] (c : K) (M : Sym3 K) : Sym3 K :=
  ⟨c * M.a00, c * M.a11, c * M.a22, c * M.a01, c * M.a02, c * M.a12⟩

/-- Determinant of a symmetric `3 x 3` matrix. -/
def detSym3 {K : Type} [CommRing K] (M : Sym3 K) : K :=
  M.a00 * (M.a11 * M.a22 - M.a12 * M.a12) -
  M.a01 * (M.a01 * M.a22 - M.a12 * M.a02) +
  M.a02 * (M.a01 * M.a12 - M.a11 * M.a02)

/-- Action of a symmetric `3 x 3` matrix on a column vector `w : Fin 3 -> K`. -/
def sym3MulVec {K : Type} [CommRing K] (M : Sym3 K) (w : Fin 3 → K) : Fin 3 → K
  | 0 => M.a00 * w 0 + M.a01 * w 1 + M.a02 * w 2
  | 1 => M.a01 * w 0 + M.a11 * w 1 + M.a12 * w 2
  | 2 => M.a02 * w 0 + M.a12 * w 1 + M.a22 * w 2

/-- Standard dot product on `K^3`. -/
def dot3 {K : Type} [CommRing K] (u v : Fin 3 → K) : K :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `K^3`. -/
def cross3 {K : Type} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- The Veronese map `v_2 : K^3 -> Sym_3(K)`, sending `u` to the rank-1 matrix `u u^T`. -/
def veronese {K : Type} [CommRing K] (u : Fin 3 → K) : Sym3 K :=
  ⟨u 0 * u 0, u 1 * u 1, u 2 * u 2, u 0 * u 1, u 0 * u 2, u 1 * u 2⟩

/-- The Veronese map as a coordinate vector `v_2 : K^3 -> K^6`. -/
def veroneseVec {K : Type} [CommRing K] (u : Fin 3 → K) : Fin 6 → K
  | 0 => u 0 * u 0
  | 1 => u 1 * u 1
  | 2 => u 2 * u 2
  | 3 => u 0 * u 1
  | 4 => u 0 * u 2
  | 5 => u 1 * u 2

/-- Tangent vector `u v^T + v u^T` to the Veronese surface at `u` in direction `v`. -/
def veroneseTangent {K : Type} [CommRing K] (u v : Fin 3 → K) : Sym3 K :=
  ⟨2 * (u 0 * v 0), 2 * (u 1 * v 1), 2 * (u 2 * v 2),
   u 0 * v 1 + u 1 * v 0, u 0 * v 2 + u 2 * v 0, u 1 * v 2 + u 2 * v 1⟩

/-- A matrix `M` lies on the secant variety `Sec(v_2(P^2))` if `M = c_1 v_2(u) + c_2 v_2(v)`. -/
def IsSecantPoint {K : Type} [CommRing K] (M : Sym3 K) : Prop :=
  ∃ (u v : Fin 3 → K) (c₁ c₂ : K),
    M = sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veronese v))

/-- Linear independence of two vectors in `K^3`. -/
def LinIndep2 {K : Type} [CommRing K] (u v : Fin 3 → K) : Prop :=
  ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0

/-- A function `f : K^3 -> K` is a quadratic form if it is homogeneous of degree 2 and its
polarization `B(u, v) = f(u + v) - f(u) - f(v)` is bilinear. -/
def IsQuadraticForm {K : Type} [CommRing K] (f : (Fin 3 → K) → K) : Prop :=
  (∀ (c : K) (x : Fin 3 → K), f (c • x) = c * c * f x) ∧
  (∀ u₁ u₂ v : Fin 3 → K,
    f (u₁ + u₂ + v) - f (u₁ + u₂) - f v =
      (f (u₁ + v) - f u₁ - f v) + (f (u₂ + v) - f u₂ - f v)) ∧
  (∀ (c : K) (u v : Fin 3 → K),
    f (c • u + v) - f (c • u) - f v = c * (f (u + v) - f u - f v))

/-- Nondegeneracy of a map `psi : K^3 -> K^6`: its image is not contained in any hyperplane. -/
def IsNondegenerate6 {K : Type} [CommRing K] (psi : (Fin 3 → K) → (Fin 6 → K)) : Prop :=
  ∀ α : Fin 6 → K, (∀ x : Fin 3 → K, ∑ i : Fin 6, α i * psi x i = 0) → α = 0

/-- Main theorem establishing the secant hypersurface equation, isomorphic projection to `P^4`,
entry-locus conic intersection property, and the Russo-Severi projective equivalence
characterization of the Veronese surface `v_2(P^2) subset P^5`. -/
theorem main :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ M : Sym3 K, IsSecantPoint M ↔ detSym3 M = 0) ∧
      (detSym3 (sym3One (K := K)) = 1 ∧
        ¬ IsSecantPoint (sym3One (K := K)) ∧
        (∀ (u v : Fin 3 → K) (c₁ c₂ t : K),
          sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veroneseTangent u v)) =
            sym3Smul t (sym3One (K := K)) → t = 0)) ∧
      (∀ (u v w : Fin 3 → K) (c₁ c₂ : K),
        c₁ ≠ 0 → c₂ ≠ 0 → LinIndep2 u v →
        sym3MulVec (sym3Add (sym3Smul c₁ (veronese u)) (sym3Smul c₂ (veronese v))) w = 0 →
        dot3 u w = 0 ∧ dot3 v w = 0) ∧
      (∀ (w₁ w₂ : Fin 3 → K),
        LinIndep2 w₁ w₂ →
        cross3 w₁ w₂ ≠ 0 ∧
        dot3 (cross3 w₁ w₂) w₁ = 0 ∧
        dot3 (cross3 w₁ w₂) w₂ = 0 ∧
        (∀ x : Fin 3 → K, dot3 x w₁ = 0 → dot3 x w₂ = 0 →
          ∃ c : K, x = c • cross3 w₁ w₂ ∧
            veronese x = sym3Smul (c * c) (veronese (cross3 w₁ w₂)))) ∧
      (∀ psi : (Fin 3 → K) → (Fin 6 → K),
        (∀ i : Fin 6, IsQuadraticForm (fun x => psi x i)) →
        IsNondegenerate6 psi →
        ∃ A : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K), ∀ x : Fin 3 → K, psi x = A (veroneseVec x)) := by
  sorry

end OMA.S_mo_234425
