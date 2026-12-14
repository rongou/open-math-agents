import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# MathOverflow 297880: Degree of hypersurfaces in a Grassmannian and flag varieties

Formalizes the well-posedness of the Gelfand–Kapranov–Zelevinsky (GKZ) definition of the
degree of a hypersurface $Z = V(F) \subset \mathrm{Gr}(k, n)$ via pencils $P_{NM}$ parametrized
by the partial flag variety $\mathcal{Fl}(n; k - 1, k + 1) = \{N \subset M : \dim N = k - 1,
\dim M = k + 1\}$, together with the incidence dimension count and rank-1 tangent-vector
transversality argument in $T_L \mathrm{Gr}(k, n) \cong M_{k \times (n - k)}(K)$.
-/

namespace OMA.S_mo_297880

/-- Given a flag frame `A : Fin (k + 1) × Fin n → K` (rows `0 .. k - 2` spanning `N`,
row `k - 1` giving `v₀`, and row `k` giving `v₁`) and a vector `v : Fin n → K`, form the
`k × n` matrix whose first `k - 1` rows are the basis of `N` and whose last row is `v`. -/
def flagPlaneMatrix (k n : ℕ) {K : Type*} (A : Fin (k + 1) × Fin n → K)
    (v : Fin n → K) : Matrix (Fin k) (Fin n) K :=
  Matrix.of fun i j =>
    if h : i.1 < k - 1 then A (⟨i.1, by omega⟩, j) else v j

/-- Plücker coordinates (`k × k` minors) of the `k`-plane spanned by `N` and `v`. -/
def pluckerCoord (k n : ℕ) {K : Type*} [CommRing K]
    (A : Fin (k + 1) × Fin n → K) (v : Fin n → K) : (Fin k → Fin n) → K :=
  fun I => ((flagPlaneMatrix k n A v).submatrix id I).det

/-- The row vector `v₀` (row `k - 1`) of a flag frame `A`. -/
def frameV0 (k n : ℕ) (hk : 0 < k) {K : Type*} (A : Fin (k + 1) × Fin n → K) : Fin n → K :=
  fun j => A (⟨k - 1, by omega⟩, j)

/-- The row vector `v₁` (row `k`) of a flag frame `A`. -/
def frameV1 (k n : ℕ) {K : Type*} (A : Fin (k + 1) × Fin n → K) : Fin n → K :=
  fun j => A (⟨k, Nat.lt_succ_self k⟩, j)

/-- Plücker coordinates of the base point `N ⊕ K v₀` (corresponding to `[1 : 0]`) of the pencil. -/
def pluckerCoord0 (k n : ℕ) (hk : 0 < k) {K : Type*} [CommRing K]
    (A : Fin (k + 1) × Fin n → K) : (Fin k → Fin n) → K :=
  pluckerCoord k n A (frameV0 k n hk A)

/-- Plücker coordinates of the point `N ⊕ K v₁` (corresponding to `[0 : 1]`) of the pencil. -/
def pluckerCoord1 (k n : ℕ) {K : Type*} [CommRing K]
    (A : Fin (k + 1) × Fin n → K) : (Fin k → Fin n) → K :=
  pluckerCoord k n A (frameV1 k n A)

/-- Restriction of a Plücker polynomial `F` to the affine chart `s ↦ N ⊕ K (s • v₀ + v₁)`
of the pencil `P_{NM}` determined by the flag frame `A`. -/
noncomputable def pencilPoly (k n : ℕ) (hk : 0 < k) {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin k → Fin n) K) (A : Fin (k + 1) × Fin n → K) : Polynomial K :=
  MvPolynomial.aeval
    (fun I => Polynomial.C (pluckerCoord0 k n hk A I) * Polynomial.X +
              Polynomial.C (pluckerCoord1 k n A I)) F

/-- Number of distinct projective intersection points of the hypersurface `V(F)` with the
pencil `P_{NM}` determined by `A` (counting distinct affine roots plus `[1 : 0]` if
`F(p₀) = 0`), defined for pencils not contained in `V(F)`. -/
noncomputable def pencilInterCount (k n : ℕ) (hk : 0 < k) {K : Type*} [Field K] [DecidableEq K]
    (F : MvPolynomial (Fin k → Fin n) K) (A : Fin (k + 1) × Fin n → K) : ℕ :=
  (pencilPoly k n hk F A).roots.toFinset.card +
    if MvPolynomial.eval (pluckerCoord0 k n hk A) F = 0 then 1 else 0

/--
Main theorem answering MathOverflow 297880:
1. **Plücker linearity of pencils**: Along any pencil `P_{NM}`, the Plücker coordinates of
   `N ⊕ K (s • v₀ + t • v₁)` vary linearly as `s • p₀ + t • p₁`.
2. **GKZ well-posedness and Zariski-openness**: For any algebraically closed field `K`,
   `0 < k`, `d ≥ 1`, and homogeneous degree-`d` Plücker polynomial `F`, every pencil
   `P_{NM} ⊄ V(F)` meets `V(F)` in at most `d` distinct projective points, and there is an
   explicit polynomial `R` on the flag frames cutting out a Zariski-open subset `U = {R ≠ 0}`
   on which every pencil meets `V(F)` in exactly `d` distinct projective points; moreover `U`
   is nonempty whenever some pencil `P ⊄ V(F)` achieves `d` distinct intersection points.
3. **Incidence dimension count and rank-1 tangent-vector transversality**: For `3 ≤ n` and
   `0 < k < n`, the dimensions of `Gr(k, n)`, `Z`, the flag variety `Fl(n; k - 1, k + 1)`,
   and the incidence fiber satisfy the exact codimension-1 bounds over both smooth and
   singular loci; in `T_L Gr(k, n) ≅ M_{k × (n - k)}(K)`, rank-1 pencil tangent vectors
   `vecMulVec u w` span the full tangent space, so every proper tangent hyperplane `ker Λ`
   admits a transverse pencil direction.
4. **Degree-1 Schubert hyperplane**: Every general pencil meets a degree-1 Plücker hyperplane
   in exactly `1` point.
-/
theorem main :
    (∀ (K : Type) [CommRing K] (k n : ℕ) (hk : 0 < k)
        (A : Fin (k + 1) × Fin n → K) (s t : K),
      pluckerCoord k n A (s • frameV0 k n hk A + t • frameV1 k n A) =
        s • pluckerCoord0 k n hk A + t • pluckerCoord1 k n A) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] [DecidableEq K]
        (k n d : ℕ) (hk : 0 < k) (hd : 0 < d)
        (F : MvPolynomial (Fin k → Fin n) K),
      F.IsHomogeneous d →
      (∀ A : Fin (k + 1) × Fin n → K,
        pencilPoly k n hk F A ≠ 0 → pencilInterCount k n hk F A ≤ d) ∧
      ∃ R : MvPolynomial (Fin (k + 1) × Fin n) K,
        (∀ A : Fin (k + 1) × Fin n → K,
          MvPolynomial.eval A R ≠ 0 →
            pencilPoly k n hk F A ≠ 0 ∧ pencilInterCount k n hk F A = d) ∧
        ((∃ A₀ : Fin (k + 1) × Fin n → K,
            pencilPoly k n hk F A₀ ≠ 0 ∧ pencilInterCount k n hk F A₀ = d) →
          ∃ A : Fin (k + 1) × Fin n → K, MvPolynomial.eval A R ≠ 0)) ∧
    (∀ (K : Type) [Field K] (k n : ℕ), 3 ≤ n → 0 < k → k < n →
      let dimGr := k * (n - k)
      let dimZ := dimGr - 1
      let dimFiber := (k - 1) + (n - k - 1)
      let dimFl := (k - 1) * (n - k + 1) + 2 * (n - k - 1)
      (dimFl = dimGr + dimFiber - 1 ∧
       dimZ + (dimFiber - 1) < dimFl ∧
       (dimZ - 1) + dimFiber < dimFl) ∧
      Submodule.span K
        (Set.range fun p : (Fin k → K) × (Fin (n - k) → K) => Matrix.vecMulVec p.1 p.2) = ⊤ ∧
      (∀ Λ : Matrix (Fin k) (Fin (n - k)) K →ₗ[K] K, Λ ≠ 0 →
        ∃ (u : Fin k → K) (w : Fin (n - k) → K), Λ (Matrix.vecMulVec u w) ≠ 0)) ∧
    (∀ (K : Type) [Field K] [DecidableEq K] (k n : ℕ) (hk : 0 < k)
        (F : MvPolynomial (Fin k → Fin n) K),
      F.IsHomogeneous 1 →
      ∀ A : Fin (k + 1) × Fin n → K,
        MvPolynomial.eval (pluckerCoord0 k n hk A) F ≠ 0 →
          pencilPoly k n hk F A ≠ 0 ∧ pencilInterCount k n hk F A = 1) := by
  sorry

end OMA.S_mo_297880
