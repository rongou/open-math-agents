import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Formalization of `mo-444343`: Genus of a 3D Curve via Newton Polyhedra

Given a plane affine curve $\sum_{i,j} a_{i,j} k_x^i k_y^j = 0$, Baker–Khovanskii's theorem gives
its genus as the number of strictly interior lattice points of its 2D Newton polygon.
Over $\mathbb{C}$, a single equation $f(k_x, k_y, k_z) = 0$ defines a complex surface of
geometric genus $p_g = B^+(\Delta(f))$, whereas a curve in 3-space is a complete intersection
$f_1(k_x, k_y, k_z) = f_2(k_x, k_y, k_z) = 0$ (for a complex-valued polynomial $f = P + iQ$
on $\mathbb{R}^3$, the two real equations $P = 0$ and $Q = 0$).

By Khovanskii's theorem (1978), the geometric genus of a nondegenerate complete-intersection
curve $\{f_1 = f_2 = 0\} \subset (\mathbb{C}^*)^3$ with 3D Newton polytopes
$\Delta_1 = \Delta(f_1)$ and $\Delta_2 = \Delta(f_2)$ is
$$g(X) = B^+(\Delta_1 + \Delta_2) - B^+(\Delta_1) - B^+(\Delta_2),$$
realized algebraically as the dimension of the Poincaré-residue quotient
$V((\Delta_1 + \Delta_2)^\circ) / (f_2 V(\Delta_1^\circ) + f_1 V(\Delta_2^\circ))$.

This statement formalizes:
1. **Khovanskii's 3D Complete-Intersection Genus Formula**: Well-definedness, injectivity of the
   Koszul relation map, and the exact dimension formula
   $\dim_K H^0_{\mathrm{Kh}}(f_1, f_2) = B^+(\Delta_1 + \Delta_2) - B^+(\Delta_1) - B^+(\Delta_2)$
   for any coprime pair $f_1, f_2 \in K[k_x, k_y, k_z]$ over a field $K$.
2. **Exact Algebraic Structure of the Question's Polynomial**: The explicit polynomial
   $f(k_x, k_y, k_z) = P + i Q$ factors identically as
   $(k_x + i k_y)^2 + i\bigl(k_x^2 + k_y^2 + k_z^2 - m + i k_z\bigr)^3$.
3. **Exact 2D Slice and 3D Newton Polytope Computations for $f = P + iQ$ ($m \neq 0$)**:
   - $k_z = 0$ plane slice: $B^+(\Delta_{2\mathrm{D}}) = 10$;
   - 3D single hypersurface $\Delta(P) \cup \Delta(Q) = 6\Delta_3$: $B^+ = 10$;
   - 3D complete intersection $\{P = 0, Q = 0\}$:
     $B^+(\Delta(P)) = 4$, $B^+(\Delta(Q)) = 10$, $B^+(\Delta(P) + \Delta(Q)) = 120$,
     giving Khovanskii curve genus $120 - 4 - 10 = 106$.
4. **General Degree-$(d_1, d_2)$ Simplex Family**: For $d$-dilated 3-simplices $S_d$,
   $B^+(S_d) = \binom{d-1}{3}$ and
   $2\bigl(B^+(S_{d_1} + S_{d_2}) - B^+(S_{d_1}) - B^+(S_{d_2})\bigr) = d_1 d_2 (d_1 + d_2 - 4) + 2$,
   recovering the classical complete-intersection curve genus in $\mathbb{P}^3$.
-/

namespace OMA.S_mo_444343

/-- The 3D Newton support of a trivariate polynomial, viewed as a finite subset of `Fin 3 → ℕ`. -/
noncomputable def newtonSupport3 {K : Type*} [CommSemiring K] (f : MvPolynomial (Fin 3) K) :
    Finset (Fin 3 → ℕ) :=
  f.support.image (fun e i => e i)

/-- The Minkowski sum of two finite sets of 3D lattice points. -/
noncomputable def minkowskiSum3 (A B : Finset (Fin 3 → ℕ)) : Finset (Fin 3 → ℕ) :=
  (A ×ˢ B).image (fun p i => p.1 i + p.2 i)

/-- A lattice point `p` lies in the strict interior of the 3D Newton polytope `conv(S)` iff
`S` is nonempty and every nonzero integer linear functional attains a strictly larger value
on some point of `S` than at `p`. -/
def InStrictInterior3 (S : Finset (Fin 3 → ℕ)) (p : Fin 3 → ℕ) : Prop :=
  S.Nonempty ∧
  ∀ c : Fin 3 → ℤ, (c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0) →
    ∃ v ∈ S, ∑ i : Fin 3, c i * (p i : ℤ) < ∑ i : Fin 3, c i * (v i : ℤ)

/-- Bounding box of a finite set of 3D lattice points in `ℕ^3`. -/
noncomputable def boundingBox3 (S : Finset (Fin 3 → ℕ)) : Finset (Fin 3 → ℕ) :=
  let m0 := S.sup (fun v => v 0)
  let m1 := S.sup (fun v => v 1)
  let m2 := S.sup (fun v => v 2)
  (((Finset.range (m0 + 1)) ×ˢ (Finset.range (m1 + 1))) ×ˢ (Finset.range (m2 + 1))).image
    (fun t => ![t.1.1, t.1.2, t.2])

/-- The finite set of lattice points strictly interior to `conv(S)` in `ℕ^3`. -/
noncomputable def interiorPoints3 (S : Finset (Fin 3 → ℕ)) : Finset (Fin 3 → ℕ) :=
  open Classical in
  (boundingBox3 S).filter (fun p => InStrictInterior3 S p)

/-- The 2D strict interior predicate for a finite set of 2D lattice points `S ⊂ ℕ^2`. -/
def InStrictInterior2 (S : Finset (Fin 2 → ℕ)) (p : Fin 2 → ℕ) : Prop :=
  S.Nonempty ∧
  ∀ c : Fin 2 → ℤ, (c 0 ≠ 0 ∨ c 1 ≠ 0) →
    ∃ v ∈ S, ∑ i : Fin 2, c i * (p i : ℤ) < ∑ i : Fin 2, c i * (v i : ℤ)

/-- Bounding box of a finite set of 2D lattice points in `ℕ^2`. -/
noncomputable def boundingBox2 (S : Finset (Fin 2 → ℕ)) : Finset (Fin 2 → ℕ) :=
  let m0 := S.sup (fun v => v 0)
  let m1 := S.sup (fun v => v 1)
  ((Finset.range (m0 + 1)) ×ˢ (Finset.range (m1 + 1))).image (fun t => ![t.1, t.2])

/-- The finite set of lattice points strictly interior to `conv(S)` in `ℕ^2`. -/
noncomputable def interiorPoints2 (S : Finset (Fin 2 → ℕ)) : Finset (Fin 2 → ℕ) :=
  open Classical in
  (boundingBox2 S).filter (fun p => InStrictInterior2 S p)

/-- The `K`-subspace of trivariate polynomials whose exponent vectors all lie in `I`. -/
noncomputable def polySpace3 (K : Type*) [CommRing K] (I : Finset (Fin 3 → ℕ)) :
    Submodule K (MvPolynomial (Fin 3) K) where
  carrier := {h | ∀ e ∈ h.support, (fun i => e i) ∈ I}
  zero_mem' := by intro e he; simp at he
  add_mem' := by
    intro a b ha hb e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
    · exact ha e h1
    · exact hb e h2
  smul_mem' := by
    intro c a ha e he
    apply ha e
    rw [MvPolynomial.mem_support_iff] at he ⊢
    intro h0
    apply he
    rw [MvPolynomial.coeff_smul, h0, smul_zero]

/-- The Khovanskii Poincaré-residue numerator space `V((Δ(f₁) + Δ(f₂))°)`. -/
noncomputable def khovanskiiResSpace (K : Type*) [CommRing K]
    (f₁ f₂ : MvPolynomial (Fin 3) K) : Submodule K (MvPolynomial (Fin 3) K) :=
  polySpace3 K (interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂)))

/-- The Khovanskii Koszul relation submodule `f₂ · V(Δ(f₁)°) + f₁ · V(Δ(f₂)°)`. -/
noncomputable def khovanskiiRelSubmodule (K : Type*) [CommRing K]
    (f₁ f₂ : MvPolynomial (Fin 3) K) : Submodule K (MvPolynomial (Fin 3) K) :=
  (polySpace3 K (interiorPoints3 (newtonSupport3 f₁))).map (LinearMap.mulRight K f₂) ⊔
  (polySpace3 K (interiorPoints3 (newtonSupport3 f₂))).map (LinearMap.mulRight K f₁)

/-- The real part `P(k_x, k_y, k_z)` of the three-variable polynomial in `mo-444343`. -/
noncomputable def questionRealPoly (m : ℤ) : MvPolynomial (Fin 3) ℤ :=
  let kx : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let ky : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let kz : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  let cm : MvPolynomial (Fin 3) ℤ := MvPolynomial.C m
  kx ^ 2 - ky ^ 2 - 3 * kx ^ 4 * kz - 6 * kx ^ 2 * ky ^ 2 * kz - 3 * ky ^ 4 * kz + kz ^ 3
    - 6 * kx ^ 2 * kz ^ 3 - 6 * ky ^ 2 * kz ^ 3 - 3 * kz ^ 5
    + 6 * kx ^ 2 * kz * cm + 6 * ky ^ 2 * kz * cm + 6 * kz ^ 3 * cm - 3 * kz * cm ^ 2

/-- The imaginary part `Q(k_x, k_y, k_z)` of the three-variable polynomial in `mo-444343`. -/
noncomputable def questionImagPoly (m : ℤ) : MvPolynomial (Fin 3) ℤ :=
  let kx : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let ky : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let kz : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  let cm : MvPolynomial (Fin 3) ℤ := MvPolynomial.C m
  kx ^ 6 + 2 * kx * ky + 3 * kx ^ 4 * ky ^ 2 + 3 * kx ^ 2 * ky ^ 4 + ky ^ 6
    - 3 * kx ^ 2 * kz ^ 2 + 3 * kx ^ 4 * kz ^ 2 - 3 * ky ^ 2 * kz ^ 2
    + 6 * kx ^ 2 * ky ^ 2 * kz ^ 2 + 3 * ky ^ 4 * kz ^ 2 - 3 * kz ^ 4
    + 3 * kx ^ 2 * kz ^ 4 + 3 * ky ^ 2 * kz ^ 4 + kz ^ 6
    - 3 * kx ^ 4 * cm - 6 * kx ^ 2 * ky ^ 2 * cm - 3 * ky ^ 4 * cm + 3 * kz ^ 2 * cm
    - 6 * kx ^ 2 * kz ^ 2 * cm - 6 * ky ^ 2 * kz ^ 2 * cm - 3 * kz ^ 4 * cm
    + 3 * kx ^ 2 * cm ^ 2 + 3 * ky ^ 2 * cm ^ 2 + 3 * kz ^ 2 * cm ^ 2 - cm ^ 3

/-- The 2D Newton support of the `k_z = 0` slice of `f = P + iQ`. -/
noncomputable def questionSlice2DSupport (m : ℤ) : Finset (Fin 2 → ℕ) :=
  ((newtonSupport3 (questionRealPoly m) ∪ newtonSupport3 (questionImagPoly m)).filter
    (fun v => v 2 = 0)).image (fun v => ![v 0, v 1])

/-- The vertex set `{0, d·e₀, d·e₁, d·e₂}` of the `d`-dilated standard 3-simplex. -/
noncomputable def simplex3Vertices (d : ℕ) : Finset (Fin 3 → ℕ) :=
  {![0, 0, 0], ![d, 0, 0], ![0, d, 0], ![0, 0, d]}

/-- **Main Theorem (`mo-444343`)**: Complete resolution of the 3D Newton polyhedron genus
formalism via Khovanskii's complete-intersection theorem, exact factorization and polytope
genus computation for the explicit polynomial in the question, and the general degree-$(d_1, d_2)$
simplex benchmark family. -/
theorem main :
    -- Part 1: Khovanskii's 3D complete-intersection Poincaré-residue genus formula
    (∀ (K : Type) [Field K] (f₁ f₂ : MvPolynomial (Fin 3) K),
      f₁ ≠ 0 → f₂ ≠ 0 →
      (∀ q₁ q₂ : MvPolynomial (Fin 3) K, q₂ * f₂ + q₁ * f₁ = 0 →
        ∃ c : MvPolynomial (Fin 3) K, q₂ = c * f₁ ∧ q₁ = -(c * f₂)) →
      khovanskiiRelSubmodule K f₁ f₂ ≤ khovanskiiResSpace K f₁ f₂ ∧
      (interiorPoints3 (newtonSupport3 f₁)).card + (interiorPoints3 (newtonSupport3 f₂)).card ≤
        (interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂))).card ∧
      Module.finrank K
        (khovanskiiResSpace K f₁ f₂ ⧸
          (khovanskiiRelSubmodule K f₁ f₂).comap (khovanskiiResSpace K f₁ f₂).subtype) =
        (interiorPoints3 (minkowskiSum3 (newtonSupport3 f₁) (newtonSupport3 f₂))).card -
        (interiorPoints3 (newtonSupport3 f₁)).card -
        (interiorPoints3 (newtonSupport3 f₂)).card) ∧
    -- Part 2: Exact algebraic factorization of the question's polynomial f = P + iQ
    (∀ m : ℤ,
      let kx : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
      let ky : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
      let kz : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
      let R : MvPolynomial (Fin 3) ℤ := kx ^ 2 + ky ^ 2 + kz ^ 2 - MvPolynomial.C m
      questionRealPoly m = (kx ^ 2 - ky ^ 2) - 3 * R ^ 2 * kz + kz ^ 3 ∧
      questionImagPoly m = 2 * kx * ky + R ^ 3 - 3 * R * kz ^ 2) ∧
    -- Part 3: Exact 2D slice and 3D Newton polytope interior point counts for m ≠ 0
    (∀ m : ℤ, m ≠ 0 →
      (interiorPoints2 (questionSlice2DSupport m)).card = 10 ∧
      (interiorPoints3 (newtonSupport3 (questionRealPoly m) ∪
        newtonSupport3 (questionImagPoly m))).card = 10 ∧
      (interiorPoints3 (newtonSupport3 (questionRealPoly m))).card = 4 ∧
      (interiorPoints3 (newtonSupport3 (questionImagPoly m))).card = 10 ∧
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 (questionRealPoly m))
        (newtonSupport3 (questionImagPoly m)))).card = 120 ∧
      (interiorPoints3 (minkowskiSum3 (newtonSupport3 (questionRealPoly m))
        (newtonSupport3 (questionImagPoly m)))).card -
      (interiorPoints3 (newtonSupport3 (questionRealPoly m))).card -
      (interiorPoints3 (newtonSupport3 (questionImagPoly m))).card = 106) ∧
    -- Part 4: General degree-(d₁, d₂) 3-simplex complete-intersection genus identity
    ((∀ d : ℕ, 1 ≤ d → (interiorPoints3 (simplex3Vertices d)).card = Nat.choose (d - 1) 3) ∧
     (∀ d₁ d₂ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ →
      (interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂))).card =
        Nat.choose (d₁ + d₂ - 1) 3 ∧
      2 * ((interiorPoints3 (minkowskiSum3 (simplex3Vertices d₁) (simplex3Vertices d₂))).card -
           (interiorPoints3 (simplex3Vertices d₁)).card -
           (interiorPoints3 (simplex3Vertices d₂)).card) =
        d₁ * d₂ * (d₁ + d₂) + 2 - 4 * d₁ * d₂)) := by
  sorry

end OMA.S_mo_444343
