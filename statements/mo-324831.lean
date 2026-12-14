import Mathlib.Algebra.Ring.Defs

/-!
# Levi Subgroup of the Siegel Parabolic of `GSpin`

This file formalizes the explicit structure of the Levi subgroup `M` of the Siegel
parabolic `P` of `GSpin(V)` (MathOverflow 324831): `M ≅ GL_n × GL_1`, together with
the non-uniqueness of the Siegel parabolic in even rank and the contrast with `Spin(V)`.

1. **General Central-Extension Splitting**: For a central extension
   `1 → Z → M → G → 1` equipped with a group-homomorphism section `s : G → M`,
   `(g, z) ↦ s g * ι z` is a group isomorphism `G × Z ≅ M`; under a spinor-norm
   character `ν` with `ν(ι z) = z^2` and `ν(s g) = det g`, `ker ν` is the double
   cover `{(g, z) | det g * z^2 = 1}`.
2. **Explicit Clifford Algebra `Cl(V_4) = M_4(K)` Realization of `GSpin_4`**:
   Over any commutative ring `K`, we define the concrete `4 × 4` Clifford generators
   `E_1, E_2, F_1, F_2` on `⋀^• K^2 ≅ K^4`, verify all Clifford relations, construct
   the exterior-power homomorphism `Φ(g, λ) = λ · ⋀^• g ∈ Cl^+(V_4)^×`, prove its exact
   conjugation action `diag(g, (g^T)^{-1})` on `V_4 = W ⊕ W*`, prove that the Siegel
   Levi subgroup `M ⊂ Cl^+(V_4)^×` is bijectively parameterized by `GL_2(K) × K^×`,
   compute the exact spinor norm `ν(Φ(g, λ)) = λ^2 · det(g)`, and show `diag(2, 1)` has
   no lift in `Spin_4(Q)` (no integer/rational `λ` with `2 * λ^2 = 1`).
3. **Non-Uniqueness of the Siegel Parabolic in Even Rank**: Over any commutative ring `K`
   with `1 ≠ 0`, no even invertible Clifford element `X ∈ Cl^+(V_4)^×` conjugates the
   maximal isotropic subspace `W = span(E_1, E_2)` to `W' = span(E_1, F_2)`.
4. **General Rank `n ≥ 1` Maximal Torus Splitting**: Inside the `2^n`-dimensional Clifford
   idempotent torus algebra `(Fin n → Bool) → K` with anti-involution `s ↦ !s`, the map
   `H(t, λ)(s) = λ * ∏_{s i = true} t_i` is an injective group homomorphism
   `(K^×)^n × K^× → Cl^+(V_{2n})^×` with constant spinor norm `λ^2 * ∏_i t_i`.
-/

namespace OMA.S_mo_324831

/-- Concrete `2 × 2` matrices over a commutative ring `K`. -/
structure Mat2 (K : Type) where
  a : K
  b : K
  c : K
  d : K

/-- Multiplication of `2 × 2` matrices. -/
def mat2Mul {K : Type} [CommRing K] (A B : Mat2 K) : Mat2 K :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

/-- Identity `2 × 2` matrix. -/
def mat2One {K : Type} [CommRing K] : Mat2 K :=
  ⟨1, 0, 0, 1⟩

/-- Determinant of a `2 × 2` matrix. -/
def mat2Det {K : Type} [CommRing K] (A : Mat2 K) : K :=
  A.a * A.d - A.b * A.c

/-- Adjugate of a `2 × 2` matrix (also the Clifford anti-involution on each half-spinor block). -/
def mat2Adj {K : Type} [CommRing K] (A : Mat2 K) : Mat2 K :=
  ⟨A.d, -A.b, -A.c, A.a⟩

/-- Scalar multiplication on `2 × 2` matrices. -/
def mat2Smul {K : Type} [CommRing K] (r : K) (A : Mat2 K) : Mat2 K :=
  ⟨r * A.a, r * A.b, r * A.c, r * A.d⟩

/-- Concrete `4 × 4` matrices representing `End(⋀^• K^2) ≅ Cl(V_4)`. -/
def Mat4 (K : Type) : Type := Fin 4 → Fin 4 → K

/-- Matrix multiplication in `Mat4 K`. -/
def mat4Mul {K : Type} [CommRing K] (A B : Mat4 K) : Mat4 K :=
  fun i j =>
    A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j +
    A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j +
    A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j +
    A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ j

/-- Matrix addition in `Mat4 K`. -/
def mat4Add {K : Type} [CommRing K] (A B : Mat4 K) : Mat4 K :=
  fun i j => A i j + B i j

/-- Scalar multiplication in `Mat4 K`. -/
def mat4Smul {K : Type} [CommRing K] (r : K) (A : Mat4 K) : Mat4 K :=
  fun i j => r * A i j

/-- Identity matrix in `Mat4 K`. -/
def mat4One {K : Type} [CommRing K] : Mat4 K :=
  fun i j => if i = j then 1 else 0

/-- Zero matrix in `Mat4 K`. -/
def mat4Zero {K : Type} [CommRing K] : Mat4 K :=
  fun _ _ => 0

/-- Clifford generator `E_1 = e_1 ∧ (-)` on basis `(1, e_1, e_2, e_1 ∧ e_2)`. -/
def cliffE1 {K : Type} [CommRing K] : Mat4 K
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

/-- Clifford generator `E_2 = e_2 ∧ (-)` on basis `(1, e_1, e_2, e_1 ∧ e_2)`. -/
def cliffE2 {K : Type} [CommRing K] : Mat4 K
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => -1
  | _, _ => 0

/-- Clifford generator `F_1 = ι_{f_1}` on basis `(1, e_1, e_2, e_1 ∧ e_2)`. -/
def cliffF1 {K : Type} [CommRing K] : Mat4 K
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

/-- Clifford generator `F_2 = ι_{f_2}` on basis `(1, e_1, e_2, e_1 ∧ e_2)`. -/
def cliffF2 {K : Type} [CommRing K] : Mat4 K
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => -1
  | _, _ => 0

/-- Embedding of `Cl^+(V_4) ≅ M_2(K) × M_2(K)` into `Mat4 K`:
block `A` acts on even degrees `(0, 3)` and block `B` acts on odd degrees `(1, 2)`. -/
def evenBlock {K : Type} [CommRing K] (A B : Mat2 K) : Mat4 K
  | ⟨0, _⟩, ⟨0, _⟩ => A.a
  | ⟨0, _⟩, ⟨3, _⟩ => A.b
  | ⟨3, _⟩, ⟨0, _⟩ => A.c
  | ⟨3, _⟩, ⟨3, _⟩ => A.d
  | ⟨1, _⟩, ⟨1, _⟩ => B.a
  | ⟨1, _⟩, ⟨2, _⟩ => B.b
  | ⟨2, _⟩, ⟨1, _⟩ => B.c
  | ⟨2, _⟩, ⟨2, _⟩ => B.d
  | _, _ => 0

/-- Exterior-power Siegel Levi embedding `Φ : GL_2(K) × K^× → Cl^+(V_4)^×`,
`(g, λ) ↦ diag(λ, λ g, λ det g)`. -/
def siegelEmbed {K : Type} [CommRing K] (g : Mat2 K) (lam : K) : Mat4 K :=
  evenBlock ⟨lam, 0, 0, lam * mat2Det g⟩ (mat2Smul lam g)

/-- Clifford anti-involution on `Cl^+(V_4) ≅ M_2(K) × M_2(K)` (adjugate on each block). -/
def evenRev {K : Type} [CommRing K] (A B : Mat2 K) : Mat4 K :=
  evenBlock (mat2Adj A) (mat2Adj B)

/-- Product of `t i` over those `i : Fin n` with `s i = true`. -/
def prodSelected {K : Type} [CommRing K] : (n : Nat) → (Fin n → K) → (Fin n → Bool) → K
  | 0, _, _ => 1
  | n + 1, t, s =>
      prodSelected n (fun i => t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
      if s ⟨n, Nat.lt_succ_self n⟩ then t ⟨n, Nat.lt_succ_self n⟩ else 1

/-- Product of all entries `t i` over `Fin n`. -/
def prodAll {K : Type} [CommRing K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 1
  | n + 1, t =>
      prodAll n (fun i => t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * t ⟨n, Nat.lt_succ_self n⟩

/-- General-rank maximal torus embedding `H : (K^×)^n × K^× → ((Fin n → Bool) → K)`
into the `2^n`-dimensional Clifford idempotent torus algebra of `GSpin_{2n}`. -/
def torusEmbed {K : Type} [CommRing K] (n : Nat) (t : Fin n → K) (lam : K) :
    (Fin n → Bool) → K :=
  fun s => lam * prodSelected n t s

/-- Main theorem formalizing the Siegel Levi isomorphism `M ≅ GL_n × GL_1` of `GSpin`,
the contrast with `Spin`, the non-uniqueness of the Siegel parabolic in even rank,
and the general-rank maximal torus splitting in `GSpin_{2n}`. -/
theorem main :
    -- Part 1: General central-extension splitting M ≅ G × Z and Spin double-cover kernel.
    (∀ (G Z M : Type) [Group G] [Group Z] [Group M]
      (ι : Z → M) (π : M → G) (s : G → M),
      (∀ z₁ z₂, ι (z₁ * z₂) = ι z₁ * ι z₂) →
      (∀ z₁ z₂, ι z₁ = ι z₂ → z₁ = z₂) →
      (∀ z m, ι z * m = m * ι z) →
      (∀ m₁ m₂, π (m₁ * m₂) = π m₁ * π m₂) →
      (∀ m, π m = 1 ↔ ∃ z, ι z = m) →
      (∀ g₁ g₂, s (g₁ * g₂) = s g₁ * s g₂) →
      (∀ g, π (s g) = g) →
      let Φ : G × Z → M := fun p => s p.1 * ι p.2
      (∀ p₁ p₂ : G × Z, Φ (p₁.1 * p₂.1, p₁.2 * p₂.2) = Φ p₁ * Φ p₂) ∧
      (∀ p₁ p₂ : G × Z, Φ p₁ = Φ p₂ → p₁ = p₂) ∧
      (∀ m : M, ∃ p : G × Z, Φ p = m) ∧
      (∀ (ν : M → Z) (detG : G → Z),
        (∀ m₁ m₂, ν (m₁ * m₂) = ν m₁ * ν m₂) →
        (∀ z, ν (ι z) = z * z) →
        (∀ g, ν (s g) = detG g) →
        ∀ p : G × Z, ν (Φ p) = 1 ↔ detG p.1 * (p.2 * p.2) = 1)) ∧
    -- Part 2: Explicit Clifford algebra Cl(V_4) = M_4(K) realization of the Siegel Levi M ≅ GL_2 × GL_1.
    (∀ (K : Type) [CommRing K],
      -- (2a) All Clifford relations on V_4 = W ⊕ W*.
      (mat4Mul (cliffE1 (K := K)) cliffE1 = mat4Zero ∧
       mat4Mul (cliffE2 (K := K)) cliffE2 = mat4Zero ∧
       mat4Mul (cliffF1 (K := K)) cliffF1 = mat4Zero ∧
       mat4Mul (cliffF2 (K := K)) cliffF2 = mat4Zero ∧
       mat4Add (mat4Mul (cliffE1 (K := K)) cliffE2) (mat4Mul cliffE2 cliffE1) = mat4Zero ∧
       mat4Add (mat4Mul (cliffF1 (K := K)) cliffF2) (mat4Mul cliffF2 cliffF1) = mat4Zero ∧
       mat4Add (mat4Mul (cliffE1 (K := K)) cliffF1) (mat4Mul cliffF1 cliffE1) = mat4One ∧
       mat4Add (mat4Mul (cliffE2 (K := K)) cliffF2) (mat4Mul cliffF2 cliffE2) = mat4One ∧
       mat4Add (mat4Mul (cliffE1 (K := K)) cliffF2) (mat4Mul cliffF2 cliffE1) = mat4Zero ∧
       mat4Add (mat4Mul (cliffE2 (K := K)) cliffF1) (mat4Mul cliffF1 cliffE2) = mat4Zero) ∧
      -- (2b) Φ(g, λ) = λ · ⋀^• g is a group homomorphism GL_2(K) × K^× → Cl^+(V_4)^×
      -- with exact spinor norm ν(Φ(g, λ)) = λ^2 · det(g) and exact conjugation diag(g, (g^T)^{-1}).
      (siegelEmbed (K := K) mat2One 1 = mat4One ∧
       (∀ (g₁ g₂ : Mat2 K) (l₁ l₂ : K),
         mat4Mul (siegelEmbed g₁ l₁) (siegelEmbed g₂ l₂) =
           siegelEmbed (mat2Mul g₁ g₂) (l₁ * l₂)) ∧
       (∀ (g : Mat2 K) (lam : K),
         mat4Mul (siegelEmbed g lam)
           (evenRev ⟨lam, 0, 0, lam * mat2Det g⟩ (mat2Smul lam g)) =
           mat4Smul (lam * lam * mat2Det g) mat4One) ∧
       (∀ (g : Mat2 K) (lam : K),
         mat4Mul (siegelEmbed g lam) cliffE1 =
           mat4Mul (mat4Add (mat4Smul g.a cliffE1) (mat4Smul g.c cliffE2)) (siegelEmbed g lam) ∧
         mat4Mul (siegelEmbed g lam) cliffE2 =
           mat4Mul (mat4Add (mat4Smul g.b cliffE1) (mat4Smul g.d cliffE2)) (siegelEmbed g lam) ∧
         mat4Mul (mat4Smul (mat2Det g) (siegelEmbed g lam)) cliffF1 =
           mat4Mul (mat4Add (mat4Smul g.d cliffF1) (mat4Smul (-g.b) cliffF2)) (siegelEmbed g lam) ∧
         mat4Mul (mat4Smul (mat2Det g) (siegelEmbed g lam)) cliffF2 =
           mat4Mul (mat4Add (mat4Smul (-g.c) cliffF1) (mat4Smul g.a cliffF2)) (siegelEmbed g lam))) ∧
      -- (2c) Exact bijective characterization of the Siegel Levi M ⊂ Cl^+(V_4)^×:
      -- every even element preserving W and W* with invertible scalar part equals siegelEmbed g lam
      -- for a unique (g, lam).
      (∀ (A B g h : Mat2 K) (lamInv : K),
        A.a * lamInv = 1 →
        mat4Mul (evenBlock A B) cliffE1 =
          mat4Mul (mat4Add (mat4Smul g.a cliffE1) (mat4Smul g.c cliffE2)) (evenBlock A B) →
        mat4Mul (evenBlock A B) cliffE2 =
          mat4Mul (mat4Add (mat4Smul g.b cliffE1) (mat4Smul g.d cliffE2)) (evenBlock A B) →
        mat4Mul (evenBlock A B) cliffF1 =
          mat4Mul (mat4Add (mat4Smul h.a cliffF1) (mat4Smul h.c cliffF2)) (evenBlock A B) →
        evenBlock A B = siegelEmbed g A.a ∧
        (∀ (g' : Mat2 K) (lam' : K),
          siegelEmbed g' lam' = evenBlock A B → lam' = A.a ∧ g' = g))) ∧
    -- (2d) Contrast with Spin_4(Q): diag(2, 1) has det = 2, which is not a rational inverse square.
    (∀ (p q : Int), q ≠ 0 → 2 * (p * p) ≠ q * q) ∧
    -- Part 3: Non-uniqueness of the Siegel parabolic in even rank (no X ∈ Cl^+(V_4)^× maps W to W').
    (∀ (K : Type) [CommRing K], (1 : K) ≠ 0 →
      ∀ (A B Ainv Binv : Mat2 K),
        mat4Mul (evenBlock A B) (evenBlock Ainv Binv) = mat4One →
        ¬ ∃ (c : K),
          mat4Mul (mat4Mul (evenBlock A B) (mat4Mul cliffE1 cliffE2)) (evenBlock Ainv Binv) =
            mat4Smul c (mat4Mul cliffE1 cliffF2) ∧ c ≠ 0) ∧
    -- Part 4: General-rank maximal torus splitting (K^×)^n × K^× ↪ GSpin_{2n} with spinor norm λ^2 ∏ t_i.
    (∀ (K : Type) [CommRing K] (n : Nat),
      (∀ (t₁ t₂ : Fin n → K) (l₁ l₂ : K) (s : Fin n → Bool),
        torusEmbed n t₁ l₁ s * torusEmbed n t₂ l₂ s =
          torusEmbed n (fun i => t₁ i * t₂ i) (l₁ * l₂) s) ∧
      (∀ (t : Fin n → K) (lam : K) (s : Fin n → Bool),
        torusEmbed n t lam s * torusEmbed n t lam (fun i => !s i) =
          lam * lam * prodAll n t) ∧
      (∀ (t₁ t₂ : Fin n → K) (l₁ l₂ l₁Inv : K),
        l₁ * l₁Inv = 1 →
        torusEmbed n t₁ l₁ = torusEmbed n t₂ l₂ →
        l₁ = l₂ ∧ t₁ = t₂)) := by
  sorry

end OMA.S_mo_324831
