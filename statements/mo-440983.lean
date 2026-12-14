import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Arf invariant for characteristic surfaces in closed 4-manifolds

Formalization of `mo-440983`: for a closed smooth oriented 4-manifold `X` with
`H₁(X; ℤ) = 0` and a smoothly embedded characteristic surface `F ⊂ X`, the Arf
invariant `Arf_X(F) ∈ ℤ/2ℤ` depends only on the oriented homeomorphism type of
`X` and the homology class `[F] ∈ H₂(X; ℤ)` via the Rochlin / Freedman–Kirby
formula `Arf_X(F) ≡ (σ(X) - [F] · [F]) / 8 (mod 2)`.

We formalize four mathematical pillars:
1. **Intrinsic Arf invariant and Brown democratic formula on `H₁(F; ℤ/2ℤ)`**:
   for any quadratic refinement `q` of the standard symplectic form on
   `(ℤ/2ℤ)^{2g}`, its Gauss/Brown sum `∑_{x} (-1)^{q(x)}` equals
   `(-1)^{Arf(q)} · 2^g`, which implies that `Arf(q)` is invariant under every
   symplectic automorphism `T` of `(ℤ/2ℤ)^{2g}` (basis-independence).
2. **Characteristic vectors of unimodular symmetric bilinear forms**:
   any two characteristic vectors `w₁, w₂ ∈ ℤⁿ` of a unimodular symmetric form
   `A` satisfy `w₁ ≡ w₂ (mod 2)` and `Q_A(w₁) ≡ Q_A(w₂) (mod 8)`.
3. **van der Blij mod-8 congruence on diagonal and hyperbolic unimodular forms**:
   every characteristic vector `w` of a diagonal unimodular form `⊕ ⟨εᵢ⟩`
   (`εᵢ ∈ {±1}`) satisfies `Q(w) ≡ ∑ εᵢ (mod 8)`, and every characteristic
   vector of the hyperbolic plane `H` satisfies `Q_H(w) ≡ 0 (mod 8)`.
4. **Homeomorphism / isometry invariance of the Rochlin–Freedman–Kirby Arf
   invariant**: under any invertible integer isometry `P` of unimodular
   intersection forms (`Pᵀ A' P = A`, modeling `f_* : H₂(X; ℤ) ≃ H₂(X'; ℤ)`
   for an orientation-preserving homeomorphism `f : X ≃ X'`), characteristic
   classes correspond bijectively, self-intersections are preserved, and
   `fkArf σ (Q_A(w)) = fkArf σ (Q_{A'}(P w))`; moreover, shifting `w` by `8 v`
   preserves `fkArf` while shifting by `2 v` preserves `Q_A(w) (mod 8)`.
-/

namespace OMA.S_mo_440983

open scoped BigOperators

/-- Standard basis vector `eᵢ` in `(Fin n → ZMod 2)`. -/
def stdVec2 {n : ℕ} (i : Fin n) : Fin n → ZMod 2 :=
  fun j => if j = i then 1 else 0

/-- Standard symplectic intersection form on `H₁(F; ℤ/2ℤ) ≅ (Fin (2 * g) → ZMod 2)`. -/
def sympForm2 (g : ℕ) (u v : Fin (2 * g) → ZMod 2) : ZMod 2 :=
  ∑ k : Fin g,
    (u ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩ +
     u ⟨2 * k.1 + 1, by omega⟩ * v ⟨2 * k.1, by omega⟩)

/-- A quadratic refinement `q` of `sympForm2 g` on `(Fin (2 * g) → ZMod 2)`. -/
def IsQuadRefinement (g : ℕ) (q : (Fin (2 * g) → ZMod 2) → ZMod 2) : Prop :=
  q 0 = 0 ∧ ∀ u v, q (fun i => u i + v i) = q u + q v + sympForm2 g u v

/-- The Arf invariant of a quadratic refinement `q` in the standard symplectic basis. -/
def arfInv (g : ℕ) (q : (Fin (2 * g) → ZMod 2) → ZMod 2) : ZMod 2 :=
  ∑ k : Fin g, q (stdVec2 ⟨2 * k.1, by omega⟩) * q (stdVec2 ⟨2 * k.1 + 1, by omega⟩)

/-- The Brown / democratic sum `∑_{x ∈ (ℤ/2ℤ)^{2g}} (-1)^{q(x)}`. -/
def brownSum (g : ℕ) (q : (Fin (2 * g) → ZMod 2) → ZMod 2) : ℤ :=
  ∑ x : Fin (2 * g) → ZMod 2, (-1 : ℤ) ^ (q x).val

/-- Bilinear intersection pairing `Q_A(x, y) = ∑_{i, j} A i j * x i * y j` on `ℤⁿ`. -/
def bilForm {n : ℕ} (A : Fin n → Fin n → ℤ) (x y : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * x i * y j

/-- Self-intersection quadratic form `Q_A(x) = Q_A(x, x)` on `ℤⁿ`. -/
def quadForm {n : ℕ} (A : Fin n → Fin n → ℤ) (x : Fin n → ℤ) : ℤ :=
  bilForm A x x

/-- Symmetry of an integer intersection matrix `A`. -/
def IsSymMat {n : ℕ} (A : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, A i j = A j i

/-- Matrix-vector product `(P x) i = ∑ j, P i j * x j` on `ℤⁿ`. -/
def matVec {n : ℕ} (P : Fin n → Fin n → ℤ) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i => ∑ j : Fin n, P i j * x j

/-- Unimodularity of `A` over `ℤ`: existence of an integer inverse matrix `B`. -/
def IsUnimodular {n : ℕ} (A : Fin n → Fin n → ℤ) : Prop :=
  ∃ B : Fin n → Fin n → ℤ,
    (∀ i j, (∑ k : Fin n, A i k * B k j) = if i = j then 1 else 0) ∧
    (∀ i j, (∑ k : Fin n, B i k * A k j) = if i = j then 1 else 0)

/-- Characteristic element `w ∈ H₂(X; ℤ)`: `Q_A(w, x) ≡ Q_A(x, x) (mod 2)` for all `x`. -/
def IsCharacteristic {n : ℕ} (A : Fin n → Fin n → ℤ) (w : Fin n → ℤ) : Prop :=
  ∀ x : Fin n → ℤ, (2 : ℤ) ∣ (bilForm A w x - quadForm A x)

/-- Diagonal unimodular form `⊕ ⟨εᵢ⟩` on `ℤⁿ`. -/
def diagForm {n : ℕ} (ε : Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun i j => if i = j then ε i else 0

/-- The hyperbolic plane intersection matrix `H = [[0, 1], [1, 0]]`. -/
def hypForm : Fin 2 → Fin 2 → ℤ :=
  fun i j => if i = j then 0 else 1

/-- The Rochlin / Freedman–Kirby Arf invariant `(σ - w · w) / 8 (mod 2)` in `ZMod 2`. -/
def fkArf (σ selfInt : ℤ) : ZMod 2 :=
  (((σ - selfInt) / 8 : ℤ) : ZMod 2)

theorem main :
    (∀ (g : ℕ) (q : (Fin (2 * g) → ZMod 2) → ZMod 2),
      IsQuadRefinement g q →
      brownSum g q = (-1 : ℤ) ^ (arfInv g q).val * (2 : ℤ) ^ g ∧
      ∀ (T TInv : (Fin (2 * g) → ZMod 2) → (Fin (2 * g) → ZMod 2)),
        (∀ x, TInv (T x) = x) →
        (∀ x, T (TInv x) = x) →
        T 0 = 0 →
        (∀ u v, T (fun i => u i + v i) = fun i => T u i + T v i) →
        (∀ u v, sympForm2 g (T u) (T v) = sympForm2 g u v) →
        arfInv g (fun x => q (T x)) = arfInv g q) ∧
    (∀ {n : ℕ} (A : Fin n → Fin n → ℤ),
      IsSymMat A → IsUnimodular A →
      ∀ w₁ w₂ : Fin n → ℤ, IsCharacteristic A w₁ → IsCharacteristic A w₂ →
        (∀ i, (2 : ℤ) ∣ (w₁ i - w₂ i)) ∧
        (8 : ℤ) ∣ (quadForm A w₁ - quadForm A w₂)) ∧
    ((∀ {n : ℕ} (ε : Fin n → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
        ∀ w : Fin n → ℤ, IsCharacteristic (diagForm ε) w →
          (8 : ℤ) ∣ ((∑ i : Fin n, ε i) - quadForm (diagForm ε) w)) ∧
      (∀ w : Fin 2 → ℤ, IsCharacteristic hypForm w →
        (8 : ℤ) ∣ quadForm hypForm w)) ∧
    (∀ {n : ℕ} (A A' P PInv : Fin n → Fin n → ℤ) (σ : ℤ),
      IsSymMat A →
      (∀ i j, (∑ k : Fin n, P i k * PInv k j) = if i = j then 1 else 0) →
      (∀ x y, bilForm A' (matVec P x) (matVec P y) = bilForm A x y) →
      ∀ w : Fin n → ℤ,
        (IsCharacteristic A w ↔ IsCharacteristic A' (matVec P w)) ∧
        quadForm A' (matVec P w) = quadForm A w ∧
        fkArf σ (quadForm A w) = fkArf σ (quadForm A' (matVec P w)) ∧
        (IsCharacteristic A w →
          ∀ v : Fin n → ℤ,
            (8 : ℤ) ∣ (quadForm A (fun i => w i + 2 * v i) - quadForm A w) ∧
            fkArf σ (quadForm A (fun i => w i + 8 * v i)) = fkArf σ (quadForm A w))) := by
  sorry

end OMA.S_mo_440983
