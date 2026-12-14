import Mathlib.Algebra.Group.Defs

/-!
# Two-Step Chain of 2-Dimensional CW Complexes with Zero Maps on `pi_2`

This file formalizes the explicit 8-generator, 2-step chain of finite 2-dimensional
group presentation complexes `K(X) ⊂ K(Y) ⊂ K(Z)` answering MathOverflow 193845
(Mikhailov's construction based on a short balanced presentation of `SL_2(F_5)`):
1. Explicit matrices `X, Y ∈ SL_2(F_5)` realizing the balanced binary icosahedral
   presentation `P = ⟨x, y | x^2 y x^{-1} y, x y^4 x y^{-1}⟩` with `X ≠ I`, `Y ≠ I`
   and finite torsion, together with unimodularity of the exponent-sum matrix
   `∂_2^P = [[1, 2], [2, 3]]` (`H_1(K(P)) = H_2(K(P)) = 0`).
2. Universal group-homomorphism reductions showing `G(Y) ≅ Z^4` with
   `x = y = τ = σ = 1` and `G(Z) = 1` (simply connected).
3. Injectivity of right multiplication by `h - 1` in `Z[G]` for every infinite-order
   element `h ∈ G` (forcing HNN relator coefficients to vanish in Fox 2-cycles of `K(X)`)
   and injectivity of the pushed-forward `P`-Fox matrix `[[1, 2], [2, 3]]` over any
   abelian group (forcing `pi_2(K(X)) → pi_2(K(Y))` to be zero).
4. Exact cellular boundary computations `∂_2^Y : Z^10 → Z^8` and `∂_2^Z : Z^14 → Z^8`:
   `H_2(K(Y)) ≅ Z^6 ≅ H_2(Z^4)` (so `K(Y)` is Cockcroft), the identity property for
   `(K(Y), K(X))` (`τ, σ`-cell coordinates vanish in spherical cycles), and
   `H_1(K(Z)) = 0`, `pi_2(K(Z)) ≅ H_2(K(Z)) ≅ Z^6 ≠ 0`.
5. The general Cockcroft / `H_2`-obstruction explaining why `K_1 = RP^2` alone cannot
   extend to a two-step zero chain on `pi_2`.
-/

namespace OMA.S_mo_193845

/-- Concrete `2 × 2` matrices over `F_5`. -/
structure Mat2F5 where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  deriving DecidableEq

/-- Matrix multiplication over `F_5`. -/
def mat5Mul (M N : Mat2F5) : Mat2F5 :=
  { a := ⟨(M.a.val * N.a.val + M.b.val * N.c.val) % 5, Nat.mod_lt _ (by decide)⟩
    b := ⟨(M.a.val * N.b.val + M.b.val * N.d.val) % 5, Nat.mod_lt _ (by decide)⟩
    c := ⟨(M.c.val * N.a.val + M.d.val * N.c.val) % 5, Nat.mod_lt _ (by decide)⟩
    d := ⟨(M.c.val * N.b.val + M.d.val * N.d.val) % 5, Nat.mod_lt _ (by decide)⟩ }

/-- Determinant in `F_5` of a `2 × 2` matrix. -/
def mat5Det (M : Mat2F5) : Fin 5 :=
  ⟨(M.a.val * M.d.val + 25 - M.b.val * M.c.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Adjugate inverse for determinant-1 matrices in `SL_2(F_5)`. -/
def mat5Inv (M : Mat2F5) : Mat2F5 :=
  { a := M.d
    b := ⟨(5 - M.b.val) % 5, Nat.mod_lt _ (by decide)⟩
    c := ⟨(5 - M.c.val) % 5, Nat.mod_lt _ (by decide)⟩
    d := M.a }

/-- Identity matrix in `SL_2(F_5)`. -/
def mat5One : Mat2F5 :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩

/-- Explicit generator `X ∈ SL_2(F_5)` of order 6 for `P`. -/
def mat5X : Mat2F5 :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩⟩

/-- Explicit generator `Y ∈ SL_2(F_5)` of order 10 for `P`. -/
def mat5Y : Mat2F5 :=
  ⟨⟨4, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩, ⟨4, by decide⟩⟩

/-- Exponent-sum boundary map `∂_2^P : Z^2 → Z^2` of the balanced presentation `P`. -/
def expSumP (c : Fin 2 → Int) : Fin 2 → Int
  | ⟨0, _⟩ => c ⟨0, by decide⟩ + 2 * c ⟨1, by decide⟩
  | ⟨1, _⟩ => 2 * c ⟨0, by decide⟩ + 3 * c ⟨1, by decide⟩

/-- Group commutator `[u, v] = u * v * u⁻¹ * v⁻¹`. -/
def comm {G : Type} [Group G] (u v : G) : G :=
  u * v * u⁻¹ * v⁻¹

/-- The 10 relators of the middle presentation `Y = ⟨X | τ, σ⟩`. -/
def SatisfiesYRelators {G : Type} [Group G] (x y a b c d τ σ : G) : Prop :=
  x * x * y * x⁻¹ * y = 1 ∧
  x * y * y * y * y * x * y⁻¹ = 1 ∧
  comm a c = 1 ∧
  comm a d = 1 ∧
  comm b c = 1 ∧
  comm b d = 1 ∧
  τ⁻¹ * x * comm a b * τ * (comm c d)⁻¹ = 1 ∧
  σ⁻¹ * y * comm a b * σ * (comm a b * comm a b)⁻¹ = 1 ∧
  τ = 1 ∧
  σ = 1

/-- The 14 relators of the final presentation `Z = ⟨Y | a, b, c, d⟩`. -/
def SatisfiesZRelators {G : Type} [Group G] (x y a b c d τ σ : G) : Prop :=
  SatisfiesYRelators x y a b c d τ σ ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1

/-- An element `h` of a group `G` has infinite order if `h^n ≠ 1` for every `n > 0`. -/
def HasInfiniteOrder {G : Type} [Group G] (h : G) : Prop :=
  ∀ n : Nat, 0 < n → h ^ n ≠ 1

/-- A function `f : G → Int` is finitely supported (represents an element of `Z[G]`). -/
def FinSupported {G : Type} (f : G → Int) : Prop :=
  ∃ supp : List G, ∀ g : G, f g ≠ 0 → g ∈ supp

/-- Cellular boundary map `∂_2^Y : Z^10 → Z^8` of the 8-generator, 10-relator complex `K(Y)`. -/
def bdY (v : Fin 10 → Int) : Fin 8 → Int
  | ⟨0, _⟩ => v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩ + v ⟨6, by decide⟩
  | ⟨1, _⟩ => 2 * v ⟨0, by decide⟩ + 3 * v ⟨1, by decide⟩ + v ⟨7, by decide⟩
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => v ⟨8, by decide⟩
  | ⟨7, _⟩ => v ⟨9, by decide⟩

/-- Explicit parameterization `Z^6 → ker(∂_2^Y) = H_2(K(Y))`. -/
def kerYParam (u : Fin 6 → Int) : Fin 10 → Int
  | ⟨0, _⟩ => u ⟨0, by decide⟩
  | ⟨1, _⟩ => u ⟨1, by decide⟩
  | ⟨2, _⟩ => u ⟨2, by decide⟩
  | ⟨3, _⟩ => u ⟨3, by decide⟩
  | ⟨4, _⟩ => u ⟨4, by decide⟩
  | ⟨5, _⟩ => u ⟨5, by decide⟩
  | ⟨6, _⟩ => -(u ⟨0, by decide⟩ + 2 * u ⟨1, by decide⟩)
  | ⟨7, _⟩ => -(2 * u ⟨0, by decide⟩ + 3 * u ⟨1, by decide⟩)
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 0

/-- Cellular boundary map `∂_2^Z : Z^14 → Z^8` of the 8-generator, 14-relator complex `K(Z)`. -/
def bdZ (v : Fin 14 → Int) : Fin 8 → Int
  | ⟨0, _⟩ => v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩ + v ⟨6, by decide⟩
  | ⟨1, _⟩ => 2 * v ⟨0, by decide⟩ + 3 * v ⟨1, by decide⟩ + v ⟨7, by decide⟩
  | ⟨2, _⟩ => v ⟨10, by decide⟩
  | ⟨3, _⟩ => v ⟨11, by decide⟩
  | ⟨4, _⟩ => v ⟨12, by decide⟩
  | ⟨5, _⟩ => v ⟨13, by decide⟩
  | ⟨6, _⟩ => v ⟨8, by decide⟩
  | ⟨7, _⟩ => v ⟨9, by decide⟩

/-- Explicit parameterization `Z^6 → ker(∂_2^Z) = H_2(K(Z)) ≅ pi_2(K(Z))`. -/
def kerZParam (u : Fin 6 → Int) : Fin 14 → Int
  | ⟨0, _⟩ => u ⟨0, by decide⟩
  | ⟨1, _⟩ => u ⟨1, by decide⟩
  | ⟨2, _⟩ => u ⟨2, by decide⟩
  | ⟨3, _⟩ => u ⟨3, by decide⟩
  | ⟨4, _⟩ => u ⟨4, by decide⟩
  | ⟨5, _⟩ => u ⟨5, by decide⟩
  | ⟨6, _⟩ => -(u ⟨0, by decide⟩ + 2 * u ⟨1, by decide⟩)
  | ⟨7, _⟩ => -(2 * u ⟨0, by decide⟩ + 3 * u ⟨1, by decide⟩)
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 0
  | ⟨10, _⟩ => 0
  | ⟨11, _⟩ => 0
  | ⟨12, _⟩ => 0
  | ⟨13, _⟩ => 0

/-- Main theorem formalizing Mikhailov's explicit two-step chain `K(X) ⊂ K(Y) ⊂ K(Z)` of
finite 2-dimensional CW complexes with nontrivial `pi_2` and both inclusion-induced maps
on `pi_2` equal to zero, together with the general Cockcroft / `H_2`-obstruction. -/
theorem main :
    -- Part 1: Explicit SL_2(F_5) witness for the balanced binary icosahedral presentation P
    -- and unimodularity of its exponent-sum matrix (H_1(K(P)) = H_2(K(P)) = 0).
    (mat5Det mat5X = ⟨1, by decide⟩ ∧
      mat5Det mat5Y = ⟨1, by decide⟩ ∧
      mat5X ≠ mat5One ∧
      mat5Y ≠ mat5One ∧
      mat5Mul mat5X mat5Y ≠ mat5Mul mat5Y mat5X ∧
      mat5Mul (mat5Mul (mat5Mul (mat5Mul mat5X mat5X) mat5Y) (mat5Inv mat5X)) mat5Y = mat5One ∧
      mat5Mul (mat5Mul (mat5Mul (mat5Mul (mat5Mul (mat5Mul mat5X mat5Y) mat5Y) mat5Y) mat5Y) mat5X)
        (mat5Inv mat5Y) = mat5One ∧
      (∀ w : Fin 2 → Int, ∃ c : Fin 2 → Int, expSumP c = w) ∧
      (∀ c₁ c₂ : Fin 2 → Int, expSumP c₁ = expSumP c₂ → c₁ = c₂)) ∧
    -- Part 2: Universal group-homomorphism reductions G(Y) ≅ Z^4 (with x = y = τ = σ = 1)
    -- and G(Z) = 1 (simply connected).
    (∀ (G : Type) [Group G] (x y a b c d τ σ : G),
      (SatisfiesYRelators x y a b c d τ σ ↔
        (x = 1 ∧ y = 1 ∧ τ = 1 ∧ σ = 1 ∧
          a * b = b * a ∧ a * c = c * a ∧ a * d = d * a ∧
          b * c = c * b ∧ b * d = d * b ∧ c * d = d * c)) ∧
      (SatisfiesZRelators x y a b c d τ σ ↔
        (x = 1 ∧ y = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ τ = 1 ∧ σ = 1))) ∧
    -- Part 3: Infinite-order zero-divisor criterion in Z[G] (killing HNN relator coefficients)
    -- and injectivity of the pushed-forward P-Fox matrix [[1, 2], [2, 3]] over any AddCommGroup.
    ((∀ (G : Type) [Group G] (h : G), HasInfiniteOrder h →
        ∀ (f : G → Int), FinSupported f →
          (∀ g : G, f (g * h⁻¹) = f g) → ∀ g : G, f g = 0) ∧
      (∀ (M : Type) [AddCommGroup M] (c₁ c₂ : M),
        c₁ + (c₂ + c₂) = 0 → (c₁ + c₁) + (c₂ + c₂ + c₂) = 0 → c₁ = 0 ∧ c₂ = 0)) ∧
    -- Part 4: Cellular homology of K(Y) and K(Z), Cockcroft rank-6 kernel, identity property
    -- for (K(Y), K(X)), and nontrivial pi_2(K(Z)) ≅ H_2(K(Z)) ≅ Z^6.
    ((∀ u₁ u₂ : Fin 6 → Int, kerYParam u₁ = kerYParam u₂ → u₁ = u₂) ∧
      (∀ v : Fin 10 → Int, (∀ i : Fin 8, bdY v i = 0) ↔ ∃ u : Fin 6 → Int, v = kerYParam u) ∧
      (∀ v : Fin 10 → Int, (∀ i : Fin 8, bdY v i = 0) →
        v ⟨8, by decide⟩ = 0 ∧ v ⟨9, by decide⟩ = 0) ∧
      (∀ w : Fin 8 → Int, ∃ v : Fin 14 → Int, bdZ v = w) ∧
      (∀ u₁ u₂ : Fin 6 → Int, kerZParam u₁ = kerZParam u₂ → u₁ = u₂) ∧
      (∀ v : Fin 14 → Int, (∀ i : Fin 8, bdZ v i = 0) ↔ ∃ u : Fin 6 → Int, v = kerZParam u) ∧
      (∃ v : Fin 14 → Int, (∀ i : Fin 8, bdZ v i = 0) ∧ v ≠ fun _ => 0)) ∧
    -- Part 5: General Cockcroft / H_2-obstruction explaining why K_1 = RP^2 alone fails.
    ((∀ (P₂ H₂ P₃ H₃ : Type) [Zero P₃] [Zero H₂] [Zero H₃]
        (h₂ : P₂ → H₂) (h₃ : P₃ → H₃) (g_pi : P₂ → P₃) (g_H : H₂ → H₃),
        h₃ 0 = 0 →
        (∀ x y : H₂, g_H x = g_H y → x = y) →
        g_H 0 = 0 →
        (∀ α : P₂, g_H (h₂ α) = h₃ (g_pi α)) →
        (∀ α : P₂, g_pi α = 0) →
        ∀ α : P₂, h₂ α = 0) ∧
      (∀ (m n : Nat) (bd : (Fin m → Int) → (Fin n → Int))
        (hlin : ∀ v w : Fin m → Int, ∀ k : Int,
          ∀ i : Fin n, bd (fun j => v j - k * w j) i = bd v i - k * bd w i)
        (r₀ : Fin m) (a₀ : Fin n) (w : Fin m → Int),
        (∀ i : Fin n, bd (fun j => if j = r₀ then 1 else 0) i = if i = a₀ then 2 else 0) →
        (∀ i : Fin n, bd w i = if i = a₀ then 1 else 0) →
        ∃ z : Fin m → Int, (∀ i : Fin n, bd z i = 0) ∧ z r₀ ≠ 0)) := by
  sorry

end OMA.S_mo_193845
