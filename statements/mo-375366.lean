import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace OMA.S_mo_375366

/-- Classification of smooth complex del Pezzo surfaces:
- `P2`: `P²` (degree `9`, Picard rank `1`),
- `P1xP1`: `P¹ × P¹` (degree `8`, Picard rank `2`),
- `Bl r hr`: blow-up of `P²` at `1 ≤ r ≤ 8` points in general position (degree `9 - r`,
  Picard rank `r + 1`). -/
inductive DelPezzoSurface where
  | P2
  | P1xP1
  | Bl (r : ℕ) (hr1 : 1 ≤ r) (hr8 : r ≤ 8)
  deriving DecidableEq

/-- Picard lattice `Pic(S)` of a smooth del Pezzo surface `S`:
- `ℤ` for `P²` (basis `H`),
- `ℤ × ℤ` for `P¹ × P¹` (basis `F₁, F₂`),
- `ℤ × (Fin r → ℤ)` for `Bl_r P²` (basis `H, -E₁, ..., -Eᵣ`, so `(a, b)` represents
  `a H - ∑ bᵢ Eᵢ`). -/
abbrev Pic : DelPezzoSurface → Type
  | .P2 => ℤ
  | .P1xP1 => ℤ × ℤ
  | .Bl r _ _ => ℤ × (Fin r → ℤ)

/-- Zero divisor class `0 ∈ Pic(S)`. -/
def picZero : (S : DelPezzoSurface) → Pic S
  | .P2 => 0
  | .P1xP1 => (0, 0)
  | .Bl _ _ _ => (0, fun _ => 0)

/-- Symmetric bilinear intersection form `D₁ · D₂` on `Pic(S)`:
- `a₁ a₂` on `P²`,
- `a₁ b₂ + b₁ a₂` on `P¹ × P¹`,
- `a₁ a₂ - ∑ i, b₁ i * b₂ i` on `Bl_r P²`. -/
def inter : (S : DelPezzoSurface) → Pic S → Pic S → ℤ
  | .P2, a1, a2 => a1 * a2
  | .P1xP1, (a1, b1), (a2, b2) => a1 * b2 + b1 * a2
  | .Bl _ _ _, (a1, b1), (a2, b2) => a1 * a2 - ∑ i, b1 i * b2 i

/-- Anticanonical divisor class `-K_S ∈ Pic(S)`:
- `3 H` on `P²`,
- `2 F₁ + 2 F₂` on `P¹ × P¹`,
- `3 H - ∑ Eᵢ` on `Bl_r P²`. -/
def antiCan : (S : DelPezzoSurface) → Pic S
  | .P2 => 3
  | .P1xP1 => (2, 2)
  | .Bl _ _ _ => (3, fun _ => 1)

/-- Degree `K_S² = (-K_S)²` of a del Pezzo surface `S`. -/
def delPezzoDeg : DelPezzoSurface → ℤ
  | .P2 => 9
  | .P1xP1 => 8
  | .Bl r _ _ => 9 - (r : ℤ)

/-- Divisibility (index) `div(-K_S) = gcd { (-K_S) · D | D ∈ Pic(S) }` of `-K_S` in `Pic(S)`. -/
def antiCanDiv : DelPezzoSurface → ℤ
  | .P2 => 3
  | .P1xP1 => 2
  | .Bl _ _ _ => 1

/-- Pullback intersection pairing `π* D₁ · π* D₂ = 2 (D₁ · D₂)` on the invariant lattice
`M = π* Pic(S) ≅ Pic(S)(2) ⊂ Pic(X)` of a K3 double cover `π : X → S` ramified in a smooth
section of `-2 K_S`. -/
def k3Inter (S : DelPezzoSurface) (D1 D2 : Pic S) : ℤ :=
  2 * inter S D1 D2

/-- Degree-4 curves on K3 double covers `π : X → S` of smooth del Pezzo surfaces (`mo-375366`).

For every smooth complex del Pezzo surface `S` and K3 double cover `π : X → S` ramified along
a smooth curve `B ∈ |-2 K_S|`:
1. **Lattice Invariants & Even K3 Pullback**: `(-K_S)² = delPezzoDeg S`, the pullback lattice
   `M = π* Pic(S) ≅ Pic(S)(2)` is even (`2 ∣ (π* D)²`), and `div(-K_S)` divides `(-K_S) · D`
   for all `D ∈ Pic(S)` and is achieved by some `D ∈ Pic(S)`.
2. **Sharp `P²` Obstruction**: On `S = P²`, every divisor class satisfies `3 ∣ (-K_{P²}) · D`
   (so by the projection formula `(-π* K_{P²}) · C = (-K_{P²}) · π_* C` is always divisible
   by `3`, ruling out `(-π* K_{P²}) · C = 4`), and `Pic(P²)` is positive definite (no nonzero
   isotropic class `D² = 0`).
3. **Uniform Lattice-Theoretic Existence & Characterization (`S ≠ P²`)**: The following are
   equivalent for a smooth del Pezzo surface `S`:
   - `S ≠ P²`;
   - `div(-K_S) ∣ 4`;
   - `∃ D ∈ Pic(S), (-K_S) · D = 4` (equivalently `∃ C` with `(-π* K_S) · C = 4` by projection);
   - `∃ F ∈ Pic(S)` nonzero, isotropic (`F² = 0`), of anticanonical degree `(-K_S) · F = 2`,
     and nef against every `(-1)`-class `L ∈ Pic(S)` (`L² = -1, (-K_S) · L = 1 → F · L ≥ 0`).
   For any such conic-bundle pencil `F`, its pullback `E = π* F ∈ M ⊂ Pic(X)` is a nonzero
   isotropic elliptic-pencil class (`E² = 0`, branch degree `(-2 K_S) · F = 4`, K3 Riemann–Roch
   `χ(O_X(E)) = E²/2 + 2 = 2`) of exact degree `(-π* K_S) · E = 4`. -/
theorem main :
    -- 1. Anticanonical degree, evenness of M = Pic(S)(2), and exact divisibility of -K_S
    (∀ S : DelPezzoSurface,
      inter S (antiCan S) (antiCan S) = delPezzoDeg S ∧
      (∀ D : Pic S, 2 ∣ k3Inter S D D) ∧
      (∀ D : Pic S, antiCanDiv S ∣ inter S (antiCan S) D) ∧
      (∃ D : Pic S, inter S (antiCan S) D = antiCanDiv S)) ∧
    -- 2. Sharp P² obstruction (mod 3 divisibility and positive definiteness)
    ((∀ D : Pic .P2, 3 ∣ inter .P2 (antiCan .P2) D) ∧
     (¬ ∃ D : Pic .P2, inter .P2 (antiCan .P2) D = 4) ∧
     (∀ D : Pic .P2, inter .P2 D D = 0 → D = picZero .P2)) ∧
    -- 3. Uniform equivalence for all del Pezzo surfaces S:
    --    S ≠ P² ↔ div(-K_S) ∣ 4 ↔ ∃ D with (-K_S)·D = 4 ↔ ∃ nef isotropic conic-bundle F
    --    pulling back to an elliptic pencil E = π* F on the K3 double cover with (-π* K_S)·E = 4
    (∀ S : DelPezzoSurface,
      (S ≠ .P2 ↔ antiCanDiv S ∣ 4) ∧
      (S ≠ .P2 ↔ ∃ D : Pic S, inter S (antiCan S) D = 4) ∧
      (S ≠ .P2 ↔
        ∃ F : Pic S,
          F ≠ picZero S ∧
          inter S F F = 0 ∧
          inter S (antiCan S) F = 2 ∧
          k3Inter S F F = 0 ∧
          k3Inter S (antiCan S) F = 4 ∧
          (∀ L : Pic S,
            inter S L L = -1 → inter S (antiCan S) L = 1 → 0 ≤ inter S F L))) := by
  sorry

end OMA.S_mo_375366
