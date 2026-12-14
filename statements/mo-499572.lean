import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs

/-!
# Equivariant Mapping Class Groups of the Torus for Wallpaper Point Groups (`mo-499572`)

Formalization of MathOverflow 499572 (*Equivariant mapping class groups of the torus*):

For the 2-torus `T² = ℝ² / ℤ²` with mapping class group `MCG(T²) ≅ GL₂(ℤ)`, a `G`-equivariant
affine diffeomorphism `x ↦ A x + t` (for a finite crystallographic point group `G ⊂ GL₂(ℤ)`
arising from one of the 16 non-trivial wallpaper groups) commutes with `G` if and only if its
linear part `A ∈ GL₂(ℤ)` lies in the centralizer `Z_{GL₂(ℤ)}(G)` and its translation part `t`
lies in the fixed-point subgroup `(T²)ᴳ = {t ∈ ℝ²/ℤ² : (g - I₂) t ∈ ℤ² ∀ g ∈ G}`.

This theorem computes explicitly, from first principles on `GL₂(ℤ)` and the fundamental domain
`[0, 1)²`:

1. **Exact Wallpaper Point Group Generators and Relations**: The 6 canonical generators
   `R₂ = -I₂`, `R₄`, `R₃`, `R₆`, `S_rect = diag(1, -1)`, `S_rhomb` in `GL₂(ℤ)` satisfy their
   exact cyclic and dihedral orders and conjugation relations, generating all 11 non-trivial
   2D arithmetic crystal classes (the point group actions of all 16 non-trivial wallpaper groups).
2. **Exact Linear Equivariant Mapping Class Groups `Z_{GL₂(ℤ)}(G)`**:
   - `C₂ = ⟨R₂⟩`: the entire infinite group `GL₂(ℤ)` (unique infinite centralizer);
   - `C₄ = ⟨R₄⟩`: `{±I₂, ±R₄} ≅ C₄` (order 4, Gaussian units);
   - `C₃ = ⟨R₃⟩` and `C₆ = ⟨R₆⟩`: `{±I₂, ±R₃, ±R₃²} ≅ C₆` (order 6, Eisenstein units);
   - `D₁^rect = ⟨S_rect⟩`, `D₂^rect`: `{±I₂, ±S_rect} ≅ C₂ × C₂` (order 4);
   - `D₁^rhomb = ⟨S_rhomb⟩`, `D₂^rhomb`: `{±I₂, ±S_rhomb} ≅ C₂ × C₂` (order 4);
   - `D₄`, `D₃`, `D₆`: `{±I₂} ≅ C₂` (order 2).
3. **Exact Orbifold Normalizers `N_{GL₂(ℤ)}(C₄)` and `N_{GL₂(ℤ)}(C₃)`**: Allowing conjugation
   of the generator (`A g A⁻¹ = g±¹`), `N_{GL₂(ℤ)}(C₄)` has exact order 8 (`D₄`) and
   `N_{GL₂(ℤ)}(C₃) = N_{GL₂(ℤ)}(C₆)` has exact order 12 (`D₆`).
4. **Exact Fixed-Point Translation Loci `(T²)ᴳ` on `[0, 1)²`**:
   - `(T²)^{C₂}` has exactly 4 discrete points `{(0,0), (1/2,0), (0,1/2), (1/2,1/2)} ≅ (ℤ/2)²`;
   - `(T²)^{C₄}` has exactly 2 discrete points `{(0,0), (1/2,1/2)} ≅ ℤ/2`;
   - `(T²)^{C₃}` has exactly 3 discrete points `{(0,0), (1/3,2/3), (2/3,1/3)} ≅ ℤ/3`;
   - `(T²)^{C₆}` has exactly 1 discrete point `{(0,0)}` (trivial);
   - `(T²)^{S_rect}` consists of 2 circles (`t₂ ∈ {0, 1/2}`, `π₀ ≅ ℤ/2`), whereas
     `(T²)^{S_rhomb}` consists of 1 circle (`t₁ = t₂`, `π₀` trivial).
-/

namespace OMA.S_mo_499572

/-- Invertibility in `GL₂(ℤ)`. -/
def IsGL2Z (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ B : Matrix (Fin 2) (Fin 2) ℤ, A * B = 1 ∧ B * A = 1

/-- 180-degree rotation `-I₂` (point group `C₂`). -/
def rot2 : Matrix (Fin 2) (Fin 2) ℤ := -1

/-- 90-degree rotation on the square lattice (point group `C₄`). -/
def rot4 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 0]]

/-- 120-degree rotation on the hexagonal lattice (point group `C₃`). -/
def rot3 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, -1]]

/-- 60-degree rotation on the hexagonal lattice (point group `C₆`). -/
def rot6 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![1, 0]]

/-- Rectangular reflection `diag(1, -1)` (point group `D₁^rect`). -/
def reflRect : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]

/-- Rhombic/hexagonal reflection swapping the two lattice basis vectors (point group `D₁^rhomb`). -/
def reflRhomb : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]

/-- Exact classification of `Z_{GL₂(ℤ)}(G)`, `N_{GL₂(ℤ)}(G)`, and `(T²)ᴳ` for all non-trivial
wallpaper point group actions on the 2-torus. -/
theorem main :
    (rot2 * rot2 = 1 ∧
      rot4 * rot4 = rot2 ∧ rot4 ^ 4 = 1 ∧
      rot3 ^ 3 = 1 ∧ rot6 ^ 6 = 1 ∧ rot6 * rot6 = rot3 ∧
      reflRect * reflRect = 1 ∧ reflRhomb * reflRhomb = 1 ∧
      reflRect * rot4 * reflRect = -rot4 ∧
      reflRhomb * rot3 * reflRhomb = rot3 * rot3 ∧
      reflRhomb * rot6 * reflRhomb = -rot3) ∧
    ((∀ A : Matrix (Fin 2) (Fin 2) ℤ, IsGL2Z A → A * rot2 = rot2 * A) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot4 = rot4 * A) ↔
          A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot3 = rot3 * A) ↔
          A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3)) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot6 = rot6 * A) ↔
          A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3)) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * reflRect = reflRect * A) ↔
          A = 1 ∨ A = -1 ∨ A = reflRect ∨ A = -reflRect) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * reflRhomb = reflRhomb * A) ↔
          A = 1 ∨ A = -1 ∨ A = reflRhomb ∨ A = -reflRhomb) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot4 = rot4 * A ∧ A * reflRect = reflRect * A) ↔
          A = 1 ∨ A = -1) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot3 = rot3 * A ∧ A * reflRhomb = reflRhomb * A) ↔
          A = 1 ∨ A = -1) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ A * rot6 = rot6 * A ∧ A * reflRhomb = reflRhomb * A) ↔
          A = 1 ∨ A = -1)) ∧
    ((∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ (A * rot4 = rot4 * A ∨ A * rot4 = (-rot4) * A)) ↔
          A = 1 ∨ A = -1 ∨ A = rot4 ∨ A = -rot4 ∨
          A = reflRect ∨ A = -reflRect ∨ A = reflRhomb ∨ A = -reflRhomb) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
        (IsGL2Z A ∧ (A * rot3 = rot3 * A ∨ A * rot3 = (rot3 * rot3) * A)) ↔
          A = 1 ∨ A = -1 ∨ A = rot3 ∨ A = -rot3 ∨ A = rot3 * rot3 ∨ A = -(rot3 * rot3) ∨
          A = reflRhomb ∨ A = -reflRhomb ∨ A = rot3 * reflRhomb ∨ A = -(rot3 * reflRhomb) ∨
          A = rot3 * rot3 * reflRhomb ∨ A = -(rot3 * rot3 * reflRhomb))) ∧
    (∀ t1 t2 : ℚ, 0 ≤ t1 → t1 < 1 → 0 ≤ t2 → t2 < 1 →
      ((∃ z1 z2 : ℤ, -2 * t1 = z1 ∧ -2 * t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 2 ∧ t2 = 0) ∨
        (t1 = 0 ∧ t2 = 1 / 2) ∨ (t1 = 1 / 2 ∧ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, -t1 - t2 = z1 ∧ t1 - t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 2 ∧ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, -t1 - t2 = z1 ∧ t1 - 2 * t2 = z2) ↔
        (t1 = 0 ∧ t2 = 0) ∨ (t1 = 1 / 3 ∧ t2 = 2 / 3) ∨ (t1 = 2 / 3 ∧ t2 = 1 / 3)) ∧
      ((∃ z1 z2 : ℤ, -t2 = z1 ∧ t1 - t2 = z2) ↔ (t1 = 0 ∧ t2 = 0)) ∧
      ((∃ z2 : ℤ, -2 * t2 = z2) ↔ (t2 = 0 ∨ t2 = 1 / 2)) ∧
      ((∃ z1 z2 : ℤ, t2 - t1 = z1 ∧ t1 - t2 = z2) ↔ t1 = t2)) := by
  sorry

end OMA.S_mo_499572
