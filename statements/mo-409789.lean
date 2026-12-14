import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# MathOverflow 409789: Automorphisms of projective planes and lines over division rings

For a division ring `D`, consider the projective plane `ℙ D (Fin 3 → D)` whose points are the
1-dimensional left `D`-subspaces of `D³` and whose lines are the 2-dimensional left `D`-subspaces.
We consider:
- the collineation group `Aut(ℙ²(D))` of bijections mapping every line onto a line,
- the projective linear group `PGL₃(D)` induced by `D`-linear automorphisms of `D³`,
- the projective semilinear group `PΓL₃(D)` induced by semilinear automorphisms of `D³`,
- the group `PJ(l)` of self-projectivities of a line `l` (finite compositions of perspectivities),
- the group `PGL₂(D)` acting on a line `l` via `D`-linear automorphisms of the 2-plane `l`,
- the group `PC(ℙ²(D))` of projective collineations (collineations whose restriction to every line
  is a projectivity onto its image line).

We prove for every division ring `D`:
1. `PC(ℙ²(D)) = PGL₃(D)`.
2. `Aut(ℙ²(D)) = PΓL₃(D)`.
3. `Aut(ℙ²(D)) = PGL₃(D)` if and only if every ring automorphism of `D` is inner.
4. For every line `l`, `PJ(l) = PGL₂(D)`.
-/

namespace OMA.S_mo_409789

open scoped LinearAlgebra.Projectivization

/-- A projective line in `ℙ D (Fin 3 → D)`, given by a 2-dimensional left `D`-subspace of `D³`. -/
abbrev ProjLine (D : Type*) [DivisionRing D] :=
  { L : Submodule D (Fin 3 → D) // Module.finrank D L = 2 }

/-- The set of points lying on a projective line `l`. -/
def linePoints {D : Type*} [DivisionRing D] (l : ProjLine D) : Set (ℙ D (Fin 3 → D)) :=
  { p | p.submodule ≤ l.1 }

/-- A bijection of `ℙ D (Fin 3 → D)` is a collineation if it maps every line onto a line. -/
def IsCollineation {D : Type*} [DivisionRing D] (g : Equiv.Perm (ℙ D (Fin 3 → D))) : Prop :=
  ∀ l : ProjLine D, ∃ l' : ProjLine D, g '' linePoints l = linePoints l'

/-- A bijection of `ℙ D (Fin 3 → D)` belongs to `PGL₃(D)` if it is induced by a `D`-linear
automorphism of `D³`. -/
def IsPGL3 {D : Type*} [DivisionRing D] (g : Equiv.Perm (ℙ D (Fin 3 → D))) : Prop :=
  ∃ T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D),
    ∀ p, g p = Projectivization.map T.toLinearMap T.injective p

/-- A bijection of `ℙ D (Fin 3 → D)` belongs to `PΓL₃(D)` if it is induced by a semilinear
automorphism of `D³` over some ring automorphism `σ` of `D`. -/
def IsPΓL3 {D : Type*} [DivisionRing D] (g : Equiv.Perm (ℙ D (Fin 3 → D))) : Prop :=
  ∃ (σ : D ≃+* D) (T : (Fin 3 → D) →ₛₗ[σ.toRingHom] (Fin 3 → D)) (hT : Function.Bijective T),
    ∀ p, g p = Projectivization.map T hT.1 p

/-- A bijection `φ` from `l₁` to `l₂` is a perspectivity with center `P ∉ l₁ ∪ l₂` if for every
point `x ∈ l₁`, the points `P`, `x`, and `φ x` are collinear. -/
def IsPerspectivity {D : Type*} [DivisionRing D] (l₁ l₂ : ProjLine D)
    (P : ℙ D (Fin 3 → D)) (φ : linePoints l₁ ≃ linePoints l₂) : Prop :=
  P ∉ linePoints l₁ ∧ P ∉ linePoints l₂ ∧
    ∀ x : linePoints l₁, ∃ m : ProjLine D,
      P ∈ linePoints m ∧ x.1 ∈ linePoints m ∧ (φ x).1 ∈ linePoints m

/-- A projectivity between two lines is a finite composition of perspectivities. -/
inductive IsProjectivity {D : Type*} [DivisionRing D] :
    ∀ {l₁ l₂ : ProjLine D}, (linePoints l₁ ≃ linePoints l₂) → Prop
  | refl (l : ProjLine D) : IsProjectivity (Equiv.refl (linePoints l))
  | trans_persp {l₁ l₂ l₃ : ProjLine D} {φ : linePoints l₁ ≃ linePoints l₂}
      {ψ : linePoints l₂ ≃ linePoints l₃} {P : ℙ D (Fin 3 → D)} :
      IsProjectivity φ → IsPerspectivity l₂ l₃ P ψ → IsProjectivity (φ.trans ψ)

/-- A collineation is a projective collineation (`PC(ℙ²(D))`) if its restriction to every line
is a projectivity onto its image line. -/
def IsProjCollineation {D : Type*} [DivisionRing D] (g : Equiv.Perm (ℙ D (Fin 3 → D))) : Prop :=
  IsCollineation g ∧
    ∀ (l l' : ProjLine D), g '' linePoints l = linePoints l' →
      ∃ φ : linePoints l ≃ linePoints l', (∀ x, (φ x).1 = g x.1) ∧ IsProjectivity φ

/-- A self-bijection of a line `l` belongs to `PGL₂(D)` if it is induced by a `D`-linear
automorphism of the 2-dimensional subspace `l.1`. -/
def IsPGL2 {D : Type*} [DivisionRing D] (l : ProjLine D) (φ : Equiv.Perm (linePoints l)) : Prop :=
  ∃ T : l.1 ≃ₗ[D] l.1,
    ∀ (v : l.1) (hv : (v : Fin 3 → D) ≠ 0),
      (φ ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
        show (Projectivization.mk D (v : Fin 3 → D) hv).submodule ≤ l.1
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact v.2⟩).1 =
      Projectivization.mk D (T v : Fin 3 → D) (fun h => hv (by
        have h0 : T v = 0 := Subtype.ext h
        exact congrArg Subtype.val ((map_eq_zero_iff T T.injective).mp h0)))

theorem main :
    (∀ (D : Type*) [DivisionRing D] (g : Equiv.Perm (ℙ D (Fin 3 → D))),
      IsProjCollineation g ↔ IsPGL3 g) ∧
    (∀ (D : Type*) [DivisionRing D] (g : Equiv.Perm (ℙ D (Fin 3 → D))),
      IsCollineation g ↔ IsPΓL3 g) ∧
    (∀ (D : Type*) [DivisionRing D],
      (∀ g : Equiv.Perm (ℙ D (Fin 3 → D)), IsCollineation g ↔ IsPGL3 g) ↔
        ∀ σ : D ≃+* D, ∃ c : Dˣ, ∀ a : D, σ a = (c : D) * a * (c⁻¹ : D)) ∧
    (∀ (D : Type*) [DivisionRing D] (l : ProjLine D) (φ : Equiv.Perm (linePoints l)),
      IsProjectivity φ ↔ IsPGL2 l φ) := by
  sorry

end OMA.S_mo_409789
