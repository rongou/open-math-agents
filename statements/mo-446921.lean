import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.S_mo_446921

/-!
# Cohomology Locus Bounds for Equivariant Toric Reflexive Sheaves (MO-446921)

An equivariant reflexive sheaf `ℱ` on a toric variety `X(Σ)` (not necessarily locally free)
is described by a Klyachko family of decreasing `ℤ`-indexed filtrations `F ρ : ℤ → Submodule R V`
for each ray `ρ` of the fan `Σ`, with finite support bounds `a ρ, b ρ ∈ ℤ` such that
`F ρ j = ⊤` for `j ≤ a ρ` and `F ρ j = ⊥` for `j > b ρ`.

For each torus character `χ : Fin d → ℤ`, the `χ`-isotypic Čech complex `C^•(Σ, F)_χ` is built
from the submodule intersections `Γ(S, χ) = ⋂_{ρ ∈ S} F ρ ⟨χ, u_ρ⟩`. Without assuming local
freeness (Klyachko's compatibility condition), we prove:
1. The Čech coboundary `δ^p` preserves `C^p(Σ, F)_χ` and satisfies `δ^{p+1} ∘ δ^p = 0`.
2. **Exact `H^0` bounding polytope**: `H^0(Σ, F)_χ ≠ 0` implies `∀ ρ, ⟨χ, u_ρ⟩ ≤ b ρ`.
3. **Exact higher-cohomology bounding locus (all `p ≥ 1`)**: if there exists a maximal cone `σ_*`
   with `∀ ρ ∉ σ_*, ⟨χ, u_ρ⟩ ≤ a ρ`, then `C^•(Σ, F)_χ` admits an explicit contracting homotopy,
   so every `p`-cocycle (`p ≥ 1`) is a `p`-coboundary (`H^p(Σ, F)_χ = 0`).
4. **Finite bounding box on complete fans**: any positive linear dependence `∑ w_ρ u_ρ = 0`
   (`w_ρ > 0`) turns both polytopes into explicit bounded intervals for every `⟨χ, u_ρ⟩`.
5. **Non-locally-free reflexive sheaf witness on `ℙ³`**: an explicit rank-2 Klyachko reflexive
   sheaf on the fan of `ℙ³` that fails Klyachko's local-freeness compatibility condition on a
   3-ray maximal cone, yet whose entire cohomology locus is sharply bounded (`H^0 = 0` for all
   `χ`, and `H^p = 0` for all `p ≥ 1` and all `χ ≠ 0`).
-/

/-- Lattice pairing `⟨χ, u⟩ = ∑ t, χ t * u t` between character `χ` and ray generator `u`. -/
def latticePair {d : Nat} (χ u : Fin d → Int) : Int :=
  ∑ t : Fin d, χ t * u t

/-- Rays common to all maximal cones indexed by a `(p + 1)`-tuple `f : Fin (p + 1) → Fin m`. -/
def coneInter {r m p : Nat} (cones : Fin m → Finset (Fin r))
    (f : Fin (p + 1) → Fin m) : Finset (Fin r) :=
  Finset.univ.filter fun ρ => ∀ q : Fin (p + 1), ρ ∈ cones (f q)

/-- The `χ`-isotypic section submodule on a cone with ray set `S`: `⋂_{ρ ∈ S} F ρ ⟨χ, u_ρ⟩`. -/
def isotypicSections {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {d r : Nat} (u : Fin r → Fin d → Int)
    (F : Fin r → Int → Submodule R V) (S : Finset (Fin r)) (χ : Fin d → Int) :
    Submodule R V :=
  S.inf fun ρ => F ρ (latticePair χ (u ρ))

/-- Predicate asserting that `c` is a valid `χ`-isotypic Čech `p`-cochain. -/
def IsCechCochain {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {d r m : Nat} (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
    (F : Fin r → Int → Submodule R V) (χ : Fin d → Int) {p : Nat}
    (c : (Fin (p + 1) → Fin m) → V) : Prop :=
  ∀ f : Fin (p + 1) → Fin m, c f ∈ isotypicSections u F (coneInter cones f) χ

/-- Simplicial Čech coboundary `δ^p c (f) = ∑_{q : Fin (p + 2)} (-1)^q • c (f ∘ q.succAbove)`. -/
def cechDiff {V : Type*} [AddCommGroup V] {m : Nat} (p : Nat)
    (c : (Fin (p + 1) → Fin m) → V) : (Fin (p + 2) → Fin m) → V :=
  fun f => ∑ q : Fin (p + 2), ((-1 : Int) ^ q.1) • c (fun t => f (q.succAbove t))

/-- Submodule `R • v ⊆ Fin 2 → R` spanned by a single vector `v`. -/
def lineSubmodule {R : Type*} [CommRing R] (v : Fin 2 → R) : Submodule R (Fin 2 → R) where
  carrier := {w | ∃ t : R, w = t • v}
  add_mem' := by
    rintro _ _ ⟨t1, rfl⟩ ⟨t2, rfl⟩
    exact ⟨t1 + t2, (add_smul t1 t2 v).symm⟩
  zero_mem' := ⟨0, (zero_smul R v).symm⟩
  smul_mem' := by
    rintro c _ ⟨t, rfl⟩
    exact ⟨c * t, (mul_smul c t v).symm⟩

/-- Ray generators of the complete fan of `ℙ³`: `(1,0,0), (0,1,0), (0,0,1), (-1,-1,-1)`. -/
def p3Rays : Fin 4 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, _ => -1
  | _, _ => 0

/-- Maximal cones of `ℙ³`: the `j`-th maximal cone consists of all rays except `j`. -/
def p3Cones (j : Fin 4) : Finset (Fin 4) :=
  Finset.univ.erase j

/-- Explicit rank-2 non-locally-free Klyachko reflexive sheaf on `ℙ³`:
rays `0, 1, 2` jump at `0` through the three pairwise distinct lines `(1,0), (0,1), (1,1)`,
and ray `3` jumps directly from `⊤` to `⊥` at `0`. -/
def witnessFiltration (R : Type*) [CommRing R] : Fin 4 → Int → Submodule R (Fin 2 → R)
  | ⟨0, _⟩, j => if j ≤ -1 then ⊤ else if j = 0 then lineSubmodule (fun i : Fin 2 => if i.1 = 0 then (1 : R) else 0) else ⊥
  | ⟨1, _⟩, j => if j ≤ -1 then ⊤ else if j = 0 then lineSubmodule (fun i : Fin 2 => if i.1 = 1 then (1 : R) else 0) else ⊥
  | ⟨2, _⟩, j => if j ≤ -1 then ⊤ else if j = 0 then lineSubmodule (fun _ : Fin 2 => (1 : R)) else ⊥
  | ⟨3, _⟩, j => if j ≤ -1 then ⊤ else ⊥

theorem main :
    -- (1) Čech coboundary preserves `IsCechCochain` and satisfies `δ^{p+1} ∘ δ^p = 0`
    (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
        (d r m : Nat) (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
        (F : Fin r → Int → Submodule R V) (χ : Fin d → Int)
        (p : Nat) (c : (Fin (p + 1) → Fin m) → V),
        IsCechCochain u cones F χ c →
        IsCechCochain u cones F χ (cechDiff p c) ∧ cechDiff (p + 1) (cechDiff p c) = 0) ∧
    -- (2) Exact `H^0` bounding polytope (no local freeness needed)
    (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
        (d r m : Nat) (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
        (F : Fin r → Int → Submodule R V) (b : Fin r → Int)
        (_ : ∀ ρ : Fin r, ∃ j : Fin m, ρ ∈ cones j)
        (_ : ∀ (ρ : Fin r) (j : Int), b ρ < j → F ρ j = ⊥)
        (χ : Fin d → Int),
        (∃ ρ : Fin r, b ρ < latticePair χ (u ρ)) →
        ∀ c : (Fin 1 → Fin m) → V,
          IsCechCochain u cones F χ c → cechDiff 0 c = 0 → c = 0) ∧
    -- (3) Exact higher-cohomology vanishing via contracting homotopy (all `p ≥ 1`, no local freeness)
    (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
        (d r m : Nat) (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
        (F : Fin r → Int → Submodule R V) (a : Fin r → Int)
        (_ : ∀ (ρ : Fin r) (j : Int), j ≤ a ρ → F ρ j = ⊤)
        (χ : Fin d → Int) (j₀ : Fin m),
        (∀ ρ : Fin r, ρ ∉ cones j₀ → latticePair χ (u ρ) ≤ a ρ) →
        ∀ (p : Nat) (c : (Fin (p + 2) → Fin m) → V),
          IsCechCochain u cones F χ c → cechDiff (p + 1) c = 0 →
          ∃ b : (Fin (p + 1) → Fin m) → V,
            IsCechCochain u cones F χ b ∧ cechDiff p b = c) ∧
    -- (4) Finite bounding box on complete fans via positive linear relation `∑ w_ρ u_ρ = 0`
    (∀ (d r : Nat) (_ : 2 ≤ r) (u : Fin r → Fin d → Int) (w a b : Fin r → Int),
        (∀ ρ : Fin r, 0 < w ρ) →
        (∀ t : Fin d, ∑ ρ : Fin r, w ρ * u ρ t = 0) →
        (∀ χ : Fin d → Int,
          (∀ ρ : Fin r, latticePair χ (u ρ) ≤ b ρ) →
          ∀ ρ₀ : Fin r,
            -(∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * b ρ) ≤ w ρ₀ * latticePair χ (u ρ₀)) ∧
        (∀ χ : Fin d → Int,
          (∀ ρ : Fin r, a ρ < latticePair χ (u ρ)) →
          ∀ ρ₀ : Fin r,
            w ρ₀ * latticePair χ (u ρ₀) < -(∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * a ρ))) ∧
    -- (5) Non-locally-free Klyachko reflexive sheaf witness on `ℙ³`:
    --     fails compatibility on maximal cone `p3Cones 3 = {0, 1, 2}`, yet `H^0 = 0` everywhere
    --     and `H^{p+1} = 0` for every `χ ≠ 0`
    (∀ (R : Type) [CommRing R] [Nontrivial R],
        (¬ ∃ e₁ e₂ : Fin 2 → R, ∀ ρ ∈ p3Cones 3,
          witnessFiltration R ρ 0 = ⊥ ∨ witnessFiltration R ρ 0 = ⊤ ∨
          witnessFiltration R ρ 0 = lineSubmodule e₁ ∨
          witnessFiltration R ρ 0 = lineSubmodule e₂) ∧
        (∀ (χ : Fin 3 → Int) (c : (Fin 1 → Fin 4) → Fin 2 → R),
          IsCechCochain p3Rays p3Cones (witnessFiltration R) χ c →
          cechDiff 0 c = 0 → c = 0) ∧
        (∀ (χ : Fin 3 → Int), χ ≠ 0 →
          ∀ (p : Nat) (c : (Fin (p + 2) → Fin 4) → Fin 2 → R),
            IsCechCochain p3Rays p3Cones (witnessFiltration R) χ c →
            cechDiff (p + 1) c = 0 →
            ∃ b : (Fin (p + 1) → Fin 4) → Fin 2 → R,
              IsCechCochain p3Rays p3Cones (witnessFiltration R) χ b ∧
              cechDiff p b = c)) := by
  sorry

end OMA.S_mo_446921
