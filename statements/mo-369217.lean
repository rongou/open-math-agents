import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Pi

namespace OMA.S_mo_369217

/-!
# Harmonic Analysis and Regular Representations of Profinite / Galois Groups (MO 369217)

Formalization of harmonic analysis on profinite groups (such as absolute Galois groups `G_k`),
locally constant (smooth) function spaces, normalized Haar integration, convolution algebras on
finite quotients, Plancherel idempotents, and inflation compatibility along quotient towers:
1. Smooth / locally constant functions (`IsLocallyConstant`) form a `k`-subalgebra of `G → k`
   stable under commuting left and right regular actions (`leftReg`, `rightReg`).
2. Normalized Haar average (`haarAvg`) is invariant under inflation along any surjective
   homomorphism `π : Q₂ →* Q₁` (hence well-defined across finite quotients of a profinite group),
   normalized (`haarAvg 1 = 1`), and left-, right-, and inversion-invariant.
3. Normalized group convolution (`groupConv`) on finite quotients is associative with identity
   `convUnit`, equivariant for `leftReg`/`rightReg`, and class functions (`IsClassFn`) lie in its
   center.
4. Normalized characters satisfying Schur convolution `χ * χ = d⁻¹ • χ` produce central
   idempotents `e_χ = d • χ` (`plancherelIdem`) yielding commuting bimodule projections and
   mutual orthogonality.
5. Plancherel formula `f(1) = ∑ i, d i * haarAvg (y ↦ χ i y * f y⁻¹)` and degree-square sum
   `∑ i, (d i)^2 = |Q|` for complete orthogonal character decompositions.
6. Inflation compatibility: pulling back along `π : Q₂ →* Q₁` preserves normalized convolution,
   central idempotency, and Plancherel weights `χ(1)`.
-/

/-- Left regular action `(L_h f)(g) = f(h⁻¹ * g)`. -/
def leftReg {G k : Type} [Group G] (h : G) (f : G → k) : G → k :=
  fun g => f (h⁻¹ * g)

/-- Right regular action `(R_h f)(g) = f(g * h)`. -/
def rightReg {G k : Type} [Group G] (h : G) (f : G → k) : G → k :=
  fun g => f (g * h)

/-- A function `f : G → k` is locally constant (smooth) if it factors through some finite
quotient `G ⧸ N` by a finite-index normal subgroup `N ⊴ G`. -/
def IsLocallyConstant {G k : Type} [Group G] (f : G → k) : Prop :=
  ∃ (N : Subgroup G), N.Normal ∧ Finite (G ⧸ N) ∧ ∀ g n, n ∈ N → f (g * n) = f g

/-- Normalized Haar average `|Q|⁻¹ * ∑ x : Q, f x` on a finite quotient `Q`. -/
def haarAvg {Q k : Type} [Fintype Q] [Field k] (f : Q → k) : k :=
  (Fintype.card Q : k)⁻¹ * ∑ x : Q, f x

/-- Normalized convolution `(f₁ * f₂)(x) = |Q|⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * x)` on `Q`. -/
def groupConv {Q k : Type} [Group Q] [Fintype Q] [Field k] (f₁ f₂ : Q → k) : Q → k :=
  fun x => (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * x)

/-- Convolution identity `δ₁(x) = |Q|` if `x = 1` and `0` otherwise. -/
def convUnit {Q k : Type} [Group Q] [Fintype Q] [DecidableEq Q] [Field k] : Q → k :=
  fun x => if x = 1 then (Fintype.card Q : k) else 0

/-- Class function predicate `f (h * x * h⁻¹) = f x`. -/
def IsClassFn {Q k : Type} [Group Q] (f : Q → k) : Prop :=
  ∀ h x : Q, f (h * x * h⁻¹) = f x

/-- Plancherel central idempotent `e_χ(x) = d * χ(x)` associated with weight `d` and character `χ`. -/
def plancherelIdem {Q k : Type} [Field k] (d : k) (χ : Q → k) : Q → k :=
  fun x => d * χ x

/-- Main theorem for MO 369217: harmonic analysis, regular representations, and Plancherel
theory for profinite / Galois groups and their finite quotient towers. -/
theorem main :
    (∀ (G k : Type) [Group G] [Field k],
      (∃ S : Subalgebra k (G → k), ∀ f : G → k, f ∈ S ↔ IsLocallyConstant f) ∧
      (∀ (h : G) (f : G → k), IsLocallyConstant f →
        IsLocallyConstant (leftReg h f) ∧ IsLocallyConstant (rightReg h f)) ∧
      (∀ (x y : G) (f : G → k),
        leftReg x (rightReg y f) = rightReg y (leftReg x f) ∧
        leftReg (x * y) f = leftReg x (leftReg y f) ∧
        rightReg (x * y) f = rightReg x (rightReg y f))) ∧
    (∀ (Q₁ Q₂ k : Type) [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂]
      [Field k] [CharZero k] (π : Q₂ →* Q₁),
      Function.Surjective π →
      ∀ f : Q₁ → k, haarAvg (f ∘ π) = haarAvg f) ∧
    (∀ (Q k : Type) [Group Q] [Fintype Q] [Field k] [CharZero k] (h : Q) (f : Q → k),
      haarAvg (fun _ : Q => (1 : k)) = 1 ∧
      haarAvg (leftReg h f) = haarAvg f ∧
      haarAvg (rightReg h f) = haarAvg f ∧
      haarAvg (fun x : Q => f x⁻¹) = haarAvg f) ∧
    (∀ (Q k : Type) [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]
      (h : Q) (f₁ f₂ f₃ : Q → k),
      groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) ∧
      groupConv convUnit f₁ = f₁ ∧
      groupConv f₁ convUnit = f₁ ∧
      leftReg h (groupConv f₁ f₂) = groupConv (leftReg h f₁) f₂ ∧
      rightReg h (groupConv f₁ f₂) = groupConv f₁ (rightReg h f₂) ∧
      (IsClassFn f₁ → groupConv f₁ f₂ = groupConv f₂ f₁)) ∧
    (∀ (Q k : Type) [Group Q] [Fintype Q] [Field k] (d : k) (χ : Q → k),
      d ≠ 0 → IsClassFn χ → groupConv χ χ = d⁻¹ • χ →
      groupConv (plancherelIdem d χ) (plancherelIdem d χ) = plancherelIdem d χ ∧
      (∀ f : Q → k, groupConv (plancherelIdem d χ) f = groupConv f (plancherelIdem d χ)) ∧
      (∀ (h : Q) (f : Q → k),
        leftReg h (groupConv (plancherelIdem d χ) f) =
          groupConv (plancherelIdem d χ) (leftReg h f) ∧
        rightReg h (groupConv (plancherelIdem d χ) f) =
          groupConv (plancherelIdem d χ) (rightReg h f)) ∧
      (∀ (d' : k) (ψ : Q → k), groupConv χ ψ = 0 →
        groupConv (plancherelIdem d χ) (plancherelIdem d' ψ) = 0)) ∧
    (∀ (Q k ι : Type) [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k] [Fintype ι]
      (d : ι → k) (χ : ι → Q → k),
      (∑ i : ι, plancherelIdem (d i) (χ i)) = convUnit →
      (∀ f : Q → k, f 1 = ∑ i : ι, d i * haarAvg (fun y : Q => χ i y * f y⁻¹)) ∧
      ((∀ i : ι, χ i 1 = d i) → (∑ i : ι, d i * d i) = (Fintype.card Q : k))) ∧
    (∀ (Q₁ Q₂ k : Type) [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂]
      [Field k] [CharZero k] (π : Q₂ →* Q₁),
      Function.Surjective π →
      (∀ f₁ f₂ : Q₁ → k, groupConv (f₁ ∘ π) (f₂ ∘ π) = (groupConv f₁ f₂) ∘ π) ∧
      (∀ (d : k) (χ : Q₁ → k),
        groupConv (plancherelIdem d χ) (plancherelIdem d χ) = plancherelIdem d χ →
        groupConv (plancherelIdem d (χ ∘ π)) (plancherelIdem d (χ ∘ π)) =
          plancherelIdem d (χ ∘ π) ∧ (χ ∘ π) 1 = χ 1)) := by
  sorry

end OMA.S_mo_369217
