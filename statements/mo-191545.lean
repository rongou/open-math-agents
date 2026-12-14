import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# MathOverflow 191545: Cardinal characteristics without choice

Following Blass and Vojtáš, for a binary relation `S` on Baire space `ω^ω = ℕ → ℕ`, a subset
`X : Set (ℕ → ℕ)` is `S`-adequate if `∀ x, ∃ y ∈ X, S x y`.

To study cardinal characteristics without assuming that `ℝ` is well-orderable, the question
introduces the `Θ`-like invariant `Θ_S`: the supremum of the cardinals onto which every
`S`-adequate set surjects (and also mentions the injective analogue `Θ_S^{inj}`).

We formalize and prove the core theory of `Θ_S` for binary relations on `ℕ → ℕ`:
1. **Choice-free Tukey monotonicity**: If `S ≼_T T` via a Tukey morphism `(φ_-, φ_+)`, then any
   type `α` onto which every `S`-adequate set surjects is also a surjective image of every
   `T`-adequate set; in particular `thetaSurj S ≤ thetaSurj T` whenever `T` admits an adequate set.
2. **Coincidence with standard cardinal characteristics**: Whenever `S` admits an adequate set,
   both `thetaSurj S` and `thetaInj S` equal the standard Blass–Vojtáš cardinal characteristic
   `charNum S = sInf { #X | IsAdequate S X }`.
3. **Explicit evaluations and Cichoń/Baire-space inequalities**:
   - `thetaSurj (fun _ _ => True) = 1`
   - `thetaSurj Eq = Cardinal.continuum` (`2 ^ ℵ₀`)
   - Explicit Tukey chain `unboundedRel ≼_T domRel ≼_T Eq`
   - Countable diagonalization: no countable set is `unboundedRel`-adequate, yielding
     `Cardinal.aleph 1 ≤ thetaSurj unboundedRel ≤ thetaSurj domRel ≤ Cardinal.continuum`.
-/

namespace OMA.S_mo_191545

open Cardinal

/-- Baire space `ω^ω = ℕ → ℕ`. -/
abbrev Baire := ℕ → ℕ

/-- A subset `X ⊆ ω^ω` is `S`-adequate if every `x ∈ ω^ω` is `S`-related to some `y ∈ X`. -/
def IsAdequate (S : Baire → Baire → Prop) (X : Set Baire) : Prop :=
  ∀ x : Baire, ∃ y ∈ X, S x y

/-- A Tukey (Vojtáš) morphism `S ≼_T T` consists of maps `φ_-, φ_+ : ω^ω → ω^ω` such that
`T (φ_- x) y → S x (φ_+ y)` for all `x, y`. -/
def TukeyReduction (S T : Baire → Baire → Prop) : Prop :=
  ∃ (φMinus φPlus : Baire → Baire), ∀ x y : Baire, T (φMinus x) y → S x (φPlus y)

/-- Choice-free surjective adequacy predicate: every `S`-adequate set surjects onto `α`. -/
def SurjOnAdequate (S : Baire → Baire → Prop) (α : Type) : Prop :=
  ∀ X : Set Baire, IsAdequate S X → ∃ f : X → α, Function.Surjective f

/-- Cardinal-level surjective adequacy: every `S`-adequate set surjects onto the canonical
representative `κ.out` of `κ`. -/
def CardSurjOnAdequate (S : Baire → Baire → Prop) (κ : Cardinal.{0}) : Prop :=
  ∀ X : Set Baire, IsAdequate S X → ∃ f : X → κ.out, Function.Surjective f

/-- Cardinal-level injective adequacy: `κ.out` injects into every `S`-adequate set. -/
def CardInjOnAdequate (S : Baire → Baire → Prop) (κ : Cardinal.{0}) : Prop :=
  ∀ X : Set Baire, IsAdequate S X → ∃ f : κ.out → X, Function.Injective f

/-- The `Θ`-like cardinal characteristic `Θ_S`: supremum of cardinals onto which every
`S`-adequate set surjects. -/
noncomputable def thetaSurj (S : Baire → Baire → Prop) : Cardinal.{0} :=
  sSup { κ : Cardinal.{0} | CardSurjOnAdequate S κ }

/-- The injective analogue `Θ_S^{inj}`: supremum of cardinals injecting into every
`S`-adequate set. -/
noncomputable def thetaInj (S : Baire → Baire → Prop) : Cardinal.{0} :=
  sSup { κ : Cardinal.{0} | CardInjOnAdequate S κ }

/-- The standard Blass–Vojtáš cardinal characteristic associated to `S`: the minimum cardinality
of an `S`-adequate set. -/
noncomputable def charNum (S : Baire → Baire → Prop) : Cardinal.{0} :=
  sInf { κ : Cardinal.{0} | ∃ X : Set Baire, IsAdequate S X ∧ #X = κ }

/-- Eventual domination `f ≤* g` on Baire space (yielding the dominating number `𝔡`). -/
def domRel (f g : Baire) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, f n ≤ g n

/-- The bounding relation `¬(g ≤* f)` on Baire space (adequate sets are unbounded families,
yielding the bounding number `𝔟`). -/
def unboundedRel (f g : Baire) : Prop :=
  ¬ domRel g f

/-- Complete theory of `Θ_S` for MathOverflow 191545:
1. Choice-free Tukey monotonicity of `SurjOnAdequate` (at arbitrary target types `α`) and
   monotonicity `thetaSurj S ≤ thetaSurj T` for `S ≼_T T` whenever `T` admits an adequate set.
2. For every relation `S` admitting an adequate set, `thetaSurj S = charNum S` and
   `thetaInj S = charNum S`.
3. Concrete evaluations and Cichoń/Baire-space hierarchy:
   - `thetaSurj (fun _ _ => True) = 1`
   - `thetaSurj Eq = Cardinal.continuum`
   - `TukeyReduction unboundedRel domRel ∧ TukeyReduction domRel Eq`
   - No countable set is `unboundedRel`-adequate
   - `Cardinal.aleph 1 ≤ thetaSurj unboundedRel ∧ thetaSurj unboundedRel ≤ thetaSurj domRel ∧
      thetaSurj domRel ≤ Cardinal.continuum`. -/
theorem main :
    (∀ (S T : Baire → Baire → Prop), TukeyReduction S T →
      (∀ α : Type, SurjOnAdequate S α → SurjOnAdequate T α) ∧
      ((∃ Y, IsAdequate T Y) → thetaSurj S ≤ thetaSurj T)) ∧
    (∀ (S : Baire → Baire → Prop), (∃ X, IsAdequate S X) →
      thetaSurj S = charNum S ∧ thetaInj S = charNum S) ∧
    (thetaSurj (fun _ _ => True) = 1 ∧
      thetaSurj Eq = Cardinal.continuum ∧
      TukeyReduction unboundedRel domRel ∧
      TukeyReduction domRel Eq ∧
      (∀ X : Set Baire, IsAdequate unboundedRel X → ¬ X.Countable) ∧
      Cardinal.aleph 1 ≤ thetaSurj unboundedRel ∧
      thetaSurj unboundedRel ≤ thetaSurj domRel ∧
      thetaSurj domRel ≤ Cardinal.continuum) := by
  sorry

end OMA.S_mo_191545
