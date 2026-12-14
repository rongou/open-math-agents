import Mathlib

namespace OMA.S_mo_341709
open MeasureTheory
open scoped ENNReal

/-- Odometer actions of groups (https://mathoverflow.net/questions/341709).
An odometer is presented by its residue coordinates `q n`, on which `g` adds
`a g n`. The invariant probability measure is `μ`. This formulation works for
any measure-preserving realization, in particular the Cantor inverse limit.
The extended Koopman automorphisms are inverse pullbacks, and move a cylinder
with residue `b` to the cylinder with residue `b + a g n`.
-/
theorem main : ∀ (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (pres : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (m : ℕ → ℕ) (q : (n : ℕ) → X → ZMod (m n))
    (a : G → (n : ℕ) → ZMod (m n))
    (coord : ∀ g n x, q n (g • x) = q n x + a g n),
    ∃ α : G → (Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ μ),
      (∀ g f, (α g f : X → ℂ) =ᵐ[μ] fun x => f (g⁻¹ • x)) ∧
      (∀ f, α 1 f = f) ∧
      (∀ g h f, α (g * h) f = α g (α h f)) ∧
      (∀ g n (b : ZMod (m n)) (f : Lp ℂ ∞ μ),
        ((f : X → ℂ) =ᵐ[μ] fun x => if q n x = b then 1 else 0) →
        ((α g f : X → ℂ) =ᵐ[μ]
          fun x => if q n x = b + a g n then 1 else 0)) := by sorry

end OMA.S_mo_341709
