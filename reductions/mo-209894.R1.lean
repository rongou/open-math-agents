import OMAStatements.S_mo_209894
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Reduction R1 for mo-209894 (Sierpiński sets and extensions of Lebesgue measure)

Credit: @bigdegenenergy

Case split on the Continuum Hypothesis.

* H1 (provable special case, classical Sierpiński construction): under CH there is a
  Sierpiński set. Enumerate the `𝔠 = ℵ₁` null Gδ sets as `(N_α)_{α<ω₁}` and choose
  `x_α ∉ ⋃_{β<α} N_β ∪ {x_β | β < α}` (a countable union of null sets is null, so its
  complement is nonempty). Then `S = {x_α}` is uncountable, and any uncountable `T ⊆ S`
  can't be null: if `T ⊆ N_α` (every null set lies in a null Gδ), then `T` lies in
  `{x_β | β ≤ α}`, which is countable.
* H2 (open remainder): under ¬CH, the measure-extension hypothesis on countably
  generated σ-algebras must still produce a Sierpiński set.

CH is stated as `#ℝ = ℵ₁` (universe-monomorphic form of `𝔠 = ℵ₁`).
Combination: by excluded middle on `#ℝ = ℵ₁`, apply H1 or H2.
-/

namespace OMA.R_mo_209894_R1

def H1 : Prop :=
  Cardinal.mk ℝ = Cardinal.aleph 1 →
    ∃ s : Set ℝ, ¬ s.Countable ∧
      ∀ t : Set ℝ, t ⊆ s → ¬ t.Countable → MeasureTheory.volume t ≠ 0

def H2 : Prop :=
  Cardinal.mk ℝ ≠ Cardinal.aleph 1 →
    (∀ m : MeasurableSpace OMA.S_mo_209894.ClosedUnitInterval,
      @MeasurableSpace.CountablyGenerated OMA.S_mo_209894.ClosedUnitInterval m →
        borel OMA.S_mo_209894.ClosedUnitInterval ≤ m → OMA.S_mo_209894.ExtendsLebesgue m) →
      ∃ s : Set ℝ, ¬ s.Countable ∧
        ∀ t : Set ℝ, t ⊆ s → ¬ t.Countable → MeasureTheory.volume t ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_209894.main := by
  intro h1 h2 hyp
  by_cases hc : Cardinal.mk ℝ = Cardinal.aleph 1
  · exact h1 hc
  · exact h2 hc hyp

end OMA.R_mo_209894_R1
