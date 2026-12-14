import Mathlib

/-!
# Asymptotically discrete ultrafilters in ZFC

Source: MathOverflow question 326372, https://mathoverflow.net/questions/326372

A subset `D` of the integers is asymptotically discrete if for every `r ∈ ℕ` there is a finite
(equivalently, bounded) set `B ⊆ ℤ` such that `|x - y| ≥ r` for all distinct `x, y ∈ D \ B`.
A free ultrafilter `𝒰` on `ω` is asymptotically discrete if for every injective map
`f : ω → ℤ` some `U ∈ 𝒰` has asymptotically discrete image `f(U)`. Petrenko and Protasov proved
that every P-point and every Q-point is asymptotically discrete, and that under CH there are
asymptotically discrete ultrafilters that are neither. The question (Problem 1 of the post) asks:
does an asymptotically discrete ultrafilter exist in ZFC? A model without one would have neither
P-points nor Q-points. The stronger notion of a T-point (Petrenko and Protasov) implies asymptotic
discreteness, and whether T-points exist in ZFC is Problem 4.1 of the Banakh-Protasov survey
Set-Theoretical Problems in Asymptology (arXiv 2004.01979). `main` states that an asymptotically
discrete free ultrafilter exists.

Formalization. `ω` is `ℕ`, and an ultrafilter is Mathlib's `Ultrafilter ℕ`. Free means
non-principal, written `(𝒰 : Filter ℕ) ≤ Filter.cofinite` (every cofinite set belongs to `𝒰`);
without it a principal ultrafilter would be a trivial example, while the question is about free
ultrafilters on `ω` as for P-points and Q-points. For subsets of `ℤ` with its usual metric,
bounded sets are exactly the finite sets, so the exceptional set `B` is taken finite. Since the
question asks for existence in ZFC, `main` is an existence statement in Lean's foundations.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_326372

def IsAsymptoticallyDiscrete (D : Set ℤ) : Prop :=
  ∀ r : ℕ, ∃ B : Set ℤ, B.Finite ∧
    ∀ x ∈ D \ B, ∀ y ∈ D \ B, x ≠ y → (r : ℤ) ≤ |x - y|

def IsAsymptoticallyDiscreteUltrafilter (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ f : ℕ → ℤ, Function.Injective f → ∃ U ∈ 𝒰, IsAsymptoticallyDiscrete (f '' U)

theorem main :
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      IsAsymptoticallyDiscreteUltrafilter 𝒰 := by
  sorry

end OMA.S_mo_326372
