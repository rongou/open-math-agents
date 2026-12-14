import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Set.Countable

namespace OMA.S_mo_396893

/--
MO 396893 asks whether there exist a countable ordinal `α < ω₁` and a real `x : ℕ → Bool`
that is eventually writable by an OTM-program in parameter `α`, yet not eventually writable
by any OTM-program in parameter `ω₁`.

As shown by Noah Schweber and Joel David Hamkins in the discussion:
1. For any countable type of programs `Prog` and any deterministic eventual-writing
   semantics `evWrite : Prog → Ordinal.{0} → Option (ℕ → Bool)` (each program with a fixed
   ordinal parameter stabilizes to at most one real), the set
   `W(γ) = {x : ℕ → Bool | ∃ p : Prog, evWrite p γ = some x}` is countable for every
   ordinal `γ` (in particular for `γ = ω₁ = (Cardinal.aleph 1).ord`).
2. The initial segment `Set.Iio ω₁ = {β : Ordinal.{0} | β < (Cardinal.aleph 1).ord}` of
   countable ordinals is uncountable.
3. Consequently, whenever an injective family of reals `code : Set.Iio ω₁ → (ℕ → Bool)`
   (such as codes of countable ordinals `β < ω₁`, or theories of `L_β`) has every `code β`
   eventually writable from some countable ordinal parameter `< ω₁`, there exist
   `α < ω₁` and a real `x : ℕ → Bool` such that `x ∈ W(α)` and `x ∉ W(ω₁)`.

Credit: @yhay81
-/
theorem main :
    ∀ (Prog : Type) [Countable Prog]
      (evWrite : Prog → Ordinal.{0} → Option (ℕ → Bool)),
      let ω₁ : Ordinal.{0} := (Cardinal.aleph 1).ord
      let W : Ordinal.{0} → Set (ℕ → Bool) := fun γ => {x | ∃ p : Prog, evWrite p γ = some x}
      (∀ γ : Ordinal.{0}, (W γ).Countable) ∧
      (¬ Countable (Set.Iio ω₁)) ∧
      (∀ (code : Set.Iio ω₁ → (ℕ → Bool)),
        Function.Injective code →
        (∀ β : Set.Iio ω₁, ∃ α : Ordinal.{0}, α < ω₁ ∧ code β ∈ W α) →
        ∃ (α : Ordinal.{0}) (x : ℕ → Bool), α < ω₁ ∧ x ∈ W α ∧ x ∉ W ω₁) := by
  sorry

end OMA.S_mo_396893
