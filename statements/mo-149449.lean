import Mathlib.Data.Set.Basic

namespace OMA.S_mo_149449

/--
MathOverflow 149449: Does ZF prove that every `Σ_n`-axiom of ZF is true?

This theorem formalizes the affirmative answer (Emil Jeřábek's argument):
given a set-theoretic universe `(V, mem)` (`Nonempty V`), an abstract type `Code`
of (possibly nonstandard) formula codes equipped with syntactic constructors for
`∈`, `=`, `→`, `∧`, `↔`, `∀`, `∃`, and a partial truth predicate
`Sat : Code → (ℕ → V) → Prop` satisfying Tarski's compositional biconditionals:
1. For any code `φ` independent of variable `1`, `Sat`-truth of the coded
   Separation instance for `φ` is equivalent to the actual Separation instance
   for the `Sat`-definable predicate `x ↦ Sat φ (update (update ρ 0 a) 2 x)`.
2. For any code `φ` independent of variables `1` and `4`, `Sat`-truth of the
   coded Replacement instance for `φ` is equivalent to the actual Replacement
   instance for the `Sat`-definable relation
   `(x, y) ↦ Sat φ (update (update (update ρ 0 a) 2 x) 3 y)`.
3. Consequently, if `(V, mem)` satisfies Separation and Replacement for all
   `Sat`-definable predicates (with formula code `φ` as parameter), then every
   (possibly nonstandard) coded Separation and Replacement instance is `Sat`-true.

Credit: @yhay81
-/
theorem main :
    ∀ (V : Type*) [Nonempty V] (mem : V → V → Prop)
      (Code : Type*)
      (memVar eqVar : ℕ → ℕ → Code)
      (impCode andCode iffCode : Code → Code → Code)
      (allCode exCode : ℕ → Code → Code)
      (Sat : Code → (ℕ → V) → Prop)
      (_hmem : ∀ i j ρ, Sat (memVar i j) ρ ↔ mem (ρ i) (ρ j))
      (_heq : ∀ i j ρ, Sat (eqVar i j) ρ ↔ ρ i = ρ j)
      (_himp : ∀ φ ψ ρ, Sat (impCode φ ψ) ρ ↔ (Sat φ ρ → Sat ψ ρ))
      (_hand : ∀ φ ψ ρ, Sat (andCode φ ψ) ρ ↔ (Sat φ ρ ∧ Sat ψ ρ))
      (_hiff : ∀ φ ψ ρ, Sat (iffCode φ ψ) ρ ↔ (Sat φ ρ ↔ Sat ψ ρ))
      (_hall : ∀ i φ ρ, Sat (allCode i φ) ρ ↔ ∀ x : V, Sat φ (Function.update ρ i x))
      (_hex : ∀ i φ ρ, Sat (exCode i φ) ρ ↔ ∃ x : V, Sat φ (Function.update ρ i x)),
      let sepCode : Code → Code := fun φ =>
        allCode 0 (exCode 1 (allCode 2
          (iffCode (memVar 2 1) (andCode (memVar 2 0) φ))))
      let repCode : Code → Code := fun φ =>
        allCode 0 (impCode
          (allCode 2 (impCode (memVar 2 0)
            (exCode 4 (allCode 3 (impCode φ (eqVar 3 4))))))
          (exCode 1 (allCode 3
            (iffCode (memVar 3 1)
              (exCode 2 (andCode (memVar 2 0) φ))))))
      (∀ (φ : Code) (ρ : ℕ → V),
        (∀ σ x, Sat φ (Function.update σ 1 x) ↔ Sat φ σ) →
        (Sat (sepCode φ) ρ ↔
          ∀ a : V, ∃ b : V, ∀ x : V,
            mem x b ↔ (mem x a ∧ Sat φ (Function.update (Function.update ρ 0 a) 2 x)))) ∧
      (∀ (φ : Code) (ρ : ℕ → V),
        (∀ σ x, Sat φ (Function.update σ 1 x) ↔ Sat φ σ) →
        (∀ σ x, Sat φ (Function.update σ 4 x) ↔ Sat φ σ) →
        (Sat (repCode φ) ρ ↔
          ∀ a : V,
            (∀ x : V, mem x a → ∀ y₁ y₂ : V,
              Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₁) →
              Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₂) →
              y₁ = y₂) →
            ∃ b : V, ∀ y : V,
              mem y b ↔ ∃ x : V, mem x a ∧
                Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y))) ∧
      ((∀ (φ : Code) (ρ : ℕ → V) (a : V),
          ∃ b : V, ∀ x : V,
            mem x b ↔ (mem x a ∧ Sat φ (Function.update (Function.update ρ 0 a) 2 x))) →
       (∀ (φ : Code) (ρ : ℕ → V) (a : V),
          (∀ x : V, mem x a → ∀ y₁ y₂ : V,
            Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₁) →
            Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₂) →
            y₁ = y₂) →
          ∃ b : V, ∀ y : V,
            mem y b ↔ ∃ x : V, mem x a ∧
              Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y)) →
       ∀ (φ : Code) (ρ : ℕ → V),
         ((∀ σ x, Sat φ (Function.update σ 1 x) ↔ Sat φ σ) → Sat (sepCode φ) ρ) ∧
         ((∀ σ x, Sat φ (Function.update σ 1 x) ↔ Sat φ σ) →
          (∀ σ x, Sat φ (Function.update σ 4 x) ↔ Sat φ σ) → Sat (repCode φ) ρ)) := by
  sorry

end OMA.S_mo_149449
