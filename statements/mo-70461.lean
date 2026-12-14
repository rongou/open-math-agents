import Mathlib

/-! # Diagonal lemma from recursion theorem?
Source: https://mathoverflow.net/questions/70461 -/

namespace OMA.S_mo_70461

/-- An abstract presentation of the arithmetic syntax used in the reduction.
`F₁` and `F₂` are the one- and two-variable Σ₁ formula types; `equiv₁` and
`equiv₂` express provability of the universally closed biconditional.
`subst` replaces the second variable by a numeral. `bind` forms
`∃ y (G(y) ∧ φ(x,y))`; `eqNum n` is `y = numeral n`.
The evaluator graph assertion is numeralwise strong representability,
not an assumption that the base theory proves termination on all inputs. -/
theorem main :
    ∀ (F₁ F₂ : Type) [Primcodable F₁],
    ∀ (equiv₁ : F₁ → F₁ → Prop) (equiv₂ : F₂ → F₂ → Prop)
      (subst : F₂ → ℕ → F₁) (bind : F₁ → F₂ → F₁)
      (eqNum : ℕ → F₁) (evalGraph : ℕ → F₁),
    (∀ G H φ, equiv₁ G H → equiv₁ (bind G φ) (bind H φ)) →
    (∀ φ n, equiv₁ (bind (eqNum n) φ) (subst φ n)) →
    (∀ A B C, equiv₁ A B → equiv₁ B C → equiv₁ A C) →
    (∀ c : Nat.Partrec.Code, ∀ n ∈ c.eval 0,
      equiv₁ (evalGraph (Encodable.encode c)) (eqNum n)) →
    (∀ φ, Computable (fun k => bind (evalGraph k) φ)) →
    (∀ f : Nat.Partrec.Code → Nat.Partrec.Code, Computable f →
      ∃ c, (f c).eval = c.eval) →
    ∀ φ, ∃ θ, equiv₁ θ (subst φ (Encodable.encode θ)) := by
  sorry

end OMA.S_mo_70461
