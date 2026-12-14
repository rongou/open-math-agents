import Mathlib
/-! # Harvey Friedman's minimalist axioms for set theory
https://mathoverflow.net/questions/404966
-/
namespace OMA.S_mo_404966
universe u
variable {V : Type u}
/-- Predicates built by first-order operations, with free variables indexed by I. -/
inductive FO (E : V → V → Prop) : {I : Type} → ((I → V) → Prop) → Prop where
| eq {I} (i j : I) : FO E (fun v => v i = v j)
| mem {I} (i j : I) : FO E (fun v => E (v i) (v j))
| neg {I} {p : (I → V) → Prop} : FO E p → FO E (fun v => ¬ p v)
| conj {I} {p q : (I → V) → Prop} : FO E p → FO E q → FO E (fun v => p v ∧ q v)
| ex {I} {p : (Option I → V) → Prop} : FO E p → FO E (fun v => ∃ x : V, p (fun i => i.elim x v))
| sub {I J} {p : (I → V) → Prop} (f : I → J) : FO E p → FO E (fun v => p (v ∘ f))

def SS (E : V → V → Prop) (U : V) := ∀ (n : ℕ) (p : (Option (Fin n) → V) → Prop), FO E p → ∀ (a : Fin n → V) x, E x U → ∃ y, E y U ∧ ∀ z, E z y ↔ E z x ∧ p (fun i => i.elim z a)

def Red (E : V → V → Prop) (U : V) (n : ℕ) := ∀ (p : (Option (Fin n) → V) → Prop), FO E p → ∀ (a : Fin n → V), (∀ i, E (a i) U) → (∃ y, p (fun i => i.elim y a)) → ∃ y, E y U ∧ p (fun i => i.elim y a)

theorem main : ∀ (E : V → V → Prop) (U : V), SS E U → ((∀ n, Red E U n) ↔ ∀ n ≤ 2, Red E U n) := by sorry
end OMA.S_mo_404966
