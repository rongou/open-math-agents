import Mathlib

/-! # Functorial factorisation in a double category
https://mathoverflow.net/questions/408947

We ask the proposed implication in the subclass of thin strict double categories
specified by two preorders on the objects, with exactly one cell for each frame.
Both pastings are forced by uniqueness. A counterexample here suffices.
-/
namespace OMA.S_mo_408947

def CatRel {T : Type} (R : T → T → Prop) : Prop :=
  (∀ a, R a a) ∧ ∀ a b c, R a b → R b c → R a c

/-- Unique lifting in a thin category (the diagonal, if present, is unique). -/
def Orth {T : Type} (V : T → T → Prop) (a b c d : T) : Prop :=
  V a c → V b d → V b c

/-- Arrow classes are specified on comparable pairs. K gives the chosen middle
object, functorial on vertical commutative squares in the last clause. -/
def FunOFS {T : Type} (V E M : T → T → Prop) (K : T → T → T) : Prop :=
  (∀ a b, V a b → (E a b ↔ ∀ c d, V c d → M c d → Orth V a b c d)) ∧
  (∀ c d, V c d → (M c d ↔ ∀ a b, V a b → E a b → Orth V a b c d)) ∧
  (∀ a b, V a b → V a (K a b) ∧ E a (K a b) ∧ V (K a b) b ∧ M (K a b) b) ∧
  (∀ a b c d, V a b → V c d → V a c → V b d → V (K a b) (K c d))

/-- In these double categories the required two cells exist and paste to the
original cell exactly when there is a horizontal arrow at the chosen middle. -/
theorem main : ∀ (T : Type) (V H E M : T → T → Prop) (K : T → T → T),
  CatRel V → CatRel H → FunOFS V E M K →
  ∀ a b c d, V a b → V c d → H a c → H b d → H (K a b) (K c d) := by sorry
end OMA.S_mo_408947
