import Mathlib.Logic.Basic

/-!
# An equilateral-triangle construction in neutral Tarski geometry

Source: https://mathoverflow.net/questions/438515
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This is Problem 2, the congruence asserted for the proposed straightedge
and divider construction. The starting triangle aob is right and
isosceles, m bisects ab, and the auxiliary right triangle mo d has
od congruent to oa. The proposed third vertex c lies perpendicular
to ab at m with cm congruent to od.
-/

namespace OMA.S_mo_438515

/-- The seven dimension-independent neutral axioms, with inclusive betweenness. -/
structure TarskiAxioms {X : Type*} (B : X → X → X → Prop)
    (Cong : X → X → X → X → Prop) : Prop where
  reversal : ∀ a b, Cong a b b a
  transitivity : ∀ a b p q r s, Cong a b p q → Cong a b r s → Cong p q r s
  congruenceIdentity : ∀ a b c, Cong a b c c → a = b
  segmentConstruction : ∀ a b c q, ∃ x, B q a x ∧ Cong a x b c
  fiveSegments : ∀ a b c d a' b' c' d',
    a ≠ b → B a b c → B a' b' c' →
    Cong a b a' b' → Cong b c b' c' → Cong a d a' d' → Cong b d b' d' →
    Cong c d c' d'
  betweennessIdentity : ∀ a b, B a b a → a = b
  innerPasch : ∀ a p c b q, B a p c → B b q c → ∃ x, B p x b ∧ B q x a

/-- The angle at o is right when reflection of a through o preserves its distance to b. -/
def IsRight {X : Type*} (B : X → X → X → Prop) (Cong : X → X → X → X → Prop)
    (a o b : X) : Prop :=
  ∃ a', B a o a' ∧ Cong a o o a' ∧ Cong a b a' b

theorem main :
    ∀ {X : Type*} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop},
      TarskiAxioms B Cong → ∀ a o b m d c,
      a ≠ b → Cong a o o b → IsRight B Cong a o b →
      B a m b → Cong a m m b →
      IsRight B Cong m o d → Cong o d o a →
      IsRight B Cong c m a → Cong c m o d →
      Cong a c a b := by
  sorry

end OMA.S_mo_438515
