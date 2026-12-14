import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
Splits the sixteen-label obligation by further turns: every table
satisfying the hypotheses falls under exactly one of the listed cases.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

/-- The sixteen-label obligation under 2 further prescribed turns. -/
def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false →
  g 6 9 10 = false → g 8 9 10 = false → g 6 7 10 = true → g 5 8 9 = true → False

/-- The sixteen-label obligation under 2 further prescribed turns. -/
def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false →
  g 6 9 10 = false → g 8 9 10 = false → g 6 7 10 = true → g 5 8 9 = false → False

/-- The sixteen-label obligation under 2 further prescribed turns. -/
def H3 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false →
  g 6 9 10 = false → g 8 9 10 = false → g 6 7 10 = false → g 5 6 7 = true → False

/-- The sixteen-label obligation under 2 further prescribed turns. -/
def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false →
  g 6 9 10 = false → g 8 9 10 = false → g 6 7 10 = false → g 5 6 7 = false → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro q1 q2 q3 q4 g Pk N5 N6 J44 J53 s1 s2 s3 s4 s5 s6
  cases e1 : g 6 7 10
  · cases e2 : g 5 6 7
    · exact q4 g Pk N5 N6 J44 J53 s1 s2 s3 s4 s5 s6 e1 e2
    · exact q3 g Pk N5 N6 J44 J53 s1 s2 s3 s4 s5 s6 e1 e2
  · cases e2 : g 5 8 9
    · exact q2 g Pk N5 N6 J44 J53 s1 s2 s3 s4 s5 s6 e1 e2
    · exact q1 g Pk N5 N6 J44 J53 s1 s2 s3 s4 s5 s6 e1 e2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
