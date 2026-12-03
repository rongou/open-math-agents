import Mathlib
/-! Minimization of second-order unifiers. https://mathoverflow.net/questions/405621 -/
namespace OMA.S_mo_405621
/-- Metavariable names of each arity. -/
abbrev Ctx := ℕ → Type
/-- Free signature with one rigid constant; n ordinary parameters. -/
inductive T (D : Ctx) (n : ℕ) where
| a
| var (i : Fin n)
| app {k : ℕ} (m : D k) (args : Fin k → T D n)

def plug {D : Ctx} {k n : ℕ} (v : Fin k → T D n) : T D k → T D n
| .a => .a
| .var i => v i
| .app m f => .app m (fun i => plug v (f i))
abbrev Sub (E D : Ctx) := ∀ k, D k → T E k

def inst {D E : Ctx} (s : Sub E D) {n : ℕ} : T D n → T E n
| .a => .a
| .var i => .var i
| .app (k := k) m f => plug (fun i => inst s (f i)) (s k m)
/-- Images of P and Q for the equation P(Q(a)) = P(a). -/
structure Pair (D : Ctx) where
  p : T D 1
  q : T D 1

def Unifies {D : Ctx} (x : Pair D) : Prop :=
  plug (fun _ => plug (n := 0) (fun _ => .a) x.q) x.p = plug (fun _ => .a) x.p

def Factors {D E : Ctx} (x : Pair E) (y : Pair D) : Prop := ∃ s : Sub E D, inst s y.p = x.p ∧ inst s y.q = x.q

theorem main : ∀ (D : Ctx) (x : Pair D), Unifies x → ∃ (E : Ctx) (r : Pair E), Unifies r ∧ Factors x r ∧ ∀ (F : Ctx) (z : Pair F), Unifies z → Factors x z → Factors z r := by sorry
end OMA.S_mo_405621
