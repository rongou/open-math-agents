import Mathlib
/-! # Invariant proof that De Rham differential is a derivation?
https://mathoverflow.net/questions/289470

We use word evaluations of forms on lists of derivations. `sh` splits a word into two ordered subsequences; sending the head right crosses all remaining left arguments. `lie` differentiates an evaluation and subtracts the brackets in each slot. `extD` is the recursive Koszul formula (Cartan recursion). -/
namespace OMA.S_mo_289470
variable {A : Type} [CommRing A] [Algebra ℝ A]
abbrev X (A : Type) [CommRing A] [Algebra ℝ A] := Derivation ℝ A A
abbrev F (A : Type) [CommRing A] [Algebra ℝ A] := List (X A) → A
def ins (x : X A) (f : F A) : F A := fun l => f (x::l)
def sh (s : ℤ) (f g : F A) : F A
| [] => f [] * g []
| x::l => sh (-s) (ins x f) g l + (s : A) * sh s f (ins x g) l
termination_by l => l.length
def lie (x : X A) (f : F A) : F A
| [] => x (f [])
| y::l => lie x (ins y f) l - ins ⁅x,y⁆ f l
termination_by l => l.length
def extD (f : F A) : F A
| [] => 0
| x::l => lie x f l - extD (ins x f) l
termination_by l => l.length
/-- Evaluation of an alternating form on words, zero away from its arity. -/
def ev {p : ℕ} (f : AlternatingMap A (X A) A (Fin p)) : F A := fun l => if h : l.length = p then f (fun i => l.get (Fin.cast h.symm i)) else 0
/-- Evaluated graded Leibniz identity. The initial shuffle sign parameter is the parity of the number of left slots. -/
theorem main : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (p q : ℕ) (a : AlternatingMap A (X A) A (Fin p)) (b : AlternatingMap A (X A) A (Fin q)) (l : List (X A)), l.length = p+q+1 → extD (sh ((-1)^p) (ev a) (ev b)) l = sh ((-1)^(p+1)) (extD (ev a)) (ev b) l + (((-1 : ℤ)^p : ℤ) : A) * sh ((-1)^p) (ev a) (extD (ev b)) l := by sorry
end OMA.S_mo_289470
