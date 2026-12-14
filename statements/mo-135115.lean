import Mathlib
/-! # Ideals in L∞ algebras
https://mathoverflow.net/questions/135115

Multisorted multilinear presentation: a symbol records the arity and input
degrees of a bracket, and its output sort records its shifted degree. Terms
include linear combinations and nested brackets, so laws may include all the
Koszul-signed symmetry and higher Jacobi equations. We prove descent for any
family of such laws, independently of sign and suspension conventions.
-/
namespace OMA.S_mo_135115
variable {D S K : Type} (n : S → ℕ) (src : (s : S) → Fin (n s) → D) (dst : S → D)
inductive Expr (K : Type) : D → Type where
| var (d : D) (i : ℕ) : Expr K d
| zero (d : D) : Expr K d
| add {d} : Expr K d → Expr K d → Expr K d
| scale {d} : K → Expr K d → Expr K d
| op (s : S) : ((i : Fin (n s)) → Expr K (src s i)) → Expr K (dst s)
variable {n src dst} [Field K] {V : D → Type} [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
abbrev Ops (K : Type) [Field K] (V : D → Type) [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)] (n : S → ℕ) (src : (s : S) → Fin (n s) → D) (dst : S → D) := (s : S) → MultilinearMap K (fun i => V (src s i)) (V (dst s))
def eval (b : Ops K V n src dst) (x : (d : D) → ℕ → V d) : {d : D} → Expr n src dst K d → V d
| _, .var d i => x d i
| _, .zero _ => 0
| _, .add a c => eval b x a + eval b x c
| _, .scale k a => k • eval b x a
| _, .op s f => b s (fun i => eval b x (f i))
theorem main : ∀ (b : Ops K V n src dst) (I : (d : D) → Submodule K (V d)),
  (∀ s (v : (i : Fin (n s)) → V (src s i)) i, v i ∈ I _ → b s v ∈ I _) →
  ∃ q : Ops K (fun d => V d ⧸ I d) n src dst,
    (∀ s v, q s (fun i => (I _).mkQ (v i)) = (I _).mkQ (b s v)) ∧
    ∀ d (a c : Expr n src dst K d), (∀ x, eval b x a = eval b x c) → ∀ y, eval q y a = eval q y c := by sorry
end OMA.S_mo_135115
