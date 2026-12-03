import Mathlib
/-! # Deterministic finite-state automaton driven by a Markov chain
https://mathoverflow.net/questions/191230
-/
namespace OMA.S_mo_191230
open Filter Topology
noncomputable def avoid {G B E : Type} [Fintype B] [DecidableEq G] (d : G → E → G) (θ : B → E) (P : B → B → ℝ) (a : G) : ℕ → G → B → ℝ
| 0, _, _ => 1
| n+1, g, q => if d g (θ q) = a then 0 else ∑ r, P q r * avoid d θ P a n (d g (θ q)) r

def path {G B E : Type} (d : G → E → G) (θ : B → E) (P : B → B → ℝ) (a : G) : ℕ → G → B → Prop
| 0, _, _ => False
| n+1, g, q => d g (θ q) = a ∨ ∃ r, 0 < P q r ∧ path d θ P a n (d g (θ q)) r

theorem main : ∀ {G B E : Type} [Fintype G] [Fintype B] [Fintype E] [Nonempty G] [Nonempty B] [DecidableEq G] [DecidableEq B]
  (d : G → E → G) (θ : B → E) (P : B → B → ℝ), Function.Surjective θ →
  (∀ g h, Relation.ReflTransGen (fun x y => ∃ e, d x e = y) g h) →
  (∀ q r, 0 ≤ P q r) → (∀ q, ∑ r, P q r = 1) →
  (∃ n : ℕ, 0 < n ∧ ∀ q r, 0 < ((Matrix.of P)^n) q r) →
  ((∀ a g q, Tendsto (fun n => avoid d θ P a n g q) atTop (𝓝 0)) ↔
   ∃ L : ℕ, ∀ a g q, path d θ P a L g q) := by sorry
end OMA.S_mo_191230
