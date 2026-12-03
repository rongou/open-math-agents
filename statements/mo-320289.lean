import Mathlib
/-! # Different definitions of a structure on principal bundles
https://mathoverflow.net/questions/320289

Counterexample to the proposed correspondence, already detected on pairs with trivial underlying bundle. Take additive H = ℝ and G = ℝ × ℝ, with ψ the first-coordinate inclusion. Both groups are contractible. Models of the universal bundles are the trivial bundles over ℝ with contractible total spaces ℝ × H and ℝ × G. Their base map Bψ is the identity fibration: extension of the former along ψ is the latter. Take B = ℝ and g the identity. Any proposed correspondence must in particular distinguish inequivalent pairs with the fixed trivial H-bundle used below.
-/
namespace OMA.S_mo_320289
abbrev E := ℝ × ℝ
abbrev F := ℝ × (ℝ × ℝ)
def PairMap := {p : C(E,F) // (∀ b x : ℝ, (p (b,x)).1 = b) ∧
  ∀ b x t : ℝ, (p (b,x+t)).2 = (p (b,x)).2 + (t,0)}
def IsoOver (p q : PairMap) : Prop := ∃ f : E ≃ₜ E,
  (∀ b x : ℝ, (f (b,x)).1 = b) ∧
  (∀ b x t : ℝ, (f (b,x+t)).2 = (f (b,x)).2 + t) ∧
  ∀ z, q.val (f z) = p.val z
abbrev Lift := {h : C(ℝ,ℝ) // ∀ b, id (h b) = id b}
def Vert (h k : Lift) : Prop := ∃ K : C(ℝ × unitInterval,ℝ),
  (∀ b, K (b,0) = h.val b) ∧ (∀ b, K (b,1) = k.val b) ∧
  ∀ b t, id (K (b,t)) = id b

theorem main : ¬ ∃ a : PairMap → Lift, ∀ p q, IsoOver p q ↔ Vert (a p) (a q) := by sorry
end OMA.S_mo_320289
