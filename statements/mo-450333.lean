import Mathlib
/-! # Homotopy type / Homology of the free loop space of aspherical manifolds
https://mathoverflow.net/questions/450333

Centralizer computation for the Klein bottle, using the normal form (a,b)
acting on the plane by (x,y) ↦ (a + (-1)^b x, y+b). By the component-cover
correspondence in the question this specifies each component's covering model:
the Klein bottle, its translation torus, or the cyclic glide-reflection cover.
-/
namespace OMA.S_mo_450333
abbrev Deck := ℤ × ℤ
def mul (g h : Deck) : Deck :=
  (g.1 + (if g.2 % 2 = 0 then h.1 else -h.1), g.2 + h.2)
def centralizer (g : Deck) : Set Deck := {h | mul g h = mul h g}
theorem main : ∀ a b : ℤ, centralizer (a,b) =
    if b % 2 = 0 then
      if a = 0 then Set.univ else {h | h.2 % 2 = 0}
    else Set.range (fun n : ℤ => ((if n % 2 = 0 then 0 else a), n)) := by sorry
end OMA.S_mo_450333
