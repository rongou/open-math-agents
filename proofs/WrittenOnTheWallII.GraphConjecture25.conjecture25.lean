import FormalConjectures.WrittenOnTheWallII.GraphConjecture25
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
Counterexample K2 box K7 (vertices ULift (Fin 2) x Fin 7), as in the incumbent proof, which also
supplied the connectivity argument (connected_top.boxProd), the use of csSup_le' on the defining set
and the injection of a bipartite vertex set into (row, colour) pairs, giving b G at most 4.
New here: distEven G is computed to be the constant 7 (edist_boxProd and edist_top, then decide),
so the minimum is evaluated by norm_num via image_const, and the final inequality is closed by
contraposing and comparing the supremum bound 4 with 6.
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture25.conjecture25 := by
  intro h
  let G : SimpleGraph (ULift (Fin 2) × Fin 7) := ⊤ □ ⊤
  have := h G (connected_top.boxProd connected_top)
  have hd : distEven G = fun _ => 7 := by
    funext x
    simp [distEven, SimpleGraph.dist, G, edist_boxProd, edist_top]
    decide +revert
  norm_num [hd, b, image_const] at this
  contrapose! this
  refine (csSup_le' ?_).trans_lt (by norm_num : 4 < 6)
  rintro _ ⟨s, ⟨c⟩, rfl⟩
  have := Fintype.card_le_of_injective (fun x : s => (x.1.1, c x)) fun x y he => by
    simp at he
    exact Subtype.ext <| Prod.ext he.1 <| by_contra fun h₃ => c.valid (by simp [G, he.1, h₃]) he.2
  simpa using this
