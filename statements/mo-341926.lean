import Mathlib

/-!
# Is there a known proof that R(5,5) ≤ 47?

Source: https://mathoverflow.net/questions/341926
Credit: @HaZeLnU7

The question (September 2019) asks whether the upper bound `R(5,5) ≤ 47` for the diagonal
Ramsey number `R(5,5)` had been proved; the asker believed to have a proof, while the
Dynamic Survey of Ramsey Numbers did not yet list that bound.

`R(5,5) ≤ 47` means: every graph on 47 vertices contains a clique of size 5 or an independent set
of size 5 (equivalently, every red/blue colouring of the edges of `K₄₇` has a monochromatic `K₅`).
`main` states exactly this.

Formalization notes:
* A graph on 47 vertices is a `SimpleGraph (Fin 47)`; any graph on a 47-element vertex set is
  isomorphic to one of these.
* "Clique of size 5" is `G.IsNClique 5 s` for a 5-element `Finset` `s`; an independent set of size 5
  in `G` is a 5-clique of the complement `Gᶜ`.
* Literature: V. Angeltveit and B. D. McKay proved `R(5,5) ≤ 46` (arXiv:2409.15709, 2024),
  which implies the statement; the bound known in 2019 was `R(5,5) ≤ 48`.
-/

namespace OMA.S_mo_341926

/-- `R(5,5) ≤ 47`: every graph on 47 vertices has a 5-clique or an independent set of size 5. -/
theorem main : ∀ G : SimpleGraph (Fin 47),
    (∃ s : Finset (Fin 47), G.IsNClique 5 s) ∨ (∃ s : Finset (Fin 47), Gᶜ.IsNClique 5 s) := by
  sorry

end OMA.S_mo_341926
