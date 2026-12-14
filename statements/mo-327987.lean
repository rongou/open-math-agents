import Mathlib

/-!
# Group with Character Degrees {1,pq,pr,qr}, where p,q and r are distinct primes

Source: https://mathoverflow.net/questions/327987
Credit: @ssepic

Question, as the source states it: for a (finite, solvable) group `G` whose set of
irreducible complex character degrees is `cd(G) = {1, pq, pr, qr}` with `p, q, r` distinct
primes, "I would in particular like to know whether these (solvable) groups have derived
length at most 3".

Conventions:
* `cd(G)` is the set of degrees of the irreducible complex characters of `G`, i.e. the
  dimensions of the irreducible complex representations of `G`. Every irreducible complex
  representation of a finite group is finite-dimensional, so `cd G` below collects
  `finrank ℂ V` over all irreducible representations `ρ : Representation ℂ G V` on
  finite-dimensional complex vector spaces `V` (in `Type`, which loses nothing: such a `V`
  is isomorphic to `Fin n → ℂ`).
* "Derived length at most 3" means that the third derived subgroup is trivial:
  `derivedSeries G 3 = ⊥` (Mathlib's `derivedSeries G 0 = ⊤`, `derivedSeries G 1 = ⁅⊤, ⊤⁆`).

`main` states the positive answer.
-/

namespace OMA.S_mo_327987

open Module

/-- The set `cd(G)` of irreducible complex character degrees of `G`. -/
def cd (G : Type) [Group G] : Set ℕ :=
  {d | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ finrank ℂ V = d}

theorem main :
    ∀ (G : Type) [Group G] [Finite G], IsSolvable G →
      ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
        cd G = {1, p * q, p * r, q * r} →
        derivedSeries G 3 = ⊥ := by
  sorry

end OMA.S_mo_327987
