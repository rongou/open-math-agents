import Mathlib

/-!
# A possible relator gap for a finite p-group

Source: https://mathoverflow.net/questions/209438
Credit: Alireza Abdollahi (MathOverflow question).

The question is whether a finite p-group requires strictly more
ordinary defining relators on a minimum-size generating set than
the dimension of its second cohomology with trivial F_p coefficients.
The statement gives the existence formulation. Presentations here
use the abstract free group and its ordinary normal closure.
-/

namespace OMA.S_mo_209438

def GeneratedBy {G : Type} [Group G] (d : ℕ) : Prop :=
  ∃ g : Fin d → G, Subgroup.closure (Set.range g) = ⊤

def HasPresentation (G : Type) [Group G] (d r : ℕ) : Prop :=
  ∃ rel : Fin r → FreeGroup (Fin d),
    Nonempty (PresentedGroup (Set.range rel) ≃* G)

noncomputable def cohomologyDimension (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : ℕ :=
  Module.finrank (ZMod p) (groupCohomology (Rep.trivial (ZMod p) G (ZMod p)) 2)

theorem main :
    ∃ (p : ℕ) (prime : Fact p.Prime) (G : Type) (group : Group G) (_ : Finite G),
      letI := prime
      letI := group
      IsPGroup p G ∧ ∃ d : ℕ,
        GeneratedBy (G := G) d ∧
        (∀ e : ℕ, GeneratedBy (G := G) e → d ≤ e) ∧
        (∃ r : ℕ, HasPresentation G d r) ∧
        (∀ r : ℕ, HasPresentation G d r → cohomologyDimension p G < r) := by
  sorry

end OMA.S_mo_209438
