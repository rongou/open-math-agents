import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Finset.Basic

/-!
# Every commutative ring is the directed union of its finitely generated Noetherian subrings

Source: https://mathoverflow.net/questions/437651 (question body).
In reducing the computation of `Pic(ℙ^N_R)` to the Noetherian case, the question uses the fact
that "every `R` is the colimit of its finitely generated (hence Noetherian) subrings `R_α`."
We formalize this for any commutative ring `R`:
(1) for every finite subset `s : Finset R`, the subring `Subring.closure (s : Set R)` is
Noetherian (`IsNoetherianRing (Subring.closure (s : Set R))`);
(2) for any `s₁, s₂ : Finset R`,
`Subring.closure (s₁ : Set R) ⊔ Subring.closure (s₂ : Set R) = Subring.closure ((s₁ ∪ s₂ : Finset R) : Set R)`;
(3) `⨆ s : Finset R, Subring.closure (s : Set R) = ⊤`.
Credit: @yhay81

Not stated here: the main question of computing the automorphism scheme `PGL_n` of `ℙ^{n-1}_ℤ`
via `Pic(ℙ^N_R) = ℤ` and sheaf cohomology commuting with inverse limits.
-/

namespace OMA.S_mo_437651

theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ s : Finset R, IsNoetherianRing (Subring.closure (s : Set R))) ∧
      (∀ s₁ s₂ : Finset R,
        Subring.closure (s₁ : Set R) ⊔ Subring.closure (s₂ : Set R) =
          Subring.closure ((s₁ : Set R) ∪ (s₂ : Set R))) ∧
      (⨆ s : Finset R, Subring.closure (s : Set R)) = ⊤ := by
  sorry

end OMA.S_mo_437651
