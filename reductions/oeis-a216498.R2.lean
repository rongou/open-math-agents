import OMAStatements.S_oeis_a216498

/-!
# Second decomposition of A216498

`oeis-a216498` describes the primes `p` with no five-term descending arithmetic progression of
primes `p - k * d`, `k = 1, ..., 5`; the entry claims that this set is finite, has 9198 elements,
and has greatest element 2521081. The first reduction separates those three conjuncts; this one
splits along the direction of each bound. The search obligation is that nothing is missed: the
set is finite, has at most 9198 elements, and has no element above 2521081. The witness obligation
is that the count is reached and that 2521081 is in the set.
-/

namespace OMA.R_oeis_a216498_R2

open OMA.S_oeis_a216498

/-- The search obligation: finite, at most 9198 elements, none above 2521081. -/
def H1 : Prop := S.Finite ∧ S.ncard ≤ 9198 ∧ ∀ n : ℕ, n ∈ S → n ≤ 2521081

/-- The witness obligation: at least 9198 elements, and 2521081 is one of them. -/
def H2 : Prop := 9198 ≤ S.ncard ∧ 2521081 ∈ S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216498.main := by
  intro h1 h2
  obtain ⟨hfin, hle, htop⟩ := h1
  obtain ⟨hge, hmem⟩ := h2
  exact ⟨hfin, le_antisymm hle hge, hmem, htop⟩

end OMA.R_oeis_a216498_R2
