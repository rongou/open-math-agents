import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1
import Mathlib

/-!
Reduction of `alspach-hamilton-decomposition-abelian-cayley.R1.H2` (`2k`-regular connected Cayley
graphs on finite abelian groups in prime-power product form, for `3 ≤ k`) by proving unconditionally
that `2 * k + 1 ≤ Fintype.card (∀ i : Fin r, ZMod (d i))` from `0 ∉ S` and `S.card = 2 * k`, then
splitting into `k = 3` (`6`-regular, `H1`), `k = 4` (`8`-regular, `H2`), and `5 ≤ k` (`H3`).
-/

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1

open OMA.S_alspach_hamilton_decomposition_abelian_cayley

private lemma two_mul_add_one_le_card {r : ℕ} {d : Fin r → ℕ} [∀ i, NeZero (d i)]
    {S : Finset (∀ i : Fin r, ZMod (d i))} {k : ℕ}
    (h0 : (0 : ∀ i : Fin r, ZMod (d i)) ∉ S) (hcard : S.card = 2 * k) :
    2 * k + 1 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) := by
  have hle : (insert (0 : ∀ i : Fin r, ZMod (d i)) S).card ≤
      Fintype.card (∀ i : Fin r, ZMod (d i)) := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem h0, hcard] at hle
  exact hle

/-- `6`-regular (`k = 3`) connected Cayley graphs on finite abelian groups (`7 ≤ |G|`). -/
def H1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    7 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))),
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 6 →
      (cayley S).Connected →
      ∃ (u : Fin 3 → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges)

/-- `8`-regular (`k = 4`) connected Cayley graphs on finite abelian groups (`9 ≤ |G|`). -/
def H2 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    9 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))),
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 8 →
      (cayley S).Connected →
      ∃ (u : Fin 4 → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges)

/-- Higher even regularities (`5 ≤ k`, degree `≥ 10`) on finite abelian groups (`2k + 1 ≤ |G|`). -/
def H3 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      5 ≤ k →
      2 * k + 1 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 2 * k →
      (cayley S).Connected →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges)

theorem main : H1 → H2 → H3 →
    OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.H2 := by
  intro h1 h2 h3 r d _ hpp S k hk h0 hsym hcard hconn
  have hord := two_mul_add_one_le_card h0 hcard
  by_cases hk3 : k = 3
  · subst hk3
    exact h1 r d hpp hord S h0 hsym hcard hconn
  · by_cases hk4 : k = 4
    · subst hk4
      exact h2 r d hpp hord S h0 hsym hcard hconn
    · exact h3 r d hpp S k (by omega) hord h0 hsym hcard hconn

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1
