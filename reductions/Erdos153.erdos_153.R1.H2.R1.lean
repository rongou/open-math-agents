import OMAReductions.R_Erdos153_erdos_153_R1
import Mathlib

-- Reduction Erdos153.erdos_153.R1.H2.R1 of step Erdos153.erdos_153.R1.H2
-- Credit: @MBimrose

/-!
# Erdős Problem 153, step R1.H2: split of the pure-`ℕ` gap-energy core into a WIDE-diameter
step and a DENSE (bounded-diameter) step

The target `OMA.R_Erdos153_erdos_153_R1.H2` says: for every `M` and all large `n`, every
`n`-element Sidon set `A : Finset ℕ` satisfies `M * (n*(n+1)/2) ≤ Σ (gaps of A+A)²`.
Write `t = (A+A).card` and `D = max A - min A`. Two facts hold with no hypothesis on `A`:

* telescoping: the gaps of `A + A` sum to `2 * D` (`max (A+A) = 2 max A`, `min (A+A) = 2 min A`);
* Cauchy–Schwarz: `(Σ gaps)² ≤ (t-1) * Σ gaps²`;
* `t - 1 ≤ n*(n+1)/2` for every `n`-element `A` (merged `H1` bridge, `card_add_le`).

Attribution: the previously published wide-diameter telescoping/Cauchy–Schwarz argument is due to Sayan Dutta, https://www.erdosproblems.com/forum/thread/153#post-4306 (15 February 2026).

So `4 D² ≤ (n*(n+1)/2) * Σ gaps²`, and the target splits by the size of the diameter:

* `H2` (WIDE): `K * n * (n+1) ≤ 4 * D` with `K ^ 2 ≥ M` — then `8 D² / (n(n+1)) ≥ M n(n+1)/2`
  gives the bound directly from the displayed inequality (no Sidon structure needed).
* `H1` (DENSE): `4 * D < (M.sqrt + 1) * n * (n+1)` — the bounded-diameter regime
  (`D ≍ n²`), where Cauchy–Schwarz gives only the constant `16 (D/n²)²`. This is the open core.

Hence `R1.H2` follows from `H1 ∧ H2` (and `H2` alone carries no Sidon hypothesis: it is a pure
quantitative statement about the sorted sumset of any finite set).
-/

namespace OMA.R_Erdos153_erdos_153_R1_H2_R1

open scoped Pointwise

/-- DENSE case (the open core): the gap-energy bound for Sidon sets whose diameter is bounded by
`(M.sqrt + 1) * n * (n+1) / 4`. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ) (hA : A.Nonempty),
    A.card = n → IsSidon (A : Set ℕ) →
    4 * (A.max' hA - A.min' hA) < (Nat.sqrt M + 1) * n * (n + 1) →
    M * (n * (n + 1) / 2) ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2

/-- WIDE case: if the diameter already exceeds `K n (n+1) / 4` with `K ^ 2 ≥ M`, the gap-energy
bound is a consequence of Cauchy–Schwarz and telescoping (see the module docstring). -/
def H2 : Prop :=
  ∀ M K n : ℕ, ∀ (A : Finset ℕ) (hA : A.Nonempty),
    A.card = n → IsSidon (A : Set ℕ) → M ≤ K ^ 2 →
    K * n * (n + 1) ≤ 4 * (A.max' hA - A.min' hA) →
    M * (n * (n + 1) / 2) ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos153_erdos_153_R1.H2 := by
  intro h1 h2 M
  obtain ⟨N, hN⟩ := h1 M
  refine ⟨max N 1, ?_⟩
  intro n hn A hcard hS
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have key := hN n (le_trans (le_max_left _ _) hn) A hne hcard hS
  by_cases hcase : 4 * (A.max' hne - A.min' hne) < (Nat.sqrt M + 1) * n * (n + 1)
  · exact key hcase
  · push_neg at hcase
    exact h2 M (Nat.sqrt M + 1) n A hne hcard hS
      (by rw [pow_two]; exact (Nat.lt_succ_sqrt M).le) hcase

end OMA.R_Erdos153_erdos_153_R1_H2_R1
