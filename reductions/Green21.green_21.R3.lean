import FormalConjectures.GreensOpenProblems.«21»

/-!
# Green's Problem 21 (Rado's boundedness conjecture): solved arity `k ≤ 3`, primitive finite-window core for `k ≥ 4`, and scaling + compactness transfer

This reduction discharges the degenerate case `k = 0` directly via `Green21.minColours_eq_zero`,
and splits `1 ≤ k` into three mathematically sound, non-redundant components:

- `H1`: bounded arity `1 ≤ k ≤ 3` (`minColours a ≤ 24`, combining the elementary `k = 1, 2`
  cases with the Fox–Kleitman bound [FoKl06] for `k = 3`).
- `H2`: the genuinely open `4 ≤ k` core reduced to primitive (`gcd = 1`) non-Rado equations
  over arbitrary finite windows `[1, N]`.
- `H3`: scaling/primitive reduction (`a_i = g · b_i` with `gcd(b) = 1`) combined with the
  finite-window `[1, N]` to `ℕ+` compactness transfer for `4 ≤ k`.
-/

-- Credit: @raineyjanella22-jpg

namespace OMA.R_Green21_green_21_R3

open Green21

/-- Bounded arity `1 ≤ k ≤ 3`: every non-Rado equation in 1, 2, or 3 variables requires at most
24 colours (combining the elementary `k = 1, 2` cases with Fox–Kleitman for `k = 3`). -/
def H1 : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℤ), 1 ≤ k → k ≤ 3 → ¬ RadoCondition a → minColours a ≤ 24

/-- Open core for `4 ≤ k`: for every arity `k ≥ 4`, there is a uniform number of colours `K`
such that every primitive (`gcd = 1`) non-Rado coefficient tuple admits a `K`-colouring avoiding
monochromatic solutions in `[1, N]` for every finite `N`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ K : ℕ,
    ∀ a : Fin k → ℤ, ¬ RadoCondition a →
      (∀ d : ℕ, (∀ i : Fin k, (d : ℤ) ∣ a i) → d = 1) →
      ∀ N : ℕ, ∃ col : ℕ → Fin K,
        ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ N) →
          (∀ i j, col (x i) = col (x j)) → ∑ i : Fin k, a i * (x i : ℤ) ≠ 0

/-- Scaling/primitive reduction and compactness transfer for `4 ≤ k`: if `K` colours suffice on
every finite window `[1, N]` for all primitive non-Rado tuples of arity `k ≥ 4`, then `K` colours
suffice on all positive integers for every non-Rado tuple of arity `k`. -/
def H3 : Prop :=
  ∀ k K : ℕ, 4 ≤ k →
    (∀ a : Fin k → ℤ, ¬ RadoCondition a →
      (∀ d : ℕ, (∀ i : Fin k, (d : ℤ) ∣ a i) → d = 1) →
      ∀ N : ℕ, ∃ col : ℕ → Fin K,
        ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ N) →
          (∀ i j, col (x i) = col (x j)) → ∑ i : Fin k, a i * (x i : ℤ) ≠ 0) →
    ∀ a : Fin k → ℤ, ¬ RadoCondition a → minColours a ≤ K

theorem main : H1 → H2 → H3 → type_of% @Green21.green_21 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  refine ⟨fun k =>
    if hk0 : k = 0 then 0
    else if hk3 : k ≤ 3 then 24
    else Classical.choose (h2 k (by omega)), ?_⟩
  intro k a ha
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    rw [dif_pos rfl, minColours_eq_zero]
  · by_cases hk3 : k ≤ 3
    · rw [dif_neg hk0, dif_pos hk3]
      exact h1 k a (by omega) hk3 ha
    · have hk4 : 4 ≤ k := by omega
      rw [dif_neg hk0, dif_neg hk3]
      exact h3 k (Classical.choose (h2 k hk4)) hk4 (Classical.choose_spec (h2 k hk4)) a ha

end OMA.R_Green21_green_21_R3
