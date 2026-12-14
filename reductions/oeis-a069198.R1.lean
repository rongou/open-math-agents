import OMAStatements.S_oeis_a069198

/-!
A069198 tends to infinity if its values are unbounded. The lower bound on
one update makes every bounded output come from a finite set of adjacent
pairs. Any repeated pair makes the deterministic orbit eventually periodic.

Source: https://oeis.org/A069198
Credit: @vick33
-/

namespace OMA.R_oeis_a069198_R1

open OMA.S_oeis_a069198

private theorem state_succ (n : ℕ) :
    (a (n + 1 + 1), a (n + 1 + 2)) = (a (n + 2), step (a (n + 2) + a (n + 1))) := rfl

private theorem state_add_of_eq {i j : ℕ} (h : (a (i + 1), a (i + 2)) = (a (j + 1), a (j + 2)))
    (k : ℕ) : (a (i + k + 1), a (i + k + 2)) = (a (j + k + 1), a (j + k + 2)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change (a (i + k + 1 + 1), a (i + k + 1 + 2)) =
      (a (j + k + 1 + 1), a (j + k + 1 + 2))
    rw [state_succ (i + k), state_succ (j + k)]
    exact congrArg (fun p : ℕ × ℕ => (p.2, step (p.2 + p.1))) ih

private theorem bounded_of_collision {i j : ℕ} (hij : i < j)
    (h : (a (i + 1), a (i + 2)) = (a (j + 1), a (j + 2))) : ∃ B : ℕ, ∀ n : ℕ, a n ≤ B := by
  let B := (Finset.range (j + 2)).sup a
  refine ⟨B, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < j + 2
    · exact Finset.le_sup (f := a) (Finset.mem_range.mpr hn)
    · let k := n - (j + 2)
      have hk : j + k + 2 = n := by omega
      have hv : a (i + k + 2) = a n := by
        simpa only [hk] using congrArg Prod.snd (state_add_of_eq h k)
      rw [← hv]
      exact ih _ (by omega)

private theorem state_injective (hu : ∀ B : ℕ, ∃ n : ℕ, B < a n) : Function.Injective (fun n : ℕ => (a (n + 1), a (n + 2))) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨B, hB⟩ := bounded_of_collision hij h
    obtain ⟨n, hn⟩ := hu B
    exact (not_lt_of_ge (hB n) hn).elim
  · exact hij
  · obtain ⟨B, hB⟩ := bounded_of_collision hij h.symm
    obtain ⟨n, hn⟩ := hu B
    exact (not_lt_of_ge (hB n) hn).elim

/-- The orbit is unbounded, with no restriction on the location of large values. -/
def H1 : Prop := ∀ B : ℕ, ∃ n : ℕ, B < a n

/-- One step reduces the sum of its inputs by a factor of at most three. -/
def H2 : Prop := ∀ n : ℕ, a (n + 1) + a (n + 2) ≤ 3 * a (n + 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069198.main := by
  intro hu hs
  rw [Filter.tendsto_atTop]
  intro B
  let state := fun n : ℕ => (a (n + 1), a (n + 2))
  let box := Set.Icc (0 : ℕ) (3 * B) ×ˢ Set.Icc (0 : ℕ) (3 * B)
  have hbox : box.Finite := (Set.finite_Icc 0 (3 * B)).prod (Set.finite_Icc 0 (3 * B))
  have hf : (state ⁻¹' box).Finite :=
    hbox.preimage (state_injective hu).injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  filter_upwards [Filter.eventually_ge_atTop (N + 4)] with n hn
  by_contra! hsmall
  let k := n - 3
  have hk : k + 3 = n := by omega
  have hsum : a (k + 1) + a (k + 2) ≤ 3 * a n := by
    simpa only [hk] using hs k
  have hmem : k ∈ state ⁻¹' box :=
    ⟨⟨Nat.zero_le _, by change a (k + 1) ≤ 3 * B; omega⟩,
      ⟨Nat.zero_le _, by change a (k + 2) ≤ 3 * B; omega⟩⟩
  -- With the bound N, the possible small-output indices are at most N + 3.
  have hkn := hN hmem
  omega

end OMA.R_oeis_a069198_R1

