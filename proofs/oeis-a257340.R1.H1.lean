import OMAReductions.R_oeis_a257340_R1
import Mathlib

/-!
Step `oeis-a257340.R1.H1`: the greedy coprime spiral exists. Define `a n` by well-founded recursion:
`a 0 = 1`, and `a n` is the least value eligible after the earlier terms. A prime above the sum of all
earlier terms is unused and coprime to each of them (they are positive), so the eligible set is
nonempty and `Nat.find` gives its least element.
-/

namespace OMA.A257340Greedy

open OMA.S_oeis_a257340
open Classical

/-- Eligibility of `v` at index `n`, for a prefix `b` of the sequence. -/
def P (n : ℕ) (b : ∀ j, j < n → ℕ) (v : ℕ) : Prop :=
  0 < v ∧ (∀ j (hj : j < n), b j hj ≠ v) ∧
    ∀ j (hj : j < n), Adjacent (position j) (position n) → Nat.Coprime v (b j hj)

noncomputable def g (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    if h : ∃ v, P n (fun j _ => g j) v then Nat.find h else 1
termination_by n
decreasing_by all_goals omega

theorem g_pos (n : ℕ) : 0 < g n := by
  rw [g]
  split_ifs with h0 h
  · exact Nat.one_pos
  · exact (Nat.find_spec h).1
  · exact Nat.one_pos

theorem g_exists (n : ℕ) : ∃ v, P n (fun j _ => g j) v := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes ((∑ j ∈ Finset.range n, g j) + 1)
  have hlt : ∀ j < n, g j < p := by
    intro j hj
    have : g j ≤ ∑ i ∈ Finset.range n, g i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (g i)) (Finset.mem_range.mpr hj)
    omega
  refine ⟨p, hp.pos, ?_, ?_⟩
  · intro j hj heq
    dsimp only at heq
    have := hlt j hj
    omega
  · intro j hj _
    dsimp only
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (g_pos j) hd
    have := hlt j hj
    omega

theorem g_eq (n : ℕ) (hn : 0 < n) : g n = Nat.find (g_exists n) := by
  rw [g, if_neg (by omega : ¬ n = 0), dif_pos (g_exists n)]

end OMA.A257340Greedy

open Classical OMA.S_oeis_a257340 OMA.A257340Greedy in
theorem OMA.solution : OMA.R_oeis_a257340_R1.H1 := by
  refine ⟨g, ?_, ?_⟩
  · rw [g, if_pos rfl]
  · intro n hn
    rw [g_eq n hn]
    constructor
    · exact Nat.find_spec (g_exists n)
    · intro v hv
      exact Nat.find_min' (g_exists n) hv
