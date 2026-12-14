import OMAReductions.R_oeis_a094339_R1
import Mathlib

/-!
Step oeis-a094339.R1.H2: hypothesis H2 of reduction oeis-a094339.R1 (the step structure of the
definition of A094339).

For `n ≥ 1` the prefix of length `n + 1` is the prefix of length `n` followed by `a (n + 1)`, and
`a (n + 1)` is a positive number not used before that divides the running sum and is the least
such number.

Proof. Write `S(l) = {m | 1 ≤ m ∧ m ∉ l ∧ m ∣ sum l}`, so `prefixList (k + 2)` is
`prefixList (k + 1) ++ [sInf S(prefixList (k + 1))]`. By induction every prefix `prefixList (k + 1)`
is `2 :: rest` with all entries positive, and then `S` is nonempty: it contains `1` when the prefix
is `[2]`, and otherwise the sum itself, which exceeds every entry of a list of at least two positive
numbers. So `sInf S ∈ S`, which gives the four properties, and `Nat.sInf_le` gives minimality.
-/

namespace OMA.A094339R1H2Proof

open OMA.S_oeis_a094339

/-- The admissible next terms after the list `l`. -/
def nextSet (l : List ℕ) : Set ℕ := {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ m ∣ l.sum}

theorem prefixList_two_add (k : ℕ) :
    prefixList (k + 2) = prefixList (k + 1) ++ [sInf (nextSet (prefixList (k + 1)))] := rfl

theorem a_two_add (k : ℕ) : a (k + 2) = sInf (nextSet (prefixList (k + 1))) := by
  rw [a, prefixList_two_add, List.getLastD_concat]

/-- In a list of positive numbers with at least two entries, every entry is below the sum. -/
theorem lt_sum_of_mem (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x) (hlen : 2 ≤ l.length)
    {x : ℕ} (hx : x ∈ l) : x < l.sum := by
  have hsum := List.sum_erase hx
  have hlen' : (l.erase x).length = l.length - 1 := List.length_erase_of_mem hx
  have hpos' : ∀ y ∈ l.erase x, 1 ≤ y := fun y hy => hpos y (List.mem_of_mem_erase hy)
  have hle := List.length_le_sum_of_one_le (l.erase x) hpos'
  omega

/-- After a prefix `2 :: rest` of positive numbers there is an admissible next term. -/
theorem nextSet_nonempty (rest : List ℕ) (hpos : ∀ x ∈ rest, 1 ≤ x) :
    (nextSet (2 :: rest)).Nonempty := by
  rcases rest with _ | ⟨y, t⟩
  · exact ⟨1, by simp [nextSet]⟩
  · have hall : ∀ x ∈ 2 :: y :: t, 1 ≤ x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · norm_num
      · exact hpos x hx
    refine ⟨(2 :: y :: t).sum, ?_, ?_, dvd_refl _⟩
    · rw [List.sum_cons]; omega
    · intro hmem
      have := lt_sum_of_mem (2 :: y :: t) hall (by simp) hmem
      omega

/-- Every nonempty prefix is `2 :: rest` with positive entries. -/
theorem invariant (k : ℕ) :
    ∃ rest : List ℕ, prefixList (k + 1) = 2 :: rest ∧ ∀ x ∈ rest, 1 ≤ x := by
  induction k with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ k ih =>
    obtain ⟨rest, hrest, hpos⟩ := ih
    have hne := nextSet_nonempty rest hpos
    rw [← hrest] at hne
    obtain ⟨h1, -, -⟩ := Nat.sInf_mem hne
    refine ⟨rest ++ [sInf (nextSet (prefixList (k + 1)))], ?_, ?_⟩
    · rw [show k + 1 + 1 = k + 2 by ring, prefixList_two_add, hrest]
      simp
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hpos x hx
      · rw [List.mem_singleton.1 hx]
        exact h1

end OMA.A094339R1H2Proof

theorem OMA.solution : OMA.R_oeis_a094339_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rest, hrest, hpos⟩ := OMA.A094339R1H2Proof.invariant k
  have hne := OMA.A094339R1H2Proof.nextSet_nonempty rest hpos
  rw [← hrest] at hne
  obtain ⟨h1, h2, h3⟩ := Nat.sInf_mem hne
  rw [show k + 1 + 1 = k + 2 by ring, OMA.A094339R1H2Proof.a_two_add,
    OMA.A094339R1H2Proof.prefixList_two_add]
  exact ⟨rfl, h2, h1, h3, fun m hm1 hm2 hm3 => Nat.sInf_le ⟨hm1, hm2, hm3⟩⟩
