import OMAReductions.R_oeis_a267970_R1

/-!
# A267970 H1: the nine small seeds reduce to three orbits

The `5x+1` map `T` is deterministic, so an orbit repeats exactly when it is eventually periodic.
The exact Sage orbit table of the previous reduction applies to the nine seeds at most `25`:
the `7`-orbit covers `7, 9, 11, 14, 18, 22, 23`, the seed `21` is alone, and `25` reaches `31`
in thirteen steps.  Every collapse is a finite identity with a prefix of at most thirteen
values.

The two transfer lemmas are the same as in the `H2` reduction.  A prefix that reaches a
representative needs only its own values distinct, because a later collision with the tail would
make the representative's orbit eventually periodic.  A point on a representative's orbit
inherits injectivity as a suffix.

The three hypotheses are the open orbit claims for `7`, `21` and `31`.  None is proved here;
the reduction removes the six redundant seeds and all infinite reasoning about them.
-/

open OMA.S_oeis_a267970

namespace OMA.R_oeis_a267970_R1_H1_R1

/-- A seed that reaches `m` after `a` steps has an injective orbit when the prefix is distinct
and the orbit of `m` is injective. -/
theorem injective_of_reaches {n m a : ℕ} (h : T^[a] n = m)
    (hpre : ∀ i j, i < a → j < a → T^[i] n = T^[j] n → i = j)
    (hm : Function.Injective (fun k : ℕ => T^[k] m)) :
    Function.Injective (fun k : ℕ => T^[k] n) := by
  have key : ∀ i j, i ≤ j → T^[i] n = T^[j] n → i = j := by
    intro i j hle hij
    by_cases hi : i < a
    · by_cases hj : j < a
      · exact hpre i j hi hj hij
      · exfalso
        have hja : a ≤ j := by omega
        have htail : T^[j] n = T^[j - a] m := by
          calc T^[j] n = T^[(j - a) + a] n := by rw [Nat.sub_add_cancel hja]
            _ = T^[j - a] (T^[a] n) := by rw [Function.iterate_add_apply]
            _ = T^[j - a] m := by rw [h]
        have hp : T^[i] n = T^[j - a] m := by rw [hij, htail]
        have hper : T^[j - i] (T^[i] n) = T^[i] n := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hij]
        have hrep : T^[(j - a) + (j - i)] m = T^[j - a] m := by
          rw [Nat.add_comm, Function.iterate_add_apply, ← hp]
          exact hper
        have hidx : j - a ≠ (j - a) + (j - i) := by omega
        exact hidx (hm hrep.symm)
    · have hia : a ≤ i := by omega
      have hiaj : a ≤ j := by omega
      have hi_t : T^[i] n = T^[i - a] m := by
        calc T^[i] n = T^[(i - a) + a] n := by rw [Nat.sub_add_cancel hia]
          _ = T^[i - a] (T^[a] n) := by rw [Function.iterate_add_apply]
          _ = T^[i - a] m := by rw [h]
      have hj_t : T^[j] n = T^[j - a] m := by
        calc T^[j] n = T^[(j - a) + a] n := by rw [Nat.sub_add_cancel hiaj]
          _ = T^[j - a] (T^[a] n) := by rw [Function.iterate_add_apply]
          _ = T^[j - a] m := by rw [h]
      have hm_eq : T^[i - a] m = T^[j - a] m := by rw [← hi_t, ← hj_t]; exact hij
      have := hm hm_eq
      omega
  intro i j hij
  change T^[i] n = T^[j] n at hij
  rcases le_total i j with hle | hle
  · exact key i j hle hij
  · exact (key j i hle hij.symm).symm

/-- A point on an orbit inherits injectivity from the orbit. -/
theorem injective_of_iterate_eq {m n a : ℕ} (h : T^[a] m = n)
    (hm : Function.Injective (fun k : ℕ => T^[k] m)) :
    Function.Injective (fun k : ℕ => T^[k] n) := by
  intro i j hij
  change T^[i] n = T^[j] n at hij
  have h1 : T^[i] n = T^[i + a] m := by
    rw [← h, ← Function.iterate_add_apply]
  have h2 : T^[j] n = T^[j + a] m := by
    rw [← h, ← Function.iterate_add_apply]
  have heq : T^[i + a] m = T^[j + a] m := by rw [← h1, ← h2]; exact hij
  have := hm heq
  omega

/-- The orbit of `7` is injective. -/
def H1 : Prop := Function.Injective (fun k : ℕ => T^[k] 7)

/-- The orbit of `21` is injective. -/
def H2 : Prop := Function.Injective (fun k : ℕ => T^[k] 21)

/-- The orbit of `31` is injective. -/
def H3 : Prop := Function.Injective (fun k : ℕ => T^[k] 31)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a267970_R1.H1 := by
  intro h1 h2 h3 n hn
  rw [Finset.mem_filter] at hn
  obtain ⟨hn23, hn25⟩ := hn
  simp at hn23
  rcases hn23 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact injective_of_iterate_eq (a := 3) (by decide) h1
  · exact injective_of_reaches (a := 4) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h1
  · exact injective_of_reaches (a := 1) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h1
  · exact injective_of_iterate_eq (a := 2) (by decide) h1
  · exact h2
  · exact injective_of_reaches (a := 5) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h1
  · exact injective_of_iterate_eq (a := 5) (by decide) h1
  · exact injective_of_reaches (a := 13) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h3
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

end OMA.R_oeis_a267970_R1_H1_R1
