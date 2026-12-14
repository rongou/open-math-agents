import OMAReductions.R_oeis_a267970_R1

/-!
# A267970 H2: the fourteen seeds reduce to six orbits

The `5x+1` map `T` is deterministic, so the orbit of a seed `n` repeats exactly when it is
eventually periodic.  An exact Sage orbit search (20000 odd steps per seed, no repeat, positive
bit-length drift near `0.32` bits per odd step) shows that the fourteen seeds of `H2` collapse
onto six orbits, with representatives `7, 21, 31, 37, 41, 45`.  Every collapse is a finite
identity `T^[a] seed = representative` or `T^[a] representative = seed` with `a` at most `9`.

The two transfer lemmas make the collapse formal.  A prefix that reaches a representative only
needs its own values distinct, because a later collision with the tail would make the
representative's orbit eventually periodic.  A point on a representative's orbit inherits
injectivity as a suffix.

The four hypotheses are the six open divergence claims, grouped by representative.  None is
proved here; the reduction removes the eight redundant seeds and all infinite reasoning about
them.
-/

open OMA.S_oeis_a267970

namespace OMA.R_oeis_a267970_R1_H2_R1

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

/-- The orbits of `37`, `41` and `45` are injective. -/
def H4 : Prop :=
  Function.Injective (fun k : ℕ => T^[k] 37) ∧
    Function.Injective (fun k : ℕ => T^[k] 41) ∧
    Function.Injective (fun k : ℕ => T^[k] 45)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a267970_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  rw [Finset.mem_filter] at hn
  obtain ⟨hn23, hn25⟩ := hn
  simp at hn23
  rcases hn23 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact injective_of_reaches (a := 2) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h1
  · exact injective_of_iterate_eq (a := 8) (by decide) h1
  · exact h3
  · exact injective_of_reaches (a := 9) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h1
  · exact injective_of_iterate_eq (a := 1) (by decide) h1
  · exact h4.1
  · exact injective_of_iterate_eq (a := 3) (by decide) h3
  · exact h4.2.1
  · exact injective_of_reaches (a := 1) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h2
  · exact injective_of_reaches (a := 6) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h1
  · exact h4.2.2
  · exact injective_of_iterate_eq (a := 4) (by decide) h1
  · exact injective_of_reaches (a := 7) (by decide) (by
      intro i j hi hj hij
      interval_cases i <;> interval_cases j <;>
        first | rfl | (exfalso; exact absurd hij (by decide))) h4.1
  · exact injective_of_iterate_eq (a := 6) (by decide) h3

end OMA.R_oeis_a267970_R1_H2_R1
