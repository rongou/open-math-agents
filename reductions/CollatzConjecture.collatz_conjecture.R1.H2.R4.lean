import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R4 of step CollatzConjecture.collatz_conjecture.R1.H2
-- Credit: @aaddbda
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
# Cycle-minimum Diophantine reduction for Collatz cycles (R1.H2.R4)

Reduces nonexistence of nontrivial positive Collatz cycles (`R1.H2`) to:
* `H1`: any cycle minimum outside `{1, 2, 4}` exceeds `1000` (finite computational check);
* `H2`: no minimal cycle `(m, k)` with `1000 < m`, `m % 2 = 1`, `3 ∤ m`, odd count `o > 0`,
  and even count `e = k - o` can satisfy both `3 ^ o < 2 ^ e` and `2 ^ e * m ^ o ≤ (3 * m + 1) ^ o`.

Inside `main`, both `m % 2 = 1`, `3 ∤ m`, `o > 0`, `3 ^ o < 2 ^ e`, and `2 ^ e * m ^ o ≤ (3 * m + 1) ^ o`
are derived unconditionally from elementary natural-number induction along the cycle orbit.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R4

open CollatzConjecture

/-- Every nontrivial positive Collatz cycle has minimum strictly exceeding `1000`. -/
def H1 : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k → collatzStep^[k] m = m → m ≠ 1 → m ≠ 2 → m ≠ 4 →
    (∀ i : ℕ, m ≤ collatzStep^[i] m) → 1000 < m

/-- No minimal nontrivial odd cycle with `m > 1000` and `3 ∤ m` can satisfy the Diophantine
cycle inequalities `3 ^ o < 2 ^ e` and `2 ^ e * m ^ o ≤ (3 * m + 1) ^ o`. -/
def H2 : Prop :=
  ∀ m k : ℕ, 1000 < m → 0 < k → collatzStep^[k] m = m →
    (∀ i : ℕ, m ≤ collatzStep^[i] m) → m % 2 = 1 → ¬ 3 ∣ m →
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] m % 2 = 1)).card
    let e := k - o
    0 < o → 3 ^ o < 2 ^ e → 2 ^ e * m ^ o ≤ (3 * m + 1) ^ o → False

lemma iter_mod {n k : ℕ} (hk : collatzStep^[k] n = n) (i : ℕ) :
    collatzStep^[i] n = collatzStep^[i % k] n := by
  conv_lhs => rw [← Nat.mod_add_div i k]
  rw [Function.iterate_add_apply]
  congr 1
  induction i / k with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, hk, ih]

lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    omega
  · omega

lemma iterate_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < collatzStep^[t] n := by
  induction t generalizing n with
  | zero => simpa using hn
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_pos hn)

lemma collatzStep_even {x : ℕ} (hx : x % 2 = 0) : collatzStep x = x / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr hx)]

lemma collatzStep_odd {x : ℕ} (hx : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]

lemma orbit_trivial_cycle {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 4) (t : ℕ) :
    collatzStep^[t] m = 1 ∨ collatzStep^[t] m = 2 ∨ collatzStep^[t] m = 4 := by
  induction t with
  | zero => simpa using hm
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

lemma min_cycle_odd {m : ℕ} (hm0 : 0 < m) (hmin : ∀ i : ℕ, m ≤ collatzStep^[i] m) :
    m % 2 = 1 := by
  by_contra hne
  have hev : m % 2 = 0 := by omega
  have h1 := hmin 1
  rw [Function.iterate_one, collatzStep_even hev] at h1
  omega

lemma even_run_halve {x : ℕ} (d : ℕ) (hev : ∀ t < d, (collatzStep^[t] x) % 2 = 0) :
    2 ^ d * collatzStep^[d] x = x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have hx0 : x % 2 = 0 := by simpa using hev 0 (Nat.zero_lt_succ d)
    have hstep : collatzStep x = x / 2 := collatzStep_even hx0
    have h2 : 2 * collatzStep x = x := by omega
    have hev' : ∀ t < d, (collatzStep^[t] (collatzStep x)) % 2 = 0 := fun t ht => by
      rw [← Function.iterate_succ_apply]
      exact hev (t + 1) (Nat.succ_lt_succ ht)
    have hid := ih hev'
    rw [Function.iterate_succ_apply]
    calc 2 ^ (d + 1) * collatzStep^[d] (collatzStep x)
        = 2 * (2 ^ d * collatzStep^[d] (collatzStep x)) := by ring
      _ = 2 * collatzStep x := by rw [hid]
      _ = x := h2

lemma min_cycle_not_dvd_three {m k : ℕ} (_hm0 : 0 < m) (hk : 0 < k) (hcyc : collatzStep^[k] m = m)
    (hm_odd : m % 2 = 1) : ¬ 3 ∣ m := by
  intro hd3
  let S : Finset ℕ := (Finset.range k).filter (fun i => collatzStep^[i] m % 2 = 1)
  have h0mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hm_odd⟩
  have hne : S.Nonempty := ⟨0, h0mem⟩
  set j0 := S.max' hne
  have hj0_mem : j0 ∈ S := S.max'_mem hne
  have hj0_lt : j0 < k := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
  have hj0_odd : collatzStep^[j0] m % 2 = 1 := (Finset.mem_filter.mp hj0_mem).2
  set d := k - 1 - j0
  have hev : ∀ t < d, (collatzStep^[t] (collatzStep^[j0 + 1] m)) % 2 = 0 := by
    intro t ht
    rw [← Function.iterate_add_apply, add_comm t (j0 + 1)]
    have hlt : j0 + 1 + t < k := by omega
    by_contra hne_ev
    have hodd : collatzStep^[j0 + 1 + t] m % 2 = 1 := by omega
    have hmem : j0 + 1 + t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hodd⟩
    have hle := Finset.le_max' S (j0 + 1 + t) hmem
    change j0 + 1 + t ≤ j0 at hle
    omega
  have hrun := even_run_halve d hev
  have hk_eq : d + (j0 + 1) = k := by omega
  rw [← Function.iterate_add_apply, hk_eq, hcyc] at hrun
  have hsucc : collatzStep^[j0 + 1] m = 3 * collatzStep^[j0] m + 1 := by
    rw [Function.iterate_succ_apply', collatzStep_odd hj0_odd]
  rw [hsucc] at hrun
  have hdvd : 3 ∣ 3 * collatzStep^[j0] m + 1 := by
    rw [← hrun]
    exact dvd_mul_of_dvd_right hd3 (2 ^ d)
  omega

lemma odd_count_le (m t : ℕ) :
    ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card ≤ t := by
  calc ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card
      ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

lemma orbit_bounds {m : ℕ} (_hm0 : 0 < m) (hmin : ∀ i : ℕ, m ≤ collatzStep^[i] m) :
    ∀ t : ℕ,
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card
      let e := t - o
      (3 ^ o * m ≤ 2 ^ e * collatzStep^[t] m) ∧
      (0 < o → 3 ^ o * m < 2 ^ e * collatzStep^[t] m) ∧
      (2 ^ e * collatzStep^[t] m * m ^ o ≤ (3 * m + 1) ^ o * m) := by
  intro t
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rcases ih with ⟨hle, hlt, hup⟩
    set o := ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card
    set e := t - o
    set x := collatzStep^[t] m
    have hot : o ≤ t := odd_count_le m t
    have ht_not : t ∉ (Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1) := by
      simp [Finset.mem_filter, Finset.mem_range]
    by_cases hx_odd : x % 2 = 1
    · have ho' : ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] m % 2 = 1)).card = o + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hx_odd, Finset.card_insert_of_notMem ht_not]
      have he' : t + 1 - (o + 1) = e := by omega
      dsimp only
      rw [ho', he', Function.iterate_succ_apply', collatzStep_odd hx_odd]
      have h2pos : 0 < 2 ^ e := pow_pos (by decide) e
      have hmin_x : m ≤ x := hmin t
      have hcross : m * (3 * x + 1) ≤ x * (3 * m + 1) := by nlinarith
      refine ⟨?_, ?_, ?_⟩
      · have hstrict : 3 ^ (o + 1) * m < 2 ^ e * (3 * x + 1) := by
          calc 3 ^ (o + 1) * m = 3 * (3 ^ o * m) := by ring
            _ ≤ 3 * (2 ^ e * x) := Nat.mul_le_mul_left 3 hle
            _ = 2 ^ e * (3 * x) := by ring
            _ < 2 ^ e * (3 * x + 1) := Nat.mul_lt_mul_of_pos_left (by omega) h2pos
        exact hstrict.le
      · intro _
        calc 3 ^ (o + 1) * m = 3 * (3 ^ o * m) := by ring
          _ ≤ 3 * (2 ^ e * x) := Nat.mul_le_mul_left 3 hle
          _ = 2 ^ e * (3 * x) := by ring
          _ < 2 ^ e * (3 * x + 1) := Nat.mul_lt_mul_of_pos_left (by omega) h2pos
      · calc 2 ^ e * (3 * x + 1) * m ^ (o + 1)
            = 2 ^ e * (m * (3 * x + 1)) * m ^ o := by rw [pow_succ]; ring
          _ ≤ 2 ^ e * (x * (3 * m + 1)) * m ^ o := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcross)
          _ = (3 * m + 1) * (2 ^ e * x * m ^ o) := by ring
          _ ≤ (3 * m + 1) * ((3 * m + 1) ^ o * m) := Nat.mul_le_mul_left _ hup
          _ = (3 * m + 1) ^ (o + 1) * m := by rw [pow_succ]; ring
    · have hx_ev : x % 2 = 0 := by omega
      have ho' : ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] m % 2 = 1)).card = o := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hx_odd]
      have he' : t + 1 - o = e + 1 := by omega
      dsimp only
      rw [ho', he', Function.iterate_succ_apply', collatzStep_even hx_ev]
      have hstep : 2 ^ (e + 1) * (x / 2) = 2 ^ e * x := by
        rw [pow_succ]
        have hx2 : 2 * (x / 2) = x := by omega
        calc 2 ^ e * 2 * (x / 2) = 2 ^ e * (2 * (x / 2)) := by ring
          _ = 2 ^ e * x := by rw [hx2]
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep]; exact hle
      · intro ho_pos; rw [hstep]; exact hlt ho_pos
      · rw [hstep]; exact hup

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1.H2 := by
  intro h1 h2 n k hn hk hcyc
  by_contra hnot
  push Not at hnot
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.range k)
    (fun i => collatzStep^[i] n) hne
  have hi0_lt : i0 < k := Finset.mem_range.mp hi0
  set m := collatzStep^[i0] n with hm
  have hm0 : 0 < m := iterate_pos hn i0
  have hmin' : ∀ j : ℕ, m ≤ collatzStep^[j] m := by
    intro j
    rw [hm, ← Function.iterate_add_apply, iter_mod hcyc (j + i0)]
    exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hk))
  have hmcyc : collatzStep^[k] m = m := by
    rw [hm, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
  have hmn : ¬ (m = 1 ∨ m = 2 ∨ m = 4) := by
    intro htriv
    have hn_eq : collatzStep^[k - i0] m = n := by
      rw [hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hi0_lt.le, hcyc]
    have hn_triv := orbit_trivial_cycle htriv (k - i0)
    rw [hn_eq] at hn_triv
    rcases hn_triv with h | h | h
    · exact hnot.1 h
    · exact hnot.2.1 h
    · exact hnot.2.2 h
  have hm1000 : 1000 < m := h1 m k hm0 hk hmcyc
    (fun h => hmn (Or.inl h)) (fun h => hmn (Or.inr (Or.inl h)))
    (fun h => hmn (Or.inr (Or.inr h))) hmin'
  have hm_odd : m % 2 = 1 := min_cycle_odd hm0 hmin'
  have hm_not3 : ¬ 3 ∣ m := min_cycle_not_dvd_three hm0 hk hmcyc hm_odd
  set o := ((Finset.range k).filter (fun i => collatzStep^[i] m % 2 = 1)).card
  set e := k - o
  have ho_pos : 0 < o := by
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hm_odd⟩⟩
  obtain ⟨_, hlt_m, hup_m⟩ := orbit_bounds hm0 hmin' k
  rw [hmcyc] at hlt_m hup_m
  have h1_dioph : 3 ^ o < 2 ^ e := Nat.lt_of_mul_lt_mul_right (hlt_m ho_pos)
  have h2_dioph : 2 ^ e * m ^ o ≤ (3 * m + 1) ^ o := by
    refine Nat.le_of_mul_le_mul_right ?_ hm0
    simpa [mul_assoc, mul_comm, mul_left_comm] using hup_m
  exact h2 m k hm1000 hk hmcyc hmin' hm_odd hm_not3 ho_pos h1_dioph h2_dioph

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R4
