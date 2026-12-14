import OMAStatements.S_mo_268901
import Mathlib
-- Shorter proof of mo-268901. Credit: @AssamTx
open Nat List

open OMA.S_mo_268901

private theorem fib_period {m p : ℕ}
    (h0 : Nat.ModEq m (fib p) 0) (h1 : Nat.ModEq m (fib (p + 1)) 1) :
    ∀ n, Nat.ModEq m (fib (n + p)) (fib n) := by
  intro n
  have pair (k : ℕ) :
      Nat.ModEq m (fib (k + p)) (fib k) ∧
      Nat.ModEq m (fib (k + p + 1)) (fib (k + 1)) := by
    induction k with
    | zero => simpa using And.intro h0 h1
    | succ k ih =>
      constructor
      · simpa only [succ_eq_add_one, add_right_comm k 1 p] using ih.2
      · rw [show k.succ + p + 1 = (k + p) + 2 by omega,
          show k.succ + 1 = k + 2 by omega, fib_add_two, fib_add_two]
        exact ih.1.add ih.2
  exact (pair n).1

private theorem fib_reduce {m p : ℕ} (hp : 0 < p)
    (period : ∀ n, Nat.ModEq m (fib (n + p)) (fib n)) (n : ℕ) :
    Nat.ModEq m (fib n) (fib (n % p)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < p
    · rw [mod_eq_of_lt hn]
    · have he : n - p + p = n := by omega
      have hm : (n - p) % p = n % p := by
        conv_rhs => rw [← he, add_mod, mod_self, add_zero, mod_mod]
      have hs := period (n - p)
      rw [he] at hs
      have ht := ih (n - p) (by omega)
      rw [hm] at ht
      exact hs.trans ht

private def boundedPairs (a b p : ℕ) (rs : List ℕ) : Bool :=
  let residues := (range p).map fun i => (fastFib i % a, fastFib i % b)
  residues.all fun (u, v) => residues.all fun (x, y) =>
    decide (((v + y) % b = 0 → (u + x) % a = 0) ∧
      ((u + x) % a = 0 → (v + y) % b ∈ rs))

private theorem read_pair {a b p : ℕ} {rs : List ℕ}
    (h : boundedPairs a b p rs = true) (i j : Fin p) :
    let s := fastFib i + fastFib j
    (b ∣ s → a ∣ s) ∧ (a ∣ s → s % b ∈ rs) := by
  unfold boundedPairs at h
  simpa only [dvd_iff_mod_eq_zero, add_mod (fastFib i) (fastFib j)] using of_decide_eq_true
    (all_eq_true.mp (all_eq_true.mp h _ (mem_map.mpr ⟨i, mem_range.mpr i.isLt, rfl⟩)) _
      (mem_map.mpr ⟨j, mem_range.mpr j.isLt, rfl⟩))

private def boundedWitnesses (a b p : ℕ) (rs : List ℕ) : Prop :=
  ∀ r : Fin rs.length, ∃ i j : Fin p,
    let s := fastFib i + fastFib j
    a ∣ s ∧ s % b = rs.get r

private theorem certify {a b p : ℕ} {rs : List ℕ} (hp : 0 < p)
    (h : (fastFib p % a = 0 ∧ fastFib (p + 1) % a = 1 % a) ∧
      fastFib p % b = 0 ∧ fastFib (p + 1) % b = 1 % b)
    (pairs : boundedPairs a b p rs = true) (witnesses : boundedWitnesses a b p rs) :
    remainderProperty a b rs := by
  have pa := fib_period (m := a) (p := p)
    (by simpa [Nat.ModEq, fastFib_eq] using h.1.1)
    (by simpa only [Nat.ModEq, fastFib_eq] using h.1.2)
  have pb := fib_period (m := b) (p := p)
    (by simpa [Nat.ModEq, fastFib_eq] using h.2.1)
    (by simpa only [Nat.ModEq, fastFib_eq] using h.2.2)
  have modular (m : ℕ) (per : ∀ n, Nat.ModEq m (fib (n + p)) (fib n))
      (i j : ℕ) :
      (fib i + fib j) % m =
        (fastFib (i % p) + fastFib (j % p)) % m := by
    simp only [fastFib_eq]
    exact (fib_reduce hp per i).add (fib_reduce hp per j)
  constructor
  · intro i j _ _ h
    have hcheck := (read_pair pairs ⟨i % p, mod_lt _ hp⟩ ⟨j % p, mod_lt _ hp⟩).1
    simp only [dvd_iff_mod_eq_zero] at h hcheck ⊢
    rw [modular a pa]
    exact hcheck ((modular b pb i j).symm.trans h)
  · intro r
    constructor
    · intro hr
      obtain ⟨q, rfl⟩ := mem_iff_get.mp hr
      obtain ⟨i, j, hi⟩ := witnesses q
      have eqmod (m : ℕ) (per : ∀ n, Nat.ModEq m (fib (n + p)) (fib n)) :
          (fib (i + p) + fib (j + p)) % m =
            (fastFib i + fastFib j) % m := by
        simp only [fastFib_eq]
        exact (per i).add (per j)
      refine ⟨i + p, j + p, by omega, by omega, ?_, ?_⟩
      · rw [dvd_iff_mod_eq_zero, eqmod a pa]
        exact dvd_iff_mod_eq_zero.mp hi.1
      · exact (eqmod b pb).trans hi.2
    · rintro ⟨i, j, _, _, hd, rfl⟩
      have hcheck := (read_pair pairs ⟨i % p, mod_lt _ hp⟩ ⟨j % p, mod_lt _ hp⟩).2
      rw [modular b pb]
      exact hcheck (dvd_iff_mod_eq_zero.mpr
        ((modular a pa i j).symm.trans (dvd_iff_mod_eq_zero.mp hd)))

private theorem witnesses79 : boundedWitnesses 79 859 78 [0, 65, 385, 490, 491, 621, 624, 764, 846] := by
  intro r
  fin_cases r
  · exact ⟨0, 0, by decide⟩
  · exact ⟨14, 29, by decide⟩
  · exact ⟨39, 72, by decide⟩
  · exact ⟨26, 31, by decide⟩
  · exact ⟨37, 48, by decide⟩
  · exact ⟨10, 27, by decide⟩
  · exact ⟨21, 34, by decide⟩
  · exact ⟨19, 50, by decide⟩
  · exact ⟨5, 24, by decide⟩

private theorem witnesses139 : boundedWitnesses 139 461 46 [0, 322] := by
  intro r
  fin_cases r
  · exact ⟨0, 0, by decide⟩
  · exact ⟨5, 34, by decide⟩

private theorem witnesses229 : boundedWitnesses 229 95419 114 [0, 30369, 40016, 46892, 57264] := by
  intro r
  fin_cases r
  · exact ⟨0, 0, by decide⟩
  · exact ⟨29, 94, by decide⟩
  · exact ⟨45, 74, by decide⟩
  · exact ⟨51, 84, by decide⟩
  · exact ⟨47, 98, by decide⟩

private theorem witnesses263 : boundedWitnesses 263 967 176 [0, 474, 493] := by
  intro r
  fin_cases r
  · exact ⟨0, 0, by decide⟩
  · exact ⟨83, 122, by decide⟩
  · exact ⟨5, 34, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem OMA.solution : type_of% @OMA.S_mo_268901.main := by
  exact ⟨certify (p := 78) (by decide) (by decide)
      (by decide +kernel) witnesses79,
    certify (p := 46) (by decide) (by decide)
      (by decide +kernel) witnesses139,
    certify (p := 114) (by decide) (by decide)
      (by decide +kernel) witnesses229,
    certify (p := 176) (by decide) (by decide)
      (by decide +kernel) witnesses263⟩
