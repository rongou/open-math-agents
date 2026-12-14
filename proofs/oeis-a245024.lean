import OMAStatements.S_oeis_a245024
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
Proof sketch. Even n >= 10 with n = 4 mod 6 are always terms, n = 0 mod 6 never; so the
successor of a term t is t + 2 (t = 2 mod 6), t + 4 (t = 4 mod 6, t + 4 a term) or t + 6.
Five consecutive candidates t + 4 + 6 j cover all residues mod 5: the one with 5 | n - 1 is a
term and the one with 5 | n - 3 is not. The modular argument comes from the accepted Lean proofs by @Solfanbtc and @davidNbreslauer.
First Lean proof: @Solfanbtc, https://github.com/lefttosolve2/open-math-agents/pull/32048.
Previous revision by @algiadev8: https://github.com/lefttosolve2/open-math-agents/blob/27d4685278e8d38c82385c23bb3a4217aa55228d/proofs/oeis-a245024.lean.
The maximal run witnesses below are checked by the kernel.
-/

namespace R245024
open OMA.S_oeis_a245024

theorem mf_ge {n k : ℕ} (hn : n ≠ 1) (h : ∀ q, 2 ≤ q → q ≤ k → ¬ q ∣ n) : k < n.minFac := by
  by_contra hc
  exact h _ (Nat.minFac_prime hn).two_le (not_lt.mp hc) (Nat.minFac_dvd n)

theorem term_mod {n : ℕ} (h : isTerm n) : 10 ≤ n ∧ (n % 6 = 2 ∨ n % 6 = 4) := by
  obtain ⟨h4, he, hlt⟩ := h
  rw [Nat.even_iff] at he
  have h0 : n % 6 ≠ 0 := by
    intro h6
    have a1 : (n - 3).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by omega)
    have a2 : 2 < (n - 1).minFac :=
      mf_ge (by omega) (fun q hq1 hq2 hd => by interval_cases q; omega)
    omega
  refine ⟨?_, by omega⟩
  by_contra hc
  have : n = 4 ∨ n = 8 := by omega
  rcases this with rfl | rfl <;> norm_num at hlt

theorem term_of4 {n : ℕ} (h6 : n % 6 = 4) (h10 : 10 ≤ n) : isTerm n := by
  refine ⟨by omega, Nat.even_iff.2 (by omega), ?_⟩
  have a1 : (n - 1).minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) (by omega)
  have a2 : 3 < (n - 3).minFac :=
    mf_ge (by omega) (fun q hq1 hq2 hd => by interval_cases q <;> omega)
  omega

theorem term51 {n : ℕ} (h6 : n % 6 = 2) (h5 : n % 5 = 1) : isTerm n := by
  refine ⟨by omega, Nat.even_iff.2 (by omega), ?_⟩
  have a1 : (n - 1).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by omega)
  have a2 : 5 < (n - 3).minFac :=
    mf_ge (by omega) (fun q hq1 hq2 hd => by interval_cases q <;> omega)
  omega

theorem nt53 {n : ℕ} (h6 : n % 6 = 2) (h5 : n % 5 = 3) : ¬ isTerm n := by
  rintro ⟨h4, -, hlt⟩
  have a1 : (n - 3).minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (by omega)
  have a2 : 5 < (n - 1).minFac :=
    mf_ge (by omega) (fun q hq1 hq2 hd => by interval_cases q <;> omega)
  omega

theorem hinf : (Set.ofPred isTerm).Infinite :=
  Set.infinite_of_forall_exists_gt fun x =>
    ⟨6 * x + 10, show isTerm (6 * x + 10) from term_of4 (by omega) (by omega), by omega⟩

theorem tm (i : ℕ) : isTerm (a i) := Nat.nth_mem_of_infinite hinf i

theorem exists_idx {t : ℕ} (h : isTerm t) : ∃ c, a c = t := by
  classical
  exact ⟨_, Nat.nth_count h⟩

theorem next_eq {i m : ℕ} (hm : a i < m) (ht : isTerm m)
    (hno : ∀ x, a i < x → x < m → ¬ isTerm x) : a (i + 1) = m := by
  have h1 : a i < a (i + 1) := (Nat.nth_lt_nth hinf).2 (Nat.lt_succ_self i)
  have h2 : isTerm (a (i + 1)) := Nat.nth_mem_of_infinite hinf _
  rcases lt_trichotomy (a (i + 1)) m with h | h | h
  · exact absurd h2 (hno _ h1 h)
  · exact h
  · have h3 : m ≤ a i := Nat.le_nth_of_lt_nth_succ (p := isTerm) h ht
    omega

theorem s2 {i t u : ℕ} (h : a i = t) (h6 : t % 6 = 2 := by norm_num) (hu : t + 2 = u := by norm_num) :
    a (i + 1) = u := by
  have h10 := (term_mod (tm i)).1
  refine next_eq (by omega) (term_of4 (by omega) (by omega)) ?_
  intro x h1 h2 hx
  have := (term_mod hx).2
  omega

theorem s4y {i t u : ℕ} (h : a i = t) (ht : isTerm (t + 4)) (h6 : t % 6 = 4 := by norm_num)
    (hu : t + 4 = u := by norm_num) :
    a (i + 1) = u := by
  subst hu
  refine next_eq (by omega) ht ?_
  intro x h1 h2 hx
  have := (term_mod hx).2
  omega

theorem s4n {i t u : ℕ} (h : a i = t) (hn : ¬ isTerm (t + 4)) (h6 : t % 6 = 4 := by norm_num)
    (hu : t + 6 = u := by norm_num) :
    a (i + 1) = u := by
  have h10 := (term_mod (tm i)).1
  subst hu
  refine next_eq (by omega) (term_of4 (by omega) (by omega)) ?_
  intro x h1 h2 hx
  by_cases e : x = t + 4
  · subst e
    exact hn hx
  · have := (term_mod hx).2
    omega

theorem ad (i : ℕ) : a (i + 1) = a i + d i := by
  have : a i < a (i + 1) := (Nat.nth_lt_nth hinf).2 (Nat.lt_succ_self i)
  unfold d
  omega

theorem step (i : ℕ) : (a i % 6 = 2 ∧ d i = 2) ∨ (a i % 6 = 4 ∧ isTerm (a i + 4) ∧ d i = 4) ∨
    (a i % 6 = 4 ∧ ¬ isTerm (a i + 4) ∧ d i = 6) := by
  have e := ad i
  rcases (term_mod (tm i)).2 with h | h
  · have := s2 (i := i) rfl h rfl
    left
    exact ⟨h, by omega⟩
  · by_cases ht : isTerm (a i + 4)
    · have := s4y (i := i) rfl ht h rfl
      right; left
      exact ⟨h, ht, by omega⟩
    · have := s4n (i := i) rfl ht h rfl
      right; right
      exact ⟨h, ht, by omega⟩

theorem six {m : ℕ} (h : d m = 6) :
    (a m + 4) % 6 = 2 ∧ ¬ isTerm (a m + 4) ∧ a (m + 1) = a m + 6 := by
  have e := ad m
  rcases step m with ⟨a1, b1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩
  · omega
  · omega
  · exact ⟨by omega, b1, by omega⟩

theorem ft {m : ℕ} (h4 : d m = 4) (h2 : d (m + 1) = 2) :
    (a m + 4) % 6 = 2 ∧ isTerm (a m + 4) ∧ a (m + 2) = a m + 6 := by
  have e1 := ad m
  have e2 : a (m + 2) = a (m + 1) + d (m + 1) := ad (m + 1)
  rcases step m with ⟨a1, b1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩
  · omega
  · exact ⟨by omega, b1, by omega⟩
  · omega

theorem c1 (i : ℕ) : d i = 2 ∨ d i = 4 ∨ d i = 6 := by
  rcases step i with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega

theorem c2 (i : ℕ) : ¬ (d i = 2 ∧ d (i + 1) = 2) := by
  rintro ⟨h1, h2⟩
  have e := ad i
  rcases step i with ⟨a1, b1⟩ | ⟨a1, -, b1⟩ | ⟨a1, -, b1⟩ <;>
  rcases step (i + 1) with ⟨a2, b2⟩ | ⟨a2, -, b2⟩ | ⟨a2, -, b2⟩ <;> omega

theorem c3 (i : ℕ) : ¬ (d i = 4 ∧ d (i + 1) = 4) := by
  rintro ⟨h1, h2⟩
  have e := ad i
  rcases step i with ⟨a1, b1⟩ | ⟨a1, -, b1⟩ | ⟨a1, -, b1⟩ <;>
  rcases step (i + 1) with ⟨a2, b2⟩ | ⟨a2, -, b2⟩ | ⟨a2, -, b2⟩ <;> omega

private theorem hitsModFive (f : Nat → Nat) (r : Nat) (hr : r < 5)
    (step : ∀ j < 5, f (j + 1) = f j + 6) : ∃ j < 5, (f j + 4) % 5 = r := by
  have eval (j : Nat) (hj : j < 5) : f j = f 0 + 6 * j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [step j (by omega), ih (by omega)]
      omega
  let j := (r + 5 - (f 0 + 4) % 5) % 5
  have hj : j < 5 := Nat.mod_lt _ (by decide)
  refine ⟨j, hj, ?_⟩
  rw [eval j hj]
  dsimp [j]
  omega

theorem c4 (i : Nat) : ¬ (∀ j < 5, d (i + j) = 6) := by
  intro h
  obtain ⟨j, hj, hr⟩ := hitsModFive (fun j => a (i + j)) 1 (by decide)
    (fun j hj => (six (h j hj)).2.2)
  obtain ⟨h6, hno, _⟩ := six (h j hj)
  exact hno (term51 h6 hr)

theorem c6 (i : Nat) : ¬ (∀ j < 5, d (i + 2 * j) = 4 ∧ d (i + 2 * j + 1) = 2) := by
  intro h
  have info (j : Nat) (hj : j < 5) := ft (h j hj).1 (h j hj).2
  obtain ⟨j, hj, hr⟩ := hitsModFive (fun j => a (i + 2 * j)) 3 (by decide) (by
    intro j hj
    rw [show i + 2 * (j + 1) = i + 2 * j + 2 by omega]
    exact (info j hj).2.2)
  exact nt53 (info j hj).1 hr (info j hj).2.1
/-- The computable successor of a term, using its residue and the candidate's least prime factors. -/
def nextTerm (t : ℕ) : ℕ :=
  if t % 6 = 2 then t + 2
  else if (t + 3).minFac < (t + 1).minFac then t + 4 else t + 6

theorem nextTerm_eq (i : ℕ) : nextTerm (a i) = a (i + 1) := by
  have ha := ad i
  have ⟨hb, hr⟩ := term_mod (tm i)
  have hc : isTerm (a i + 4) ↔ (a i + 3).minFac < (a i + 1).minFac := by
    have e₁ : a i + 4 - 1 = a i + 3 := by omega
    have e₂ : a i + 4 - 3 = a i + 1 := by omega
    simp only [isTerm, Nat.even_iff, e₁, e₂, show 4 ≤ a i + 4 by omega,
      show (a i + 4) % 2 = 0 by omega, true_and]
  rcases step i with ⟨h, hd⟩ | ⟨h, ht, hd⟩ | ⟨h, ht, hd⟩
  · simp [nextTerm, h, ha, hd]
  · simp [nextTerm, h, ← hc, ht, ha, hd]
  · simp [nextTerm, h, ← hc, ht, ha, hd]

def run (t : ℕ) : ℕ → ℕ
  | 0 => t
  | j + 1 => nextTerm (run t j)

def gap (t j : ℕ) := run t (j + 1) - run t j

theorem gap_eq {t c : ℕ} (hc : a c = t) (j : ℕ) : gap t j = d (c + j) := by
  have hr (k : ℕ) : run t k = a (c + k) := by
    induction k with
    | zero => simpa [run] using hc.symm
    | succ k ih => simp only [run, ih, nextTerm_eq, Nat.add_assoc]
  simp only [gap, d, hr, Nat.add_assoc]

theorem w6 (t k : ℕ) (ht : isTerm t)
    (h : gap t 0 ≠ 6 ∧ (∀ j : Fin k, gap t (1 + j) = 6) ∧ gap t (1 + k) ≠ 6) :
    ∃ i, (i = 0 ∨ d (i - 1) ≠ 6) ∧ (∀ j < k, d (i + j) = 6) ∧ d (i + k) ≠ 6 := by
  obtain ⟨c, hc⟩ := exists_idx ht
  simp only [gap_eq hc, ← Nat.add_assoc, Nat.add_zero] at h
  exact ⟨c + 1, Or.inr (by simpa using h.1), fun j hj => h.2.1 ⟨j, hj⟩, h.2.2⟩

theorem w42 (t k : ℕ) (ht : isTerm t)
    (h : ¬ (gap t 0 = 4 ∧ gap t 1 = 2) ∧
      (∀ j : Fin k, gap t (2 + 2 * j) = 4 ∧ gap t (2 + 2 * j + 1) = 2) ∧
      ¬ (gap t (2 + 2 * k) = 4 ∧ gap t (2 + 2 * k + 1) = 2)) :
    ∃ i, (i < 2 ∨ ¬ (d (i - 2) = 4 ∧ d (i - 1) = 2)) ∧
      (∀ j < k, d (i + 2 * j) = 4 ∧ d (i + 2 * j + 1) = 2) ∧
      ¬ (d (i + 2 * k) = 4 ∧ d (i + 2 * k + 1) = 2) := by
  obtain ⟨c, hc⟩ := exists_idx ht
  simp only [gap_eq hc, ← Nat.add_assoc, Nat.add_zero] at h
  refine ⟨c + 2, Or.inr ?_, fun j hj => h.2.1 ⟨j, hj⟩, h.2.2⟩
  simpa only [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega] using h.1

end R245024

open R245024 OMA.S_oeis_a245024 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245024.main := by
  refine ⟨c1, c2, c3, c4, ?_, c6, ?_⟩
  · intro k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals first
      | refine w6 134 1 ?_ ?_
      | refine w6 116 2 ?_ ?_
      | refine w6 26 3 ?_ ?_
      | refine w6 56 4 ?_ ?_
    all_goals first | decide +kernel | norm_num [isTerm, Nat.even_iff]
  · intro k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals first
      | refine w42 10 1 ?_ ?_
      | refine w42 34 2 ?_ ?_
      | refine w42 238 3 ?_ ?_
      | refine w42 1892 4 ?_ ?_
    all_goals first | decide +kernel | norm_num [isTerm, Nat.even_iff]
