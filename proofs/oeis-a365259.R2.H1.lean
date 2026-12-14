import OMAReductions.R_oeis_a365259_R2

-- Step oeis-a365259.R2.H1: hypothesis H1 of reduction oeis-a365259.R2 is a THEOREM.
-- Credit: @MBimrose
-- Reuses our proof proofs/oeis-a365259.R1.H2.lean (machinery copied verbatim below).
--
-- The greedy sequence of A365259 exists: the eligible set is nonempty at every position and we take
-- its least element (`leastEligible` + well-founded recursion).  Hence the reduction's only open
-- hypothesis is its density statement, not its existence statement.

namespace OMA.S_oeis_a365259

theorem exists_eligible {a : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ i, 1 ≤ i → i < n → 0 < a i)
    (hlast : 1 < a (n - 1))
    (hprev : ∀ i, 2 ≤ i → i < n → 2 ≤ a i) :
    ∃ m, Eligible a n m := by
  set P : ℕ := ∏ i ∈ Finset.Ico 1 n, a i with hP
  have hPpos : 0 < P := by
    rw [hP]
    exact Finset.prod_pos fun i hi =>
      hpos i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
  set S : ℕ := ∑ i ∈ Finset.range n, a i with hS
  have hSle : ∀ i, i < n → a i ≤ S := by
    intro i hi
    rw [hS]
    exact Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  set T : ℕ := S + 1 with hT
  have hTpos : 0 < T := by omega
  set M : ℕ := P * a (n - 1) * T with hM
  have hlastpos : 0 < a (n - 1) := lt_trans Nat.zero_lt_one hlast
  have hTM : T ≤ M := by
    rw [hM]
    calc T = 1 * 1 * T := by ring
      _ ≤ P * a (n - 1) * T := by
        exact Nat.mul_le_mul_right T (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact Nat.mul_pos (Nat.mul_pos hPpos hlastpos) hTpos
  · intro i hi hin
    have h1 : a i ≤ S := hSle i hin
    have h2 : a i < T := by omega
    omega
  · have hdvd : a (n - 1) ∣ M := by
      rw [hM]
      exact ⟨P * T, by ring⟩
    rw [Nat.gcd_eq_left hdvd]
    exact hlast
  · intro i hi hin _hs
    have hi2 : 2 ≤ a i := hprev i hi hin
    have hPidvd : a i ∣ P := by
      rw [hP]
      exact Finset.dvd_prod_of_mem (f := a) (Finset.mem_Ico.mpr ⟨by omega, hin⟩)
    obtain ⟨q, hq⟩ := hPidvd
    have hdvd : a i ∣ M := by
      rw [hM, hq]
      exact ⟨q * (a (n - 1) * T), by ring⟩
    rw [Nat.gcd_eq_left hdvd]
    omega

/-- `Eligible` depends only on the values of `a` at positions `< n`. -/
theorem eligible_congr {a b : ℕ → ℕ} {n m : ℕ} (hn : 0 < n) (h : ∀ i, i < n → a i = b i) :
    Eligible a n m ↔ Eligible b n m := by
  have han : a (n - 1) = b (n - 1) := h (n - 1) (by omega)
  constructor
  · intro hh
    refine ⟨hh.1, ?_, ?_, ?_⟩
    · intro i hi hin
      rw [← h i hin]
      exact hh.2.1 i hi hin
    · rw [← han]
      exact hh.2.2.1
    · intro i hi hin hs
      rw [← h i hin] at hs
      rw [← h i hin]
      exact hh.2.2.2 i hi hin hs
  · intro hh
    refine ⟨hh.1, ?_, ?_, ?_⟩
    · intro i hi hin
      rw [h i hin]
      exact hh.2.1 i hi hin
    · rw [han]
      exact hh.2.2.1
    · intro i hi hin hs
      rw [h i hin] at hs
      rw [h i hin]
      exact hh.2.2.2 i hi hin hs

/-! ### The greedy sequence -/

/-- The least eligible value at position `n` for the prefix `a` (`0` in the degenerate case that
there is none, which the theorems below rule out). -/
noncomputable def leastEligible (n : ℕ) (a : ℕ → ℕ) : ℕ := by
  classical
  exact if h : ∃ m, Eligible a n m then Nat.find h else 0

theorem leastEligible_spec {a : ℕ → ℕ} {n : ℕ} (h : ∃ m, Eligible a n m) :
    Eligible a n (leastEligible n a) := by
  classical
  unfold leastEligible
  rw [dif_pos h]
  exact Nat.find_spec h

theorem leastEligible_min {a : ℕ → ℕ} {n : ℕ} (h : ∃ m, Eligible a n m) {m : ℕ}
    (hm : Eligible a n m) : leastEligible n a ≤ m := by
  classical
  unfold leastEligible
  rw [dif_pos h]
  exact Nat.find_min' h hm

/-- One recursion step: positions 1 and 2 are fixed, and from position 3 on we take the least
eligible value. -/
noncomputable def step (n : ℕ) (rec : ∀ y, y < n → ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then 2 else
    leastEligible n (fun i => if hi : i < n then rec i hi else 0)

/-- The greedy sequence of A365259. -/
noncomputable def g : ℕ → ℕ := WellFounded.fix (wellFounded_lt (α := ℕ)) step

theorem g_eq (n : ℕ) : g n = step n (fun y _ => g y) :=
  WellFounded.fix_eq (wellFounded_lt (α := ℕ)) step n

theorem g_one : g 1 = 1 := by
  rw [g_eq 1]
  simp [step]

theorem g_two : g 2 = 2 := by
  rw [g_eq 2]
  simp [step]

/-! ### The induction: positivity, value 2, injectivity, and the least-eligible clause -/

/-- All facts about `g` up to position `N`. -/
def Facts (N : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ N → 0 < g i) ∧
    (∀ i, 2 ≤ i → i ≤ N → 2 ≤ g i) ∧
    (∀ i j, 0 < i → i < j → j ≤ N → g i ≠ g j) ∧
    (∀ n, 3 ≤ n → n ≤ N → IsLeast {m | Eligible g n m} (g n))

theorem facts_all : ∀ N, Facts N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 3 with hN | hN
    · -- N ≤ 2: no least-eligible clause is needed
      have hbase : (∀ i, 1 ≤ i → i ≤ N → 0 < g i) := by
        intro i hi hiN
        rcases Nat.lt_or_ge i 3 with hi3 | hi3
        · have hi12 : i = 1 ∨ i = 2 := by omega
          rcases hi12 with rfl | rfl
          · rw [g_one]; exact Nat.zero_lt_one
          · rw [g_two]; exact Nat.zero_lt_two
        · omega
      have htwo : ∀ i, 2 ≤ i → i ≤ N → 2 ≤ g i := by
        intro i hi hiN
        have hi3 : i < 3 := by omega
        have hi2' : i = 2 := by omega
        simp [hi2', g_two]
      have hinj : ∀ i j, 0 < i → i < j → j ≤ N → g i ≠ g j := by
        intro i j hi hij hjN
        have hi3 : i < 3 := by omega
        have hj3 : j < 3 := by omega
        have hi' : i = 1 ∨ i = 2 := by omega
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp only [g_one, g_two] <;> omega
      exact ⟨hbase, htwo, hinj, by intro n hn; omega⟩
    · -- N ≥ 3: the main step, using the facts up to N-1
      have hprev := ih (N - 1) (by omega)
      set P : ℕ → ℕ := fun i => if hi : i < N then g i else 0 with hP
      have hPval : ∀ i, i < N → P i = g i := by
        intro i hi
        simp [hP, hi]
      have hPpos : ∀ i, 1 ≤ i → i < N → 0 < P i := by
        intro i hi hin
        rw [hPval i hin]
        exact hprev.1 i hi (by omega)
      have hPlast : 1 < P (N - 1) := by
        rw [hPval (N - 1) (by omega)]
        exact hprev.2.1 (N - 1) (by omega) (by omega)
      have hPprev : ∀ i, 2 ≤ i → i < N → 2 ≤ P i := by
        intro i hi hin
        rw [hPval i hin]
        exact hprev.2.1 i hi (by omega)
      have hex : ∃ m, Eligible P N m := exists_eligible hPpos hPlast hPprev
      have hfun : (fun i => if hi : i < N then (fun y _ => g y) i hi else 0) = P := by
        funext i
        by_cases hi : i < N
        · simp only [hP, hi]
        · simp only [hP, hi]
      have hstep : g N = leastEligible N P := by
        have h1 : g N = step N (fun y _ => g y) := g_eq N
        rw [h1, step, if_neg (by omega), if_neg (by omega), hfun]
      have hElig : Eligible g N (g N) := by
        rw [hstep]
        exact (eligible_congr (a := P) (b := g) (by omega) hPval).mp (leastEligible_spec hex)
      have hMin : ∀ m, Eligible g N m → g N ≤ m := by
        intro m hm
        rw [hstep]
        exact leastEligible_min hex ((eligible_congr (a := P) (b := g) (by omega) hPval).mpr hm)
      have hIsLeast : IsLeast {m | Eligible g N m} (g N) := ⟨hElig, hMin⟩
      have hNpos : 0 < g N := hElig.1
      have hNtwo : 2 ≤ g N := by
        have hne : g N ≠ g 1 := fun h => hElig.2.1 1 (by omega) (by omega) h.symm
        rw [g_one] at hne
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi hiN
        rcases eq_or_lt_of_le hiN with rfl | hlt
        · exact hNpos
        · exact hprev.1 i hi (by omega)
      · intro i hi hiN
        rcases eq_or_lt_of_le hiN with rfl | hlt
        · exact hNtwo
        · exact hprev.2.1 i hi (by omega)
      · intro i j hi hij hjN
        rcases eq_or_lt_of_le hjN with rfl | hlt
        · exact hElig.2.1 i hi hij
        · exact hprev.2.2.1 i j hi hij (by omega)
      · intro n hn3 hnN
        rcases eq_or_lt_of_le hnN with rfl | hlt
        · exact hIsLeast
        · exact hprev.2.2.2 n hn3 (by omega)

theorem g_pos {i : ℕ} (hi : 1 ≤ i) : 0 < g i :=
  (facts_all i).1 i hi le_rfl

theorem g_two_le {i : ℕ} (hi : 2 ≤ i) : 2 ≤ g i :=
  (facts_all i).2.1 i hi le_rfl

/-- For every `n ≥ 3`, `g n` is the least eligible value at position `n` — unconditionally. -/
theorem g_isLeast {n : ℕ} (hn : 3 ≤ n) : IsLeast {m | Eligible g n m} (g n) :=
  (facts_all n).2.2.2 n hn le_rfl

end OMA.S_oeis_a365259

theorem OMA.solution : OMA.R_oeis_a365259_R2.H1 :=
  ⟨OMA.S_oeis_a365259.g, OMA.S_oeis_a365259.g_one, OMA.S_oeis_a365259.g_two,
    fun n hn => OMA.S_oeis_a365259.g_isLeast (n := n) hn⟩
