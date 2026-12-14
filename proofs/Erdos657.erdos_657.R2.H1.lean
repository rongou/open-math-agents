import OMAReductions.R_Erdos657_erdos_657_R2

-- Credit: @Oceanswave
/-! Monotone step-function synthesis bridge (`Erdos657.erdos_657.R1.H1`). -/

open Filter
open scoped EuclideanGeometry Classical

private def sched (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (sched N m + 1) (N (m + 1))

private lemma sched_strictMono (N : ℕ → ℕ) : StrictMono (sched N) :=
  strictMono_nat_of_lt_succ fun _m => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma sched_ge_N (N : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) : N m ≤ sched N m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact le_max_right _ _

private lemma sched_ge_id (N : ℕ → ℕ) (m : ℕ) : m ≤ sched N m :=
  (sched_strictMono N).id_le m

theorem OMA.solution : OMA.R_Erdos657_erdos_657_R2.H1 := by
  intro h2
  let N : ℕ → ℕ := fun M => Classical.choose (h2 M)
  have hN : ∀ M n, N M ≤ n → ∀ A : Finset ℝ², A.card = n → (A : Set ℝ²).IsIsoscelesFree →
      M * n ≤ distinctDistances A :=
    fun M => Classical.choose_spec (h2 M)
  let T : ℕ → ℕ := sched N
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun M => T M ≤ n) n
  let f : ℕ → ℝ := fun n => (k n : ℝ)
  refine ⟨f, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b
    set M : ℕ := ⌈b⌉₊
    refine ⟨T M, fun n hn => ?_⟩
    have hM_le_n : M ≤ n := (sched_ge_id N M).trans hn
    have hM_le_k : M ≤ k n := Nat.le_findGreatest hM_le_n hn
    have h1 : b ≤ (M : ℝ) := Nat.le_ceil b
    have h2' : (M : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hM_le_k
    exact h1.trans h2'
  · intro n A hcard hiso
    rcases Nat.eq_zero_or_pos (k n) with hk0 | hkpos
    · simp [f, hk0]
    · have hTk : T (k n) ≤ n :=
        Nat.findGreatest_spec (P := fun M => T M ≤ n) (Nat.zero_le n) (Nat.zero_le n)
      have hNk : N (k n) ≤ n := (sched_ge_N N hkpos).trans hTk
      have hbound : k n * n ≤ distinctDistances A := hN (k n) n hNk A hcard hiso
      show (k n : ℝ) * (n : ℝ) ≤ (distinctDistances A : ℝ)
      exact_mod_cast hbound
