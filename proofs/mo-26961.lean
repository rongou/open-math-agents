import OMAStatements.S_mo_26961
import Mathlib

theorem OMA.W207.vzero (L : ℕ) (p : ℕ → ℝ) (n j : ℕ) (hj : L ≤ j) :
    OMA.S_mo_26961.visits L p n j = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [OMA.S_mo_26961.visits]
    rw [if_neg (by omega)]

theorem OMA.W207.vsucc (L : ℕ) (p : ℕ → ℝ) (n j : ℕ) (hj : j < L) :
    OMA.S_mo_26961.visits L p (n + 1) j =
      (if j = 0 then 1 + (1 - p 0) * OMA.S_mo_26961.visits L p n 0
       else p (j-1) * OMA.S_mo_26961.visits L p n (j-1)) +
      (1 - p (j+1)) * OMA.S_mo_26961.visits L p n (j+1) := by
  simp only [OMA.S_mo_26961.visits]
  rw [if_pos hj]

theorem OMA.W207.vnonneg (L : ℕ) (p : ℕ → ℝ) (hp : ∀ j < L, 0 < p j ∧ p j ≤ 1) (n : ℕ) :
    ∀ j, 0 ≤ OMA.S_mo_26961.visits L p n j := by
  induction n with
  | zero => intro j; simp [OMA.S_mo_26961.visits]
  | succ n ih =>
    intro j
    by_cases hj : j < L
    · rw [OMA.W207.vsucc L p n j hj]
      have h2 : 0 ≤ (1 - p (j+1)) * OMA.S_mo_26961.visits L p n (j+1) := by
        by_cases hj1 : j + 1 < L
        · exact mul_nonneg (by linarith [(hp _ hj1).2]) (ih _)
        · rw [OMA.W207.vzero L p n (j+1) (by omega)]; simp
      split_ifs with h0
      · subst h0
        have := (hp 0 hj).2
        have := ih 0
        nlinarith
      · have := (hp (j-1) (by omega)).1
        have := ih (j-1)
        nlinarith
    · rw [OMA.W207.vzero L p (n+1) j (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_26961.main := by
  intro L p m hp hm
  have hmL : ∀ j, L ≤ j → m j = 0 := by
    intro j hj
    have h := hm j
    have h0 : (fun n => OMA.S_mo_26961.visits L p n j) = fun _ => (0 : ℝ) := by
      funext n; exact OMA.W207.vzero L p n j hj
    rw [h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hm0 : ∀ j, 0 ≤ m j := by
    intro j
    exact ge_of_tendsto' (hm j) (fun n => OMA.W207.vnonneg L p hp n j)
  have bal : ∀ j < L, m j =
      (if j = 0 then 1 + (1 - p 0) * m 0 else p (j-1) * m (j-1)) + (1 - p (j+1)) * m (j+1) := by
    intro j hj
    have h1 : Filter.Tendsto (fun n => OMA.S_mo_26961.visits L p (n+1) j) Filter.atTop (nhds (m j)) :=
      (hm j).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n => OMA.S_mo_26961.visits L p (n+1) j) Filter.atTop
        (nhds ((if j = 0 then 1 + (1 - p 0) * m 0 else p (j-1) * m (j-1)) + (1 - p (j+1)) * m (j+1))) := by
      simp only [OMA.W207.vsucc L p _ j hj]
      apply Filter.Tendsto.add
      · split_ifs
        · exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hm 0))
        · exact tendsto_const_nhds.mul (hm (j-1))
      · exact tendsto_const_nhds.mul (hm (j+1))
    exact tendsto_nhds_unique h1 h2
  have flux : ∀ j < L, p j * m j - (1 - p (j+1)) * m (j+1) = 1 := by
    intro j
    induction j with
    | zero =>
      intro h0
      have := bal 0 h0
      rw [if_pos rfl] at this
      linarith
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := bal (j+1) hj
      simp only [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel] at h2
      linear_combination h1 + h2
  intro j hj
  have hf := flux j hj
  have hq : 0 ≤ (1 - p (j+1)) * m (j+1) := by
    by_cases hj1 : j + 1 < L
    · exact mul_nonneg (by linarith [(hp _ hj1).2]) (hm0 _)
    · rw [hmL (j+1) (by omega)]; simp
  have hmj : m j ≠ 0 := by
    intro h
    rw [h] at hf
    linarith
  rw [eq_div_iff hmj]
  linarith
