import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1

-- Credit: @longvvy

namespace Rule30Front

private lemma cancelRight {a b c : Bool} (h : xor a c = xor b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma agree {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- If a whole tail stays white, the update at its first cell forces the
preceding cell to stay white too. Iterate this back to the boundary. -/
private lemma white_tail (X : ℕ → ℕ → Bool) (T : ℕ)
    (step : ∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j))
    (k : ℕ) (tail : ∀ t ≥ T, ∀ j ≥ k, X t j = false) :
    ∀ t ≥ T, ∀ j, X t j = false := by
  induction k with
  | zero => exact fun t ht j => tail t ht j (Nat.zero_le _)
  | succ k ih =>
    apply ih
    intro t ht j hj
    have e := step t j
    rw [tail (t + 1) (by omega) (j + 1) (by omega),
        tail t ht (j + 2) (by omega), tail t ht (j + 1) (by omega)] at e
    simpa using e.symm

end Rule30Front

open Rule30Front

theorem OMA.solution : OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1.H2 := by
  intro w X p hp period black finite wall step avoid T
  obtain ⟨K, hK⟩ := finite
  by_contra noDefect
  -- At black times both cells are forced to be the complement of the next wall bit.
  let Repeats (j : ℕ) := ∀ t ≥ T, X (t + p) j = X t j
  have first : Repeats 0 := by
    intro t ht
    cases hw : w t with
    | false => exact of_not_not fun h => noDefect ⟨t, ht, hw, h⟩
    | true =>
      have h := avoid (t + p) ((period t).trans hw)
      rw [show t + p + 1 = t + 1 + p by omega, period] at h
      exact agree h (avoid t hw)
  -- XOR recovers the next spatial column without advancing the time threshold.
  have second : Repeats 1 := by
    intro t ht
    have h := first (t + 1) (by omega)
    rw [show t + 1 + p = t + p + 1 by omega, wall, wall t, period, first t ht] at h
    exact cancelRight h
  have pair (j : ℕ) : Repeats j ∧ Repeats (j + 1) := by
    induction j with
    | zero => exact ⟨first, second⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      intro t ht
      have h := ih.2 (t + 1) (by omega)
      rw [show t + 1 + p = t + p + 1 by omega, step, step t,
          ih.2 t ht, ih.1 t ht] at h
      exact cancelRight h
  -- The initial support can expand by at most one cell per tick.
  have outside (t : ℕ) : ∀ j ≥ K + t, X t j = false := by
    induction t with
    | zero => exact hK
    | succ t ih =>
      intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [step, ih (j + 2) (by omega), ih (j + 1) (by omega), ih j (by omega)]
        rfl
  -- Repetition makes the bound for one period uniform over the entire future.
  have tail (t : ℕ) (ht : T ≤ t) (j : ℕ) (hj : K + T + p ≤ j) : X t j = false := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases h : T + p ≤ t
      · calc
          X t j = X (t - p + p) j := by rw [Nat.sub_add_cancel (by omega : p ≤ t)]
          _ = X (t - p) j := (pair j).1 _ (by omega)
          _ = false := ih (t - p) (by omega) (by omega)
      · exact outside t j (by omega)
  have white := white_tail X T step (K + T + p) tail
  obtain ⟨b, hb⟩ := black
  have again (n : ℕ) : w (b + n * p) = true := by
    induction n with
    | zero => simpa using hb
    | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, period, ih]
  have late : T ≤ b + T * p := by
    have := Nat.mul_le_mul_left T hp
    omega
  have e := wall (b + T * p)
  rw [white _ (by omega), white _ late, white _ late, again] at e
  contradiction
