import OMAReductions.R_arxiv_1810_01210_R2

/-!
Step H1 of reduction R2 for arXiv:1810.01210: there are square-free ternary words of every length (Thue).
Credit: @bigdegenenergy

Proof: the Thue–Morse word `tm` (tm(2k) = tm k, tm(2k+1) = ¬ tm k) is overlap-free
(strong induction on the period: an even period halves, an odd period meets an
equal adjacent pair at an even index). The ternary word X n records the
pair (tm n, tm (n+1)), so equal pairs collapse to one symbol. A square in X yields
either an overlap in tm or three equal consecutive letters of tm.
-/

namespace OMA.ThueH1Aux

def tm : ℕ → Bool
  | 0 => false
  | n + 1 => xor ((n + 1) % 2 == 1) (tm ((n + 1) / 2))
decreasing_by omega

theorem tm_even (k : ℕ) : tm (2 * k) = tm k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, tm]
    have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    simp

theorem tm_odd (k : ℕ) : tm (2 * k + 1) = !tm k := by
  rw [tm]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]
  simp

theorem tm_pair (k : ℕ) : tm (2 * k + 1) ≠ tm (2 * k) := by
  rw [tm_odd, tm_even]; cases tm k <;> decide

theorem E_odd {a : ℕ} (h : tm a = tm (a + 1)) : a % 2 = 1 := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact absurd h.symm (tm_pair k)
  · omega

theorem no3 (a : ℕ) (h1 : tm a = tm (a + 1)) (h2 : tm (a + 1) = tm (a + 2)) : False := by
  have := E_odd h1
  have := E_odd h2
  omega

theorem L5 (n : ℕ) : ∃ m, n ≤ m ∧ m ≤ n + 3 ∧ tm m = tm (m + 1) := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k, n ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ n + 1 := ⟨n / 2, by omega, by omega⟩
  by_cases h1 : tm (2 * k + 1) = tm (2 * k + 1 + 1)
  · exact ⟨2 * k + 1, by omega, by omega, h1⟩
  by_cases h2 : tm (2 * k + 3) = tm (2 * k + 3 + 1)
  · exact ⟨2 * k + 3, by omega, by omega, h2⟩
  exfalso
  have e1 : tm (2 * k + 1 + 1) = tm (k + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, tm_even]
  have e2 : tm (2 * k + 3) = !tm (k + 1) := by
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, tm_odd]
  have e3 : tm (2 * k + 3 + 1) = tm (k + 2) := by
    rw [show 2 * k + 3 + 1 = 2 * (k + 2) by ring, tm_even]
  rw [tm_odd, e1] at h1
  rw [e2, e3] at h2
  apply no3 k
  · revert h1; cases tm k <;> cases tm (k + 1) <;> simp
  · revert h2; cases tm (k + 1) <;> cases tm (k + 2) <;> simp

theorem ovl (p : ℕ) : 1 ≤ p → ∀ i, ¬ ∀ j, j ≤ p → tm (i + j) = tm (i + j + p) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp i H
  rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
  · have hq : 1 ≤ q := by omega
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · apply ih q (by omega) hq m
      intro j hj
      have := H (2 * j) (by omega)
      rw [show 2 * m + 2 * j = 2 * (m + j) by ring,
        show 2 * (m + j) + 2 * q = 2 * (m + j + q) by ring, tm_even, tm_even] at this
      exact this
    · apply ih q (by omega) hq m
      intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        have := H 0 (by omega)
        rw [show 2 * m + 1 + 0 = 2 * m + 1 by ring,
          show 2 * m + 1 + 2 * q = 2 * (m + q) + 1 by ring, tm_odd, tm_odd] at this
        simpa using this
      · have := H (2 * j - 1) (by omega)
        rw [show 2 * m + 1 + (2 * j - 1) = 2 * (m + j) by omega,
          show 2 * (m + j) + 2 * q = 2 * (m + j + q) by ring, tm_even, tm_even] at this
        exact this
  · have key : ∃ j, j < 2 * q + 1 ∧
        (tm (i + j) = tm (i + j + 1) ∨ tm (i + j + (2 * q + 1)) = tm (i + j + (2 * q + 1) + 1)) := by
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq
        have h := H 0 (by omega)
        refine ⟨0, by omega, Or.inl ?_⟩
        simpa using h
      · obtain ⟨m, hm1, hm2, hm⟩ := L5 i
        by_cases hmp : m < i + (2 * q + 1)
        · refine ⟨m - i, by omega, Or.inl ?_⟩
          rw [show i + (m - i) = m by omega]; exact hm
        · refine ⟨0, by omega, Or.inr ?_⟩
          rw [show i + 0 + (2 * q + 1) = m by omega]; exact hm
    obtain ⟨j, hj, hE⟩ := key
    have h1 := H j (by omega)
    have h2 := H (j + 1) (by omega)
    rw [show i + (j + 1) = i + j + 1 by ring,
      show i + j + 1 + (2 * q + 1) = i + j + (2 * q + 1) + 1 by ring] at h2
    have hA : tm (i + j) = tm (i + j + 1) := by
      rcases hE with h | h
      · exact h
      · rw [h1, h2]; exact h
    have hB : tm (i + j + (2 * q + 1)) = tm (i + j + (2 * q + 1) + 1) := by
      rw [← h1, ← h2]; exact hA
    have := E_odd hA
    have := E_odd hB
    omega

def X (n : ℕ) : Fin 3 := if tm n = tm (n + 1) then 1 else if tm n then 0 else 2

theorem step {a b : ℕ} (h : X a = X b) (e : tm a = tm b) : tm (a + 1) = tm (b + 1) := by
  revert h e; unfold X
  cases tm a <;> cases tm (a + 1) <;> cases tm b <;> cases tm (b + 1) <;> decide

theorem step2 {a b : ℕ} (h : X a = X b) (e : tm a ≠ tm b) :
    tm a = tm (a + 1) ∧ tm b = tm (b + 1) := by
  revert h e; unfold X
  cases tm a <;> cases tm (a + 1) <;> cases tm b <;> cases tm (b + 1) <;> decide

theorem sqf (i p : ℕ) (hp : 1 ≤ p) (H : ∀ j, j < p → X (i + j) = X (i + j + p)) : False := by
  by_cases h0 : tm i = tm (i + p)
  · apply ovl p hp i
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ihj =>
      have := step (H j (by omega)) (ihj (by omega))
      rw [show i + (j + 1) = i + j + 1 by ring, show i + j + 1 + p = i + j + p + 1 by ring]
      exact this
  · have H0 := H 0 (by omega)
    simp only [add_zero] at H0
    obtain ⟨hA, hB⟩ := step2 H0 h0
    rcases Nat.eq_or_lt_of_le hp with hp1 | hp2
    · subst hp1
      exact no3 i hA hB
    · have H1 := H 1 (by omega)
      have hne : tm (i + 1) ≠ tm (i + 1 + p) := by
        intro h
        apply h0
        rw [hA, h, show i + 1 + p = i + p + 1 by ring, ← hB]
      obtain ⟨hC, _⟩ := step2 H1 hne
      exact no3 i hA hC

end OMA.ThueH1Aux

theorem OMA.solution : OMA.R_arxiv_1810_01210_R2.H1 := by
  unfold OMA.R_arxiv_1810_01210_R2.H1
  intro n
  refine ⟨OMA.ThueH1Aux.X, ?_⟩
  unfold OMA.S_arxiv_1810_01210.IsKThue
  intro d hd i _ t ht _ hall
  have hd1 : d = 1 := by
    rw [Finset.mem_Icc] at hd; omega
  subst hd1
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  apply OMA.ThueH1Aux.sqf i t ht1
  intro j hj
  have := hall j (Finset.mem_range.mpr hj)
  rw [mul_one, mul_one, ← add_assoc] at this
  exact this
