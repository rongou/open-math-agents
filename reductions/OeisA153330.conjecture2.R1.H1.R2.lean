import OMAReductions.R_OeisA153330_conjecture2_R1

/-!
# A153330 conjecture2 H1: the value 1 occurs only at index 1

The adjacent ratio law of Hexagon Math `2611.00033` says that for a terminating adjacent pair
`n, n+1` with `n ≥ 3`, the even-count difference `e = E(n) - E(n+1)` and the odd-count
difference `q = O(n) - O(n+1)` have the same sign, and `q = 0 → e = 0`.  Since
`a(n) = -(e + q)`, the value `1` would force `e + q = -1`.  But same-sign integers give
`e + q ≥ 2` when `q > 0`, `e + q ≤ -2` when `q < 0`, and `e + q = 0` when `q = 0`.

So `a(n) ≠ 1` for every `n ≥ 3`.  The small indices are the concrete values `a(1) = 1` and
`a(2) = 6`.  The reduction isolates the same-sign law; the main proof is complete.
-/

open OeisA153330

namespace OMA.R_OeisA153330_conjecture2_R1_H1_R2

/-- The same-sign half of the adjacent nearest-integer law. -/
def H1 : Prop :=
  ∀ (n s1 s2 ev1 od1 ev2 od2 : ℕ),
    3 ≤ n →
    collatzSteps n = some s1 →
    collatzSteps (n + 1) = some s2 →
    ev1 = ((Finset.range s1).filter (fun i => collatzStep^[i] n % 2 = 0)).card →
    od1 = s1 - ev1 →
    ev2 = ((Finset.range s2).filter (fun i => collatzStep^[i] (n + 1) % 2 = 0)).card →
    od2 = s2 - ev2 →
    ((od1 : ℤ) - (od2 : ℤ) = 0 → (ev1 : ℤ) - (ev2 : ℤ) = 0) ∧
    (0 < (od1 : ℤ) - (od2 : ℤ) → 0 < (ev1 : ℤ) - (ev2 : ℤ)) ∧
    ((od1 : ℤ) - (od2 : ℤ) < 0 → (ev1 : ℤ) - (ev2 : ℤ) < 0)

/-- The concrete base values. -/
def H2 : Prop := OeisA153330.a 1 = some 1 ∧ OeisA153330.a 2 = some 6

theorem exists_steps {n : ℕ} {m : ℤ} (hn : 0 < n) (ha : a n = some m) :
    ∃ s1 s2 : ℕ, collatzSteps n = some s1 ∧ collatzSteps (n + 1) = some s2 ∧
      m = (s2 : ℤ) - (s1 : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  rw [OeisA153330.a, if_neg hn0] at ha
  cases h1 : collatzSteps n with
  | none => rw [h1] at ha; simp at ha
  | some s1 =>
    cases h2 : collatzSteps (n + 1) with
    | none => rw [h2] at ha; simp at ha
    | some s2 =>
      refine ⟨s1, s2, rfl, rfl, ?_⟩
      rw [h1, h2] at ha
      simpa using ha.symm

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture2_R1.H1 := by
  intro law base
  ext n
  simp only [OeisA153330.indices, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, ha⟩
    by_cases hn3 : 3 ≤ n
    · exfalso
      obtain ⟨s1, s2, hs1, hs2, hm⟩ := exists_steps (by omega) ha
      let ev1 : ℕ := ((Finset.range s1).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let od1 : ℕ := s1 - ev1
      let ev2 : ℕ := ((Finset.range s2).filter (fun i => collatzStep^[i] (n + 1) % 2 = 0)).card
      let od2 : ℕ := s2 - ev2
      have hle1 : ev1 ≤ s1 := by
        dsimp [ev1]
        simpa using Finset.card_filter_le (Finset.range s1) (fun i => collatzStep^[i] n % 2 = 0)
      have hle2 : ev2 ≤ s2 := by
        dsimp [ev2]
        simpa using Finset.card_filter_le (Finset.range s2)
          (fun i => collatzStep^[i] (n + 1) % 2 = 0)
      have hsum1 : ev1 + od1 = s1 := by omega
      have hsum2 : ev2 + od2 = s2 := by omega
      have hlaw := law n s1 s2 ev1 od1 ev2 od2 hn3 hs1 hs2 rfl rfl rfl rfl
      have hsum : ((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ)) = -1 := by
        omega
      rcases lt_trichotomy ((od1 : ℤ) - (od2 : ℤ)) 0 with hneg | hzero | hpos
      · have h := hlaw.2.2 hneg; omega
      · have h := hlaw.1 hzero; omega
      · have h := hlaw.2.1 hpos; omega
    · interval_cases n
      · rfl
      · rw [base.2] at ha
        injection ha with h
        omega
  · rintro rfl
    exact ⟨by norm_num, base.1⟩

end OMA.R_OeisA153330_conjecture2_R1_H1_R2
