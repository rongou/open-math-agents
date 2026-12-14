import OMAReductions.R_OeisA153330_conjecture4_R1

/-!
# A153330 H1: the gap exclusion from the adjacent ratio law

The Hexagon Math paper `2611.00033` proves the adjacent nearest-integer law for Collatz
operation counts.  With `e = E(n) - E(n+1)` and `q = O(n) - O(n+1)`, the law gives
`e = nint(q log_2 3)` and `3/2 ≤ e/q ≤ 2` with the same sign, and `q = 0 -> e = 0`.
Since `a(n) = -(e + q)`, the exclusion of the eleven Frobenius gaps follows in two cases:
for `|q| >= 11`, `|e + q| >= (5/2)|q| >= 28`; for `|q| <= 10`, the nearest-integer table gives
the finite set `{0, 3, 5, 8, 10, 13, 16, 18, 21, 23, 26}`.

This reduction isolates the paper's ratio law and the finite table.  The main proof is pure
integer arithmetic and is complete.
-/

open OeisA153330

namespace OMA.R_OeisA153330_conjecture4_R1_H1_R1

/-- The adjacent ratio law, with the even/odd counts passed explicitly. -/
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
    (0 < (od1 : ℤ) - (od2 : ℤ) →
      0 < (ev1 : ℤ) - (ev2 : ℤ) ∧
        3 * ((od1 : ℤ) - (od2 : ℤ)) ≤ 2 * ((ev1 : ℤ) - (ev2 : ℤ)) ∧
        (ev1 : ℤ) - (ev2 : ℤ) ≤ 2 * ((od1 : ℤ) - (od2 : ℤ))) ∧
    ((od1 : ℤ) - (od2 : ℤ) < 0 →
      (ev1 : ℤ) - (ev2 : ℤ) < 0 ∧
        2 * ((ev1 : ℤ) - (ev2 : ℤ)) ≤ 3 * ((od1 : ℤ) - (od2 : ℤ)) ∧
        2 * ((od1 : ℤ) - (od2 : ℤ)) ≤ (ev1 : ℤ) - (ev2 : ℤ))

/-- The finite nearest-integer table for `1 ≤ |q| ≤ 10`. -/
def H2 : Prop :=
  ∀ (n s1 s2 ev1 od1 ev2 od2 : ℕ),
    3 ≤ n →
    collatzSteps n = some s1 →
    collatzSteps (n + 1) = some s2 →
    ev1 = ((Finset.range s1).filter (fun i => collatzStep^[i] n % 2 = 0)).card →
    od1 = s1 - ev1 →
    ev2 = ((Finset.range s2).filter (fun i => collatzStep^[i] (n + 1) % 2 = 0)).card →
    od2 = s2 - ev2 →
    ((od1 : ℤ) - (od2 : ℤ)).natAbs ≤ 10 →
      (((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ))).natAbs ∈
        ({0, 3, 5, 8, 10, 13, 16, 18, 21, 23, 26} : Finset ℕ)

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

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture4_R1.H1 := by
  intro law small n m hn ha
  obtain ⟨s1, s2, hs1, hs2, hm⟩ := exists_steps hn ha
  let ev1 : ℕ := ((Finset.range s1).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let od1 : ℕ := s1 - ev1
  let ev2 : ℕ := ((Finset.range s2).filter (fun i => collatzStep^[i] (n + 1) % 2 = 0)).card
  let od2 : ℕ := s2 - ev2
  have hle1 : ev1 ≤ s1 := by
    dsimp [ev1]
    simpa using Finset.card_filter_le (Finset.range s1) (fun i => collatzStep^[i] n % 2 = 0)
  have hle2 : ev2 ≤ s2 := by
    dsimp [ev2]
    simpa using Finset.card_filter_le (Finset.range s2) (fun i => collatzStep^[i] (n + 1) % 2 = 0)
  have hsum1 : ev1 + od1 = s1 := by omega
  have hsum2 : ev2 + od2 = s2 := by omega
  have hm' : m = -(((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ))) := by
    rw [hm]; omega
  by_cases hn3 : 3 ≤ n
  · have hlaw := law n s1 s2 ev1 od1 ev2 od2 hn3 hs1 hs2 rfl rfl rfl rfl
    by_cases hq : ((od1 : ℤ) - (od2 : ℤ)).natAbs ≤ 10
    · have hs := small n s1 s2 ev1 od1 ev2 od2 hn3 hs1 hs2 rfl rfl rfl rfl hq
      rw [hm', Int.natAbs_neg]
      intro hmem
      have hdisj : ∀ x ∈ ({0, 3, 5, 8, 10, 13, 16, 18, 21, 23, 26} : Finset ℕ),
          x ∉ ({2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 27} : Finset ℕ) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      exact hdisj _ hs hmem
    · have hq11 : 11 ≤ ((od1 : ℤ) - (od2 : ℤ)).natAbs := by omega
      have hqne : (od1 : ℤ) - (od2 : ℤ) ≠ 0 := by
        intro h0; rw [h0] at hq11; simp at hq11
      have hbound : 28 ≤ (((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ))).natAbs := by
        have hcast : (28 : ℤ) ≤
            ((((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ))).natAbs : ℤ) := by
          rcases lt_or_gt_of_ne hqne with hneg | hpos
          · have h := hlaw.2.2 hneg
            have hqle : (od1 : ℤ) - (od2 : ℤ) ≤ -11 := by
              have hn := Int.natAbs_of_nonneg (by omega : (0 : ℤ) ≤ -((od1 : ℤ) - (od2 : ℤ)))
              have hq11' := hq11
              have hna : (((od1 : ℤ) - (od2 : ℤ)).natAbs : ℤ) =
                  -((od1 : ℤ) - (od2 : ℤ)) := by
                have := Int.natAbs_of_nonneg (by omega : (0 : ℤ) ≤ -((od1 : ℤ) - (od2 : ℤ)))
                rw [Int.natAbs_neg] at this
                exact this
              omega
            have hlt : ((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ)) ≤ -28 := by
              have h1 : 2 * (((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ)))
                  ≤ 5 * ((od1 : ℤ) - (od2 : ℤ)) := by omega
              have h2 : 5 * ((od1 : ℤ) - (od2 : ℤ)) ≤ -55 := by omega
              omega
            rw [← Int.natAbs_neg (((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ)))]
            rw [Int.natAbs_of_nonneg (by omega :
              (0 : ℤ) ≤ -(((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ))))]
            omega
          · have h := hlaw.2.1 hpos
            have hqge : 11 ≤ (od1 : ℤ) - (od2 : ℤ) := by
              have hna : (((od1 : ℤ) - (od2 : ℤ)).natAbs : ℤ) = (od1 : ℤ) - (od2 : ℤ) :=
                Int.natAbs_of_nonneg (le_of_lt hpos)
              omega
            have hgt : 28 ≤ ((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ)) := by
              have h1 : 5 * ((od1 : ℤ) - (od2 : ℤ))
                  ≤ 2 * (((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ))) := by omega
              have h2 : 55 ≤ 5 * ((od1 : ℤ) - (od2 : ℤ)) := by omega
              omega
            rw [Int.natAbs_of_nonneg (by omega :
              (0 : ℤ) ≤ ((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ)))]
            omega
        exact_mod_cast hcast
      rw [hm', Int.natAbs_neg]
      intro hmem
      have hle : (((ev1 : ℤ) - (ev2 : ℤ)) + ((od1 : ℤ) - (od2 : ℤ))).natAbs ≤ 27 := by
        have hmax : ∀ x ∈ ({2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 27} : Finset ℕ), x ≤ 27 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide
        exact hmax _ hmem
      omega
  · interval_cases n
    · rw [OeisA153330.a_1] at ha
      injection ha with hm1
      subst hm1
      decide
    · rw [OeisA153330.a_2] at ha
      injection ha with hm2
      subst hm2
      decide

end OMA.R_OeisA153330_conjecture4_R1_H1_R1
