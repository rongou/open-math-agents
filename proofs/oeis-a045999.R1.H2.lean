import OMAReductions.R_oeis_a045999_R1

/-! Monotonicity of the binary run description from the first encoded word. -/

open OMA.S_oeis_a045999

private def changes (d : Bool) : List Bool → ℕ
  | [] => 0
  | c :: cs => (if c = d then 0 else 1) + changes c cs

private theorem scan_length (d odd : Bool) (cs : List Bool) :
    (scanRuns d odd cs).length = 2 * (changes d cs + 1) := by
  induction cs generalizing d odd with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = d
    · subst c
      simp [scanRuns, changes, ih]
    · simp [scanRuns, changes, h, ih]
      omega

private theorem scan_preserves_changes (d odd : Bool) (cs : List Bool) :
    ∃ tail, scanRuns d odd cs = d :: tail ∧ changes d cs ≤ changes d tail := by
  induction cs generalizing d odd with
  | nil => exact ⟨[odd], rfl, Nat.zero_le _⟩
  | cons c cs ih =>
    by_cases h : c = d
    · subst c
      simpa [scanRuns, changes] using ih d (!odd)
    · obtain ⟨tail, ht, hcount⟩ := ih c true
      refine ⟨odd :: c :: tail, by simp [scanRuns, h, ht], ?_⟩
      cases d <;> cases c <;> cases odd <;> simp_all [changes]

private theorem grows (w : List Bool) :
    (describe w).length ≤ (describe (describe w)).length := by
  cases hw : w.reverse with
  | nil => simp [describe, hw]
  | cons d cs =>
    obtain ⟨tail, ht, hcount⟩ := scan_preserves_changes d true cs
    have hw' : describe w = (scanRuns d true cs).reverse := by simp [describe, hw]
    have hw'' : (describe w).reverse = d :: tail := by simp [hw', ht]
    have hnext : describe (describe w) = (scanRuns d true tail).reverse := by
      rw [describe, hw'']
    rw [hnext, hw', List.length_reverse, List.length_reverse, scan_length, scan_length]
    omega

theorem OMA.solution : OMA.R_oeis_a045999_R1.H2 := by
  apply monotone_nat_of_le_succ
  intro t
  exact grows (word t)
