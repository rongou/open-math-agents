import OMAReductions.R_mo_199797_R1

-- Reduction mo-199797.R1.H2.R1 of step mo-199797.R1.H2
-- Credit: @EN1AK

namespace OMA.R_mo_199797_R1_H2_R1

open OMA.S_mo_199797

/-- The finite-automaton part of the estimate.  If there is no accepted
one-letter word in the trimmed automaton then the original growth rate is
zero.  Otherwise it is at least one, and the two endpoint counts at the
sampling length bound it to the required additive precision. -/
def H1 : Prop := by
  classical
  exact ∀ (A : InputNFA) (k : ℕ), 2 ≤ k →
    let u := fun p : Fin A.stateCount =>
      (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
      (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
    let B : InputNFA :=
      { stateCount := A.stateCount
        alphabetSize := A.alphabetSize
        initial := fun p => decide (u p)
        final := fun p => decide (u p)
        transition := fun p a q => decide (A.transition p a q = true ∧
          ∃ w, Nonempty (A.toNFA.Path q p w)) }
    let m := 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1))
    (wordCount B 1 = 0 → growthRate A = 0) ∧
    (wordCount B 1 ≠ 0 →
      1 ≤ growthRate A ∧
      growthRate A - growthRate A / (2 * (k : ℝ)) ≤
        ((3 / 4 : ℝ) * wordCount B m) ^ (1 / (m : ℝ)) ∧
      ((5 / 4 : ℝ) * wordCount B m) ^ (1 / (m : ℝ)) ≤
        growthRate A + growthRate A / (2 * (k : ℝ)))

/-- Purely real error transfer.  Monotonicity of real powers turns the two
endpoint estimates into bounds for every intermediate estimate, and the
absolute-error assumption then gives the desired relative-error bound. -/
def H2 : Prop :=
  ∀ (k m : ℕ) (g w e z : ℝ), 2 ≤ k → 0 < m → 1 ≤ g → 0 ≤ w →
    g - g / (2 * (k : ℝ)) ≤ ((3 / 4 : ℝ) * w) ^ (1 / (m : ℝ)) →
    ((5 / 4 : ℝ) * w) ^ (1 / (m : ℝ)) ≤ g + g / (2 * (k : ℝ)) →
    (3 / 4 : ℝ) * w ≤ e → e ≤ (5 / 4 : ℝ) * w →
    |z - e ^ (1 / (m : ℝ))| ≤ 1 / (2 * (k : ℝ)) →
    |z - g| ≤ g / (k : ℝ)

theorem real_error_transfer : H2 := by
  intro k m g w e z hk hm hg hw hlow hhigh heL heU hz
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : 0 ≤ 1 / (m : ℝ) := by positivity
  have hlo0 : (0 : ℝ) ≤ (3 / 4 : ℝ) * w := by positivity
  have he0 : 0 ≤ e := hlo0.trans heL
  have hroot_lo : ((3 / 4 : ℝ) * w) ^ (1 / (m : ℝ)) ≤
      e ^ (1 / (m : ℝ)) := Real.rpow_le_rpow hlo0 heL hexp
  have hroot_hi : e ^ (1 / (m : ℝ)) ≤
      ((5 / 4 : ℝ) * w) ^ (1 / (m : ℝ)) := Real.rpow_le_rpow he0 heU hexp
  have hlo : g - g / (2 * (k : ℝ)) ≤ e ^ (1 / (m : ℝ)) :=
    hlow.trans hroot_lo
  have hhi : e ^ (1 / (m : ℝ)) ≤ g + g / (2 * (k : ℝ)) :=
    hroot_hi.trans hhigh
  have hkden : (0 : ℝ) < 2 * k := by positivity
  have hd : 1 / (2 * (k : ℝ)) ≤ g / (2 * (k : ℝ)) :=
    div_le_div_of_nonneg_right hg hkden.le
  have hnorm : g / (2 * (k : ℝ)) + g / (2 * (k : ℝ)) = g / (k : ℝ) := by
    field_simp
    ring
  rw [abs_le] at hz ⊢
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_mo_199797_R1.H2 := by
  classical
  intro hcount hreal A k hk
  let u := fun p : Fin A.stateCount =>
    (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
    (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
  let B : InputNFA :=
    { stateCount := A.stateCount
      alphabetSize := A.alphabetSize
      initial := fun p => decide (u p)
      final := fun p => decide (u p)
      transition := fun p a q => decide (A.transition p a q = true ∧
        ∃ w, Nonempty (A.toNFA.Path q p w)) }
  let m := 2*k*(1+2*A.stateCount+A.alphabetSize*(A.stateCount-1))
  change ∀ e z : ℝ, (if wordCount B 1 = 0 then z = 0 else
    (3 / 4 : ℝ) * wordCount B m ≤ e ∧
    e ≤ (5 / 4 : ℝ) * wordCount B m ∧
    |z - e ^ (1 / (m : ℝ))| ≤ 1 / (2 * (k : ℝ))) →
    |z - growthRate A| ≤ growthRate A / (k : ℝ)
  intro e z h
  obtain ⟨hzero, hpos⟩ := hcount A k hk
  dsimp only at hzero hpos
  by_cases hw : wordCount B 1 = 0
  · rw [if_pos hw] at h
    have hg : growthRate A = 0 := hzero hw
    subst z
    rw [hg]
    norm_num
  · rw [if_neg hw] at h
    obtain ⟨heL, heU, hz⟩ := h
    obtain ⟨hg, hlow, hhigh⟩ := hpos hw
    apply hreal k m (growthRate A) (wordCount B m : ℝ) e z hk
    · dsimp [m]
      positivity
    · exact hg
    · positivity
    · exact hlow
    · exact hhigh
    · exact heL
    · exact heU
    · exact hz

end OMA.R_mo_199797_R1_H2_R1
