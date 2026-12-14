-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1

/-! Halving the even members of each dyadic shell gives a weighted recurrence. -/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H1

open Classical

private def shell (j : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ j) (2 ^ (j + 1))

private noncomputable def selected (S : ℕ → Prop) (j : ℕ) : Finset ℕ :=
  @Finset.filter ℕ S (fun _ => Classical.propDecidable _) (shell j)

private noncomputable def oddSelected (S : ℕ → Prop) (j : ℕ) : Finset ℕ :=
  selected (fun n => Odd n ∧ S n) j

private lemma mem_selected {S : ℕ → Prop} {j n : ℕ} :
    n ∈ selected S j ↔ n ∈ shell j ∧ S n := by
  simp only [selected, Finset.mem_filter]

private lemma initial (S : ℕ → Prop) : selected S 0 = oddSelected S 0 := by
  ext n
  simp only [oddSelected, selected, shell, Finset.mem_filter, Finset.mem_Ico]
  norm_num
  intro hl hu _
  have heq : n = 1 := by omega
  subst n
  decide

private lemma card_step (S : ℕ → Prop)
    (hhalve : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) (j : ℕ) :
    (selected S (j + 1)).card ≤ (oddSelected S (j + 1)).card + (selected S j).card := by
  let upper := selected S (j + 1)
  have hpartition := Finset.card_filter_add_card_filter_not (s := upper) (fun n => Odd n)
  have hodd : upper.filter Odd = oddSelected S (j + 1) := by
    ext n
    simp only [upper, oddSelected, selected, Finset.mem_filter]
    tauto
  rw [hodd] at hpartition
  have heven : (upper.filter (fun n => ¬Odd n)).card ≤ (selected S j).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n / 2)
    · intro n hn
      obtain ⟨hnUpper, hnOdd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      obtain ⟨hnShell, hnS⟩ := mem_selected.mp hnUpper
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnOdd)
      have hbounds := Finset.mem_Ico.mp hnShell
      change 2 ^ (j + 1) ≤ n ∧ n < 2 ^ (j + 1 + 1) at hbounds
      rw [show (2 : ℕ) ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 from pow_succ _ _,
        pow_succ (2 : ℕ) j] at hbounds
      have hpos : 0 < (2 : ℕ) ^ j := by positivity
      have hmem : k ∈ shell j := by
        apply Finset.mem_Ico.mpr
        rw [pow_succ]
        omega
      have hkS : S k := hhalve k (by omega) (by simpa only [← hk] using hnS)
      have hdiv : n / 2 = k := by omega
      change n / 2 ∈ selected S j
      rw [hdiv]
      exact mem_selected.mpr ⟨hmem, hkS⟩
    · intro n hn m hm heq
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2)
      obtain ⟨l, hl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2)
      dsimp at heq
      omega
  rw [← hpartition]
  exact Nat.add_le_add_left heven _

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1.H1 := by
  intro S K hhalve
  let F (j : ℕ) : ℚ := (selected S j).card / (2 ^ j : ℚ)
  let O (j : ℕ) : ℚ := (oddSelected S j).card / (2 ^ j : ℚ)
  change ∑ j ∈ Finset.range K, F j ≤ 2 * ∑ j ∈ Finset.range K, O j
  have hzero : F 0 = O 0 := by simp [F, O, initial]
  have hstep (j : ℕ) : 2 * F (j + 1) ≤ 2 * O (j + 1) + F j := by
    have hcard : ((selected S (j + 1)).card : ℚ) ≤
        ((oddSelected S (j + 1)).card : ℚ) + ((selected S j).card : ℚ) := by
      exact_mod_cast card_step S hhalve j
    have hweighted : F (j + 1) ≤ O (j + 1) + F j / 2 := by
      calc
        F (j + 1) ≤
            (((oddSelected S (j + 1)).card : ℚ) + ((selected S j).card : ℚ)) /
              (2 ^ (j + 1) : ℚ) :=
          div_le_div_of_nonneg_right hcard (by positivity)
        _ = O (j + 1) + F j / 2 := by simp only [F, O, add_div, div_div, pow_succ]
    linarith only [hweighted]
  -- Keeping the last shell on the left absorbs the even contribution of the next shell.
  have hsum (k : ℕ) :
      (∑ j ∈ Finset.range (k + 1), F j) + F k ≤ 2 * ∑ j ∈ Finset.range (k + 1), O j := by
    induction k with
    | zero =>
      change (∑ j ∈ Finset.range 1, F j) + F 0 ≤ 2 * ∑ j ∈ Finset.range 1, O j
      simp only [Finset.sum_range_one]
      linarith only [hzero]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := O)]
      linarith only [ih, hstep k]
  cases K with
  | zero => simp
  | succ k =>
    have hnonneg : 0 ≤ F k := by dsimp [F]; positivity
    exact (le_add_of_nonneg_right hnonneg).trans (hsum k)
