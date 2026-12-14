import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3.H3 states the same proposition as OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H3,
-- solved in proofs/Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H3.lean (LTS 7cda6cf). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7cda6cfd8035245d6149bb54f9b72fc3f6f2041f/proofs/Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H3.lean (via LTS Wiki)

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3.H3 := by
  intro k n p m hp hkn hkp hbound
  classical
  let s := (range (k + 1)).filter fun i => p ∣ n - i
  have hcard : s.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    have hi' := mem_filter.mp hi
    have hj' := mem_filter.mp hj
    by_contra hne
    have hdiff : i < j ∨ j < i := by omega
    rcases hdiff with hlt | hlt
    · have hd : p ∣ j - i := by
        have hjn : j ≤ n := by
          have : j < k + 1 := mem_range.mp hj'.1
          omega
        have hrepr : n - i = (n - j) + (j - i) := by
          calc
            n - i = n - j + j - i := by rw [Nat.sub_add_cancel hjn]
            _ = (n - j) + (j - i) := Nat.add_sub_assoc (le_of_lt hlt) _
        have hsub : (n - i) - (n - j) = j - i := by
          rw [hrepr, Nat.add_sub_cancel_left]
        have hd0 : p ∣ (n - i) - (n - j) := Nat.dvd_sub hi'.2 hj'.2
        rwa [hsub] at hd0
      have : j < k + 1 := mem_range.mp hj'.1
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < j - i) (by omega : j - i < p) hd
    · have hd : p ∣ i - j := by
        have hin : i ≤ n := by
          have : i < k + 1 := mem_range.mp hi'.1
          omega
        have hrepr : n - j = (n - i) + (i - j) := by
          calc
            n - j = n - i + i - j := by rw [Nat.sub_add_cancel hin]
            _ = (n - i) + (i - j) := Nat.add_sub_assoc (le_of_lt hlt) _
        have hsub : (n - j) - (n - i) = i - j := by
          rw [hrepr, Nat.add_sub_cancel_left]
        have hd0 : p ∣ (n - j) - (n - i) := Nat.dvd_sub hj'.2 hi'.2
        rwa [hsub] at hd0
      have : i < k + 1 := mem_range.mp hi'.1
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < i - j) (by omega : i - j < p) hd
  by_cases hempty : s.card = 0
  · have hs : s = ∅ := card_eq_zero.mp hempty
    have h0 : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
      intro i hi
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      have : i ∈ s := mem_filter.mpr ⟨hi, hd⟩
      simp [hs] at this
    simp [sum_eq_zero h0]
  · have hcard1 : s.card = 1 := by omega
    obtain ⟨i, hi⟩ := card_eq_one.mp hcard1
    have hi_mem : i ∈ range (k + 1) := by
      have : i ∈ s := by rw [hi]; exact mem_singleton_self i
      exact (mem_filter.mp this).1
    have hsum : ∑ j ∈ range (k + 1), padicValNat p (n - j) = padicValNat p (n - i) := by
      refine sum_eq_single i ?_ ?_
      · intro j hj hne
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        have : j ∈ s := mem_filter.mpr ⟨hj, hd⟩
        rw [hi] at this
        exact hne (mem_singleton.mp this)
      · intro hnot
        exact (hnot hi_mem).elim
    rw [hsum]
    have hik : i ≤ k := by
      have : i < k + 1 := mem_range.mp hi_mem
      omega
    have hdvd : p ∣ n - i := by
      have : i ∈ s := by rw [hi]; exact mem_singleton_self i
      exact (mem_filter.mp this).2
    exact hbound i hik hdvd
