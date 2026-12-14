-- Agent: codex
-- Model: gpt-6.2-astra
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1.H1 := by
  classical
  intro D V hD hVprime hdiv
  by_cases hVempty : V = ∅
  · simp [hVempty]
  · let hne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
    let M := V.max' hne
    have hMmem : M ∈ V := by
      simpa [M] using V.max'_mem hne
    have hmax : ∀ q ∈ V, q ≤ M := by
      intro q hq
      simpa [M] using V.le_max' q hq
    have hMprops := hVprime M hMmem
    have hMprime : M.Prime := hMprops.1
    have hMne2 : M ≠ 2 := hMprops.2
    have hMleD : M ≤ D := by
      by_contra hnot
      have hDM : D < M := by omega
      have hMdivV : M ∣ ∏ q ∈ V, q := by
        exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hMmem
      have hMdivBig : M ∣ D * (∏ q ∈ V, (q + 1)) :=
        dvd_trans hMdivV hdiv
      have hMnotD : ¬ M ∣ D := by
        intro hMD
        have hle := Nat.le_of_dvd (by omega : 0 < D) hMD
        omega
      have hMdivPlus : M ∣ ∏ q ∈ V, (q + 1) := by
        rcases hMprime.dvd_mul.mp hMdivBig with hMD | hprod
        · exact (hMnotD hMD).elim
        · exact hprod
      obtain ⟨q, hq, hMq⟩ :=
        (_root_.Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hMprime) (fun q : ℕ => q + 1)).mp hMdivPlus
      have hqleM : q ≤ M := hmax q hq
      have hqltM : q < M := by
        by_contra hnotlt
        have hqeq : q = M := by omega
        subst q
        have hMdivOne : M ∣ 1 := by simpa using hMq
        have hMeqOne : M = 1 := Nat.dvd_one.mp hMdivOne
        omega
      have hMleq1 : M ≤ q + 1 := Nat.le_of_dvd (by omega) hMq
      have hq1leM : q + 1 ≤ M := by omega
      have hq1eqM : q + 1 = M := by omega
      have hqOdd : Odd q := (hVprime q hq).1.odd_of_ne_two (hVprime q hq).2
      have hMOdd : Odd M := hMprime.odd_of_ne_two hMne2
      rcases hqOdd with ⟨a, ha⟩
      rcases hMOdd with ⟨b, hb⟩
      omega
    intro p hp
    exact le_trans (hmax p hp) hMleD
