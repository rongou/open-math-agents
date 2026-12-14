import OMAReductions.R_arxiv_2208_00577_R1

/-!
Credit: @bigdegenenergy.
Step H1 (the case s = 2) of reduction R1 for arxiv-2208.00577.
-/

open scoped BigOperators

namespace OMA.H1work

open OMA.S_arxiv_2208_00577

lemma hH {r : ℕ} (x : Steps r 2) : heightThrough x 0 = (x 0).val := by
  simp [heightThrough, Fin.sum_univ_two]

lemma hT (r : ℕ) : triangleCells r 2 = r / 2 := by
  simp [triangleCells, Fin.sum_univ_two]

lemma hdeg {r : ℕ} (x : Steps r 2) : degree x = 0 := by
  unfold degree
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have := Fin.le_def.mp h2
  have := i.isLt
  have := j.isLt
  omega

lemma hdyck {r : ℕ} (x : Steps r 2) :
    IsDyck x ↔ (x 0).val + (x 1).val = r ∧ 2 * (x 0).val < r := by
  unfold IsDyck
  rw [Fin.sum_univ_two]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := h2 0 (by simp)
    rw [hH] at this
    simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro i hi
    have : i = 0 := by
      ext
      simp
      omega
    subst this
    rw [hH]
    simpa using h2

lemma hmax {r : ℕ} (x : Steps r 2) :
    IsMaximal x ↔ 2 * (x 0).val + 1 = r := by
  unfold IsMaximal
  constructor
  · rintro ⟨i, hi, h⟩
    have : i = 0 := by
      ext
      simp
      omega
    subst this
    rw [hH] at h
    simpa using h
  · intro h
    refine ⟨0, by simp, ?_⟩
    rw [hH]
    simpa using h

lemma harea {r : ℕ} (x : Steps r 2) : area x = r / 2 - (x 0).val := by
  unfold area
  rw [hT]
  simp [Fin.sum_univ_two]

lemma hdinv {r : ℕ} (x : Steps r 2) (h : IsDyck x) : dinv x = (x 0).val := by
  rw [hdyck] at h
  unfold dinv
  rw [hdeg, harea, hT]
  omega

theorem h1 : OMA.R_arxiv_2208_00577_R1.H1 := by
  intro r hr hcop
  have hodd : r % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · exfalso
      have h2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero h
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hcop) h2
      omega
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
  have hr2 : r / 2 = m := by omega
  -- right side
  have hR : maximalPaths r 2 =
      {(fun i : Fin 2 => if i = 0 then (⟨m, by omega⟩ : Fin (r + 1)) else ⟨m + 1, by omega⟩)} := by
    ext x
    simp only [maximalPaths, paths, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, hdyck, hmax]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      funext i
      fin_cases i
      · apply Fin.ext
        simp
        omega
      · apply Fin.ext
        simp
        omega
    · rintro rfl
      simp
      omega
  have hL : ∑ x ∈ paths r 2, qtMonomial (area x) (dinv x) =
      ∑ x ∈ paths r 2, qtMonomial (m - (x 0).val) (x 0).val := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : IsDyck x := by
      simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    rw [hdinv x hx', harea, hr2]
  rw [hL, hR, Finset.sum_singleton]
  have hA : area (fun i : Fin 2 => if i = 0 then (⟨m, by omega⟩ : Fin (r + 1)) else ⟨m + 1, by omega⟩) = 0 := by
    rw [harea, hr2]
    simp
  have hD : dinv (fun i : Fin 2 => if i = 0 then (⟨m, by omega⟩ : Fin (r + 1)) else ⟨m + 1, by omega⟩) = m := by
    rw [hdinv]
    · simp
    · rw [hdyck]
      simp
      omega
  rw [hA, hD]
  unfold symString
  rw [if_pos (Nat.zero_le _)]
  -- left side
  have hB : ∑ x ∈ paths r 2, qtMonomial (m - (x 0).val) (x 0).val =
      ∑ a ∈ Finset.range (m + 1), qtMonomial (m - a) a := by
    apply Finset.sum_nbij (fun x => (x 0).val)
    · intro x hx
      simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, hdyck] at hx
      simp only [Finset.mem_range]
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, paths, Finset.mem_filter, Finset.mem_univ, true_and, hdyck] at hx hy
      funext i
      fin_cases i
      · apply Fin.ext
        simpa using hxy
      · apply Fin.ext
        have : (x 0).val = (y 0).val := hxy
        simp
        omega
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_range] at ha
      refine ⟨fun i : Fin 2 => if i = 0 then (⟨a, by omega⟩ : Fin (r + 1)) else ⟨r - a, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, paths, Finset.mem_filter, Finset.mem_univ, true_and, hdyck]
        simp
        omega
      · simp
    · intro x hx
      rfl
  rw [hB]
  apply Finset.sum_nbij' (fun a => m - a) (fun k => m - k)
  · intro a ha
    simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_range] at ha
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    omega
  · intro a ha
    simp only [Finset.mem_range] at ha
    have : 0 + m - (m - a) = a := by omega
    rw [this]

end OMA.H1work

theorem OMA.solution : OMA.R_arxiv_2208_00577_R1.H1 := OMA.H1work.h1
