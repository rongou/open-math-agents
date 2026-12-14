import OMAReductions.R_oeis_a380317_R1
import Mathlib

namespace OMA.P_oeis_a380317_R1_H1

open OMA.S_oeis_a380317

private def nextBlock (len v r : ℕ) : List ℕ :=
  (List.range len).map (fun k => if r % 2 = 0 then v + k + 1 else v)

private def L : ℕ → List ℕ
  | 0 => [1, 2]
  | t + 1 => L t ++ nextBlock ((L t).getD (t + 1) 1) ((L t).getD ((L t).length - 1) 1) (t + 1)

private lemma nextBlock_length (len v r : ℕ) : (nextBlock len v r).length = len := by
  simp [nextBlock]

private lemma nextBlock_pos {len v r : ℕ} (hv : 1 ≤ v) :
    ∀ x ∈ nextBlock len v r, 1 ≤ x := by
  intro x hx
  simp only [nextBlock, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨k, _, rfl⟩
  split_ifs <;> omega

private lemma L_pos (t : ℕ) : ∀ x ∈ L t, 1 ≤ x := by
  induction t with
  | zero =>
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  | succ t ih =>
    intro x hx
    simp only [L, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · apply nextBlock_pos _ x hx
      by_cases h : (L t).length - 1 < (L t).length
      · rw [List.getD_eq_getElem _ _ h]
        exact ih _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

private lemma L_getD_pos (t n : ℕ) : 1 ≤ (L t).getD n 1 := by
  by_cases h : n < (L t).length
  · rw [List.getD_eq_getElem _ _ h]
    exact L_pos t _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

private lemma L_length_ge (t : ℕ) : t + 2 ≤ (L t).length := by
  induction t with
  | zero => simp [L]
  | succ t ih =>
    simp only [L, List.length_append, nextBlock_length]
    have hpos := L_getD_pos t (t + 1)
    omega

private lemma L_prefix_succ (t : ℕ) : L t <+: L (t + 1) :=
  List.prefix_append (L t) _

private lemma L_prefix_le {t t' : ℕ} (h : t ≤ t') : L t <+: L t' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (L_prefix_succ _)

private lemma L_getD_of_prefix {l₁ l₂ : List ℕ} (hp : l₁ <+: l₂) {n : ℕ}
    (hn : n < l₁.length) : l₂.getD n 1 = l₁.getD n 1 := by
  rcases hp with ⟨s, rfl⟩
  have hn2 : n < (l₁ ++ s).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ hn2, List.getElem_append_left hn]

private def b0 (n : ℕ) : ℕ := (L n).getD n 1

private lemma b0_eq_L_getD {t n : ℕ} (hn : n < (L t).length) :
    (L t).getD n 1 = b0 n := by
  unfold b0
  have hn' : n < (L n).length := by have := L_length_ge n; omega
  have h1 := L_getD_of_prefix (L_prefix_le (le_max_left t n)) hn
  have h2 := L_getD_of_prefix (L_prefix_le (le_max_right t n)) hn'
  exact h1.symm.trans h2

private lemma b0_pos (n : ℕ) : 0 < b0 n := by
  have := L_getD_pos n n
  unfold b0
  omega

private lemma b0_zero : b0 0 = 1 := rfl

private lemma b0_one : b0 1 = 2 := by
  have h : 1 < (L 0).length := by simp [L]
  rw [← b0_eq_L_getD h]
  rfl

private lemma L_length_eq (t : ℕ) : (L t).length = runStart b0 (t + 1) + 1 := by
  induction t with
  | zero =>
    simp [L, runStart, b0_zero]
  | succ t ih =>
    simp only [L, List.length_append, nextBlock_length]
    have hlt : t + 1 < (L t).length := by have := L_length_ge t; omega
    have hstep : runStart b0 (t + 1 + 1) = runStart b0 (t + 1) + b0 (t + 1) := by
      simp [runStart, Finset.sum_range_succ]
    rw [b0_eq_L_getD hlt, ih, hstep]
    omega

private lemma L_last_eq (t : ℕ) :
    (L t).getD ((L t).length - 1) 1 = b0 (runStart b0 (t + 1)) := by
  have hlen := L_length_eq t
  have hsub : (L t).length - 1 = runStart b0 (t + 1) := by omega
  have hidx : runStart b0 (t + 1) < (L t).length := by omega
  rw [hsub]
  exact b0_eq_L_getD hidx

private lemma b0_block_elem (t k : ℕ) (hk : k < b0 (t + 1)) :
    b0 (runStart b0 (t + 1) + 1 + k) =
      if (t + 1) % 2 = 0 then b0 (runStart b0 (t + 1)) + k + 1 else b0 (runStart b0 (t + 1)) := by
  have hlen : (L t).length = runStart b0 (t + 1) + 1 := L_length_eq t
  have hlt_t : t + 1 < (L t).length := by have := L_length_ge t; omega
  have hget : (L t).getD (t + 1) 1 = b0 (t + 1) := b0_eq_L_getD hlt_t
  have hlast : (L t).getD ((L t).length - 1) 1 = b0 (runStart b0 (t + 1)) := L_last_eq t
  have hlt : runStart b0 (t + 1) + 1 + k < (L (t + 1)).length := by
    simp only [L, List.length_append, nextBlock_length, hlen, hget]
    omega
  rw [← b0_eq_L_getD hlt, List.getD_eq_getElem _ _ hlt]
  simp only [L, hget, hlast]
  rw [List.getElem_append_right (by omega)]
  have hsub : runStart b0 (t + 1) + 1 + k - (L t).length = k := by omega
  simp only [hsub, nextBlock, List.getElem_map, List.getElem_range]

private lemma firstDifference_b0 (i j : ℕ) (hj : j < b0 i) :
    firstDifference b0 (runStart b0 i + j) = if i % 2 = 0 then (1 : ℤ) else 0 := by
  cases i with
  | zero =>
    have hj0 : j = 0 := by rw [b0_zero] at hj; omega
    subst hj0
    simp [firstDifference, runStart, b0_zero, b0_one]
  | succ t =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, firstDifference]
      have h0 := b0_block_elem t 0 hj
      simp only [Nat.add_zero] at h0
      rw [h0]
      split_ifs <;> omega
    | succ m =>
      unfold firstDifference
      have hm : m < b0 (t + 1) := by omega
      have h1 := b0_block_elem t (m + 1) hj
      have h0 := b0_block_elem t m hm
      have heq1 : runStart b0 (t + 1) + (m + 1) + 1 = runStart b0 (t + 1) + 1 + (m + 1) := by omega
      have heq0 : runStart b0 (t + 1) + (m + 1) = runStart b0 (t + 1) + 1 + m := by omega
      rw [heq1, heq0, h1, h0]
      split_ifs <;> omega

private lemma hasOwnRunLengths_b0 : HasOwnRunLengths b0 := by
  refine ⟨b0_pos, fun i => ⟨fun j hj => ?_, ?_⟩⟩
  · have h1 := firstDifference_b0 i j hj
    have h0 := firstDifference_b0 i 0 (b0_pos i)
    simp only [Nat.add_zero] at h0
    rw [h1, h0]
  · have h1 := firstDifference_b0 (i + 1) 0 (b0_pos (i + 1))
    have h0 := firstDifference_b0 i 0 (b0_pos i)
    simp only [Nat.add_zero] at h1 h0
    rw [h1, h0]
    split_ifs <;> omega

section Greedy

open Classical

private def Ext (p : List ℕ) : Prop :=
  ∃ b : ℕ → ℕ, HasOwnRunLengths b ∧ ∀ k (hk : k < p.length), b k = p[k]

private lemma ext_nil : Ext [] :=
  ⟨b0, hasOwnRunLengths_b0, fun _ hk => by simp at hk⟩

private lemma exists_next {p : List ℕ} (hp : Ext p) : ∃ x : ℕ, Ext (p ++ [x]) := by
  obtain ⟨b, hb, hbp⟩ := hp
  refine ⟨b p.length, b, hb, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  by_cases h : k < p.length
  · rw [List.getElem_append_left h]
    exact hbp k h
  · have hk' : k = p.length := by omega
    subst hk'
    simp

private noncomputable def nextVal (p : List ℕ) (hp : Ext p) : ℕ :=
  Nat.find (exists_next hp)

private noncomputable def pref : (n : ℕ) → {p : List ℕ // p.length = n ∧ Ext p}
  | 0 => ⟨[], rfl, ext_nil⟩
  | n + 1 =>
    ⟨(pref n).1 ++ [nextVal (pref n).1 (pref n).2.2],
      by simp [(pref n).2.1],
      Nat.find_spec (exists_next (pref n).2.2)⟩

private lemma pref_getElem_eq {k n : ℕ} (hkn : k < n) :
    (pref n).1[k]'(by rw [(pref n).2.1]; exact hkn) =
      (pref (k + 1)).1[k]'(by rw [(pref (k + 1)).2.1]; omega) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm
      rfl
    · have hlt : k < m := by omega
      have hlen : k < (pref m).1.length := by rw [(pref m).2.1]; exact hlt
      simp only [pref]
      rw [List.getElem_append_left hlen]
      exact ih hlt

private noncomputable def a (k : ℕ) : ℕ :=
  (pref (k + 1)).1[k]'(by rw [(pref (k + 1)).2.1]; omega)

private lemma a_eq_nextVal (k : ℕ) : a k = nextVal (pref k).1 (pref k).2.2 := by
  unfold a
  simp only [pref]
  have hlen : (pref k).1.length = k := (pref k).2.1
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

private lemma exists_agree (N : ℕ) :
    ∃ b : ℕ → ℕ, HasOwnRunLengths b ∧ ∀ k < N, b k = a k := by
  obtain ⟨b, hb, hbp⟩ := (pref N).2.2
  refine ⟨b, hb, fun k hk => ?_⟩
  have hk' : k < (pref N).1.length := by rw [(pref N).2.1]; exact hk
  rw [hbp k hk']
  exact pref_getElem_eq hk

private lemma hasOwnRunLengths_a : HasOwnRunLengths a := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨b, hb, hba⟩ := exists_agree (i + 1)
    rw [← hba i (by omega)]
    exact hb.1 i
  · let N := max (i + 2) (runStart a (i + 1) + 2)
    obtain ⟨b, hb, hba⟩ := exists_agree N
    have hbi : b i = a i := hba i (by omega)
    have hrs : runStart b i = runStart a i := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      exact hba j (by omega)
    have hrs1 : runStart b (i + 1) = runStart a (i + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      exact hba j (by omega)
    have hfd : ∀ m ≤ runStart a (i + 1), firstDifference a m = firstDifference b m := by
      intro m hm
      unfold firstDifference
      rw [hba (m + 1) (by omega), hba m (by omega)]
    have hstep : runStart a (i + 1) = runStart a i + a i := by
      simp [runStart, Finset.sum_range_succ]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hfd (runStart a i + j) (by omega), hfd (runStart a i) (by omega), ← hrs]
      exact (hb.2 i).1 j (by omega)
    · rw [hfd (runStart a (i + 1)) (le_refl _), hfd (runStart a i) (by omega), ← hrs1, ← hrs]
      exact (hb.2 i).2

private lemma isA380317_a : IsA380317 a := by
  refine ⟨hasOwnRunLengths_a, fun b hb => ?_⟩
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    have hex : ∃ k, a k ≠ b k := Function.ne_iff.mp hab
    let i := Nat.find hex
    have hlt_eq : ∀ j < i, a j = b j := by
      intro j hj
      by_contra hne
      exact Nat.find_min hex hj hne
    have hne : a i ≠ b i := Nat.find_spec hex
    have hext : Ext ((pref i).1 ++ [b i]) := by
      refine ⟨b, hb, fun k hk => ?_⟩
      have hlen : (pref i).1.length = i := (pref i).2.1
      simp only [List.length_append, List.length_singleton, hlen] at hk
      by_cases hki : k < i
      · rw [List.getElem_append_left (by omega)]
        rw [← hlt_eq k hki]
        exact (pref_getElem_eq hki).symm
      · have hkeq : k = i := by omega
        subst hkeq
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
    have hle : a i ≤ b i := by
      rw [a_eq_nextVal i]
      exact Nat.find_min' (exists_next (pref i).2.2) hext
    exact ⟨i, hlt_eq, by omega⟩

end Greedy

end OMA.P_oeis_a380317_R1_H1

theorem OMA.solution : OMA.R_oeis_a380317_R1.H1 := by
  exact ⟨OMA.P_oeis_a380317_R1_H1.a, OMA.P_oeis_a380317_R1_H1.isA380317_a⟩
