import OMAStatements.S_arxiv_1809_08330
import Mathlib

open OMA.S_arxiv_1809_08330 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  intro n p hp α hα i
  dsimp only
  have hn : 0 < n := Fin.pos i
  have hthr_nonneg : ∀ k : ℕ, 0 ≤ threshold n α k := fun k => by
    unfold threshold
    have := hα.1
    positivity
  have hthr_mono : ∀ k k' : ℕ, k ≤ k' → threshold n α k ≤ threshold n α k' := by
    intro k k' h
    unfold threshold
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hα.1.le) (Nat.cast_nonneg _)
  have hcnt_mono : ∀ (q : Fin n → ℝ) (t t' : ℝ), t ≤ t' →
      (below q t).card ≤ (below q t').card := fun q t t' h =>
    Finset.card_le_card fun j hj => by
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      linarith
  set p' := Function.update p i 0 with hp'
  have hbelow_le : ∀ t, p i ≤ t → (below p' t).card = (below p t).card := by
    intro t ht
    congr 1
    ext j
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, hp']
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      constructor <;> intro <;> linarith [(hp j).1]
    · rw [Function.update_of_ne hj]
  have hbelow_gt : ∀ t, 0 ≤ t → t < p i → (below p' t).card = (below p t).card + 1 := by
    intro t h0 ht
    have e : below p' t = insert i (below p t) := by
      ext j
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, hp', Finset.mem_insert]
      by_cases hj : j = i
      · subst hj
        simp [h0]
      · simp [Function.update_of_ne hj, hj]
    rw [e, Finset.card_insert_of_notMem]
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact ht
  have hmem : ∀ (q : Fin n → ℝ) k, k ∈ eligible q α ↔
      k < n + 1 ∧ k ≤ (below q (threshold n α k)).card := by
    intro q k
    simp [eligible]
  set r := rejectionCount p α with hrdef
  set r0 := rejectionCount p' α with hr0def
  have hr : r ∈ eligible p α := by rw [hrdef]; unfold rejectionCount; exact Finset.max'_mem _ _
  have hr0 : r0 ∈ eligible p' α := by
    rw [hr0def]; unfold rejectionCount; exact Finset.max'_mem _ _
  have hle : ∀ k ∈ eligible p α, k ≤ r := fun k hk => by
    rw [hrdef]; unfold rejectionCount; exact Finset.le_max' _ k hk
  have hle0 : ∀ k ∈ eligible p' α, k ≤ r0 := fun k hk => by
    rw [hr0def]; unfold rejectionCount; exact Finset.le_max' _ k hk
  by_cases hc : p i ≤ threshold n α r
  · have hrr : r0 = r := by
      apply le_antisymm
      · by_contra hlt
        push_neg at hlt
        apply not_le.2 hlt
        apply hle
        rw [hmem] at hr0 ⊢
        refine ⟨hr0.1, ?_⟩
        rw [← hbelow_le _ (hc.trans (hthr_mono _ _ hlt.le))]
        exact hr0.2
      · apply hle0
        rw [hmem] at hr ⊢
        refine ⟨hr.1, ?_⟩
        rw [hbelow_le _ hc]
        exact hr.2
    rw [hrr]
    simp [hc]
  · have hgt : threshold n α r < p i := not_le.1 hc
    have hA : ¬ p i ≤ threshold n α r0 := by
      intro h0
      have hmemr0 : r0 ∈ eligible p α := by
        rw [hmem] at hr0 ⊢
        exact ⟨hr0.1, by rw [← hbelow_le _ h0]; exact hr0.2⟩
      exact hc (h0.trans (hthr_mono _ _ (hle _ hmemr0)))
    have hne : r0 ≠ r := by
      have h1 : r + 1 ∈ eligible p' α := by
        rw [hmem] at hr ⊢
        have hcard := hbelow_gt _ (hthr_nonneg r) hgt
        have hm := hcnt_mono p' _ _ (hthr_mono r (r + 1) (Nat.le_succ r))
        have hb : (below p' (threshold n α (r + 1))).card ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        omega
      have := hle0 _ h1
      omega
    simp [hc, hA, hne]
