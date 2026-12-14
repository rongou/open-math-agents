import OMAStatements.S_arxiv_2103_01040

namespace Arxiv210301040

open Finset OMA.S_arxiv_2103_01040
open scoped Classical

private def contributes (s : Finset ℕ) (i j : ℕ) : Prop :=
  j ∈ s ∧ i ∈ s ∧ ∃ k ∈ s, i < k

/-- Removing the largest exponent above `j` accounts for the subtraction in `alpha`. -/
private lemma card_nonmaximal_above (s : Finset ℕ) (j : ℕ) :
    ((s.filter fun i => j < i ∧ ∃ k ∈ s, i < k).card) =
      (s.filter fun i => j < i).card - 1 := by
  let t := s.filter fun i => j < i
  change _ = t.card - 1
  by_cases ht : t.Nonempty
  · have hm := t.max'_mem ht
    have hm' : t.max' ht ∈ s := (mem_filter.mp hm).1
    have he : (s.filter fun i => j < i ∧ ∃ k ∈ s, i < k) = t.erase (t.max' ht) := by
      ext i
      simp only [mem_filter, mem_erase, t]
      constructor
      · rintro ⟨his, hji, k, hks, hik⟩
        refine ⟨?_, his, hji⟩
        have hkt : k ∈ t := mem_filter.mpr ⟨hks, hji.trans hik⟩
        exact ne_of_lt (hik.trans_le (t.le_max' k hkt))
      · rintro ⟨hne, his, hji⟩
        have hit : i ∈ t := mem_filter.mpr ⟨his, hji⟩
        exact ⟨his, hji, t.max' ht, hm', lt_of_le_of_ne (t.le_max' i hit) hne⟩
    rw [he, card_erase_of_mem hm]
  · have ht0 : t = ∅ := not_nonempty_iff_eq_empty.mp ht
    rw [← filter_filter, show s.filter (fun i => j < i) = ∅ from ht0, ht0]
    simp

private lemma alpha_eq_sum_pairs (n x : ℕ) (hs : bits x ⊆ range n) :
    (alpha x : ℤ) =
      ∑ i ∈ range n, ∑ j ∈ (range i).filter (contributes (bits x) i), ((j : ℤ) + 1) := by
  let s := bits x
  calc
    (alpha x : ℤ) =
        ∑ j ∈ s, ∑ i ∈ s.filter (fun i => j < i ∧ ∃ k ∈ s, i < k), ((j : ℤ) + 1) := by
      simp only [alpha, Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_const, nsmul_eq_mul, ← card_nonmaximal_above]
      push_cast
      rfl
    _ = ∑ i ∈ range n, ∑ j ∈ (range i).filter (contributes s i), ((j : ℤ) + 1) := by
      refine sum_comm' (f := fun (j : ℕ) _ => (j : ℤ) + 1) fun j i => ?_
      simp only [mem_filter, mem_range, contributes]
      constructor
      · rintro ⟨hjs, his, hji, hk⟩
        exact ⟨⟨hji, hjs, his, hk⟩, mem_range.mp (hs his)⟩
      · rintro ⟨⟨hji, hjs, his, hk⟩, _⟩
        exact ⟨hjs, his, hji, hk⟩

/-- The elements outside the mandatory subset can be chosen independently. -/
private lemma card_powerset_containing {a b : Finset ℕ} (hab : a ⊆ b) :
    ((b.powerset.filter fun s => a ⊆ s).card) = 2 ^ (b.card - a.card) := by
  rw [← card_sdiff_of_subset hab, ← card_powerset]
  apply card_nbij' (fun s => s \ a) (fun s => s ∪ a)
  · intro s hs
    have hs' := mem_filter.mp (mem_coe.mp hs)
    apply mem_coe.mpr (mem_powerset.mpr ?_)
    intro x hx
    exact mem_sdiff.mpr ⟨mem_powerset.mp hs'.1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  · intro s hs
    have h := mem_powerset.mp (mem_coe.mp hs)
    exact mem_coe.mpr (mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset (h.trans sdiff_subset) hab), subset_union_right⟩)
  · intro s hs
    exact sdiff_union_of_subset (mem_filter.mp (mem_coe.mp hs)).2
  · intro s hs
    exact union_sdiff_cancel_right
      (disjoint_of_subset_left (mem_powerset.mp (mem_coe.mp hs)) disjoint_sdiff_self_left)

/-- Count the subsets containing both positions, then remove those with maximum `i`. -/
private lemma card_contributes {n i j : ℕ} (hji : j < i) (hin : i < n) :
    (((range n).powerset.filter fun s => contributes s i j).card : ℤ) =
      2 ^ (n - 2) - 2 ^ (i - 1) := by
  let a : Finset ℕ := {j, i}
  let pairs := (range n).powerset.filter fun s => a ⊆ s
  let p : Finset ℕ → Prop := fun s => ∃ k ∈ s, i < k
  have ha (s : Finset ℕ) : a ⊆ s ↔ j ∈ s ∧ i ∈ s := by simp [a, insert_subset_iff]
  have haCard : a.card = 2 := card_pair hji.ne
  have hai : a ⊆ range (i + 1) := (ha _).mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have hsub : range (i + 1) ⊆ range n := range_subset_range.mpr (by omega)
  have hc : pairs.card = 2 ^ (n - 2) := by
    simpa [pairs, haCard] using card_powerset_containing (hai.trans hsub)
  have hgood : pairs.filter p = (range n).powerset.filter (fun s => contributes s i j) := by
    rw [filter_filter]
    congr 1
    ext s
    simp [ha, p, contributes, and_assoc]
  have hbad : pairs.filter (fun s => ¬ p s) =
      (range (i + 1)).powerset.filter (fun s => a ⊆ s) := by
    ext s
    simp only [pairs, p, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨_, has⟩, h⟩
      refine ⟨fun k hk => mem_range.mpr ?_, has⟩
      by_contra! hki
      exact h ⟨k, hk, by omega⟩
    · rintro ⟨hs, has⟩
      refine ⟨⟨hs.trans hsub, has⟩, ?_⟩
      rintro ⟨k, hk, hik⟩
      have := mem_range.mp (hs hk)
      omega
  have hcb : (pairs.filter fun s => ¬ p s).card = 2 ^ (i - 1) := by
    rw [hbad, card_powerset_containing hai, card_range, haCard]
    congr 1
  have h := card_filter_add_card_filter_not (s := pairs) p
  rw [hgood, hcb, hc] at h
  exact eq_sub_of_add_eq (by exact_mod_cast h)

private lemma bits_range_iff (n x : ℕ) : x ∈ range (2 ^ n) ↔ bits x ∈ (range n).powerset := by
  simp only [mem_range, mem_powerset]
  constructor
  · intro hx i hi
    have hix : 2 ^ i ≤ x := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
    apply mem_range.mpr
    by_contra! h
    exact (hix.trans_lt hx).not_ge (Nat.pow_le_pow_right (by decide) h)
  · intro h
    have hsum : ∑ i ∈ bits x, (2 : ℕ) ^ i = x := sum_toFinset_bitIndices_two_pow x
    rw [← hsum]
    exact Nat.geomSum_lt (by decide) (fun i hi => mem_range.mp (h hi))

end Arxiv210301040

open Finset OMA.S_arxiv_2103_01040 Arxiv210301040

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_01040.main := by
  intro n _
  classical
  calc
    ((∑ k ∈ range (2 ^ n), alpha k : ℕ) : ℤ) =
        ∑ s ∈ (range n).powerset,
          ∑ i ∈ range n, ∑ j ∈ (range i).filter (contributes s i), ((j : ℤ) + 1) := by
      rw [Nat.cast_sum]
      refine sum_equiv equivBitIndices (bits_range_iff n) fun x hx => ?_
      exact alpha_eq_sum_pairs n x (mem_powerset.mp ((bits_range_iff n x).mp hx))
    _ = ∑ i ∈ range n, ∑ j ∈ range i,
          ∑ s ∈ ((range n).powerset.filter fun s => contributes s i j), ((j : ℤ) + 1) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [sum_filter]
      exact sum_comm
    _ = ∑ i ∈ range n, ∑ j ∈ range i, ((j : ℤ) + 1) * (2 ^ (n - 2) - 2 ^ (i - 1)) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [sum_const, nsmul_eq_mul, card_contributes (mem_range.mp hj) (mem_range.mp hi), mul_comm]
