import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3
open Finset

namespace OMA.S142sum

-- The reflected part of A about the sum s.
theorem refl_closed (A : Finset ℕ) (s : ℕ) :
    ∀ x ∈ A.filter (fun x => x ≤ s ∧ s - x ∈ A),
      ∃ y ∈ A.filter (fun x => x ≤ s ∧ s - x ∈ A), x + y = s := by
  intro x hx
  rw [mem_filter] at hx
  obtain ⟨hxA, hxs, hsx⟩ := hx
  refine ⟨s - x, ?_, by omega⟩
  rw [mem_filter]
  refine ⟨hsx, Nat.sub_le _ _, ?_⟩
  have hback : s - (s - x) = x := by omega
  rw [hback]
  exact hxA

-- The fibre of the sum map over s injects into the reflected part.
theorem fibre_le (A : Finset ℕ) (s : ℕ) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s)).card ≤
      (A.filter (fun x => x ≤ s ∧ s - x ∈ A)).card := by
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    have hp' := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨hprod, hsum⟩ := hp'
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    apply mem_coe.mpr
    rw [mem_filter]
    have hle : p.1 ≤ s := by omega
    have hback : s - p.1 = p.2 := by omega
    refine ⟨h1, hle, ?_⟩
    show s - p.1 ∈ A
    rw [hback]
    exact h2
  · intro p hp q hq hpq
    have hp' := (mem_filter.mp (mem_coe.mp hp)).2
    have hq' := (mem_filter.mp (mem_coe.mp hq)).2
    have h1 : p.1 = q.1 := hpq
    have h2 : p.2 = q.2 := by omega
    exact Prod.ext h1 h2

end OMA.S142sum

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3.H1 := by
  intro N A hA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ∅, by simp, by simp, by simp⟩
  · obtain ⟨a, ha⟩ := hne
    have haN := mem_Icc.mp (hA ha)
    have hTne : (Icc 2 (2 * N)).Nonempty :=
      ⟨2, mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩
    obtain ⟨s, _, hmax⟩ := exists_max_image (Icc 2 (2 * N))
      (fun s => (A.filter (fun x => x ≤ s ∧ s - x ∈ A)).card) hTne
    have hmaps : ((A ×ˢ A : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo
        (fun p : ℕ × ℕ => p.1 + p.2) (Icc 2 (2 * N)) := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
      have b1 := mem_Icc.mp (hA h1)
      have b2 := mem_Icc.mp (hA h2)
      apply mem_coe.mpr
      rw [mem_Icc]
      constructor <;> dsimp only <;> omega
    have hcount := card_eq_sum_card_fiberwise hmaps
    refine ⟨s, A.filter (fun x => x ≤ s ∧ s - x ∈ A), filter_subset _ _,
      OMA.S142sum.refl_closed A s, ?_⟩
    calc A.card ^ 2 = (A ×ˢ A).card := by rw [card_product, sq]
      _ = ∑ t ∈ Icc 2 (2 * N),
            ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = t)).card := hcount
      _ ≤ ∑ _t ∈ Icc 2 (2 * N),
            (A.filter (fun x => x ≤ s ∧ s - x ∈ A)).card :=
          sum_le_sum (fun t ht => (OMA.S142sum.fibre_le A t).trans (hmax t ht))
      _ = (Icc 2 (2 * N)).card * (A.filter (fun x => x ≤ s ∧ s - x ∈ A)).card := by
          rw [sum_const, smul_eq_mul]
      _ ≤ 2 * N * (A.filter (fun x => x ≤ s ∧ s - x ∈ A)).card := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Icc]
          omega
