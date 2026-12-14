import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1

/-!
Every graph on at least 2^12 vertices has 6 pairwise adjacent vertices or n ≤ 6 pairwise
non-adjacent ones (the doubling Ramsey bound, proved here by induction). Six pairwise adjacent
vertices give the complete bipartite graph K_{3,3}; n pairwise non-adjacent ones receive any
graph H on n vertices inside the complement. So C₀ = 4096 works.
-/

namespace OMA.P_Erdos567_ii_R1_H2_R1_H1

theorem ram {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    ∀ s t : ℕ, s + t = k → ∀ S : Finset V, 2 ^ (s + t) ≤ S.card →
      (∃ T ⊆ S, T.card = s ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) ∨
      (∃ T ⊆ S, T.card = t ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ G.Adj x y) := by
  classical
  induction k with
  | zero =>
    intro s t hst S _
    left
    exact ⟨∅, Finset.empty_subset _, by simp; omega, by simp⟩
  | succ k ih =>
    intro s t hst S hS
    rcases Nat.eq_zero_or_pos s with hs | hs
    · left
      exact ⟨∅, Finset.empty_subset _, by simp [hs], by simp⟩
    rcases Nat.eq_zero_or_pos t with ht | ht
    · right
      exact ⟨∅, Finset.empty_subset _, by simp [ht], by simp⟩
    have hpow : 2 ^ (s + t) = 2 * 2 ^ k := by rw [hst, pow_succ]; ring
    have hpk : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    have hpos : 0 < S.card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hsum : ((S.erase v).filter (fun x => G.Adj v x)).card +
        ((S.erase v).filter (fun x => ¬ G.Adj v x)).card = S.card - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
    by_cases hNc : 2 ^ k ≤ ((S.erase v).filter (fun x => G.Adj v x)).card
    · rcases ih (s - 1) t (by omega) ((S.erase v).filter (fun x => G.Adj v x))
          (by rw [show s - 1 + t = k by omega]; exact hNc) with
        ⟨T, hT, hTc, hTa⟩ | ⟨T, hT, hTc, hTa⟩
      · left
        have hvT : v ∉ T := fun h => by
          have := hT h
          simp at this
        refine ⟨insert v T, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hx | hx
          · rw [hx]; exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hT hx))
        · rw [Finset.card_insert_of_notMem hvT]; omega
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hx | hx <;>
            rcases Finset.mem_insert.mp hy with hy | hy
          · exact absurd (hx.trans hy.symm) hxy
          · rw [hx]; exact (Finset.mem_filter.mp (hT hy)).2
          · rw [hy]; exact ((Finset.mem_filter.mp (hT hx)).2).symm
          · exact hTa x hx y hy hxy
      · right
        exact ⟨T, fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hT hx)),
          hTc, hTa⟩
    · have hMc : 2 ^ k ≤ ((S.erase v).filter (fun x => ¬ G.Adj v x)).card := by omega
      rcases ih s (t - 1) (by omega) ((S.erase v).filter (fun x => ¬ G.Adj v x))
          (by rw [show s + (t - 1) = k by omega]; exact hMc) with
        ⟨T, hT, hTc, hTa⟩ | ⟨T, hT, hTc, hTa⟩
      · left
        exact ⟨T, fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hT hx)),
          hTc, hTa⟩
      · right
        have hvT : v ∉ T := fun h => by
          have := hT h
          simp at this
        refine ⟨insert v T, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hx | hx
          · rw [hx]; exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hT hx))
        · rw [Finset.card_insert_of_notMem hvT]; omega
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hx | hx <;>
            rcases Finset.mem_insert.mp hy with hy | hy
          · exact absurd (hx.trans hy.symm) hxy
          · rw [hx]; exact (Finset.mem_filter.mp (hT hy)).2
          · rw [hy]; exact fun h => (Finset.mem_filter.mp (hT hx)).2 h.symm
          · exact hTa x hx y hy hxy

theorem key (n : ℕ) (hn : n ≤ 6) (H : SimpleGraph (Fin n)) (M : ℕ) (hM : n = 0 ∨ 4096 ≤ M)
    (C : SimpleGraph (Fin M)) :
    (∃ a b : Fin 3 → Fin M, Function.Injective a ∧ Function.Injective b ∧
        (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin M, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v)) := by
  rcases hM with h0 | hM
  · subst h0
    right
    exact ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩
  have hS : 2 ^ (6 + n) ≤ (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc 2 ^ (6 + n) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ M := by norm_num; omega
  rcases ram C (6 + n) 6 n rfl Finset.univ hS with ⟨T, -, hTc, hTa⟩ | ⟨T, -, hTc, hTa⟩
  · left
    refine ⟨fun i => T.orderEmbOfFin hTc ⟨i.1, by omega⟩,
      fun j => T.orderEmbOfFin hTc ⟨j.1 + 3, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro i j h
      exact Fin.ext (Fin.mk.inj_iff.mp ((T.orderEmbOfFin hTc).injective h))
    · intro i j h
      have := Fin.mk.inj_iff.mp ((T.orderEmbOfFin hTc).injective h)
      exact Fin.ext (by omega)
    · intro i j h
      have := Fin.mk.inj_iff.mp ((T.orderEmbOfFin hTc).injective h)
      have := i.isLt
      omega
    · intro i j
      apply hTa _ (T.orderEmbOfFin_mem hTc _) _ (T.orderEmbOfFin_mem hTc _)
      intro h
      have := Fin.mk.inj_iff.mp ((T.orderEmbOfFin hTc).injective h)
      have := i.isLt
      omega
  · right
    refine ⟨fun u => T.orderEmbOfFin hTc u, (T.orderEmbOfFin hTc).injective, ?_⟩
    intro u v huv
    apply hTa _ (T.orderEmbOfFin_mem hTc _) _ (T.orderEmbOfFin_mem hTc _)
    intro h
    exact H.ne_of_adj huv ((T.orderEmbOfFin hTc).injective h)

end OMA.P_Erdos567_ii_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1.H1
  refine ⟨4096, by norm_num, ?_⟩
  intro n hn H hH C
  apply OMA.P_Erdos567_ii_R1_H2_R1_H1.key n hn H _ ?_ C
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact Or.inl h0
  · right
    obtain ⟨w, hw⟩ := hH ⟨0, hpos⟩
    apply Nat.le_mul_of_pos_right
    apply Finset.card_pos.mpr
    rcases lt_or_gt_of_ne (H.ne_of_adj hw) with h | h
    · exact ⟨(⟨0, hpos⟩, w), by simp [h, hw]⟩
    · exact ⟨(w, ⟨0, hpos⟩), by simp [h, hw.symm]⟩
