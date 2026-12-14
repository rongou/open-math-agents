import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R5.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R1.H2.R2.H2.R1
-- Credit: @MatEE404
-- H1 := if every F t has at most 3 elements and every element lies in at most d of the sets,
-- some subfamily M with pairwise disjoint sets has |S| <= 3 d |M|.
-- Proof: greedy. t conflicts with u when F t and F u meet; t meets at most 3 (d - 1) other
-- members. A greedy independent set in a conflict graph of degree at most D has size at least
-- |S|/(D+1), and 3 (d - 1) + 1 <= 3 d.

open EuclideanGeometry

namespace OMA.E2G

lemma greedy {α : Type} [DecidableEq α] (C : α → α → Prop) [DecidableRel C] (D : ℕ) :
    ∀ T : Finset α, (∀ x ∈ T, ∀ y ∈ T, C x y → C y x) →
    (∀ x ∈ T, (T.filter (fun y => y ≠ x ∧ C x y)).card ≤ D) →
    ∃ U ⊆ T, T.card ≤ (D + 1) * U.card ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ C x y := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hsym hdeg
    rcases T.eq_empty_or_nonempty with hT | ⟨x, hx⟩
    · subst hT
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · let N := T.filter (fun y => y ≠ x ∧ C x y)
      let T' := (T.erase x) \ N
      have hT'T : T' ⊆ T := fun y hy => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy).1
      have hxT' : x ∉ T' := fun h => by
        simp [T'] at h
      have hss : T' ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hT'T, fun h => hxT' (h ▸ hx)⟩
      obtain ⟨U', hU'T', hcard, hind⟩ := ih T' hss
        (fun a ha b hb h => hsym a (hT'T ha) b (hT'T hb) h)
        (fun a ha => le_trans (Finset.card_le_card (fun y hy => by
          simp only [Finset.mem_filter] at hy ⊢
          exact ⟨hT'T hy.1, hy.2⟩)) (hdeg a (hT'T ha)))
      have hxU' : x ∉ U' := fun h => hxT' (hU'T' h)
      refine ⟨insert x U', Finset.insert_subset hx (hU'T'.trans hT'T), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxU']
        have h1 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
        have h2 : (T.erase x).card ≤ T'.card + N.card := Finset.card_le_card_sdiff_add_card
        have h3 : N.card ≤ D := hdeg x hx
        nlinarith
      · intro a ha b hb hab
        rw [Finset.mem_insert] at ha hb
        have notN : ∀ y ∈ U', y ≠ x → ¬ C x y := by
          intro y hy hyx hC
          have hyT' := Finset.mem_sdiff.mp (hU'T' hy)
          exact hyT'.2 (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hyT'.1, hyx, hC⟩)
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact notN b hb (Ne.symm hab)
        · intro hC
          exact notN a ha hab (hsym a (hU'T'.trans hT'T ha) _ hx hC)
        · exact hind a ha b hb hab

end OMA.E2G

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1.H1 := by
  intro α β S F d hd h3 hL
  classical
  let C : α → α → Prop := fun t u => ¬ Disjoint (F t) (F u)
  have hCs : ∀ x ∈ S, ∀ y ∈ S, C x y → C y x := fun x _ y _ h hdis => h hdis.symm
  have hD : ∀ t ∈ S, (S.filter (fun u => u ≠ t ∧ C t u)).card ≤ 3 * (d - 1) := by
    intro t ht
    let Bu := (F t).biUnion (fun L => (S.filter (fun u => L ∈ F u)).erase t)
    have hsub : S.filter (fun u => u ≠ t ∧ C t u) ⊆ Bu := by
      intro u hu
      obtain ⟨huS, hut, hC⟩ := Finset.mem_filter.mp hu
      obtain ⟨L, hLt, hLu⟩ := Finset.not_disjoint_iff.mp hC
      exact Finset.mem_biUnion.mpr ⟨L, hLt, Finset.mem_erase.mpr ⟨hut,
        Finset.mem_filter.mpr ⟨huS, hLu⟩⟩⟩
    have hBu : Bu.card ≤ 3 * (d - 1) := by
      calc Bu.card ≤ ∑ L ∈ F t, ((S.filter (fun u => L ∈ F u)).erase t).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ L ∈ F t, (d - 1) := by
          apply Finset.sum_le_sum
          intro L hLt
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ht, hLt⟩)]
          have := hL L
          omega
        _ = (F t).card * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 * (d - 1) := Nat.mul_le_mul_right _ (h3 t ht)
    exact (Finset.card_le_card hsub).trans hBu
  obtain ⟨U, hUS, hcard, hind⟩ := OMA.E2G.greedy C (3 * (d - 1)) S hCs hD
  refine ⟨U, hUS, ?_, ?_⟩
  · intro t ht u hu htu
    by_contra h
    exact hind t ht u hu htu h
  · have h1 : 3 * (d - 1) + 1 ≤ 3 * d := by omega
    calc S.card ≤ (3 * (d - 1) + 1) * U.card := hcard
      _ ≤ 3 * d * U.card := Nat.mul_le_mul_right _ h1
      _ = U.card * (3 * d) := Nat.mul_comm _ _
