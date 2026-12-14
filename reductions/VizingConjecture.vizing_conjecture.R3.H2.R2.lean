import OMAReductions.R_VizingConjecture_vizing_conjecture_R3

/-!
Reduction `VizingConjecture.vizing_conjecture.R3.H2.R2` of Vizing's conjecture for
non-decomposable graphs (`R3.H2`).

Unconditionally proves:
1. Product commutativity `(G □ H).dominationNumber = (H □ G).dominationNumber`, reducing WLOG
   to `G.dominationNumber ≤ H.dominationNumber`.
2. Elimination of `G.dominationNumber ≤ 1` (and `H.dominationNumber ≤ 1`) via projection onto
   the other factor, forcing `2 ≤ G.dominationNumber ≤ H.dominationNumber`.
3. Jacobson-Kinch 2-packing theorem (1984): if either `G` or `H` admits a 2-packing of size `γ`
   (pairwise disjoint closed neighborhoods), then `γ(G) * γ(H) ≤ γ(G □ H)`.

Splits the remaining non-decomposable, `ρ < γ`, `2 ≤ γ(G) ≤ γ(H)` frontier into:
- `H1`: `G.dominationNumber = 2` and `2 ≤ H.dominationNumber`.
- `H2`: `3 ≤ G.dominationNumber ≤ H.dominationNumber`.
-/

-- Reduction VizingConjecture.vizing_conjecture.R3.H2.R2 of step VizingConjecture.vizing_conjecture.R3.H2
-- Credit: @danwahl

namespace OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2

open Classical SimpleGraph

private lemma boxProd_dominationNumber_comm {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β) :
    (G □ H).dominationNumber = (H □ G).dominationNumber := by
  have hle : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (A : SimpleGraph X) (B : SimpleGraph Y),
      (B □ A).dominationNumber ≤ (A □ B).dominationNumber := by
    intro X Y _ _ _ _ A B
    obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (A □ B)
    refine le_trans (dominationNumber_le_of_isDominating (B □ A) (D.image Prod.swap) ?_) ?_
    · rintro ⟨y, x⟩
      rcases hD (x, y) with h | ⟨⟨u, v⟩, huv, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.swap (Finset.mem_coe.mp h)))
      · rw [boxProd_adj] at hadj
        refine Or.inr ⟨(v, u), Finset.mem_coe.mpr
          (Finset.mem_image_of_mem Prod.swap (Finset.mem_coe.mp huv)), ?_⟩
        rw [boxProd_adj]
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
    · exact hcard ▸ Finset.card_image_le
  exact le_antisymm (hle H G) (hle G H)

private lemma vizing_of_dom_le_one {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β)
    (hG : G.dominationNumber ≤ 1) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  rcases Nat.eq_zero_or_pos G.dominationNumber with h0 | hpos
  · rw [h0, zero_mul]; exact Nat.zero_le _
  · have hne : Nonempty α := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hdom : G.IsDominating ((∅ : Finset α) : Set α) := fun x => isEmptyElim x
      have hle := dominationNumber_le_of_isDominating G ∅ hdom
      simp only [Finset.card_empty] at hle
      omega
    have h1 : G.dominationNumber = 1 := by omega
    rw [h1, one_mul]
    obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
    refine le_trans (dominationNumber_le_of_isDominating H (D.image Prod.snd) ?_) ?_
    · intro y
      obtain ⟨a⟩ := hne
      rcases hD (a, y) with h | ⟨⟨u, v⟩, huv, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd (Finset.mem_coe.mp h)))
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨_, rfl⟩ | ⟨hyv, _⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd (Finset.mem_coe.mp huv)))
        · exact Or.inr ⟨v, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd (Finset.mem_coe.mp huv)), hyv⟩
    · exact hcard ▸ Finset.card_image_le

private lemma jacobson_kinch_packing {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β)
    (S : Finset α) (hSc : S.card = G.dominationNumber)
    (hpack : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z : α, ¬ (G.Adj x z ∧ G.Adj y z)) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hDcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let Dx : α → Finset (α × β) := fun x => D.filter fun p => p.1 = x ∨ G.Adj x p.1
  have hdisj : Set.PairwiseDisjoint (S : Set α) Dx := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hp := hpack x hx y hy hxy
    rcases h1' with rfl | hxu <;> rcases h2' with hyu | hyu
    · exact hxy hyu
    · exact hp.1 hyu.symm
    · exact hp.1 (hyu ▸ hxu)
    · exact hp.2 u ⟨hxu, hyu⟩
  have hH_le : ∀ x ∈ S, H.dominationNumber ≤ (Dx x).card := by
    intro x _
    refine le_trans (dominationNumber_le_of_isDominating H ((Dx x).image Prod.snd) ?_)
      Finset.card_image_le
    intro y
    rcases hD (x, y) with h | ⟨⟨u, v⟩, huv, hadj⟩
    · have hm : (x, y) ∈ Dx x := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h, Or.inl rfl⟩
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hm))
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hxu, rfl⟩ | ⟨hyv, rfl⟩
      · have hm : (u, y) ∈ Dx x := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp huv, Or.inr hxu⟩
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hm))
      · have hm : (x, v) ∈ Dx x := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp huv, Or.inl rfl⟩
        exact Or.inr ⟨v, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hm), hyv⟩
  have hsub : S.biUnion Dx ⊆ D := by
    intro p hp
    obtain ⟨x, _, hpx⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpx).1
  calc G.dominationNumber * H.dominationNumber
      = S.card * H.dominationNumber := by rw [hSc]
    _ = ∑ _x ∈ S, H.dominationNumber := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, (Dx x).card := Finset.sum_le_sum hH_le
    _ = (S.biUnion Dx).card := (Finset.card_biUnion hdisj).symm
    _ ≤ D.card := Finset.card_le_card hsub
    _ = (G □ H).dominationNumber := hDcard

/-- `γ(G) = 2 ≤ γ(H)` with neither factor Barcalkin-German decomposable nor having a
`γ`-element 2-packing. -/
def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    G.dominationNumber = 2 → 2 ≤ H.dominationNumber →
    (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset α, S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset β, T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z, ¬ (H.Adj x z ∧ H.Adj y z)) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- `3 ≤ γ(G) ≤ γ(H)` with neither factor Barcalkin-German decomposable nor having a
`γ`-element 2-packing. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    3 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset α, S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset β, T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z, ¬ (H.Adj x z ∧ H.Adj y z)) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R3.H2 := by
  intro h1 h2
  have hordered : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (G : SimpleGraph α) (H : SimpleGraph β),
      G.dominationNumber ≤ H.dominationNumber →
      (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
      (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y) →
      G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
    intro α β _ _ _ _ G H hle hndG hndH
    by_cases hG1 : G.dominationNumber ≤ 1
    · exact vizing_of_dom_le_one G H hG1
    · by_cases hpackG : ∃ S : Finset α, S.card = G.dominationNumber ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)
      · obtain ⟨S, hSc, hSp⟩ := hpackG
        exact jacobson_kinch_packing G H S hSc hSp
      · by_cases hpackH : ∃ T : Finset β, T.card = H.dominationNumber ∧
            ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z, ¬ (H.Adj x z ∧ H.Adj y z)
        · obtain ⟨T, hTc, hTp⟩ := hpackH
          rw [mul_comm, boxProd_dominationNumber_comm]
          exact jacobson_kinch_packing H G T hTc hTp
        · by_cases hG2 : G.dominationNumber = 2
          · exact h1 G H hG2 (by omega) hndG hndH hpackG hpackH
          · exact h2 G H (by omega) hle hndG hndH hpackG hpackH
  intro α β _ _ _ _ G H hndG hndH
  by_cases hle : G.dominationNumber ≤ H.dominationNumber
  · exact hordered G H hle hndG hndH
  · rw [mul_comm, boxProd_dominationNumber_comm]
    exact hordered H G (by omega) hndH hndG

end OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2
