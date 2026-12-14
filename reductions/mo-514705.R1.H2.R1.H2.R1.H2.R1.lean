import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1

/-!
# Join injections for Phan's weighted Frankl problem

The extension counts are those of the ancestor reduction mo-514705.R1.H2.R1.
A join that separates all members omitting one coordinate proves the inequality
at that coordinate for every degree and every nonnegative layer coefficient.
In an intersection-closed family a smallest nonempty member supplies such a join.

For the remaining families we isolate degree one as a finite certificate problem.
Its matrix is the incidence-gap matrix tested in the parent desk discussion
(note 603943). A nonzero nonnegative integer combination of its rows with
nonnegative column sums certifies all choices of the real weights at once.
-/ 

namespace OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Adjoining a fixed member pairs every extension omitting the coordinate with a
distinct extension containing it. The chosen coordinate works in every degree. -/
theorem coordinate_of_join_injective {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {U T : Finset α} {k : α} (cover : ∀ A ∈ F, A ⊆ U)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hT : T ∈ F) (hk : k ∈ T)
    (inj : ∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B)
    (m : ℕ) (w : Finset α → ℝ) (hw : ∀ C, 0 ≤ w C) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, w B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, w B := by
  apply OMA.R_mo_514705_R1_H2_R1.coordinate_of_extension_counts F cover m k _ w hw
  intro C _ _
  apply Finset.card_le_card_of_injOn (fun A => A ∪ T)
  · intro A hA
    obtain ⟨hAF, hCA, _⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨closed A hAF T hT, hCA.trans Finset.subset_union_left,
      Finset.mem_union_right A hk⟩
  · intro A hA B hB hab
    obtain ⟨hAF, _, hkA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF, _, hkB⟩ := Finset.mem_filter.mp hB
    exact inj A hAF hkA B hBF hkB hab

/-- A smallest nonempty member of an intersection-closed family is disjoint from
every member omitting one of its points. Outside this member, joining preserves
the entire row. -/
theorem meet_closed_injective {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (meet : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) (nontriv : ∃ A ∈ F, A.Nonempty) :
    ∃ T ∈ F, ∃ k ∈ T,
      ∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B := by
  classical
  obtain ⟨D, hDF, hD⟩ := nontriv
  obtain ⟨T, hT, hmin⟩ := (F.filter Finset.Nonempty).exists_min_image Finset.card
    ⟨D, Finset.mem_filter.mpr ⟨hDF, hD⟩⟩
  obtain ⟨hTF, k, hk⟩ := Finset.mem_filter.mp hT
  refine ⟨T, hTF, k, hk, ?_⟩
  have disj (A : Finset α) (hAF : A ∈ F) (hkA : k ∉ A) : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro j hjA hjT
    have hpos : (A ∩ T).Nonempty := ⟨j, Finset.mem_inter.mpr ⟨hjA,hjT⟩⟩
    have hle := hmin (A ∩ T) (Finset.mem_filter.mpr ⟨meet A hAF T hTF, hpos⟩)
    have eq : A ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
    exact hkA (Finset.mem_inter.mp (eq.symm ▸ hk)).1
  intro A hA hkA B hB hkB eq
  ext j
  have da : j ∈ A → j ∉ T := fun hj => Finset.disjoint_left.mp (disj A hA hkA) hj
  have db : j ∈ B → j ∉ T := fun hj => Finset.disjoint_left.mp (disj B hB hkB) hj
  have h : j ∈ A ∪ T ↔ j ∈ B ∪ T := by rw [eq]
  simp only [Finset.mem_union] at h
  tauto

private lemma one_layer {n : ℕ} (S : Finset (Finset (Fin n))) (f : Finset (Fin n) → Finset (Fin n))
    (x : Fin n → ℝ) :
    (∑ A ∈ S, ∑ B ∈ (f A).powersetCard 1, ∏ i ∈ B, x i) =
      ∑ j, (((S.filter (fun A => j ∈ f A)).card : ℕ) : ℝ) * x j := by
  classical
  simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
    Finset.prod_singleton]
  calc
    _ = ∑ A ∈ S, ∑ j, if j ∈ f A then x j else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp

private theorem of_certificate {n : ℕ} (F : Finset (Finset (Fin n))) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (y : Fin n → ℕ) (positive : ∃ k, 0 < y k)
    (cert : ∀ j, 0 ≤ ∑ k, (y k : ℝ) * (((((F.filter (k ∈ ·)).filter (fun A => j ∈ A.erase k)).card : ℕ) : ℝ) -
      ((((F.filter (k ∉ ·)).filter (fun A => j ∈ A)).card : ℕ) : ℝ))) : ∃ k : Fin n,
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard 1, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard 1, ∏ i ∈ B, x i := by
  classical
  by_contra! bad
  have neg (k : Fin n) : ∑ j, (((((F.filter (k ∈ ·)).filter (fun A => j ∈ A.erase k)).card : ℕ) : ℝ) -
      ((((F.filter (k ∉ ·)).filter (fun A => j ∈ A)).card : ℕ) : ℝ)) * x j < 0 := by
    have hn := bad k
    rw [one_layer _ (fun A => A.erase k) x, one_layer _ (fun A => A) x] at hn
    simpa only [sub_mul, Finset.sum_sub_distrib, id_eq, sub_neg] using hn
  obtain ⟨i, hi⟩ := positive
  have strict : ∑ k, (y k : ℝ) * (∑ j, (((((F.filter (k ∈ ·)).filter (fun A => j ∈ A.erase k)).card : ℕ) : ℝ) -
      ((((F.filter (k ∉ ·)).filter (fun A => j ∈ A)).card : ℕ) : ℝ)) * x j) < 0 := by
    apply Finset.sum_neg'
    · intro k _
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg k).le
    · exact ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (by exact_mod_cast hi) (neg i)⟩
  simp_rw [Finset.mul_sum, ← mul_assoc] at strict
  rw [Finset.sum_comm] at strict
  simp_rw [← Finset.sum_mul] at strict
  exact (not_lt_of_ge (Finset.sum_nonneg fun j _ => mul_nonneg (cert j) (hx j))) strict

/-- A finite certificate for the degree-one branch. A single nonzero vector of
natural multiplicities on the coordinates covers every column of the matrix. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∃ U ∈ F, 1 + 5 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ 1 + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ T ∈ F, ∀ k ∈ T, ¬ (∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B)) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ y : Fin n → ℕ, (∃ k, 0 < y k) ∧ ∀ j, 0 ≤ ∑ k, (y k : ℝ) * (((((F.filter (k ∈ ·)).filter (fun A => j ∈ A.erase k)).card : ℕ) : ℝ) -
      ((((F.filter (k ∉ ·)).filter (fun A => j ∈ A)).card : ℕ) : ℝ))

/-- The higher-degree residual problem has both a failed intersection and a
collision of joins for every possible member and every one of its points. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ), 2 ≤ m →
    (∃ U ∈ F, m + 5 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ T ∈ F, ∀ k ∈ T, ¬ (∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B)) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) → (∀ i, 0 ≤ x i) → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n m F x hm top closed small hx
  have htop := top
  obtain ⟨U, hUF, hsize, cover, _⟩ := top
  by_cases obs : (∀ T ∈ F, ∀ k ∈ T, ¬ (∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B))
  · have hole : ∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F := by
      by_contra! meet
      have hU : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨T, hTF, k, hk, inj⟩ := meet_closed_injective meet ⟨U, hUF, hU⟩
      exact obs T hTF k hk inj
    by_cases h : m = 1
    · subst m
      obtain ⟨y, hy, hc⟩ := h₁ n F htop closed small obs hole
      exact of_certificate F x hx y hy hc
    · exact h₂ n m F x (by omega) htop closed small obs hole hx
  · push Not at obs
    obtain ⟨T, hTF, k, hk, inj⟩ := obs
    exact ⟨k, coordinate_of_join_injective cover closed hTF hk inj m _
      (fun B => Finset.prod_nonneg fun i _ => hx i)⟩

end OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R1
