import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R1.H2.R2.H2.R1
-- H2 := if every packing of disjoint triples inside U with distinct labels has at most k members,
-- then removing at most k labels C leaves every disjoint packing inside U with at most 3 k members.
-- Proof: take a packing P0 of maximum size with distinct labels and let C = r(P0), so |C| <= k.
-- A member i of a disjoint packing avoiding C must meet the union X of the triples of P0, which
-- has at most 3 k points; otherwise P0 plus i is a larger packing with distinct labels. Disjoint
-- triples each meeting X number at most |X| <= 3 k.

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro I V _ _ U e r k he hk
  let good : Finset I → Prop := fun P => (∀ i ∈ P, e i ⊆ U) ∧
    (P : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) ∧ (P : Set I).InjOn r
  obtain ⟨P0, hP0mem, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset I)).filter good) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [good]⟩⟩
  obtain ⟨h0U, h0d, h0r⟩ := (Finset.mem_filter.1 hP0mem).2
  have hP0k := hk P0 h0U h0d h0r
  refine ⟨P0.image r, Finset.card_image_le.trans hP0k, ?_⟩
  intro P hP hPd
  let X := P0.biUnion e
  have hX : X.card ≤ 3 * k := by
    calc X.card ≤ ∑ i ∈ P0, (e i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ P0, 3 := Finset.sum_le_sum (fun i _ => he i)
      _ = 3 * P0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * k := Nat.mul_le_mul_left _ hP0k
  have hmeet : ∀ i ∈ P, (e i ∩ X).Nonempty := by
    intro i hi
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hri : r i ∉ P0.image r := (hP i hi).2
    have hiP0 : i ∉ P0 := fun h => hri (Finset.mem_image_of_mem r h)
    have hdisj : ∀ j ∈ P0, Disjoint (e i) (e j) := by
      intro j hj
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hxX : x ∈ X := Finset.mem_biUnion.2 ⟨j, hj, hxj⟩
      have : x ∈ e i ∩ X := Finset.mem_inter.2 ⟨hxi, hxX⟩
      rw [hne] at this
      exact Finset.notMem_empty x this
    have hgood : good (insert i P0) := by
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact (hP j hi).1
        · exact h0U j hj
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨h0d, fun j hj _ => ⟨hdisj j hj, (hdisj j hj).symm⟩⟩
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hiP0)]
        refine ⟨h0r, ?_⟩
        rintro ⟨j, hj, hji⟩
        exact hri (Finset.mem_image.2 ⟨j, hj, hji⟩)
    have := hmax (insert i P0) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood⟩)
    rw [Finset.card_insert_of_notMem hiP0] at this
    omega
  have hpd : (P : Set I).PairwiseDisjoint (fun i => e i ∩ X) := by
    intro i hi j hj hij
    exact (hPd hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  calc P.card = ∑ _i ∈ P, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ P, (e i ∩ X).card :=
        Finset.sum_le_sum (fun i hi => Finset.card_pos.2 (hmeet i hi))
    _ = (P.biUnion (fun i => e i ∩ X)).card := (Finset.card_biUnion hpd).symm
    _ ≤ X.card := Finset.card_le_card (Finset.biUnion_subset.2 (fun i _ =>
        Finset.inter_subset_right))
    _ ≤ 3 * k := hX
