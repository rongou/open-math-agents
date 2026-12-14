import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1

/-! Bound occupied orders by the height and width of divisibility. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    let a := n.factorization 2
    let P := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
    let D := ((P.image (fun p => orderOf (2 : ZMod p))).filter
      (fun d => d ∣ 2 * a ∧ ¬ d ∣ a))
    ∀ S ⊆ D, (S : Set ℕ).Pairwise (fun x y => x ∣ y ∨ y ∣ x) → S.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    let a := n.factorization 2
    let P := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
    let D := ((P.image (fun p => orderOf (2 : ZMod p))).filter
      (fun d => d ∣ 2 * a ∧ ¬ d ∣ a))
    ∀ S ⊆ D, (S : Set ℕ).Pairwise (fun x y => ¬ x ∣ y) → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨h, height⟩ ⟨w, width⟩
  refine ⟨w * (h + 1), fun n hn ha he => ?_⟩
  let P := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
  let D := (P.image (fun p => orderOf (2 : ZMod p))).filter
    (fun d => d ∣ 2 * n.factorization 2 ∧ ¬ d ∣ n.factorization 2)
  let chains := fun x : ℕ => D.powerset.filter (fun (S : Finset ℕ) =>
    (S : Set ℕ).Pairwise (fun a b => a ∣ b ∨ b ∣ a) ∧ ∀ a ∈ S, a ∣ x)
  have nonempty (x : ℕ) : (chains x).Nonempty := by
    exact ⟨∅, by simp [chains]⟩
  choose C mem maximal using fun x => (chains x).exists_max_image Finset.card (nonempty x)
  let rank := fun x => (C x).card
  have strict {x y : ℕ} (hy : y ∈ D) (hd : x ∣ y) (hne : x ≠ y) : rank x < rank y := by
    obtain ⟨hs, hc, hdiv⟩ := Finset.mem_filter.mp (mem x)
    have fresh : y ∉ C x := fun hmem => hne (Nat.dvd_antisymm hd (hdiv y hmem))
    have ext : insert y (C x) ∈ chains y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy (Finset.mem_powerset.mp hs)), ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hc, fun b hb _ => ⟨Or.inr ((hdiv b hb).trans hd), Or.inl ((hdiv b hb).trans hd)⟩⟩
      · intro a hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact dvd_refl _
        · exact (hdiv a hm).trans hd
    simpa [rank, Finset.card_insert_of_notMem fresh, Nat.succ_le_iff] using
      maximal y _ ext
  change D.card ≤ _
  rw [← Finset.card_range (h + 1)]
  apply Finset.card_le_mul_card_image_of_maps_to (f := rank)
  · intro x _
    obtain ⟨hs, hc, _⟩ := Finset.mem_filter.mp (mem x)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (height n hn ha he _ (Finset.mem_powerset.mp hs) hc))
  · intro k _
    apply width n hn ha he _ (Finset.filter_subset _ D)
    intro x hx y hy hne hd
    obtain ⟨_, hxk⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyD, hyk⟩ := Finset.mem_filter.mp hy
    have hlt := strict hyD hd hne
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R1
