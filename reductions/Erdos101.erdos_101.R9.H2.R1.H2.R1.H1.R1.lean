import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R1

/-! Count all transversal four-cliques and discard those with a repeated side witness. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1

open scoped Classical

/-- Four-partite clique removal in packing form, for arbitrary pair relations. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ,
    ∀ (A E : Type) [Fintype A] [Fintype E]
      (r : Fin 4 → Fin 4 → A → A → Prop) (x : E → Fin 4 → A),
      M ≤ Fintype.card A → δ * (Fintype.card A : ℝ) ^ 2 ≤ Fintype.card E →
      (∀ i j, i < j → Function.Injective (fun e => (x e i, x e j))) →
      (∀ e i j, i < j → r i j (x e i) (x e j)) →
      ∃ C : Finset (Fin 4 → A), c * (Fintype.card A : ℝ) ^ 4 ≤ C.card ∧
        ∀ q ∈ C, ∀ i j, i < j → r i j (q i) (q j)

/-- A union bound on words agreeing with a codeword outside one position. -/
def H2 : Prop :=
  ∀ (A E : Type) [Fintype A] [Fintype E] (x : E → Fin 4 → A)
    (B : Finset (Fin 4 → A)),
    (∀ q ∈ B, ∃ e i, ∀ j, j ≠ i → q j = x e j) →
    B.card ≤ 4 * Fintype.card E * Fintype.card A

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1.H1 := by
  classical
  intro removal bound δ hδ
  obtain ⟨c, hc, M, pack⟩ := removal δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / c)
  refine ⟨c / 2, by positivity, max M K, ?_⟩
  intro A E _ _ x hn dense pairs
  let r := fun (i j : Fin 4) (a b : A) => ∃ e, x e i = a ∧ x e j = b
  obtain ⟨C, lower, edges⟩ := pack A E r x ((le_max_left _ _).trans hn) dense pairs
    (fun e _ _ _ => ⟨e, rfl, rfl⟩)
  let B := C.filter fun q => ∃ e i, ∀ j, j ≠ i → q j = x e j
  have bad := bound A E x B (fun _ h => (Finset.mem_filter.mp h).2)
  have small := Fintype.card_le_of_injective _ (pairs 0 1 (by decide))
  simp only [Fintype.card_prod] at small
  have bnat : B.card ≤ 4 * (Fintype.card A * Fintype.card A) * Fintype.card A := by
    apply bad.trans
    gcongr <;> assumption
  have b : (B.card : ℝ) ≤ 4 * ((Fintype.card A : ℝ) * Fintype.card A) * Fintype.card A := by
    exact_mod_cast bnat
  have scale : 8 ≤ (Fintype.card A : ℝ) * c := by
    apply le_of_lt
    apply (div_lt_iff₀ hc).mp
    exact hK.trans_le (by exact_mod_cast (le_max_right M K).trans hn)
  refine ⟨C \ B, ?_, ?_⟩
  · have sub : B ⊆ C := Finset.filter_subset _ _
    have sum : ((C \ B).card : ℝ) + B.card = C.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
    nlinarith [mul_nonneg (sub_nonneg.mpr scale) (show 0 ≤ (Fintype.card A : ℝ)^3 by positivity)]
  · intro q hq
    obtain ⟨hC, hB⟩ := Finset.mem_sdiff.mp hq
    have h01 := edges q hC 0 1 (by decide)
    let side := fun (i j : Fin 4) => if h : i < j then (edges q hC i j h).choose else h01.choose
    have ends (i j : Fin 4) (h : i < j) :
        x (side i j) i = q i ∧ x (side i j) j = q j := by
      simpa [side, h] using (edges q hC i j h).choose_spec
    refine ⟨side, ends, ?_⟩
    intro i j k l hij hkl hd he
    apply hB
    apply Finset.mem_filter.mpr
    refine ⟨hC, side i j, ?_⟩
    have a := ends i j hij
    have b := ends k l hkl
    rw [← he] at b
    have cover : ∀ (u v w z : Fin 4), u < v → w < z → (u,v) ≠ (w,z) →
        ∃ t : Fin 4, ∀ s, s ≠ t → s = u ∨ s = v ∨ s = w ∨ s = z := by decide
    obtain ⟨t, ht⟩ := cover i j k l hij hkl hd
    refine ⟨t, fun s hs => ?_⟩
    rcases ht s hs with rfl | rfl | rfl | rfl
    · exact a.1.symm
    · exact a.2.symm
    · exact b.1.symm
    · exact b.2.symm

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1
