import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R3

-- Source: reductions/Erdos723.erdos_723.variants.eq_12.R3.lean
/-! Encode partial transversals by ten indexed cells and three missing values. -/

namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R3_H1_R1

open scoped BigOperators

private theorem erase_card (x : Fin 11) :
    ((Finset.univ : Finset (Fin 11)).erase x).card = 10 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]

private theorem common_missing (x y : Fin 11) :
    (∃ a : Fin 11, a ∉ Finset.univ.erase x ∧ a ∉ Finset.univ.erase y) ↔ x = y := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_ne_iff]
  constructor
  · rintro ⟨a, hx, hy⟩
    exact hx.symm.trans hy
  · intro h
    exact ⟨x, rfl, h⟩

private theorem full_score {score : Fin 103 → Fin 103 → ℕ}
    (upper : ∀ i j, i ≠ j → score i j ≤ 1)
    (lower : 103 * 102 ≤ ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i, score i j) :
    ∀ i j, i ≠ j → score i j = 1 := by
  intro i j hij
  by_contra h
  have below : score i j < 1 := lt_of_le_of_ne (upper i j hij) h
  have strictRow : (∑ b ∈ Finset.univ.erase i, score i b) <
      ∑ b ∈ Finset.univ.erase i, (1 : ℕ) := by
    refine Finset.sum_lt_sum (fun b hb => upper i b (Finset.mem_erase.mp hb).1.symm) ?_
    exact ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, below⟩
  have strictTotal : (∑ a : Fin 103, ∑ b ∈ Finset.univ.erase a, score a b) <
      ∑ a : Fin 103, ∑ b ∈ Finset.univ.erase a, (1 : ℕ) := by
    refine Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b hb =>
      upper a b (Finset.mem_erase.mp hb).1.symm) ⟨i, Finset.mem_univ i, strictRow⟩
  have count : (∑ a : Fin 103, ∑ b ∈ Finset.univ.erase a, (1 : ℕ)) = 103 * 102 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem, Finset.mem_univ, Finset.card_fin] <;> norm_num
  exact (not_lt_of_ge lower) (strictTotal.trans_eq count)

/-- Each list of ten indexed cells hits every row, column and symbol except its
specified missing value. Compatibility counts intersections and equal missing values. -/
def H1 : Prop :=
  ∃ (s : (Fin 11 × Fin 11) → Fin 11)
    (row col : Fin 103 → Fin 10 → Fin 11) (missing : Fin 103 → Fin 3 → Fin 11),
    let B (i : Fin 103) := Finset.univ.image (fun k : Fin 10 => (row i k, col i k))
    let c : Fin 3 → (Fin 11 × Fin 11) → Fin 11 := ![Prod.fst, Prod.snd, s]
    (∀ r : Fin 11, Function.Injective (fun k : Fin 11 => s (r, k))) ∧
    (∀ k : Fin 11, Function.Injective (fun r : Fin 11 => s (r, k))) ∧
    let cellCount (x : Fin 11 × Fin 11) :=
      (Finset.univ.filter (fun i : Fin 103 => x ∈ B i)).card
    let missingCount (d : Fin 3) (v : Fin 11) :=
      (Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card
    (∀ i d, (B i).image (c d) = Finset.univ.erase (missing i d)) ∧
    (∀ i j, i ≠ j →
      (B i ∩ B j).card +
        (Finset.univ.filter (fun d : Fin 3 => missing i d = missing j d)).card ≤ 1) ∧
    103 * 102 ≤
      (∑ x : Fin 11 × Fin 11, cellCount x * (cellCount x - 1)) +
      ∑ d : Fin 3, ∑ v : Fin 11, missingCount d v * (missingCount d v - 1)

/-- Count each shared cell and shared missing value by either its multiplicity
or the ordered pair of distinct blocks that shares it. -/
def H2 : Prop :=
  ∀ (B : Fin 103 → Finset (Fin 11 × Fin 11)) (missing : Fin 103 → Fin 3 → Fin 11),
    let cellCount (x : Fin 11 × Fin 11) :=
      (Finset.univ.filter (fun i : Fin 103 => x ∈ B i)).card
    let missingCount (d : Fin 3) (v : Fin 11) :=
      (Finset.univ.filter (fun i : Fin 103 => missing i d = v)).card
    (∑ x : Fin 11 × Fin 11, cellCount x * (cellCount x - 1)) +
      (∑ d : Fin 3, ∑ v : Fin 11, missingCount d v * (missingCount d v - 1)) =
      ∑ i : Fin 103, ∑ j ∈ Finset.univ.erase i,
        ((B i ∩ B j).card +
          (Finset.univ.filter (fun d : Fin 3 => missing i d = missing j d)).card)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R3.H1 := by
  rintro ⟨s, row, col, missing, rows, cols, image, upper, lower⟩ count
  let B (i : Fin 103) := Finset.univ.image (fun k : Fin 10 => (row i k, col i k))
  let c : Fin 3 → (Fin 11 × Fin 11) → Fin 11 := ![Prod.fst, Prod.snd, s]
  let score (i j : Fin 103) :=
    (B i ∩ B j).card + (Finset.univ.filter (fun d : Fin 3 => missing i d = missing j d)).card
  have pairs : ∀ i j, i ≠ j → score i j = 1 :=
    full_score upper (lower.trans_eq (count B missing))
  have image_card (i : Fin 103) (d : Fin 3) : ((B i).image (c d)).card = 10 := by
    rw [image i d]
    exact erase_card (missing i d)
  have size (i : Fin 103) : (B i).card = 10 := by
    apply Nat.le_antisymm
    · exact Finset.card_image_le.trans (Finset.card_fin 10).le
    · exact (image_card i 0).ge.trans Finset.card_image_le
  refine ⟨s, B, rows, cols, ?_, ?_⟩
  · intro i
    refine ⟨size i, fun d => Finset.card_image_iff.mp ?_⟩
    exact (image_card i d).trans (size i).symm
  · intro i j hij
    have filters :
        (Finset.univ.filter (fun d : Fin 3 =>
          ∃ a : Fin 11, a ∉ (B i).image (c d) ∧ a ∉ (B j).image (c d))) =
        (Finset.univ.filter (fun d : Fin 3 => missing i d = missing j d)) := by
      apply Finset.ext
      intro d
      simp only [Finset.mem_filter_univ]
      rw [image i d, image j d]
      exact common_missing (missing i d) (missing j d)
    change (B i ∩ B j).card +
      (Finset.univ.filter (fun d : Fin 3 =>
        ∃ a : Fin 11, a ∉ (B i).image (c d) ∧ a ∉ (B j).image (c d))).card = 1
    rw [filters]
    exact pairs i j hij

end OMA.R_Erdos723_erdos_723_variants_eq_12_R3_H1_R1
