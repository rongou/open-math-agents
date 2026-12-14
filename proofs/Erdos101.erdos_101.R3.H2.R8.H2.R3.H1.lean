import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R3

/-! Count labelled boxes by doubling one coordinate at a time and discarding equal pairs. -/

open Finset EuclideanGeometry
open scoped Classical

private noncomputable def indicator (p : Prop) : ℕ := if p then 1 else 0

private lemma filter_count {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, indicator (p x) := by
  calc
    _ = ∑ x ∈ s, (if p x then 1 else 0 : ℕ) := (sum_boole (R := ℕ) p s).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      by_cases hx : p x <;> simp [indicator, hx]

private lemma double_last {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) (d : ℕ) (hb : 2 * d ^ 2 ≤ B.card)
    (h : A.card * B.card ≤ d * ∑ a ∈ A, ∑ b ∈ B, indicator (P a b)) :
    A.card * B.card ^ 2 ≤ (2 * d ^ 2) *
      ∑ p ∈ B ×ˢ B, ∑ a ∈ A, indicator (p.1 ≠ p.2 ∧ P a p.1 ∧ P a p.2) := by
  classical
  let S (a : α) := B.filter (P a)
  have hs : ∀ a, (∑ b ∈ B, indicator (P a b)) = (S a).card := by
    intro a
    simp [S, indicator]
  simp_rw [hs] at h
  have hp (a : α) : (∑ p ∈ B ×ˢ B, indicator (p.1 ≠ p.2 ∧ P a p.1 ∧ P a p.2)) =
      (S a).offDiag.card := by
    rw [← filter_count]
    apply congrArg Finset.card
    ext p
    simp [S, and_comm, and_left_comm, and_assoc]
  rw [sum_comm]
  simp_rw [hp]
  have split (a : α) : (S a).card ^ 2 = (S a).offDiag.card + (S a).card := by
    rw [offDiag_card, sq]
    cases hc : (S a).card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  have cs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun a => (S a).card)
  simp_rw [split, sum_add_distrib] at cs
  have upper : ∑ a ∈ A, (S a).card ≤ A.card * B.card := by
    exact (sum_le_sum (fun a _ => card_filter_le B (P a))).trans_eq (by simp)
  by_cases hz : A.card = 0
  · simp [hz]
  have hsq := Nat.pow_le_pow_left h 2
  have bound := Nat.mul_le_mul_left (d ^ 2) cs
  have cancelled : A.card * B.card ^ 2 ≤ d ^ 2 *
      ((∑ a ∈ A, (S a).offDiag.card) + ∑ a ∈ A, (S a).card) := by
    apply Nat.le_of_mul_le_mul_left (c := A.card) _ (by omega)
    nlinarith only [hsq, bound]
  have small := Nat.mul_le_mul_left (A.card * B.card) hb
  nlinarith only [cancelled, small, Nat.mul_le_mul_left (d ^ 2) upper]

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3.H1 := by
  classical
  intro d hd
  let D (x : ℕ) := 2 * x ^ 2
  have grow (x : ℕ) : x ≤ D x := by
    cases x <;> simp [D]
    nlinarith
  refine ⟨D (D (D (D d))), D (D (D (D d))), by dsimp [D]; positivity, ?_⟩
  intro B hm E entries dense
  let C := B ×ˢ B
  let P0 (a b c e : ℝ²) := ![a,b,c,e] ∈ E
  let P1 (p : ℝ² × ℝ²) (a : ℝ²) (b : ℝ²) (c : ℝ²) :=
    p.1 ≠ p.2 ∧ P0 a b c p.1 ∧ P0 a b c p.2
  let P2 (p : ℝ² × ℝ²) (a : (ℝ² × ℝ²)) (b : ℝ²) (c : ℝ²) :=
    p.1 ≠ p.2 ∧ P1 a b c p.1 ∧ P1 a b c p.2
  let P3 (p : ℝ² × ℝ²) (a : (ℝ² × ℝ²)) (b : (ℝ² × ℝ²)) (c : ℝ²) :=
    p.1 ≠ p.2 ∧ P2 a b c p.1 ∧ P2 a b c p.2
  let P4 (p : ℝ² × ℝ²) (a : (ℝ² × ℝ²)) (b : (ℝ² × ℝ²)) (c : (ℝ² × ℝ²)) :=
    p.1 ≠ p.2 ∧ P3 a b c p.1 ∧ P3 a b c p.2

  let T := B ×ˢ (B ×ˢ (B ×ˢ B))
  let tup (t : ℝ² × ℝ² × ℝ² × ℝ²) := ![t.1,t.2.1,t.2.2.1,t.2.2.2]
  let S := T.filter (fun t => tup t ∈ E)
  have cover : E ⊆ S.image tup := by
    intro e he
    have eqn : tup (e 0,e 1,e 2,e 3) = e := by funext i; fin_cases i <;> rfl
    apply mem_image.mpr ⟨(e 0,e 1,e 2,e 3), ?_, eqn⟩
    exact mem_filter.mpr ⟨by simp [T, entries e he], eqn ▸ he⟩
  have size := (card_le_card cover).trans card_image_le
  have start := dense.trans (Nat.mul_le_mul_left d size)
  dsimp only [S] at start
  rw [filter_count] at start
  simp only [T, sum_product] at start
  have next0 := double_last (B ×ˢ (B ×ˢ B)) B
    (fun t x => P0 t.1 t.2.1 t.2.2 x) (d) (by
      exact (le_trans (grow _) (le_trans (grow _) (le_trans (grow _) hm)))) (by
      simp only [card_product, sum_product]
      convert start using 1 <;> first | rfl | ring)
  simp only [card_product, sum_product] at next0
  have next1 := double_last (C ×ˢ (B ×ˢ B)) B
    (fun t x => P1 t.1 t.2.1 t.2.2 x) (D (d)) (by
      exact (le_trans (grow _) (le_trans (grow _) hm))) (by
      simp only [C, card_product, sum_product]
      convert next0 using 1
      ring)
  simp only [C, card_product, sum_product] at next1
  have next2 := double_last (C ×ˢ (C ×ˢ B)) B
    (fun t x => P2 t.1 t.2.1 t.2.2 x) (D (D (d))) (by
      exact (le_trans (grow _) hm)) (by
      simp only [C, card_product, sum_product]
      convert next1 using 1
      ring)
  simp only [C, card_product, sum_product] at next2
  have next3 := double_last (C ×ˢ (C ×ˢ C)) B
    (fun t x => P3 t.1 t.2.1 t.2.2 x) (D (D (D (d)))) (by
      exact hm) (by
      simp only [C, card_product, sum_product]
      convert next2 using 1
      ring)
  simp only [C, card_product, sum_product] at next3

  let U := C ×ˢ (C ×ˢ (C ×ˢ C))
  let G := U.filter (fun t => P4 t.1 t.2.1 t.2.2.1 t.2.2.2)
  let pair (p : ℝ² × ℝ²) := ![p.1,p.2]
  let box (t : (ℝ² × ℝ²) × (ℝ² × ℝ²) × (ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
    ![pair t.1,pair t.2.1,pair t.2.2.1,pair t.2.2.2]
  have inj : Function.Injective box := by
    intro t u h
    exact congrArg (fun f : Fin 4 → Fin 2 → ℝ² =>
      ((f 0 0,f 0 1),(f 1 0,f 1 1),(f 2 0,f 2 1),(f 3 0,f 3 1))) h

  refine ⟨G.image box, ?_, ?_⟩
  · rw [card_image_of_injective _ inj]
    dsimp only [G]
    rw [filter_count]
    simp only [U, C, sum_product]
    convert next3 using 1
    ring
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
    dsimp only [G] at ht
    simp only [mem_filter] at ht
    have h := ht.2
    change P4 t.1 t.2.1 t.2.2.1 t.2.2.2 at h
    dsimp only [P4,P3,P2,P1,P0] at h
    constructor
    · have pinj (p : ℝ² × ℝ²) (hne : p.1 ≠ p.2) : Function.Injective (pair p) := by
        intro x y he
        fin_cases x <;> fin_cases y <;> first | rfl | exact (hne he).elim | exact (hne he.symm).elim
      intro i
      fin_cases i
      · exact pinj _ h.1
      · exact pinj _ h.2.1.1
      · exact pinj _ h.2.1.2.1.1
      · exact pinj _ h.2.1.2.1.2.1.1
    · intro v
      have ev (i : Fin 4) : v i = 0 ∨ v i = 1 := by omega
      rw [show (fun i => box t i (v i)) =
          ![box t 0 (v 0),box t 1 (v 1),box t 2 (v 2),box t 3 (v 3)] by
            funext i; fin_cases i <;> rfl]
      rcases ev 0 with h0 | h0 <;> rcases ev 1 with h1 | h1 <;>
        rcases ev 2 with h2 | h2 <;> rcases ev 3 with h3 | h3 <;> rw [h0,h1,h2,h3]
      · exact h.2.1.2.1.2.1.2.1
      · exact h.2.1.2.1.2.1.2.2
      · exact h.2.1.2.1.2.2.2.1
      · exact h.2.1.2.1.2.2.2.2
      · exact h.2.1.2.2.2.1.2.1
      · exact h.2.1.2.2.2.1.2.2
      · exact h.2.1.2.2.2.2.2.1
      · exact h.2.1.2.2.2.2.2.2
      · exact h.2.2.2.1.2.1.2.1
      · exact h.2.2.2.1.2.1.2.2
      · exact h.2.2.2.1.2.2.2.1
      · exact h.2.2.2.1.2.2.2.2
      · exact h.2.2.2.2.2.1.2.1
      · exact h.2.2.2.2.2.1.2.2
      · exact h.2.2.2.2.2.2.2.1
      · exact h.2.2.2.2.2.2.2.2
