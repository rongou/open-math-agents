import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1

/-! Reduce the incidence estimate to centers with disjoint row-and-column crosses. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R3

open scoped Classical

/-- Greedy packing of closed neighborhoods in a graph of maximum degree four.
A chosen center excludes at most twenty-five candidates at distance at most two. -/
def H1 : Prop :=
  ∀ (α : Type) (V T : Finset α) (R : α → α → Prop), T ⊆ V →
    (∀ x ∈ V, ∀ y ∈ V, R x y → R y x) →
    (∀ x ∈ V, (V.filter (R x)).card ≤ 5) →
    ∃ U ⊆ T, T.card ≤ 25 * U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z ∈ V, R x z → ¬ R y z

/-- The geometric estimate for centers supported on disjoint crosses. -/
def H2 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ P L T : Finset (ℝ × ℝ),
    M ≤ P.card → T ⊆ P →
    (∀ b : ℝ, (P.filter (fun p => p.1 = b)).card ≤ 3) →
    (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ z ∈ P,
      (z.1 = x.1 ∨ z.2 = x.2) → ¬ (z.1 = y.1 ∨ z.2 = y.2)) →
    (∀ p ∈ T, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3 ∧
      a * P.card ≤ (L.filter (fun l => J l p)).card) →
    (T.card : ℝ) ≤ a * P.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1.H3 := by
  classical
  intro pack sparse a ha
  obtain ⟨M, hm⟩ := sparse (a / 25) (by positivity)
  refine ⟨M, ?_⟩
  intro P L T hM hTP hc hr hcap hfour ht
  let R := fun (x z : ℝ × ℝ) => z.1 = x.1 ∨ z.2 = x.2
  have hbound : ∀ x ∈ P, (P.filter (R x)).card ≤ 5 := by
    intro x hx
    let A := P.filter (fun z => z.1 = x.1)
    let B := P.filter (fun z => z.2 = x.2)
    have he : P.filter (R x) = A ∪ B := by ext z; simp [A, B, R, and_or_left]
    have hinter : x ∈ A ∩ B := by simp [A, B, hx]
    have hpos := Finset.card_pos.mpr ⟨x, hinter⟩
    have hsum := Finset.card_union_add_card_inter A B
    have hA : A.card ≤ 3 := hc _
    have hB : B.card ≤ 3 := hr _
    rw [he]
    omega
  obtain ⟨U, hu, hsize, hd⟩ := pack _ P T R hTP (by
    intro x _ y _ h
    exact h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)) (by
      intro x hx
      convert hbound x hx using 3)
  have hU := hm P L U hM (hu.trans hTP) hc hr hcap hfour hd (by
    intro x hx
    obtain ⟨hcol, hrow, hdeg⟩ := ht x (hu hx)
    exact ⟨hcol, hrow, (mul_le_mul_of_nonneg_right (by linarith : a / 25 ≤ a)
      (Nat.cast_nonneg P.card)).trans hdeg⟩)
  have hcast : (T.card : ℝ) ≤ 25 * U.card := by exact_mod_cast hsize
  linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R3
