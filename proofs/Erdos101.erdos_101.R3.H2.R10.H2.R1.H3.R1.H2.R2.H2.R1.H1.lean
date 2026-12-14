import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R10.H2.R1.H3.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R10.H2.R1.H3.R1.H2.R2.H2.R1
-- H1 := if every point of V lies on more than |T| / (8 s) lines of F, there are more than
-- |T|^4 / k ordered rectangles (a, a', d, d') between colour classes 0 and 1, with k = (8 s)^4.
-- Proof: a point of colour 0 has at least deg(a) neighbours of colour 1 (the colour-1 point of each
-- line through a; two lines through a and d coincide), so at least r = |T| / (8 s) + 1 > |T| / (8 s).
-- Common neighbour counts and Cauchy-Schwarz twice give |X|^2 r^4 <= |Y|^2 * rectangles for
-- (X, Y) = (A, D) and (D, A); apply it with |X| >= |Y| to get r^4 <= rectangles.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101EF4

lemma cs4 {α : Type} (X Y : Finset α) (R : α → α → Prop) (r : ℕ)
    (hr : ∀ x ∈ X, r ≤ (Y.filter (fun y => R x y)).card) :
    X.card ^ 2 * r ^ 4 ≤ Y.card ^ 2 * (((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun z =>
      R z.1.1 z.2.1 ∧ R z.1.1 z.2.2 ∧ R z.1.2 z.2.1 ∧ R z.1.2 z.2.2)).card := by
  let deg : α → ℕ := fun a => (Y.filter (fun b => R a b)).card
  let f : α × α → ℕ := fun p => (X.filter (fun a => R a p.1 ∧ R a p.2)).card
  let K := ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun z =>
    R z.1.1 z.2.1 ∧ R z.1.1 z.2.2 ∧ R z.1.2 z.2.1 ∧ R z.1.2 z.2.2)
  have I2 : ∑ p ∈ Y ×ˢ Y, f p = ∑ a ∈ X, deg a ^ 2 := by
    simp only [f, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.card_filter, sq]
    simp only [deg]
    rw [← Finset.card_product, Finset.filter_product (fun b => R a b) (fun b => R a b)]
  have I3 : K.card = ∑ p ∈ Y ×ˢ Y, f p ^ 2 := by
    simp only [K]
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter, sq]
    simp only [f]
    rw [← Finset.card_product]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have CS2 : (∑ p ∈ Y ×ˢ Y, f p) ^ 2 ≤ Y.card ^ 2 * K.card := by
    rw [I3]
    refine (sq_sum_le_card_mul_sum_sq (s := Y ×ˢ Y) (f := f)).trans_eq ?_
    rw [Finset.card_product, sq, Nat.cast_id]
  have hlow : X.card * r ^ 2 ≤ ∑ a ∈ X, deg a ^ 2 := by
    calc X.card * r ^ 2 = ∑ _a ∈ X, r ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun a ha => Nat.pow_le_pow_left (hr a ha) 2)
  calc X.card ^ 2 * r ^ 4 = (X.card * r ^ 2) ^ 2 := by ring
    _ ≤ (∑ p ∈ Y ×ˢ Y, f p) ^ 2 := by rw [I2]; exact Nat.pow_le_pow_left hlow 2
    _ ≤ Y.card ^ 2 * K.card := CS2

end OMA.E101EF4

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro s hs
  refine ⟨(8 * s) ^ 4, ?_⟩
  intro T V hVT F hF color hcol hVne hdeg A D adj rect
  have hadj : ∀ p q, adj p q → adj q p := by
    rintro p q ⟨L, hL, hp, hq⟩; exact ⟨L, hL, hq, hp⟩
  -- the neighbour bound for a point of colour i towards colour j
  have hnb : ∀ (i j : Fin 4), i ≠ j → ∀ p ∈ V, color p = i →
      (F.filter (fun L => p ∈ L)).card ≤
        ((V.filter (fun q => color q = j)).filter (fun q => adj p q)).card := by
    intro i j hij p hpV hpc
    have hsub : F.filter (fun L => p ∈ L) ⊆
        ((V.filter (fun q => color q = j)).filter (fun q => adj p q)).biUnion
          (fun q => F.filter (fun L => p ∈ L ∧ q ∈ L)) := by
      intro L hL
      obtain ⟨hLF, hpL⟩ := Finset.mem_filter.1 hL
      obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (hcol L hLF j)
      have hqm : q ∈ V.filter (fun x => x ∈ L ∧ color x = j) := by rw [hq]; simp
      obtain ⟨hqV, hqL, hqc⟩ := Finset.mem_filter.1 hqm
      rw [Finset.mem_biUnion]
      exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hqV, hqc⟩, L, hLF, hpL, hqL⟩,
        Finset.mem_filter.2 ⟨hLF, hpL, hqL⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc _ ≤ ∑ _q ∈ (V.filter (fun q => color q = j)).filter (fun q => adj p q), 1 := by
          apply Finset.sum_le_sum
          intro q hq
          have hqc : color q = j := (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2
          have hpq : p ≠ q := by rintro rfl; exact hij (hpc.symm.trans hqc)
          apply Finset.card_le_one.2
          intro L1 h1 L2 h2
          obtain ⟨hL1F, hp1, hq1⟩ := Finset.mem_filter.1 h1
          obtain ⟨hL2F, hp2, hq2⟩ := Finset.mem_filter.1 h2
          obtain ⟨⟨a1, -, b1, -, -, e1⟩, -⟩ := (hF L1 hL1F).1
          obtain ⟨⟨a2, -, b2, -, -, e2⟩, -⟩ := (hF L2 hL2F).1
          subst e1 e2
          exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq).symm.trans
            (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have h8 : 0 < 8 * s := by omega
  set r := T.card / (8 * s) + 1 with hrdef
  have hrA : ∀ a ∈ A, r ≤ (D.filter (fun d => adj a d)).card := by
    intro a ha
    obtain ⟨haV, hac⟩ := Finset.mem_filter.1 ha
    have h1 := hnb 0 1 (by decide) a haV hac
    have h2 := hdeg a haV
    have h3 : T.card < (D.filter (fun d => adj a d)).card * (8 * s) := by
      calc T.card < 8 * s * (F.filter (fun L => a ∈ L)).card := h2
        _ ≤ 8 * s * (D.filter (fun d => adj a d)).card := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have := (Nat.div_lt_iff_lt_mul h8).2 h3
    omega
  have hrD : ∀ d ∈ D, r ≤ (A.filter (fun a => adj d a)).card := by
    intro d hd
    obtain ⟨hdV, hdc⟩ := Finset.mem_filter.1 hd
    have h1 := hnb 1 0 (by decide) d hdV hdc
    have h2 := hdeg d hdV
    have h3 : T.card < (A.filter (fun a => adj d a)).card * (8 * s) := by
      calc T.card < 8 * s * (F.filter (fun L => d ∈ L)).card := h2
        _ ≤ 8 * s * (A.filter (fun a => adj d a)).card := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have := (Nat.div_lt_iff_lt_mul h8).2 h3
    omega
  -- some line exists, so both classes are nonempty
  obtain ⟨p, hp⟩ := hVne
  have hpos : 0 < (F.filter (fun L => p ∈ L)).card := by
    have := hdeg p hp
    rcases Nat.eq_zero_or_pos (F.filter (fun L => p ∈ L)).card with h | h
    · rw [h, mul_zero] at this; omega
    · exact h
  obtain ⟨L, hL⟩ := Finset.card_pos.1 hpos
  have hLF := (Finset.mem_filter.1 hL).1
  have hApos : 0 < A.card := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (hcol L hLF 0)
    have hqm : q ∈ V.filter (fun x => x ∈ L ∧ color x = 0) := by rw [hq]; simp
    obtain ⟨hqV, -, hqc⟩ := Finset.mem_filter.1 hqm
    exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hqV, hqc⟩⟩
  have hDpos : 0 < D.card := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (hcol L hLF 1)
    have hqm : q ∈ V.filter (fun x => x ∈ L ∧ color x = 1) := by rw [hq]; simp
    obtain ⟨hqV, -, hqc⟩ := Finset.mem_filter.1 hqm
    exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hqV, hqc⟩⟩
  have hsw : ∀ S : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)), (∀ z ∈ S,
      ((z.1.1 ∈ D ∧ z.1.2 ∈ D) ∧ z.2.1 ∈ A ∧ z.2.2 ∈ A) ∧
      adj z.1.1 z.2.1 ∧ adj z.1.1 z.2.2 ∧ adj z.1.2 z.2.1 ∧ adj z.1.2 z.2.2) →
      S.card ≤ rect.card := by
    intro S hS
    apply Finset.card_le_card_of_injOn Prod.swap
    · intro z hz
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, a1, a2, a3, a4⟩ := hS z (Finset.mem_coe.1 hz)
      apply Finset.mem_coe.2
      simp only [rect, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨⟨h3, h4⟩, h1, h2⟩, hadj _ _ a1, hadj _ _ a3, hadj _ _ a2, hadj _ _ a4⟩
    · intro z _ w _ h
      exact Prod.swap_injective h
  have hr4 : r ^ 4 ≤ rect.card := by
    rcases le_or_gt D.card A.card with hle | hlt
    · have hc := OMA.E101EF4.cs4 A D adj r (fun x hx => by
        convert hrA x hx using 2 <;> ext y <;> simp)
      have hc' : A.card ^ 2 * r ^ 4 ≤ D.card ^ 2 * rect.card :=
        hc.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (fun z hz => by
          simp only [rect, Finset.mem_filter, Finset.mem_product] at hz ⊢
          exact hz)))
      have h1 : D.card ^ 2 * r ^ 4 ≤ D.card ^ 2 * rect.card :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)).trans hc'
      exact Nat.le_of_mul_le_mul_left h1 (pow_pos hDpos 2)
    · have hc := OMA.E101EF4.cs4 D A adj r (fun x hx => by
        convert hrD x hx using 2 <;> ext y <;> simp)
      have h1 : A.card ^ 2 * r ^ 4 ≤ A.card ^ 2 * rect.card :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlt.le 2)).trans
          (hc.trans (Nat.mul_le_mul_left _ (hsw _ (fun z hz => by
            simpa only [Finset.mem_filter, Finset.mem_product] using hz))))
      exact Nat.le_of_mul_le_mul_left h1 (pow_pos hApos 2)
  have hm : T.card < 8 * s * r := Nat.lt_mul_div_succ _ h8
  calc T.card ^ 4 < (8 * s * r) ^ 4 := Nat.pow_lt_pow_left hm (by norm_num)
    _ = (8 * s) ^ 4 * r ^ 4 := by ring
    _ ≤ (8 * s) ^ 4 * rect.card := Nat.mul_le_mul_left _ hr4
