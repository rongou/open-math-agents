import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1.H2.R1.H2.R1
-- H1 := if every point of T lies on at least eps |T| lines of C, the outer-strip graph E has at
-- least delta |T|^4 ordered rectangles with distinct vertices on each side.
-- Proof: each line of C has exactly 4 points of T, so 4 |C| = sum of degrees >= eps |T|^2. Each line
-- of C contains a point x with x 0 < a and a point y with b < y 0, and line[x, y] is that line, so
-- the edge set Es of E in T x T has |Es| >= |C| >= (eps / 4) |T|^2. Then C4 supersaturation with
-- kappa = eps / 4: delta = kappa^4 / 2, N = ceil(4 / kappa^4); with deg(a) and common-neighbour
-- counts f, Cauchy-Schwarz twice gives at least kappa^4 n^4 rectangles, and the degenerate ones
-- (equal vertices on one side) number at most 2 n^3 <= kappa^4 n^4 / 2.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101EF6

lemma four_pts {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) : (T.filter (fun p => p ∈ L)).card = 4 := by
  rw [← hL.2, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

lemma line_of {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

lemma c4 (κ : ℝ) (hκ : 0 < κ) : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (T : Finset ℝ²) (E : Finset (ℝ² × ℝ²)), N ≤ T.card → E ⊆ T ×ˢ T →
    κ * (T.card : ℝ)^2 ≤ E.card →
    δ * (T.card : ℝ)^4 ≤ ((((T ×ˢ T) ×ˢ (T ×ˢ T)).filter (fun r =>
      r.1.1 ≠ r.1.2 ∧ r.2.1 ≠ r.2.2 ∧
      (r.1.1, r.2.1) ∈ E ∧ (r.1.1, r.2.2) ∈ E ∧
      (r.1.2, r.2.1) ∈ E ∧ (r.1.2, r.2.2) ∈ E)).card : ℝ) := by
  refine ⟨κ ^ 4 / 2, by positivity, ⌈4 / κ ^ 4⌉₊, ?_⟩
  intro T E hN hE hEc
  let A := T
  let Bs := T
  set n := T.card with hndef
  have hA : A.card ≤ n := le_rfl
  have hB : Bs.card ≤ n := le_rfl
  let deg : ℝ² → ℕ := fun a => (Bs.filter (fun b => (a, b) ∈ E)).card
  let f : ℝ² × ℝ² → ℕ := fun p => (A.filter (fun a => (a, p.1) ∈ E ∧ (a, p.2) ∈ E)).card
  let K := ((A ×ˢ A) ×ˢ (Bs ×ˢ Bs)).filter (fun z =>
    (z.1.1, z.2.1) ∈ E ∧ (z.1.1, z.2.2) ∈ E ∧ (z.1.2, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ E)
  -- identities
  have I1 : ∑ a ∈ A, deg a = E.card := by
    have h1 : (A ×ˢ Bs).filter (fun x => x ∈ E) = E := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hx; exact hE hx
    rw [← h1, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [deg]; rw [Finset.card_filter]
  have I2 : ∑ p ∈ Bs ×ˢ Bs, f p = ∑ a ∈ A, deg a ^ 2 := by
    simp only [f, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.card_filter, sq]
    simp only [deg]
    rw [← Finset.card_product, Finset.filter_product (fun b => (a, b) ∈ E) (fun b => (a, b) ∈ E)]
  have I3 : K.card = ∑ p ∈ Bs ×ˢ Bs, f p ^ 2 := by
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
  -- Cauchy-Schwarz
  have CS1 : E.card ^ 2 ≤ n * ∑ p ∈ Bs ×ˢ Bs, f p := by
    rw [I2, ← I1]
    exact (sq_sum_le_card_mul_sum_sq (s := A) (f := deg)).trans
      (Nat.mul_le_mul_right _ hA)
  have CS2 : (∑ p ∈ Bs ×ˢ Bs, f p) ^ 2 ≤ n ^ 2 * K.card := by
    rw [I3]
    refine (sq_sum_le_card_mul_sum_sq (s := Bs ×ˢ Bs) (f := f)).trans
      (Nat.mul_le_mul_right _ ?_)
    rw [Finset.card_product, sq]; exact Nat.mul_le_mul hB hB
  have hE4 : E.card ^ 4 ≤ n ^ 4 * K.card := by
    have h1 : (E.card ^ 2) ^ 2 ≤ (n * ∑ p ∈ Bs ×ˢ Bs, f p) ^ 2 := Nat.pow_le_pow_left CS1 2
    calc E.card ^ 4 = (E.card ^ 2) ^ 2 := by ring
      _ ≤ (n * ∑ p ∈ Bs ×ˢ Bs, f p) ^ 2 := h1
      _ = n ^ 2 * (∑ p ∈ Bs ×ˢ Bs, f p) ^ 2 := by ring
      _ ≤ n ^ 2 * (n ^ 2 * K.card) := Nat.mul_le_mul_left _ CS2
      _ = n ^ 4 * K.card := by ring
  -- degenerate quadruples
  let Tg := ((T ×ˢ T) ×ˢ (T ×ˢ T)).filter (fun z =>
        z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧
        (z.1.1, z.2.1) ∈ E ∧ (z.1.1, z.2.2) ∈ E ∧
        (z.1.2, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ E)
  let D1 := (A.image (fun a => (a, a))) ×ˢ (Bs ×ˢ Bs)
  let D2 := (A ×ˢ A) ×ˢ (Bs.image (fun b => (b, b)))
  have hsub : K ⊆ Tg ∪ D1 ∪ D2 := by
    intro z hz
    simp only [K, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, he⟩ := hz
    by_cases h1 : z.1.1 = z.1.2
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨z.1.1, ha1, ?_⟩, Finset.mem_product.2 ⟨hb1, hb2⟩⟩
      exact Prod.ext rfl h1
    by_cases h2 : z.2.1 = z.2.2
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨ha1, ha2⟩, Finset.mem_image.2 ⟨z.2.1, hb1, ?_⟩⟩
      exact Prod.ext rfl h2
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      simp only [Tg, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, h1, h2, he⟩
  have hD1 : D1.card ≤ n ^ 3 := by
    simp only [D1]
    rw [Finset.card_product, Finset.card_product]
    have := (Finset.card_image_le (s := A) (f := fun a => (a, a))).trans hA
    calc _ ≤ n * (n * n) := Nat.mul_le_mul this (Nat.mul_le_mul hB hB)
      _ = n ^ 3 := by ring
  have hD2 : D2.card ≤ n ^ 3 := by
    simp only [D2]
    rw [Finset.card_product, Finset.card_product]
    have := (Finset.card_image_le (s := Bs) (f := fun b => (b, b))).trans hB
    calc _ ≤ (n * n) * n := Nat.mul_le_mul (Nat.mul_le_mul hA hA) this
      _ = n ^ 3 := by ring
  have hKle : K.card ≤ Tg.card + n ^ 3 + n ^ 3 := by
    have := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Tg ∪ D1) D2
    have h3 := Finset.card_union_le Tg D1
    omega
  -- real arithmetic
  have hnR : ((4 / κ ^ 4 : ℝ)) ≤ n := by
    have := Nat.ceil_le.1 hN
    exact this
  have hκ4 : 0 < κ ^ 4 := by positivity
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnR
  have hE4R : ((E.card : ℝ)) ^ 4 ≤ (n : ℝ) ^ 4 * K.card := by exact_mod_cast hE4
  have hEκ : (κ * (n : ℝ) ^ 2) ^ 4 ≤ (E.card : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hEc 4
  have hK : κ ^ 4 * (n : ℝ) ^ 4 ≤ K.card := by
    have h1 : (n : ℝ) ^ 4 * (κ ^ 4 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 4 * K.card := by
      calc (n : ℝ) ^ 4 * (κ ^ 4 * (n : ℝ) ^ 4) = (κ * (n : ℝ) ^ 2) ^ 4 := by ring
        _ ≤ _ := hEκ.trans hE4R
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hKR : (K.card : ℝ) ≤ Tg.card + 2 * (n : ℝ) ^ 3 := by
    have : (K.card : ℝ) ≤ ((Tg.card + n ^ 3 + n ^ 3 : ℕ) : ℝ) := by exact_mod_cast hKle
    push_cast at this; linarith
  have hbig : 2 * (n : ℝ) ^ 3 ≤ κ ^ 4 / 2 * (n : ℝ) ^ 4 := by
    have h1 : 4 ≤ κ ^ 4 * n := by
      have := mul_le_mul_of_nonneg_left hnR hκ4.le
      rwa [mul_div_cancel₀ _ hκ4.ne'] at this
    have h2 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  show κ ^ 4 / 2 * (n : ℝ) ^ 4 ≤ (Tg.card : ℝ)
  linarith

end OMA.E101EF6

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := OMA.E101EF6.c4 (ε / 4) (by positivity)
  refine ⟨δ, hδ, N, ?_⟩
  intro T hT _hcap a t b hat htb C hC hdeg E P Q
  let Es := (T ×ˢ T).filter (fun xy : ℝ² × ℝ² => E xy.1 xy.2)
  have hEs : Es ⊆ T ×ˢ T := Finset.filter_subset _ _
  have hsum : ∑ p ∈ T, (C.filter (fun L => p ∈ L)).card = 4 * C.card := by
    calc ∑ p ∈ T, (C.filter (fun L => p ∈ L)).card
        = ∑ p ∈ T, ∑ L ∈ C, if p ∈ L then 1 else 0 :=
          Finset.sum_congr rfl (fun p _ => Finset.card_filter _ _)
      _ = ∑ L ∈ C, ∑ p ∈ T, if p ∈ L then 1 else 0 := Finset.sum_comm
      _ = ∑ _L ∈ C, 4 := Finset.sum_congr rfl (fun L hL => by
          rw [← Finset.card_filter]; exact OMA.E101EF6.four_pts (hC L hL).1)
      _ = 4 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hCbig : ε / 4 * (T.card : ℝ) ^ 2 ≤ C.card := by
    have h1 : ∑ _p ∈ T, (ε * T.card : ℝ) ≤ ∑ p ∈ T, ((C.filter (fun L => p ∈ L)).card : ℝ) :=
      Finset.sum_le_sum hdeg
    have h2 : ∑ p ∈ T, ((C.filter (fun L => p ∈ L)).card : ℝ) = 4 * C.card := by
      exact_mod_cast hsum
    rw [Finset.sum_const, nsmul_eq_mul, h2] at h1
    nlinarith
  have hCE : C.card ≤ Es.card := by
    have hsub : C ⊆ Es.image (fun xy : ℝ² × ℝ² => line[ℝ, xy.1, xy.2]) := by
      intro L hL
      obtain ⟨hL4, ⟨x, hxT, hxL, hxa⟩, -, -, ⟨y, hyT, hyL, hyb⟩⟩ := hC L hL
      have hxy : x ≠ y := by
        intro h
        rw [h] at hxa
        linarith
      rw [Finset.mem_image]
      exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxT, hyT⟩, hxa, hyb, L, hL,
        hxL, hyL⟩, OMA.E101EF6.line_of hL4 hxL hyL hxy⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hEbig : ε / 4 * (T.card : ℝ) ^ 2 ≤ Es.card :=
    hCbig.trans (by exact_mod_cast hCE)
  refine (hN T Es hT hEs hEbig).trans ?_
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzP, h1, h2, e1, e2, e3, e4⟩ := Finset.mem_filter.1 hz
  exact Finset.mem_filter.2 ⟨hzP, h1, h2, (Finset.mem_filter.1 e1).2, (Finset.mem_filter.1 e2).2,
    (Finset.mem_filter.1 e3).2, (Finset.mem_filter.1 e4).2⟩
