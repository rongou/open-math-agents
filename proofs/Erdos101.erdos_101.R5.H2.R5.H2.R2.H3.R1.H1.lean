import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R5.H2.R2.H3.R1
-- H1 := kappa |V|^2 edges between X 0 and X 3 give >= delta |V|^4 ordered four-cycles with distinct
-- vertices on each side.
-- Proof: delta = kappa^4 / 2, N = ceil(4 / kappa^4). With deg(a) = #neighbours of a and
-- f(b,b') = #common neighbours, Cauchy-Schwarz twice gives
-- |E|^2 <= n sum_a deg(a)^2 = n sum_(b,b') f(b,b') and (sum f)^2 <= n^2 sum f^2 = n^2 K,
-- K = all (a,a',b,b') with four edges; so K >= kappa^4 n^4. Quadruples with a = a' or b = b'
-- number at most 2 n^3 <= kappa^4 n^4 / 2.

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2_H3_R1.H1 := by
  intro κ hκ
  refine ⟨κ ^ 4 / 2, by positivity, ⌈4 / κ ^ 4⌉₊, ?_⟩
  intro V X E hN hX hE hEc
  set A := X 0 with hAdef
  set Bs := X 3 with hBdef
  set n := V.card with hndef
  have hA : A.card ≤ n := Finset.card_le_card (hX 0)
  have hB : Bs.card ≤ n := Finset.card_le_card (hX 3)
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
  let Tg := ((X 0 ×ˢ X 0) ×ˢ (X 3 ×ˢ X 3)).filter (fun z =>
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
