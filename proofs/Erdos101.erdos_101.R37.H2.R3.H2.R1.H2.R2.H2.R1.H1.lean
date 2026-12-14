import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R37.H2.R3.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R37.H2.R3.H2.R1.H2.R2.H2.R1
-- H1 := eta n^4 quadruples (p, r, b, c) with p != r in A, b in B, c in C give a pair p != r and
-- delta n^4 tuples (b, b', c, c') with b != b', c != c' and all four (p, r, b, c) in Q.
-- Proof: delta = eta^4 / 2, M = ceil(4 / eta^4). The fibres G(p, r) = {(b, c) : (p, r, b, c) in Q}
-- over the at most n^2 pairs of A.offDiag cover Q, so one fibre has at least eta n^2 edges. In that
-- bipartite graph between B and C, Cauchy-Schwarz twice (degrees, then common neighbours) gives at
-- least eta^4 n^4 rectangles, of which at most 2 n^3 <= eta^4 n^4 / 2 have b = b' or c = c'.

open scoped Classical

namespace OMA.E101EF7

lemma c4b {α : Type} (X Y : Finset α) (E : Finset (α × α)) (n : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (hN : ⌈4 / κ ^ 4⌉₊ ≤ n) (hA : X.card ≤ n) (hB : Y.card ≤ n) (hE : E ⊆ X ×ˢ Y)
    (hEc : κ * (n : ℝ) ^ 2 ≤ E.card) :
    ∃ S : Finset ((α × α) × (α × α)), κ ^ 4 / 2 * (n : ℝ) ^ 4 ≤ (S.card : ℝ) ∧
      ∀ z ∈ S, z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧
        (z.1.1, z.2.1) ∈ E ∧ (z.1.1, z.2.2) ∈ E ∧
        (z.1.2, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ E := by
  let A := X
  let Bs := Y
  let deg : α → ℕ := fun a => (Bs.filter (fun b => (a, b) ∈ E)).card
  let f : α × α → ℕ := fun p => (A.filter (fun a => (a, p.1) ∈ E ∧ (a, p.2) ∈ E)).card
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
  let Tg := ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun z =>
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
  have hnR : ((4 / κ ^ 4 : ℝ)) ≤ n := Nat.ceil_le.1 hN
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
  exact ⟨Tg, by linarith, fun z hz => (Finset.mem_filter.1 hz).2⟩

end OMA.E101EF7

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro η hη
  refine ⟨η ^ 4 / 2, by positivity, ⌈4 / η ^ 4⌉₊, ?_⟩
  intro n hn A B C hA hB hC Q hQ hQc
  have hη4 : 0 < η ^ 4 := by positivity
  have hnpos : 0 < n := by
    have h1 : (0 : ℝ) < 4 / η ^ 4 := by positivity
    have h2 : (4 / η ^ 4 : ℝ) ≤ n := Nat.ceil_le.1 hn
    exact_mod_cast h1.trans_le h2
  let G : (ℝ × ℝ) × (ℝ × ℝ) → Finset ((ℝ × ℝ) × (ℝ × ℝ)) := fun pr =>
    (B ×ˢ C).filter (fun bc => (pr.1, pr.2, bc.1, bc.2) ∈ Q)
  have hQsub : Q.card ≤ ∑ pr ∈ A.offDiag, (G pr).card := by
    calc Q.card ≤ (A.offDiag.biUnion (fun pr => (G pr).image
          (fun bc => (pr.1, pr.2, bc.1, bc.2)))).card := by
          apply Finset.card_le_card
          intro q hq
          obtain ⟨h1, h2, h3, h4, h5⟩ := hQ q hq
          rw [Finset.mem_biUnion]
          exact ⟨(q.1, q.2.1), Finset.mem_offDiag.2 ⟨h1, h2, h3⟩, Finset.mem_image.2
            ⟨(q.2.2.1, q.2.2.2), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h4, h5⟩, hq⟩, rfl⟩⟩
      _ ≤ ∑ pr ∈ A.offDiag, ((G pr).image (fun bc => (pr.1, pr.2, bc.1, bc.2))).card :=
          Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
  have hQpos : 0 < Q.card := by
    have : (0 : ℝ) < η * (n : ℝ) ^ 4 := by positivity
    exact_mod_cast this.trans_le hQc
  have hne : A.offDiag.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    push_neg at h0
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 h0), Finset.sum_empty] at hQsub
    omega
  obtain ⟨pr, hpr, hmax⟩ := Finset.exists_max_image A.offDiag (fun pr => (G pr).card) hne
  have hQle : Q.card ≤ n ^ 2 * (G pr).card := by
    refine hQsub.trans ((Finset.sum_le_card_nsmul _ _ _ hmax).trans ?_)
    rw [smul_eq_mul]
    apply Nat.mul_le_mul_right
    rw [Finset.offDiag_card, sq]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hA hA)
  have hG : η * (n : ℝ) ^ 2 ≤ (G pr).card := by
    have h1 : η * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 * (G pr).card := by
      have := hQc.trans (show (Q.card : ℝ) ≤ ((n ^ 2 * (G pr).card : ℕ) : ℝ) by
        exact_mod_cast hQle)
      push_cast at this
      exact this
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h2 : (n : ℝ) ^ 2 * (η * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * (G pr).card := by
      calc (n : ℝ) ^ 2 * (η * (n : ℝ) ^ 2) = η * (n : ℝ) ^ 4 := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_left h2 hn2
  obtain ⟨S0, hS0, hS0p⟩ := OMA.E101EF7.c4b B C (G pr) n η hη hn hB hC
    (Finset.filter_subset _ _) hG
  obtain ⟨hp, hr, hpr'⟩ := Finset.mem_offDiag.1 hpr
  refine ⟨pr.1, hp, pr.2, hr, hpr', S0.image (fun z => (z.1.1, z.1.2, z.2.1, z.2.2)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · exact hS0
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩ ⟨⟨b1, b2⟩, b3, b4⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1 h2 h3 h4
      rfl
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨h1, h2, e1, e2, e3, e4⟩ := hS0p z hz
    refine ⟨h1, h2, ?_⟩
    intro b hb c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact (Finset.mem_filter.1 e1).2
    · exact (Finset.mem_filter.1 e2).2
    · exact (Finset.mem_filter.1 e3).2
    · exact (Finset.mem_filter.1 e4).2
