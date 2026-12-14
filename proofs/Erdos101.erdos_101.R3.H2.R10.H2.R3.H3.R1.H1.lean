import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R1

open EuclideanGeometry
open scoped Classical Finset

namespace OMA.H1aux

theorem c4 (T : Finset ℝ²) (E : Finset (ℝ² × ℝ²)) (hE : E ⊆ T ×ˢ T) :
    E.card ^ 4 ≤ T.card ^ 4 * ∑ x1 ∈ T, ∑ x2 ∈ T, ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if ((x1, y1) ∈ E ∧ (x2, y1) ∈ E) ∧ ((x1, y2) ∈ E ∧ (x2, y2) ∈ E) then 1 else 0) := by
  set n := T.card
  let deg : ℝ² → ℕ := fun y => ∑ x ∈ T, if (x, y) ∈ E then 1 else 0
  let c : ℝ² → ℝ² → ℕ := fun x1 x2 => ∑ y ∈ T, if (x1, y) ∈ E ∧ (x2, y) ∈ E then 1 else 0
  have h1 : E.card = ∑ y ∈ T, deg y := by
    have : E = (T ×ˢ T).filter (· ∈ E) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hE h, h⟩, fun h => h.2⟩
    rw [this, Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  have h2 : ∑ y ∈ T, deg y ^ 2 = ∑ x1 ∈ T, ∑ x2 ∈ T, c x1 x2 := by
    simp only [deg, c, sq, Finset.sum_mul_sum, ite_zero_mul_ite_zero, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.sum_comm]
  have h3 : ∀ x1 x2, c x1 x2 ^ 2 = ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if ((x1, y1) ∈ E ∧ (x2, y1) ∈ E) ∧ ((x1, y2) ∈ E ∧ (x2, y2) ∈ E) then 1 else 0) := by
    intro x1 x2
    simp only [c, sq, Finset.sum_mul_sum, ite_zero_mul_ite_zero, mul_one]
  have cs1 : (∑ y ∈ T, deg y) ^ 2 ≤ n * ∑ y ∈ T, deg y ^ 2 := sq_sum_le_card_mul_sum_sq
  have cs2 : (∑ x1 ∈ T, ∑ x2 ∈ T, c x1 x2) ^ 2 ≤
      n ^ 2 * ∑ x1 ∈ T, ∑ x2 ∈ T, c x1 x2 ^ 2 := by
    calc (∑ x1 ∈ T, ∑ x2 ∈ T, c x1 x2) ^ 2
        ≤ n * ∑ x1 ∈ T, (∑ x2 ∈ T, c x1 x2) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ n * ∑ x1 ∈ T, n * ∑ x2 ∈ T, c x1 x2 ^ 2 := by
          gcongr with x1 _
          exact sq_sum_le_card_mul_sum_sq
      _ = n ^ 2 * ∑ x1 ∈ T, ∑ x2 ∈ T, c x1 x2 ^ 2 := by
          rw [← Finset.mul_sum]; ring
  have key : ∑ x1 ∈ T, ∑ x2 ∈ T, c x1 x2 ^ 2 = ∑ x1 ∈ T, ∑ x2 ∈ T, ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if ((x1, y1) ∈ E ∧ (x2, y1) ∈ E) ∧ ((x1, y2) ∈ E ∧ (x2, y2) ∈ E) then 1 else 0) := by
    simp only [h3]
  rw [← key]
  calc E.card ^ 4 = ((∑ y ∈ T, deg y) ^ 2) ^ 2 := by rw [h1]; ring
    _ ≤ (n * ∑ y ∈ T, deg y ^ 2) ^ 2 := by gcongr
    _ = n ^ 2 * (∑ x1 ∈ T, ∑ x2 ∈ T, c x1 x2) ^ 2 := by rw [h2]; ring
    _ ≤ n ^ 2 * (n ^ 2 * ∑ x1 ∈ T, ∑ x2 ∈ T, c x1 x2 ^ 2) := by gcongr
    _ = _ := by ring

end OMA.H1aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R1.H1 := by
  intro k hk
  refine ⟨2 * k ^ 4, 4 * k ^ 4 + 1, by positivity, ?_⟩
  intro T F q hN hdense hF
  set n := T.card
  let E : Finset (ℝ² × ℝ²) := F.image (fun L => (q L 0, q L 1))
  have hEcard : E.card = F.card := by
    apply Finset.card_image_of_injOn
    have hline : ∀ L ∈ F, L = line[ℝ, q L 0, q L 1] := by
      intro L hL
      obtain ⟨hLw, hinj, hmem⟩ := hF L hL
      obtain ⟨⟨p, _, p', _, hpp, rfl⟩, _⟩ := hLw
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (hmem 0).2 (hmem 1).2
        (fun h => absurd (hinj h) (by decide))).symm
    intro L1 h1 L2 h2 h
    simp only [Prod.mk.injEq] at h
    rw [hline L1 h1, hline L2 h2, h.1, h.2]
  have hEsub : E ⊆ T ×ˢ T := by
    intro p hp
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨((hF L hL).2.2 0).1, ((hF L hL).2.2 1).1⟩
  have hc4 := OMA.H1aux.c4 T E hEsub
  set H := ∑ x1 ∈ T, ∑ x2 ∈ T, ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if ((x1, y1) ∈ E ∧ (x2, y1) ∈ E) ∧ ((x1, y2) ∈ E ∧ (x2, y2) ∈ E) then 1 else 0)
    with hH
  let P : ℝ² → ℝ² → ℝ² → ℝ² → Prop := fun x1 x2 y1 y2 =>
    x1 ≠ x2 ∧ y1 ≠ y2 ∧ ((x1, y1) ∈ E ∧ (x2, y1) ∈ E) ∧ ((x1, y2) ∈ E ∧ (x2, y2) ∈ E)
  set H' := ∑ x1 ∈ T, ∑ x2 ∈ T, ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if P x1 x2 y1 y2 then 1 else 0) with hH'
  have hsplit : H ≤ H' + (∑ x1 ∈ T, ∑ x2 ∈ T, ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if x1 = x2 then 1 else 0)) + (∑ x1 ∈ T, ∑ x2 ∈ T, ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if y1 = y2 then 1 else 0)) := by
    simp only [hH, hH', ← Finset.sum_add_distrib]
    gcongr with x1 _ x2 _ y1 _ y2 _
    simp only [P]
    split_ifs <;> simp_all
  have hd1 : (∑ x1 ∈ T, ∑ x2 ∈ T, ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if x1 = x2 then 1 else 0 : ℕ)) = n ^ 3 := by
    simp [Finset.sum_ite_eq, Finset.sum_const, n]; ring
  have hd2 : (∑ x1 ∈ T, ∑ x2 ∈ T, ∑ y1 ∈ T, ∑ y2 ∈ T,
      (if y1 = y2 then 1 else 0 : ℕ)) = n ^ 3 := by
    simp [Finset.sum_ite_eq, Finset.sum_const, n]; ring
  rw [hd1, hd2] at hsplit
  -- build R
  let Q := ((T ×ˢ T) ×ˢ (T ×ˢ T)).filter (fun p => P p.1.1 p.1.2 p.2.1 p.2.2)
  have hQ : Q.card = H' := by
    simp only [Q, Finset.card_filter, Finset.sum_product, hH']
  let f : (ℝ² × ℝ²) × (ℝ² × ℝ²) → (Fin 2 → ℝ²) × (Fin 2 → ℝ²) :=
    fun p => (![p.1.1, p.1.2], ![p.2.1, p.2.2])
  refine ⟨Q.image f, ?_, ?_⟩
  · have hRc : (Q.image f).card = H' := by
      rw [Finset.card_image_of_injective, hQ]
      intro a b h
      simp only [f, Prod.mk.injEq] at h
      have e0 := congrFun h.1 0
      have e1 := congrFun h.1 1
      have e2 := congrFun h.2 0
      have e3 := congrFun h.2 1
      simp at e0 e1 e2 e3
      ext <;> simp_all
    rw [hRc]
    have hn : 4 * k ^ 4 + 1 ≤ n := hN
    have hE4 : n ^ 8 ≤ k ^ 4 * E.card ^ 4 := by
      have : n ^ 2 ≤ k * E.card := by rw [hEcard]; exact hdense
      calc n ^ 8 = (n ^ 2) ^ 4 := by ring
        _ ≤ (k * E.card) ^ 4 := by gcongr
        _ = _ := by ring
    have hnpos : 0 < n ^ 4 := pow_pos (by omega) 4
    have h4 : n ^ 4 ≤ k ^ 4 * H := by
      have : n ^ 4 * n ^ 4 ≤ n ^ 4 * (k ^ 4 * H) := by
        calc n ^ 4 * n ^ 4 = n ^ 8 := by ring
          _ ≤ k ^ 4 * E.card ^ 4 := hE4
          _ ≤ k ^ 4 * (n ^ 4 * H) := by gcongr
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left this hnpos
    have h5 : 4 * k ^ 4 * n ^ 3 ≤ n ^ 4 := by
      calc 4 * k ^ 4 * n ^ 3 ≤ n * n ^ 3 := by gcongr; omega
        _ = n ^ 4 := by ring
    have h6 : k ^ 4 * H ≤ k ^ 4 * H' + 2 * (k ^ 4 * n ^ 3) := by
      calc k ^ 4 * H ≤ k ^ 4 * (H' + n ^ 3 + n ^ 3) := by gcongr
        _ = _ := by ring
    have h7 : 4 * k ^ 4 * n ^ 3 = 4 * (k ^ 4 * n ^ 3) := by ring
    have h8 : 2 * k ^ 4 * H' = 2 * (k ^ 4 * H') := by ring
    omega
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, hne1, hne2, ⟨e11, e21⟩, ⟨e12, e22⟩⟩ := Finset.mem_filter.mp hp
    have hinj : ∀ a b : ℝ², a ≠ b → Function.Injective ![a, b] := by
      intro a b hab i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hab
      · exact absurd hij.symm hab
      · rfl
    refine ⟨hinj _ _ hne1, hinj _ _ hne2, ?_⟩
    have get : ∀ x y, (x, y) ∈ E → ∃ L ∈ F, q L 0 = x ∧ q L 1 = y := by
      intro x y h
      obtain ⟨L, hL, h'⟩ := Finset.mem_image.mp h
      simp only [Prod.mk.injEq] at h'
      exact ⟨L, hL, h'.1, h'.2⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact get _ _ e11
    · exact get _ _ e12
    · exact get _ _ e21
    · exact get _ _ e22
