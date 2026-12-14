import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R2

/-! A density increment extracts a linear-sized lower-regular rectangle. -/

open scoped Classical
open EuclideanGeometry

namespace DenseRectangle

private noncomputable def edges (E : ℝ² × ℝ² → Prop) (A B : Finset ℝ²) : ℝ :=
  ((A ×ˢ B).filter E).card

private lemma edges_le (E : ℝ² × ℝ² → Prop) (A B : Finset ℝ²) :
    edges E A B ≤ (A.card : ℝ) * B.card := by
  unfold edges
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)

private lemma split_edges (E : ℝ² × ℝ² → Prop) {A B U V : Finset ℝ²}
    (hu : U ⊆ A) (hv : V ⊆ B) :
    edges E A B = edges E U V + edges E U (B \ V) + edges E (A \ U) B := by
  classical
  unfold edges
  exact_mod_cast (show ((A ×ˢ B).filter E).card = _ from by
    have eqn : (A ×ˢ B).filter E =
        ((U ×ˢ V).filter E ∪ (U ×ˢ (B \ V)).filter E) ∪ (((A \ U) ×ˢ B).filter E) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_sdiff]
      grind
    rw [eqn, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint] <;>
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff] <;> grind)

private lemma iterate_pair (δ : ℝ) (hd : 0 < δ) (k : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ (n : ℕ) (A B : Finset ℝ²) (E : ℝ² × ℝ² → Prop)
      (t s : ℝ), 0 < n → A.card ≤ n → B.card ≤ n → 0 < s → 3 * δ / 4 ≤ t →
      1 ≤ t + k * (δ / 16) →
      t * A.card * B.card + s * n ^ 2 ≤ edges E A B →
      ∃ X ⊆ A, ∃ Y ⊆ B, g * s * n ≤ X.card ∧ g * s * n ≤ Y.card ∧
        ∀ U ⊆ X, ∀ V ⊆ Y, (X.card : ℝ) / 2 ≤ U.card → (Y.card : ℝ) / 2 ≤ V.card →
          δ / 2 * U.card * V.card ≤ edges E U V := by
  classical
  induction k with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro n A B E t s hn ha hb hs ht hk he
    simp only [Nat.cast_zero, zero_mul, add_zero] at hk
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    nlinarith [edges_le E A B, mul_nonneg (sub_nonneg.mpr hk)
      (mul_nonneg (Nat.cast_nonneg A.card : (0:ℝ) ≤ _) (Nat.cast_nonneg B.card)),
      mul_pos hs (sq_pos_of_pos hn')]
  | succ k ih =>
    obtain ⟨g, hg, ih⟩ := ih
    refine ⟨min 1 (g / 2), lt_min (by norm_num) (by positivity), ?_⟩
    intro n A B E t s hn ha hb hs ht hk he
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hA : (A.card : ℝ) ≤ n := by exact_mod_cast ha
    have hB : (B.card : ℝ) ≤ n := by exact_mod_cast hb
    have area : s * n ^ 2 ≤ (A.card : ℝ) * B.card := by
      linarith [edges_le E A B, show 0 ≤ t * A.card * B.card by
        have : 0 ≤ t := by linarith
        positivity]
    by_cases good : ∀ U ⊆ A, ∀ V ⊆ B, (A.card : ℝ) / 2 ≤ U.card →
        (B.card : ℝ) / 2 ≤ V.card → δ / 2 * U.card * V.card ≤ edges E U V
    · refine ⟨A, by rfl, B, by rfl, ?_, ?_, good⟩
      all_goals
        apply le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left 1 (g / 2)) hs.le) hn'.le)
        rw [one_mul]
        apply le_of_mul_le_mul_right _ hn'
      · nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg A.card)]
      · nlinarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg B.card)]
    push Not at good
    obtain ⟨U, hu, V, hv, hU, hV, bad⟩ := good
    have small : (A.card : ℝ) * B.card / 4 ≤ U.card * (V.card : ℝ) := by
      nlinarith [mul_le_mul hU hV (by positivity) (by positivity)]
    have split := split_edges E hu hv
    have cu : ((A \ U).card : ℝ) = A.card - U.card := by
      rw [Finset.card_sdiff_of_subset hu, Nat.cast_sub (Finset.card_le_card hu)]
    have cv : ((B \ V).card : ℝ) = B.card - V.card := by
      rw [Finset.card_sdiff_of_subset hv, Nat.cast_sub (Finset.card_le_card hv)]
    have step : ∃ P ⊆ A, ∃ Q ⊆ B,
        (t + δ / 16) * P.card * Q.card + s / 2 * n ^ 2 ≤ edges E P Q := by
      by_contra! fail
      have l := fail U hu (B \ V) Finset.sdiff_subset
      have r := fail (A \ U) Finset.sdiff_subset B (by rfl)
      rw [cv] at l
      rw [cu] at r
      nlinarith only [l,r,split,he,bad,
        mul_nonneg (show 0 ≤ t - 3 * δ / 4 by linarith) (show 0 ≤ (U.card : ℝ) * V.card by positivity),
        mul_le_mul_of_nonneg_left small hd.le,
        show 0 ≤ δ * U.card * V.card by positivity]
    obtain ⟨P,hp,Q,hq,hinc⟩ := step
    obtain ⟨X,hx,Y,hy,h1,h2,h3⟩ := ih n P Q E (t + δ / 16) (s / 2) hn
      ((Finset.card_le_card hp).trans ha) ((Finset.card_le_card hq).trans hb)
      (by positivity) (by linarith) (by push_cast at hk; linarith) hinc
    have bound : min 1 (g / 2) * s * n ≤ g * (s / 2) * n := by
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right 1 (g / 2)) hs.le) hn'.le]
    exact ⟨X,hx.trans hp,Y,hy.trans hq,bound.trans h1,bound.trans h2,h3⟩

end DenseRectangle

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R2.H1 := by
  classical
  intro δ hd
  obtain ⟨k, hk⟩ := exists_nat_gt (16 / δ)
  obtain ⟨g,hg,h⟩ := DenseRectangle.iterate_pair δ hd k
  refine ⟨g * (δ / 4), by positivity, 1, ?_⟩
  intro n A B E hn ha hb he
  apply h n A B E (3 * δ / 4) (δ / 4) hn ha hb (by positivity) le_rfl
  · have := (div_lt_iff₀ hd).mp hk
    linarith
  · have harea := mul_le_mul (show (A.card : ℝ) ≤ n by exact_mod_cast ha)
        (show (B.card : ℝ) ≤ n by exact_mod_cast hb) (by positivity) (by positivity)
    unfold DenseRectangle.edges
    nlinarith [mul_le_mul_of_nonneg_left harea hd.le]
