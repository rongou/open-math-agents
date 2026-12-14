import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R2

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- The quantitative triple-line estimate of Raz, Sharir and de Zeeuw,
with the exponent 11/6 expressed by raising the count to the sixth power. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (S : Finset ℝ²) (F G H : MvPolynomial (Fin 2) ℝ),
    Irreducible F → Irreducible G → Irreducible H →
    2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
    F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
    (¬ ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
      ∀ Q ∈ [F, G, H], ∀ p : ℝ², eval (fun i => p i) Q = 0 →
        eval (fun i => p i) P = 0) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
        eval (fun i => x i) F = 0 ∧ eval (fun i => y i) G = 0 ∧
        eval (fun i => z i) H = 0) →
      (B.card : ℝ) ^ 6 ≤ C * (S.card : ℝ) ^ 11

/-- Charge each secant meeting T at a marked point to that point and a
distinct point of S on the same line. -/
def H2 : Prop :=
  ∀ (S T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ line[ℝ, x, y] = L ∧
      ∃ p ∈ T, p ∈ L) → B.card ≤ T.card * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R2.H1 := by
  classical
  intro inc charge d k δ hδ
  obtain ⟨C, hC⟩ := inc d
  obtain ⟨N, hN⟩ := exists_nat_gt (max (C / δ ^ 6) ((k : ℝ) / δ))
  refine ⟨N, ?_⟩
  intro S hS F G H iF iG iH loF loG loH hiF hiG hiH B dense lines
  have hn : max (C / δ ^ 6) ((k : ℝ) / δ) < S.card :=
    lt_of_lt_of_le hN (by exact_mod_cast hS)
  have hc := (div_lt_iff₀ (pow_pos hδ 6)).mp ((le_max_left _ _).trans_lt hn)
  have hk := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hn)
  have hs : 0 < (S.card : ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (le_trans (mul_nonpos_of_nonpos_of_nonneg h hδ.le)
      (Nat.cast_nonneg k))) hk
  have cubic : ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
      ∀ Q ∈ [F, G, H], ∀ p : ℝ², eval (fun i => p i) Q = 0 →
        eval (fun i => p i) P = 0 := by
    by_contra h
    have upper := hC S F G H iF iG iH loF loG loH hiF hiG hiH h B lines
    have lower := pow_le_pow_left₀ (by positivity : 0 ≤ δ * (S.card : ℝ) ^ 2) dense 6
    have gap := mul_lt_mul_of_pos_right hc (pow_pos hs 11)
    linarith only [upper, lower, gap]
  obtain ⟨P, hp, deg, van⟩ := cubic
  refine ⟨P, hp, deg, ?_⟩
  intro Q hQ
  let T := S.filter (fun p => eval (fun i => p i) Q = 0)
  have bound := charge S T B (by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, _, _, rfl, hzL, fx, gy, hzQ⟩ := lines L hL
    refine ⟨x, hx, y, hy, hxy, rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx, fx⟩, left_mem_affineSpan_pair ..⟩
    · exact ⟨y, Finset.mem_filter.mpr ⟨hy, gy⟩, right_mem_affineSpan_pair ..⟩
    · exact ⟨z, Finset.mem_filter.mpr ⟨hz, hzQ⟩, hzL⟩)
  have hb : (B.card : ℝ) ≤ (T.card : ℝ) * S.card := by exact_mod_cast bound
  have ht : δ * (S.card : ℝ) ≤ T.card := by
    apply le_of_mul_le_mul_right _ hs
    calc
      δ * (S.card : ℝ) * S.card = δ * (S.card : ℝ) ^ 2 := by ring
      _ ≤ _ := dense.trans hb
  refine ⟨T, Finset.filter_subset .., ?_, ?_⟩
  · rw [mul_comm] at hk
    exact_mod_cast hk.le.trans ht
  · intro p h
    have hz := (Finset.mem_filter.mp h).2
    exact ⟨hz, van Q hQ p hz⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R2_H1_R1
