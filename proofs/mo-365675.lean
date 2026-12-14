import OMAStatements.S_mo_365675

section

private def P_tri : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ 1}
private def Q_tri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
private def P_pos : Set (ℝ × ℝ) := {p ∈ P_tri | 0 ≤ p.1}
private def P_neg : Set (ℝ × ℝ) := {p ∈ P_tri | p.1 ≤ 0}
private def foldMap (p : ℝ × ℝ) : ℝ × ℝ := (|p.1|, p.2)

private lemma convex_P_tri : Convex ℝ P_tri := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx2, hx12⟩
  rcases hy with ⟨hy2, hy12⟩
  constructor
  · change 0 ≤ a * x.2 + b * y.2
    nlinarith
  · change |a * x.1 + b * y.1| + (a * x.2 + b * y.2) ≤ 1
    have h1 : |a * x.1 + b * y.1| ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    nlinarith

private lemma not_centrally_symmetric_P_tri :
    ¬ (∃ c : ℝ × ℝ, ∀ x : ℝ × ℝ, x ∈ P_tri ↔ (2 • c - x) ∈ P_tri) := by
  rintro ⟨⟨cx, cy⟩, hc⟩
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ P_tri := by
    simp [P_tri]
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ P_tri := by
    simp [P_tri]
  have hm10 : ((-1 : ℝ), (0 : ℝ)) ∈ P_tri := by
    simp [P_tri]
  have h01' := (hc (0, 1)).mp h01
  have h10' := (hc (1, 0)).mp h10
  have hm10' := (hc (-1, 0)).mp hm10
  simp only [P_tri, Set.mem_ofPred_eq, two_smul, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add] at h01' h10' hm10'
  have hcy : 1 ≤ cy + cy := by linarith [h01'.1]
  have h1 : |cx + cx - 1| ≤ 0 := by linarith [h10'.2]
  have h2 : |cx + cx - (-1)| ≤ 0 := by linarith [hm10'.2]
  have h1' : cx + cx - 1 = 0 := abs_nonpos_iff.mp h1
  have h2' : cx + cx - (-1) = 0 := abs_nonpos_iff.mp h2
  linarith

private lemma continuous_foldMap : Continuous foldMap :=
  (continuous_abs.comp continuous_fst).prodMk continuous_snd

private lemma lipschitz_foldMap (x y : ℝ × ℝ) : dist (foldMap x) (foldMap y) ≤ dist x y := by
  simp only [foldMap, Prod.dist_eq, Real.dist_eq]
  exact max_le_max (abs_abs_sub_abs_le_abs_sub x.1 y.1) le_rfl

private lemma image_foldMap_P_tri : foldMap '' P_tri = Q_tri := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hy, hxy⟩, h⟩
    simp only [foldMap, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨abs_nonneg x, hy, hxy⟩
  · rintro ⟨hu, hv, huv⟩
    refine ⟨(u, v), ⟨hv, ?_⟩, ?_⟩
    · simpa [abs_of_nonneg hu] using huv
    · simp [foldMap, abs_of_nonneg hu]

private lemma interior_Q_tri_fst_pos {q : ℝ × ℝ} (hq : q ∈ interior Q_tri) : 0 < q.1 := by
  by_contra hle
  push Not at hle
  have hmem : Q_tri ∈ nhds q := mem_interior_iff_mem_nhds.mp hq
  rw [Metric.mem_nhds_iff] at hmem
  rcases hmem with ⟨ε, hε, hball⟩
  have hpt : (q.1 - ε / 2, q.2) ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |q.1 - ε / 2 - q.1| = ε / 2 := by
      rw [show q.1 - ε / 2 - q.1 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    have h2 : |q.2 - q.2| = 0 := by simp
    rw [h1, h2]
    exact max_lt (by linarith) hε
  have hQ := hball hpt
  exact not_lt.mpr hQ.1 (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_365675.main := by
  refine ⟨P_tri, Q_tri, P_pos, P_neg, foldMap, convex_P_tri, not_centrally_symmetric_P_tri,
    continuous_foldMap, lipschitz_foldMap, image_foldMap_P_tri, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [P_pos, P_neg, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp
      rcases le_total 0 p.1 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro x hx y hy
    simp only [foldMap, Prod.dist_eq, Real.dist_eq, abs_of_nonneg hx.2, abs_of_nonneg hy.2]
  · intro x hx y hy
    simp only [foldMap, Prod.dist_eq, Real.dist_eq, abs_of_nonpos hx.2, abs_of_nonpos hy.2]
    have : |-x.1 - -y.1| = |x.1 - y.1| := by
      rw [show -x.1 - -y.1 = -(x.1 - y.1) by ring, abs_neg]
    rw [this]
  · rintro ⟨q1, q2⟩ hq
    have hqQ : (q1, q2) ∈ Q_tri := interior_subset hq
    have hq1 : 0 < q1 := interior_Q_tri_fst_pos hq
    have hset : {p ∈ P_tri | foldMap p = (q1, q2)} = {(q1, q2), (-q1, q2)} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        foldMap, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hx, rfl⟩
        rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hqQ.2.1, by simpa [abs_of_pos hq1] using hqQ.2.2⟩, abs_of_pos hq1, rfl⟩
        · exact ⟨⟨hqQ.2.1, by simpa [abs_neg, abs_of_pos hq1] using hqQ.2.2⟩,
            by rw [abs_neg, abs_of_pos hq1], rfl⟩
    rw [hset, Set.ncard_pair]
    intro h
    have h1 : q1 = -q1 := congrArg Prod.fst h
    linarith

end
