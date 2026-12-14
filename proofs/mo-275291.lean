import OMAStatements.S_mo_275291

open OMA.S_mo_275291
open Filter Function
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_275291.main := by
  intro X H _ _ _ t₀ A B hB D hD T hdense hbd
  obtain ⟨M, hM, hev⟩ := hbd
  have key : ∀ t (u : D), B t (T t₀ u) - B t₀ (T t₀ u) = B t (T t₀ u - T t u) := by
    intro t u
    have h1 : B t (T t u) = (u : H) := hB t ⟨(u : H), hD t u.property⟩
    have h2 : B t₀ (T t₀ u) = (u : H) := hB t₀ ⟨(u : H), hD t₀ u.property⟩
    rw [map_sub, h1, h2]
  constructor
  · intro hcont y
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hN : 0 ≤ ‖B t₀‖ := norm_nonneg _
    have hCpos : 0 < M + ‖B t₀‖ + 1 := by linarith
    set C : ℝ := M + ‖B t₀‖ + 1 with hC
    set δ : ℝ := ε / (3 * C) with hδdef
    have hδ : 0 < δ := by positivity
    have hδeq : 3 * C * δ = ε := by rw [hδdef]; field_simp
    obtain ⟨u, hu⟩ := hdense.exists_dist_lt y hδ
    have hTu := Metric.tendsto_nhds.mp (hcont u) δ hδ
    filter_upwards [hev, hTu] with t ht1 ht2
    rw [dist_eq_norm] at hu ht2 ⊢
    have hdecomp : B t y - B t₀ y
        = B t (y - T t₀ u) + B t (T t₀ u - T t u) + B t₀ (T t₀ u - y) := by
      rw [← key t u]
      simp only [map_sub]
      abel
    rw [hdecomp]
    have e1 : ‖B t (y - T t₀ u)‖ ≤ M * ‖y - T t₀ u‖ := (B t).le_of_opNorm_le ht1 _
    have e2 : ‖B t (T t₀ u - T t u)‖ ≤ M * ‖T t₀ u - T t u‖ := (B t).le_of_opNorm_le ht1 _
    have e3 : ‖B t₀ (T t₀ u - y)‖ ≤ ‖B t₀‖ * ‖T t₀ u - y‖ := (B t₀).le_opNorm _
    rw [norm_sub_rev] at e3 e2
    have f1 : M * ‖y - T t₀ u‖ < M * δ := mul_lt_mul_of_pos_left hu hM
    have f2 : M * ‖T t u - T t₀ u‖ < M * δ := mul_lt_mul_of_pos_left ht2 hM
    have f3 : ‖B t₀‖ * ‖y - T t₀ u‖ ≤ ‖B t₀‖ * δ := mul_le_mul_of_nonneg_left hu.le hN
    have g : M * δ + M * δ + ‖B t₀‖ * δ ≤ 3 * C * δ := by
      rw [hC]; nlinarith
    calc ‖B t (y - T t₀ u) + B t (T t₀ u - T t u) + B t₀ (T t₀ u - y)‖
        ≤ ‖B t (y - T t₀ u)‖ + ‖B t (T t₀ u - T t u)‖ + ‖B t₀ (T t₀ u - y)‖ := norm_add₃_le
      _ < ε := by linarith
  · intro hrel
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (2 * M) := by positivity
    filter_upwards [hev, hrel _ hδ] with t ht1 ht2
    rw [dist_eq_norm]
    have hbound : ‖B t - B t₀‖ ≤ M * (ε / (2 * M)) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro y
      refine hdense.induction_on
        (p := fun y => ‖(B t - B t₀) y‖ ≤ M * (ε / (2 * M)) * ‖y‖) y ?_ ?_
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · intro u
        simp only [ContinuousLinearMap.sub_apply]
        rw [key t u]
        calc ‖B t (T t₀ u - T t u)‖ ≤ M * ‖T t₀ u - T t u‖ := (B t).le_of_opNorm_le ht1 _
          _ ≤ M * (ε / (2 * M) * ‖T t₀ u‖) := by
              rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (ht2 u) hM.le
          _ = M * (ε / (2 * M)) * ‖T t₀ u‖ := by ring
    have : M * (ε / (2 * M)) = ε / 2 := by field_simp
    linarith
