import OMAStatements.S_mo_390226

open OMA.S_mo_390226

namespace OMA.P_mo_390226

open Set Filter
open scoped Topology

lemma count_ne (A : Set ℝ) (hS : Samplable A) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ t in (atTop : Filter ℝ), count A s t ≠ 0 := by
  filter_upwards [hS s hs] with t ht
  unfold count
  have := (Set.ncard_pos ht.1).2 ht.2
  exact_mod_cast this.ne'

lemma count_nonpos (A : Set ℝ) (x t : ℝ) (hx : x ≤ 0) : count A x t = 0 := by
  have : pairs A x t = ∅ := by
    ext p
    simp only [pairs, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, h1, -, h2⟩
    linarith
  simp [count, this]

lemma F_ge (A : Set ℝ) (hS : Samplable A) (s : ℝ) (hs : 0 < s) (F : ℝ → ℝ)
    (hF : ∀ x, Tendsto (fun t => empirical A s t x) atTop (𝓝 (F x))) (x : ℝ) (hx : s ≤ x) :
    F x = 1 := by
  have h1 : Tendsto (fun t => empirical A s t x) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [count_ne A hS s hs] with t ht
    simp [empirical, min_eq_right hx, div_self ht]
  exact tendsto_nhds_unique (hF x) h1

lemma F_le (A : Set ℝ) (s : ℝ) (hs : 0 < s) (F : ℝ → ℝ)
    (hF : ∀ x, Tendsto (fun t => empirical A s t x) atTop (𝓝 (F x))) (x : ℝ) (hx : x ≤ 0) :
    F x = 0 := by
  have h1 : Tendsto (fun t => empirical A s t x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with t
    simp [empirical, min_eq_left (show x ≤ s by linarith), count_nonpos A x t hx]
  exact tendsto_nhds_unique (hF x) h1

end OMA.P_mo_390226

open Set Filter OMA.P_mo_390226 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_390226.main := by
  rintro ⟨A, -, -, hS, hall⟩
  obtain ⟨ρ, ⟨-, -, F, hF, hFd⟩, -⟩ := hall 2 (by norm_num)
  have hzero : ∀ y ∈ Ioo (0:ℝ) 2, ρ y = 0 := by
    rintro y ⟨hy0, hy2⟩
    obtain ⟨g, ⟨-, -, G, hG, hGd⟩, -⟩ := hall y hy0
    have hG1 : ∀ x, y ≤ x → G x = 1 := F_ge A hS y hy0 G hG
    have hrel : ∀ x, x ≤ y → F x = G x * F y := by
      intro x hx
      have h1 : Tendsto (fun t => empirical A y t x * empirical A 2 t y) atTop
          (𝓝 (G x * F y)) := (hG x).mul (hF y)
      have h2 : Tendsto (fun t => empirical A 2 t x) atTop (𝓝 (G x * F y)) := by
        apply h1.congr'
        filter_upwards [count_ne A hS y hy0] with t ht
        simp only [empirical, min_eq_left hx, min_eq_left (show x ≤ 2 by linarith),
          min_eq_left hy2.le]
        exact div_mul_div_cancel₀ ht
      exact tendsto_nhds_unique (hF x) h2
    have hg : g y = 0 := by
      have a1 : HasDerivWithinAt G (g y) (Ici y) y := (hGd y).hasDerivWithinAt
      have a2 : HasDerivWithinAt G 0 (Ici y) y :=
        (hasDerivWithinAt_const y (Ici y) (1:ℝ)).congr_of_mem
          (fun x hx => hG1 x hx) (Set.mem_Ici.2 le_rfl)
      exact (uniqueDiffWithinAt_Ici y).eq_deriv _ a1 a2
    have b1 : HasDerivWithinAt F (ρ y) (Iic y) y := (hFd y).hasDerivWithinAt
    have b2 : HasDerivWithinAt F (g y * F y) (Iic y) y :=
      ((hGd y).hasDerivWithinAt.mul_const (F y)).congr_of_mem
        (fun x hx => hrel x hx) (Set.mem_Iic.2 le_rfl)
    rw [(uniqueDiffWithinAt_Iic y).eq_deriv _ b1 b2, hg, zero_mul]
  have hcont : ContinuousOn F (Icc 0 2) := fun x _ => (hFd x).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope F ρ (by norm_num : (0:ℝ) < 2) hcont
    (fun x _ => hFd x)
  rw [hzero c hc, F_ge A hS 2 (by norm_num) F hF 2 le_rfl,
    F_le A 2 (by norm_num) F hF 0 le_rfl] at hc'
  norm_num at hc'
