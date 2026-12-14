import OMAStatements.S_mo_485328

open OMA.S_mo_485328

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485328.main) := by
  classical
  intro claim
  obtain ⟨N, _, hN⟩ := claim ℝ Bool 1 one_ne_zero
  let G : Graph Bool := {(false, true)}
  let x : Graph Bool →₀ ℝ := Finsupp.single G 1
  have hneg : -x ∈ relations ℝ Bool := by
    apply Submodule.subset_span
    exact ⟨G, G, by simp [x, joinG]⟩
  have hx : x ∈ relations ℝ Bool := by
    simpa only [neg_neg] using (relations ℝ Bool).neg_mem hneg
  have hgen : gen ℝ G = 0 := by
    rw [gen, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx
  have hweight : weight 1 G = 2 := by
    norm_num [weight, deg, G, Finset.filter_singleton]
  have hzero := hN G
  rw [hgen, map_zero, hweight] at hzero
  exact (by norm_num : (0 : ℝ) ≠ 2) hzero
