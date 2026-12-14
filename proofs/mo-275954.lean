import OMAStatements.S_mo_275954
import Mathlib
open OMA.S_mo_275954 MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_275954.main := by
  intro Ω H m P _ _ _ _ e F X A _ _ _ _ hc h
  obtain ⟨D, hco, hd⟩ := TopologicalSpace.exists_countable_dense (α := ℝ≥0)
  letI := hco.toEncodable
  have hD : ∀ᵐ w ∂P, ∀ t : D, ∀ s : Finset ℕ, ∀ a : ℕ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * ⟪A t w (e i), e j⟫_ℝ := by
    apply ae_all_iff.mpr
    intro t
    apply ae_all_iff.mpr
    intro s
    obtain ⟨n, _, hs⟩ := h t s
    filter_upwards [hs] with w hw
    intro a
    apply ge_of_tendsto (tendsto_finsetSum s (fun i hi => tendsto_finsetSum s (fun j hj => tendsto_const_nhds.mul (hw i hi j hj))))
    apply Eventually.of_forall
    intro l
    let b := inc X e t w (n l)
    change 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * ∑ k ∈ Finset.range _, b k i * b k j
    simp only [Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := s) (t := Finset.range _)]
    apply Finset.sum_nonneg
    intro k _
    convert mul_self_nonneg (∑ i ∈ s, a i * b k i) using 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  filter_upwards [hc, hD] with w hw hp
  intro t x
  let a := (e.repr x : ℕ → ℝ)
  have hfin (s) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * ⟪A t w (e i), e j⟫_ℝ := by
    let f := fun u => ∑ i ∈ s, ∑ j ∈ s, a i * a j * ⟪A u w (e i), e j⟫_ℝ
    have cf : Continuous f := continuous_iff_continuousAt.mpr fun u => tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ => tendsto_const_nhds.mul (hw u i j).tendsto
    exact ((isClosed_Ici.preimage cf).closure_subset_iff.mpr (fun u hu => hp ⟨u,hu⟩ s a)) (hd t)
  have hx := e.hasSum_repr x
  apply ge_of_tendsto (((A t w).continuous.continuousAt.tendsto.comp hx).inner hx)
  apply Eventually.of_forall
  intro s
  have hh := hfin s
  rw [Finset.sum_comm] at hh
  simpa [map_sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hh

