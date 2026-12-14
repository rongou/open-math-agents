import OMAStatements.S_arxiv_2504_04879
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Filter Finset OMA.S_arxiv_2504_04879
open scoped Topology ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_04879.main) := by
  intro hmain
  let b : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure b := ⟨by simp [b, ENNReal.inv_two_add_inv_two]⟩
  let μ : Measure ((ℕ × ℕ) → Bool) := Measure.infinitePi fun _ => b
  let s : Bool → ℝ := fun c => if c then 1 else -1
  let ξ : ℕ → ℕ → ((ℕ × ℕ) → Bool) → ℝ := fun ν i ω => s (ω (ν, i))
  let F : ℝ → ℝ := fun x => x ^ 2 + x
  let m : Fin 1 → ℝ := fun _ => -1
  have hd : ∀ x, deriv F x = 2 * x + 1 := fun x => by
    have h := ((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).deriv
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
    exact h
  have hmc : ∀ i ω, mixedConfigCoord ξ F m i ω = -ξ 0 i ω := fun i ω => by
    have hne : (-1 : ℝ) ≠ 0 := by norm_num
    simp only [mixedConfigCoord, Fin.sum_univ_one, Fin.val_zero, m, hd, hopfieldSign, ξ, s]
    rw [if_pos hne]
    split_ifs <;> linarith
  have hiff := hmain ((ℕ × ℕ) → Bool) μ ξ
    (fun ν i => (measurable_of_countable s).comp (measurable_pi_apply (ν, i)))
    (iIndepFun_infinitePi (X := fun _ => s) (fun _ => measurable_of_countable _))
    (fun ν i ω => by dsimp [ξ, s]; split_ifs <;> simp)
    (fun ν i => by
      have hs : {ω : (ℕ × ℕ) → Bool | ξ ν i ω = 1} = (fun ω => ω (ν, i)) ⁻¹' {true} := by
        ext ω; dsimp [ξ, s]; cases h : ω (ν, i) <;> simp [h]; norm_num
      rw [hs, ← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
        Measure.infinitePi_map_eval]
      simp [b])
    F (by fun_prop) (fun x hx => by rw [hd]; linarith) 1 1 ⟨0, rfl⟩ le_rfl m
  have hmm : IsMixedMemory μ ξ F 1 1 m := ⟨fun _ => by norm_num [m], by simp [m],
    fun i ω => by rw [hmc]; dsimp [ξ, s]; split_ifs <;> norm_num,
    fun ν => by
      have hν : ν = 0 := Subsingleton.elim _ _
      subst hν
      have hu : {ω | Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ i ∈ Finset.range N,
          mixedConfigCoord ξ F m i ω * ξ 0 i ω) atTop (𝓝 (-1))} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hp : ∀ i, mixedConfigCoord ξ F m i ω * ξ 0 i ω = -1 := fun i => by
          rw [hmc]; dsimp [ξ, s]; split_ifs <;> norm_num
        simp_rw [hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun N hN => by
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          field_simp⟩)
      simp [m, hu]⟩
  obtain ⟨L, π, _, _, _, _, _, hno⟩ := hiff.mp hmm
  have hodd : ¬ Function.Odd (deriv F) := fun ho => by
    have := ho 0; simp [hd] at this; linarith
  have h0 : (-1 : ℝ) = (expandBlocks L).getD (π 0).val 0 := hno hodd 0
  have hnn : 0 ≤ (expandBlocks L).getD (π 0).val 0 := by
    rw [List.getD_eq_getElem?_getD]
    rcases hget : (expandBlocks L)[(π 0).val]? with _ | y
    · simp
    · have hy : y ∈ expandBlocks L := List.mem_of_getElem? hget
      simp only [expandBlocks, List.mem_flatMap, List.mem_replicate] at hy
      obtain ⟨k, _, _, rfl⟩ := hy
      simp only [Option.getD_some, gammaCoeff]
      exact Finset.prod_nonneg fun _ _ => by unfold alphaCoeff; positivity
  linarith
