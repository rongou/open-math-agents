import OMAStatements.S_mo_380884
import Mathlib
open OMA.S_mo_380884 MeasureTheory Filter Topology
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_380884.main := by
  intro n m hn hm M N _ _ _ _ _ _ _ _ _ _ _ μ _ _ A B g hg hell hc f₀ h₀ hi
  let F := {f : C(M,N) // ContMDiff 𝓘(ℝ, V n) 𝓘(ℝ, V m) ∞ f ∧ f.Homotopic f₀}
  letI : Nonempty F := ⟨⟨f₀,h₀,ContinuousMap.Homotopic.refl f₀⟩⟩
  let E := fun t (f : F) => ∫ x, density A B (g t) f.val x ∂μ
  let L := fun t => ⨅ f, E t f
  change Continuous L
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨c,hcpos,hbound⟩ := hell t
  have pos : 0 ≤ L t := by
    apply le_ciInf
    intro f
    apply integral_nonneg
    intro x
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg
    intro j _
    apply le_trans _ (hbound x _)
    positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let k := min (1/2 : ℝ) (ε / (2*(L t+1)))
  have hk : 0 < k := lt_min (by norm_num) (div_pos hε (by linarith))
  have hk1 : k ≤ 1/2 := min_le_left ..
  have hkε : k * (2*(L t+1)) ≤ ε := (le_div_iff₀ (by linarith : 0 < 2*(L t+1))).mp (min_le_right ..)
  filter_upwards [hc t (k*c) (mul_pos hk hcpos)] with s hs
  have hq (x : M) (v : Fin n → ℝ) := (abs_le.mp (hs x v))
  have q (x : M) (v : Fin n → ℝ) : (1-k)*coeff (g t x) v ≤ coeff (g s x) v ∧ coeff (g s x) v ≤ (1+k)*coeff (g t x) v := by
    have h := mul_le_mul_of_nonneg_left (hbound x v) hk.le
    constructor <;> nlinarith [(hq x v).1,(hq x v).2]
  have cmp (f : F) : (1-k)*E t f ≤ E s f ∧ E s f ≤ (1+k)*E t f := by
    dsimp only [E]
    rw [← integral_const_mul, ← integral_const_mul]
    constructor
    · apply integral_mono ((hi t _ f.property.1).const_mul _) (hi s _ f.property.1)
      intro x
      simp only [density, mul_div_assoc', Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => (q x _).1
    · apply integral_mono (hi s _ f.property.1) ((hi t _ f.property.1).const_mul _)
      intro x
      simp only [density, mul_div_assoc', Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => (q x _).2
  have lower (u) : BddBelow (Set.range (E u)) := by
    obtain ⟨d,hd,h⟩ := hell u
    refine ⟨0, ?_⟩
    rintro _ ⟨f,rfl⟩
    apply integral_nonneg
    intro x
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg
    intro j _
    apply le_trans _ (h x _)
    positivity
  have lo : (1-k)*L t ≤ L s := le_ciInf fun f => le_trans (mul_le_mul_of_nonneg_left (ciInf_le (lower t) f) (by linarith)) (cmp f).1
  have up : L s ≤ (1+k)*L t := by
    change L s ≤ (1+k)*(⨅ f, E t f)
    rw [Real.mul_iInf_of_nonneg (by linarith : 0 ≤ 1+k)]
    exact le_ciInf fun f => (ciInf_le (lower s) f).trans (cmp f).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [mul_nonneg hk.le pos]
