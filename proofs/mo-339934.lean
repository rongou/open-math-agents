import OMAStatements.S_mo_339934

open OMA.S_mo_339934
open MeasureTheory Set
open scoped ENNReal Function

private lemma shift_nd (a : ℝ) (f : E) :
    IsNowhereDifferentiable (ContinuousMap.const _ a + f) ↔ IsNowhereDifferentiable f := by
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      DifferentiableWithinAt ℝ (extend (ContinuousMap.const _ a + f)) (Icc 0 1) x ↔
        DifferentiableWithinAt ℝ (fun y => a + extend f y) (Icc 0 1) x := by
    have he (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
        extend (ContinuousMap.const _ a + f) y = a + extend f y := by
      simp [OMA.S_mo_339934.extend, hy, ContinuousMap.add_apply]
    exact ⟨fun h => h.congr (fun y hy => (he y hy).symm) (he x hx).symm,
      fun h => h.congr he (he x hx)⟩
  constructor
  · intro h x hx hf
    exact h x hx ((hd x hx).2 ((differentiableWithinAt_const_add_iff a).2 hf))
  · intro h x hx hf
    exact h x hx ((differentiableWithinAt_const_add_iff a).1 ((hd x hx).1 hf))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339934.main) := by
  classical
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  rintro ⟨μ, hμ, hmass⟩
  letI : μ.IsAddLeftInvariant := hμ
  let N : Set E := {f | IsNowhereDifferentiable f}
  let ν := μ.restrict N
  let p : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let B (n : ℤ) : Set E := (fun f : E => f p) ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1)
  have hm (n : ℤ) : MeasurableSet (B n) :=
    measurableSet_Ico.preimage (continuous_eval_const p).measurable
  have hu : (⋃ n : ℤ, B n) = univ := by
    ext f
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⌊f p⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have hdis : Pairwise (Disjoint on B) := by
    intro i j hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro f hi hj
    change (i : ℝ) ≤ f p ∧ f p < (i : ℝ) + 1 at hi
    change (j : ℝ) ≤ f p ∧ f p < (j : ℝ) + 1 at hj
    have h1 : (i : ℝ) < (j : ℝ) + 1 := hi.1.trans_lt hj.2
    have h2 : (j : ℝ) < (i : ℝ) + 1 := hj.1.trans_lt hi.2
    have h1' : i < j + 1 := by exact_mod_cast h1
    have h2' : j < i + 1 := by exact_mod_cast h2
    omega
  have heq (n : ℤ) : ν (B n) = ν (B 0) := by
    rw [Measure.restrict_apply (hm n), Measure.restrict_apply (hm 0)]
    have hp : (fun f : E => ContinuousMap.const _ (n : ℝ) + f) ⁻¹' (B n ∩ N) =
        B 0 ∩ N := by
      ext f
      simp only [mem_preimage, mem_inter_iff, N, mem_setOf_eq, shift_nd]
      simp only [B, mem_preimage, mem_Ico, ContinuousMap.add_apply,
        ContinuousMap.const_apply, Int.cast_zero]
      constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hp, measure_preimage_add]
  have hν : ν univ = 1 := by
    rw [Measure.restrict_apply_univ]
    exact hmass
  have hs : (∑' n : ℤ, ν (B 0)) = 1 := by
    calc
      _ = ∑' n : ℤ, ν (B n) := by simp only [heq]
      _ = ν (⋃ n : ℤ, B n) := (measure_iUnion hdis hm).symm
      _ = 1 := by rw [hu, hν]
  by_cases hz : ν (B 0) = 0
  · simp [hz] at hs
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hz] at hs
    exact ENNReal.top_ne_one hs
