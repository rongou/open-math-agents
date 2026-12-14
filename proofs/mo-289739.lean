import OMAStatements.S_mo_289739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289739.main := by
  have hlap : ∀ p : ℝ × ℝ, OMA.S_mo_289739.laplacian (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p = 4 := by
    intro p
    unfold OMA.S_mo_289739.laplacian
    have h1 : ∀ c : ℝ, (fun x : ℝ => deriv (fun x' : ℝ => x' ^ 2 + c) x) = fun x => 2 * x := by
      intro c
      funext x
      have hd : HasDerivAt (fun x' : ℝ => x' ^ 2 + c) (2 * x) x := by
        have h := (hasDerivAt_pow 2 x).add_const c
        simpa [pow_one] using h
      exact hd.deriv
    have h2 : ∀ c : ℝ, (fun y : ℝ => deriv (fun y' : ℝ => c + y' ^ 2) y) = fun y => 2 * y := by
      intro c
      funext y
      have hd : HasDerivAt (fun y' : ℝ => c + y' ^ 2) (2 * y) y := by
        have h := (hasDerivAt_pow 2 y).const_add c
        simpa [pow_one] using h
      exact hd.deriv
    have h3 : ∀ x : ℝ, deriv (fun t : ℝ => 2 * t) x = 2 := by
      intro x
      have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact hd.deriv
    rw [h1 (p.2 ^ 2), h2 (p.1 ^ 2), h3 p.1, h3 p.2]
    norm_num
  refine ⟨fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2, by fun_prop, hlap, ?_⟩
  have hconst : OMA.S_mo_289739.laplacian (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) = fun _ => (4 : ℝ) :=
    funext hlap
  rw [hconst, MeasureTheory.integrable_const_iff]
  rintro (h0 | hlt)
  · norm_num at h0
  · have huniv : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) Set.univ = ⊤ := by
      change (MeasureTheory.volume.prod MeasureTheory.volume) Set.univ = ⊤
      rw [← Set.univ_prod_univ, MeasureTheory.Measure.prod_prod]
      simp [Real.volume_univ]
    have hlt' : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) Set.univ < ⊤ :=
      hlt.measure_univ_lt_top
    rw [huniv] at hlt'
    exact lt_irrefl _ hlt'
