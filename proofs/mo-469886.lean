import OMAStatements.S_mo_469886
import Mathlib

open unitInterval
noncomputable section
private def angleP : Path (0 : ℝ) (2 * Real.pi) := Path.segment _ _
private def circP : Path (1 : Circle) 1 := ((angleP.map Circle.exp.continuous).cast (by simp) (by simp [Circle.exp_two_pi]))
private lemma circ_no : ¬ circP.Homotopic (Path.refl 1) := by
  intro H
  let cov := Circle.isCoveringMap_exp
  let a : Circle.exp ⁻¹' {(1 : Circle)} := ⟨0, by simp⟩
  let b : Circle.exp ⁻¹' {(1 : Circle)} := ⟨2 * Real.pi, by simp [Circle.exp_two_pi]⟩
  have m : cov.monodromy (Path.Homotopic.Quotient.mk circP) a = b := by
    apply cov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk angleP)
    rfl
  have he : Path.Homotopic.Quotient.mk circP = Path.Homotopic.Quotient.refl 1 := Quotient.sound H
  rw [he, cov.monodromy_refl] at m
  have hm := congrArg Subtype.val m
  change 0 = 2 * Real.pi at hm
  linarith [Real.pi_pos]

private abbrev e := Complex.orthonormalBasisOneI.repr
private lemma cnorm (z : Circle) : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
private def normal (z : ℂ) := ‖z‖⁻¹ • z
private lemma normal_radius (r : ℝ) (hr : 0 < r) (z : Circle) : normal (r • (z : ℂ)) = z := by
  simp [normal, norm_smul, abs_of_pos hr, cnorm, smul_smul, ne_of_gt hr]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469886.main) := by
  intro h
  obtain ⟨D, hD, _, _, hloop⟩ := h 2 Set.univ ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ => Set.mem_univ _, fun _ _ _ => rfl⟩ {0} isCompact_singleton (Set.subset_univ _)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hD.isBounded
  let r := |R| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let f (z : Circle) := e (r • (z : ℂ))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hn (z : Circle) : f z ∉ D := by
    intro hz
    have hh := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    simp [f, abs_of_pos hr, cnorm] at hh
    dsimp [r] at hh
    linarith [le_abs_self R]
  obtain ⟨F, hF⟩ := hloop (f 1) (circP.map hf) (fun t => ⟨Set.mem_univ _, hn _⟩)
  let g (p : I × I) := e.symm (F p)
  have hg : Continuous g := e.symm.continuous.comp F.continuous
  have hg0 (p) : g p ≠ 0 := by
    intro eq
    apply (hF p).2
    change F p = 0
    apply e.symm.injective
    simpa only [map_zero] using eq
  have hunit (p) : ‖normal (g p)‖ = 1 := by
    simp [normal, norm_smul, hg0 p]
  let G (p : I × I) : Circle := ⟨normal (g p), mem_sphere_zero_iff_norm.mpr (hunit p)⟩
  apply circ_no
  refine ⟨{ toFun := G, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · exact (Continuous.smul (hg.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hg0 p))) hg).subtype_mk _
  · intro t
    apply Subtype.ext
    change normal (e.symm (F (0,t))) = _
    rw [F.apply_zero]
    change normal (e.symm (f (circP t))) = _
    simpa [f] using normal_radius r hr (circP t)
  · intro t
    apply Subtype.ext
    change normal (e.symm (F (1,t))) = _
    rw [F.apply_one]
    change normal (e.symm (f (1 : Circle))) = _
    simpa [f] using normal_radius r hr (1 : Circle)
  · intro s t ht
    apply Subtype.ext
    have heq : F (s,t) = f (circP t) := F.prop' s t ht
    change normal (e.symm (F (s,t))) = _
    rw [heq]
    simpa [f] using normal_radius r hr (circP t)
