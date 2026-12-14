import OMAReductions.R_mo_99144_R1

/-!
# Uniform rationality for homogeneous smooth rational complex threefolds

-- Credit: @bigdegenenergy

This proves hypothesis `H1` of `OMA.R_mo_99144_R1` (Gromov's homogeneity special case of MO 99144):
if `X` is a smooth integral rational threefold over `Spec ℂ` whose `ℂ`-automorphism group acts
transitively on closed points, then every closed point of `X` has an open neighborhood isomorphic
over `ℂ` to an open subscheme of `𝔸³_ℂ`.
-/

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : OMA.R_mo_99144_R1.H1 := by
  intro X f hInt _hSep hSmooth _hQC hAut hRat y hy
  obtain ⟨U, i, j, hi, hj, hdi, _hdj, hcomm⟩ := hRat
  have : IsIntegral X := hInt
  have : Smooth f := hSmooth
  have : IsOpenImmersion i := hi
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hne : (Set.range i).Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcl := hdi.closure_eq
    rw [h, closure_empty] at hcl
    have hx₀ : x₀ ∈ (∅ : Set X) := hcl ▸ Set.mem_univ x₀
    exact hx₀
  obtain ⟨y₁, hy₁_range, hy₁_cp⟩ :=
    nonempty_inter_closedPoints hne hi.base_open.isOpen_range.isLocallyClosed
  obtain ⟨φ, hφf, hφy⟩ := hAut y₁ hy₁_cp y hy
  refine ⟨U, i ≫ φ.hom, j, inferInstance, hj, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hy₁_range
    refine ⟨u, ?_⟩
    rw [Scheme.Hom.comp_apply, hu, hφy]
  · rw [Category.assoc, hφf, hcomm]
