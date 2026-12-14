import OMAStatements.S_mo_392306

/- Crux
∃ G : IntegralModel 0, ∀ (R : Type) [CommRing R] (g : MatrixGL 0 R), g ∈ G.points R.

Use the kernel of evaluating the sole coordinate at 1 as the equations.
The resulting coordinate quotient is isomorphic to ℤ, giving flatness. -/

open OMA.S_mo_392306

private instance matrixGLZeroSubsingleton (R : Type) [CommRing R] :
    Subsingleton (MatrixGL 0 R) :=
  ⟨fun a b => Units.ext (Subsingleton.elim a.val b.val)⟩

private noncomputable def evaluationAtOne : Coordinates 0 ℤ →+* ℤ :=
  MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ => 1)

private theorem evaluationAtOne_surjective : Function.Surjective evaluationAtOne := by
  intro z
  exact ⟨MvPolynomial.C z, by simp [evaluationAtOne]⟩

private theorem determinantRelation_mem :
    determinantRelation 0 ∈ RingHom.ker evaluationAtOne := by
  have hdet : Matrix.det (fun i j : Fin 0 =>
      (MvPolynomial.X (some (i, j)) : Coordinates 0 ℤ)) = 1 :=
    Matrix.det_isEmpty
  rw [RingHom.mem_ker, determinantRelation, hdet]
  simp [evaluationAtOne]

private theorem matrixEvaluation_zero (R : Type) [CommRing R] (g : MatrixGL 0 R) :
    matrixEvaluation (Int.castRingHom R) g =
      (Int.castRingHom R).comp evaluationAtOne := by
  rw [Subsingleton.elim g 1]
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [matrixEvaluation, evaluationAtOne]
  · intro q
    cases q with
    | none => simp [matrixEvaluation, evaluationAtOne]
    | some ij => exact Fin.elim0 ij.1

private theorem all_mem_zeroSet (R : Type) [CommRing R] (g : MatrixGL 0 R) :
    g ∈ matrixZeroSet (Int.castRingHom R)
      (RingHom.ker evaluationAtOne : Set (Coordinates 0 ℤ)) := by
  intro q hq
  rw [matrixEvaluation_zero, RingHom.comp_apply, RingHom.mem_ker.mp hq, map_zero]

private noncomputable def zeroModel : IntegralModel 0 where
  equations := RingHom.ker evaluationAtOne
  flat := by
    rw [Set.insert_eq_of_mem determinantRelation_mem, Ideal.span_eq]
    let e := evaluationAtOne.quotientKerEquivOfSurjective evaluationAtOne_surjective
    exact Module.Flat.of_linearEquiv e.toAddEquiv.toIntLinearEquiv
  one_mem R := all_mem_zeroSet R _
  mul_mem := by
    intro R _ x y _ _
    exact all_mem_zeroSet R (x * y)
  inv_mem := by
    intro R _ x _
    exact all_mem_zeroSet R x⁻¹

private theorem connected_zero (S : Set (MatrixGL 0 Qbar)) : ZariskiConnected S := by
  intro U V _ _ hcover _
  by_cases h : S ⊆ U
  · exact Or.inl h
  · rw [Set.not_subset] at h
    obtain ⟨g, hg, hgu⟩ := h
    have hgv := (hcover hg).resolve_left hgu
    exact Or.inr (fun x _ => Subsingleton.elim g x ▸ hgv)

private theorem reductive_zero : GeometricallyReductive zeroModel := by
  refine ⟨connected_zero _, ?_⟩
  intro U _ _ _ _ _
  exact Subsingleton.elim _ _

private theorem compact_zero : CompactModuloCenter zeroModel := by
  unfold CompactModuloCenter
  infer_instance

private theorem maximal_zero :
    IsMaximalRationalTorus zeroModel (∅ : Set (Coordinates 0 ℚ)) := by
  have hclosed : ZariskiClosed (Set.univ : Set (MatrixGL 0 Qbar)) :=
    ⟨∅, by ext g; simp [matrixZeroSet]⟩
  refine ⟨⊤, ?_, ⟨?_, connected_zero _, ?_⟩, ?_⟩
  · ext g
    simp only [Subgroup.coe_top, Set.mem_univ, torusPoints, Set.mem_inter_iff,
      true_iff]
    exact ⟨all_mem_zeroSet Qbar g, by simp [matrixZeroSet]⟩
  · simpa only [Subgroup.coe_top] using hclosed
  · exact ⟨1, fun g hg i => Fin.elim0 i⟩
  · intro L _ _ _
    exact Subsingleton.elim _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392306.main) := by
  intro h
  obtain ⟨p, hp, φ, _, ⟨x, hx⟩, _⟩ :=
    h 0 zeroModel ∅ reductive_zero compact_zero maximal_zero
  exact hx (Subsingleton.elim _ _)
