import OMAStatements.S_mo_101303

open OMA.S_mo_101303

universe u

noncomputable section

namespace OMA.S_mo_101303

private def determinantSize (p : ℕ) [Fact p.Prime] : G p →* ℂ where
  toFun g := (‖g.val.det‖ : ℝ)
  map_one' := by simp
  map_mul' g h := by simp [Matrix.det_mul, norm_mul]

section ComplexLine

private abbrev Line := ULift.{u} ℂ

local instance : InnerProductSpace ℂ Line.{u} :=
  InnerProductSpace.induced (ULift.moduleEquiv : Line.{u} ≃ₗ[ℂ] ℂ)

private def determinantAction (p : ℕ) [Fact p.Prime] :
    Representation ℂ (G p) Line.{u} :=
  (algebraMap ℂ (Module.End ℂ Line.{u})).toMonoidHom.comp (determinantSize p)

private theorem determinantAction_apply (p : ℕ) [Fact p.Prime] (g : G p) (x : Line.{u}) :
    determinantAction p g x = determinantSize p g • x :=
  Module.algebraMap_end_apply ℂ ℂ _ _ _

private def determinantRep (p : ℕ) [Fact p.Prime] : HilbertRep.{u} p where
  V := Line.{u}
  act := determinantAction p
  complete := inferInstance
  nontrivial := inferInstance
  bounded g := by
    change Continuous (fun x => determinantAction p g x)
    simp only [determinantAction_apply]
    exact (continuous_const : Continuous fun _ : Line.{u} => determinantSize p g).smul
      (continuous_id : Continuous fun x : Line.{u} => x)
  orbit_continuous x := by
    simp only [determinantAction_apply]
    have hdet : Continuous fun g : G p => g.val.det :=
      Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det
    exact (Complex.continuous_ofReal.comp hdet.norm).smul continuous_const
  irreducible W _ := by
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      have hSub : W.toSubmodule ≠ ⊥ := fun h =>
        hW (Subrepresentation.toSubmodule_injective h)
      obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff W.toSubmodule).mp hSub
      apply Subrepresentation.toSubmodule_injective
      apply top_unique
      intro x _
      have hw' : w.down ≠ 0 := fun h => hw₀ (ULift.down_injective h)
      have hx : (x.down / w.down) • w = x := by
        apply ULift.down_injective
        change x.down / w.down * w.down = x.down
        exact div_mul_cancel₀ _ hw'
      rw [← hx]
      exact W.toSubmodule.smul_mem _ hw

private theorem determinantRep_not_in_range (p : ℕ) [Fact p.Prime] :
    ¬ ∃ A : UnitarySmoothRep.{u} p, CompletionGraph A (determinantRep.{u} p) := by
  rintro ⟨A, K, ⟨j, hj, hjAct⟩, e, he⟩
  have hK (g : G p) :
      (fun y : K.toInnerRep.V => ‖K.toInnerRep.act g y‖) =
        (fun y : K.toInnerRep.V => ‖y‖) := by
    apply hj.equalizer (continuous_norm.comp (K.bounded g)) continuous_norm
    funext x
    change ‖K.toInnerRep.act g (j x)‖ = ‖j x‖
    rw [← hjAct g x]
    simp only [j.norm_map, A.unitary]
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2)
    (Units.mk0 (p : ℚ_[p]) hp)
  have hgval : g.val.det = (p : ℚ_[p]) := congrArg Units.val hg
  have hsmall : ‖determinantSize p g‖ < 1 := by
    change ‖((‖g.val.det‖ : ℝ) : ℂ)‖ < 1
    simpa [hgval, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
      (Padic.norm_p_lt_one (p := p))
  let : Nontrivial K.toInnerRep.V := K.nontrivial
  obtain ⟨y, hy⟩ := exists_ne (0 : K.toInnerRep.V)
  have hscalar : K.toInnerRep.act g y = determinantSize p g • y := by
    apply e.injective
    rw [he, map_smul]
    exact determinantAction_apply p g (e y)
  have hnorm :
      ‖determinantSize p g‖ * ‖y‖ = ‖y‖ := by
    simpa only [hscalar, norm_smul] using congrFun (hK g) y
  have hlt := mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr hy)
  rw [one_mul] at hlt
  exact (ne_of_lt hlt) hnorm

end ComplexLine

/-- At every prime, the absolute value of the determinant gives a Hilbert class
outside the image of completion. -/
theorem completion_not_surjective (p : ℕ) [Fact p.Prime] :
    ¬ (∀ B : HilbertRep.{u} p, ∃ A, CompletionGraph A B) :=
  fun h => determinantRep_not_in_range p (h (determinantRep p))

end OMA.S_mo_101303

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101303.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact OMA.S_mo_101303.completion_not_surjective 2 (h 2).2.2.1
