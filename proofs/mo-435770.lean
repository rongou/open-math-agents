import OMAStatements.S_mo_435770
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open OMA.S_mo_435770
open Set
open scoped ContinuousMap

namespace OMA.P_mo_435770

abbrev Outside := {p : ℂ × ℝ // 1 ≤ ‖p.1‖}
abbrev Polar := Circle × (Ici (1 : ℝ) × ℝ)

lemma norm_pos (p : Outside) : 0 < ‖p.1.1‖ := zero_lt_one.trans_le p.2

lemma norm_mul_circle (r : Ici (1 : ℝ)) (z : Circle) :
    ‖(r.1 : ℂ) * (z : ℂ)‖ = r.1 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans r.2)]

noncomputable def polar : Polar ≃ₜ Outside where
  toFun p := ⟨((p.2.1.1 : ℂ) * (p.1 : ℂ), p.2.2), by
    rw [norm_mul_circle]; exact p.2.1.2⟩
  invFun p := (⟨p.1.1 / (‖p.1.1‖ : ℂ), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos p).ne']⟩, ⟨‖p.1.1‖, p.2⟩, p.1.2)
  left_inv := by
    intro p
    have hn := norm_mul_circle p.2.1 p.1
    have hr : (p.2.1.1 : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le p.2.1.2).ne'
    apply Prod.ext
    · apply Circle.ext
      change ((p.2.1.1 : ℂ) * (p.1 : ℂ)) / (↑‖(p.2.1.1 : ℂ) * (p.1 : ℂ)‖ : ℂ) = _
      rw [hn, mul_comm, mul_div_cancel_right₀ _ hr]
    · exact Prod.ext (Subtype.ext hn) rfl
  right_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · change (‖p.1.1‖ : ℂ) * (p.1.1 / (‖p.1.1‖ : ℂ)) = _
      have hn : (‖p.1.1‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos p).ne'
      rw [mul_comm, div_mul_cancel₀ _ hn]
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · change Continuous (fun p : Outside => (⟨_, _⟩ : Circle))
      apply Continuous.subtype_mk
      exact (continuous_fst.comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val).norm)
        (fun p => by exact_mod_cast (norm_pos p).ne')
    · fun_prop

lemma circle_fg : ¬ Subsingleton (FundamentalGroup Circle 1) := by
  let p := Circle.isAddQuotientCoveringMap_exp
  let b : Circle.exp ⁻¹' {(1 : Circle)} := ⟨0, Circle.exp_zero⟩
  let e := p.fundamentalGroupEquiv b
  intro hs
  haveI := e.toEquiv.subsingleton_congr.mp hs
  let z : AddSubgroup.zmultiples (2 * Real.pi) :=
    ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩
  have hz : MulOpposite.op (Multiplicative.ofAdd z) = 1 := Subsingleton.elim _ _
  have hz' : (2 * Real.pi : ℝ) = 0 :=
    congrArg (fun a => (Multiplicative.toAdd (MulOpposite.unop a)).val) hz
  exact (by positivity : 0 < 2 * Real.pi).ne' hz'

lemma map_id {X : Type} [TopologicalSpace X] {x : X} (q : Path.Homotopic.Quotient x x) :
    q.map (ContinuousMap.id X) = q := by
  rcases q with ⟨p⟩
  change Path.Homotopic.Quotient.mk (p.map continuous_id) = Path.Homotopic.Quotient.mk p
  rw [Path.map_id]

lemma polar_not_sc : ¬ SimplyConnectedSpace Polar := by
  intro h
  letI := h
  apply circle_fg
  let i : C(Circle, Polar) := (ContinuousMap.id _).prodMk
    (ContinuousMap.const _ (⟨1, mem_Ici.mpr le_rfl⟩, 0))
  let r : C(Polar, Circle) := ContinuousMap.fst
  constructor
  intro a b
  change Path.Homotopic.Quotient _ _ at a b
  have hh : a.map i = b.map i := Subsingleton.elim _ _
  have hh' := congrArg (fun q => q.map r) hh
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp] at hh'
  change a.map (ContinuousMap.id Circle) = b.map (ContinuousMap.id Circle) at hh'
  simp only [map_id] at hh'
  exact hh'

end OMA.P_mo_435770

open OMA.P_mo_435770

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435770.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 3)
  let e : E ≃ₜ ℂ × ℝ := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by
    simp [E, finrank_euclideanSpace_fin, Module.finrank_prod, Complex.finrank_real_complex]) :
    E ≃L[ℝ] ℂ × ℝ).toHomeomorph
  let D : Set E := e ⁻¹' (Metric.ball (0 : ℂ) 1 ×ˢ univ)
  have hD : IsOpen D := (Metric.isOpen_ball.prod isOpen_univ).preimage e.continuous
  let u : D ≃ₜ Metric.ball (0 : E) 1 :=
    (e.sets rfl).trans ((Homeomorph.Set.prod _ _).trans
      (((Homeomorph.unitBall (E := ℂ)).symm.prodCongr (Homeomorph.Set.univ ℝ)).trans
        (e.symm.trans (Homeomorph.unitBall (E := E)))))
  let v : ↥(Dᶜ : Set E) ≃ₜ Outside := e.subtype (q := fun p => 1 ≤ ‖p.1‖) (by
    intro x
    change (¬ ((e x).1 ∈ Metric.ball (0 : ℂ) 1 ∧ (e x).2 ∈ (univ : Set ℝ))) ↔ _
    simp [Metric.mem_ball, dist_zero_right, not_lt])
  let w := polar.trans v.symm
  letI : PathConnectedSpace (Ici (1 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ici _).isPathConnected ⟨1, mem_Ici.mpr le_rfl⟩)
  letI : PathConnectedSpace ↥(Dᶜ : Set E) := w.surjective.pathConnectedSpace w.continuous
  have hh := h 3 le_rfl D hD ⟨u⟩ (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
  apply polar_not_sc
  apply w.toHomotopyEquiv.simplyConnectedSpace_iff.mpr
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x p => ?_⟩
  letI := hh x
  exact Quotient.eq.mp (Subsingleton.elim (α := FundamentalGroup ↥(Dᶜ : Set E) x) ⟦p⟧ ⟦Path.refl x⟧)
