import OMAStatements.S_mo_383079
import Mathlib
open Circle
namespace OMA.S_mo_383079
private noncomputable def liftA (p : C(unitInterval, Circle)) : C(unitInterval, ℝ) :=
  isCoveringMap_exp.liftPath p _ (exp_arg _).symm
private theorem projA (p : C(unitInterval, Circle)) (t : unitInterval) : exp (liftA p t) = p t :=
  congrFun (isCoveringMap_exp.liftPath_lifts p _ (exp_arg _).symm) t
private theorem calcTurns (p : C(unitInterval, Circle)) (g : C(unitInterval, ℝ)) (hg : ∀ t, exp (g t) = p t) : turns p = (g 1 - g 0) / (2 * Real.pi) := by
  let f := liftA p
  let k := f 0 - g 0
  have hk : exp k = 1 := by
    dsimp [k,f]; rw [sub_eq_add_neg,exp_add,exp_neg,projA,hg]; simp
  have he : (fun t => g t + k) = (f : unitInterval → ℝ) := by
    let hcomp : (exp ∘ (fun t => g t + k)) = (exp ∘ (f : unitInterval → ℝ)) := by
      funext t
      change exp (g t + k) = exp (f t)
      rw [exp_add, hk, mul_one, hg, projA]
    have h0 : g 0 + k = f 0 := by dsimp [k]; ring
    exact isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) hcomp 0 h0
  change (f 1 - f 0) / _ = _
  rw [← congrFun he 1, ← congrFun he 0]; ring
private theorem phaseAt (p : C(unitInterval,Circle)) (t : unitInterval) : phase p t = p t * p t := by
  apply Subtype.ext
  change ((!![(1:ℂ),0;0,(p t : ℂ)].det)^2) = (p t : ℂ) * (p t : ℂ)
  simp [Matrix.det_fin_two_of, pow_two]
private theorem phaseTurns (p : C(unitInterval,Circle)) : turns (phase p) = 2 * turns p := by
  let g : C(unitInterval, ℝ) := ⟨fun t => liftA p t + liftA p t, by fun_prop⟩
  rw [calcTurns _ g (fun t => by change exp (liftA p t + liftA p t) = _; rw [exp_add,projA,phaseAt])]
  change (_ + _ - (_ + _)) / _ = 2 * ((liftA p 1 - liftA p 0) / _); ring
end OMA.S_mo_383079
open OMA.S_mo_383079 in
theorem OMA.solution : type_of% @OMA.S_mo_383079.main := by
  intro p
  refine ⟨phaseTurns p, ?_, ?_⟩
  · intro h
    obtain ⟨k,hk⟩ := exp_eq_exp.mp ((projA p 1).trans (h.trans (projA p 0).symm))
    have ht : turns p = (k:ℝ) := by change (liftA p 1 - liftA p 0) / _ = _; rw [hk]; field_simp; ring
    exact ⟨k,ht,by rw [phaseTurns,ht]⟩
  · intro d hd hd' he
    let g : C(unitInterval,ℝ) := ⟨fun t => liftA p 1 + t.val * d, by fun_prop⟩
    have hc := calcTurns (cap p d) g (fun t => by change exp (_ + _) = _; rw [exp_add,projA]; rfl)
    have hcd : turns (cap p d) = d / (2*Real.pi) := by rw [hc]; simp [g]
    have hp (x:ℝ) : exp (2*x) = exp x * exp x := by rw [two_mul,exp_add]
    have hend : exp (2*(liftA p 1 + d)) = exp (2*liftA p 0) := by
      rw [hp,hp,exp_add,projA,projA]; simpa [phaseAt,cap] using he
    obtain ⟨k,hk⟩ := exp_eq_exp.mp hend
    have hsum : 2 * turns p + 2 * (d / (2*Real.pi)) = (k:ℝ) := by
      change 2 * ((liftA p 1 - liftA p 0) / _) + _ = _; field_simp; linarith
    have hl : 0 < 2 * (d / (2*Real.pi)) := by positivity
    have hu : 2 * (d / (2*Real.pi)) < 1 := by rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
    have hf : ⌊2 * turns p⌋ = k - 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [phaseTurns,phaseTurns,hcd,hsum,hf]; simp

