import OMAStatements.S_mo_360559
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

open OMA.S_mo_360559

namespace OMA.P_mo_360559

private def unitI : ℂˣ :=
  ⟨Complex.I, -Complex.I, by simp, by simp⟩

private def unitNegOne : ℂˣ :=
  ⟨-1, -1, by norm_num, by norm_num⟩

private def unitNegI : ℂˣ :=
  ⟨-Complex.I, Complex.I, by simp, by simp⟩

private def chiVal (n : ℕ) : ℂˣ :=
  match n % 5 with
  | 1 => 1
  | 2 => unitI
  | 3 => unitNegI
  | 4 => unitNegOne
  | _ => 1

private def order4Char : F5ˣ →* ℂˣ where
  toFun t := chiVal t.val.val
  map_one' := rfl
  map_mul' a b := by
    rcases a with ⟨⟨av, hav⟩, ainv, ha1, ha2⟩
    rcases b with ⟨⟨bv, hbv⟩, binv, hb1, hb2⟩
    have ha0 : av ≠ 0 := by
      intro h0
      subst h0
      have h01 : (0 : ZMod 5) * ainv = 1 := ha1
      rw [zero_mul] at h01
      exact absurd h01 (by decide)
    have hb0 : bv ≠ 0 := by
      intro h0
      subst h0
      have h01 : (0 : ZMod 5) * binv = 1 := hb1
      rw [zero_mul] at h01
      exact absurd h01 (by decide)
    have ha_ge : 1 ≤ av := Nat.pos_of_ne_zero ha0
    have hb_ge : 1 ≤ bv := Nat.pos_of_ne_zero hb0
    have ha_lt : av < 5 := hav
    have hb_lt : bv < 5 := hbv
    change chiVal ((av * bv) % 5) = chiVal av * chiVal bv
    interval_cases av <;> interval_cases bv <;>
      apply Units.ext <;>
      simp [chiVal, unitI, unitNegOne, unitNegI]

private def weylElem : SL2F5 :=
  ⟨!![(0 : F5), -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private noncomputable def weylVec (g : SL2F5) : ℂ :=
  by
    classical
    exact if h : IsUnit (g.1 1 0) then (order4Char (h.unit⁻¹) : ℂ) else 0

private lemma borel_mul_entry (t : F5ˣ) (x : F5) (g : SL2F5) :
    (borelElem t x * g).1 1 0 = ((t⁻¹ : F5ˣ) : F5) * g.1 1 0 := by
  have hmul : (borelElem t x * g).1 = (borelElem t x).1 * g.1 := rfl
  rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [borelElem]

private lemma mul_unip_entry (g : SL2F5) (x : F5) :
    (g * unipElem x).1 1 0 = g.1 1 0 := by
  have hmul : (g * unipElem x).1 = g.1 * (unipElem x).1 := rfl
  rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [unipElem, borelElem]

private lemma mul_torus_entry (g : SL2F5) (t : F5ˣ) :
    (g * torusElem t).1 1 0 = g.1 1 0 * (t : F5) := by
  have hmul : (g * torusElem t).1 = g.1 * (torusElem t).1 := rfl
  rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [torusElem, borelElem]

private lemma weylVec_in_res : InParabolicRes order4Char weylVec := by
  constructor
  · intro t x g
    classical
    simp only [weylVec, borel_mul_entry]
    by_cases h : IsUnit (g.1 1 0)
    · have h' : IsUnit (((t⁻¹ : F5ˣ) : F5) * g.1 1 0) := (t⁻¹).isUnit.mul h
      rw [dif_pos h', dif_pos h]
      have hu : h'.unit = t⁻¹ * h.unit := by
        apply Units.ext
        simp [IsUnit.unit_spec]
      rw [hu, mul_inv_rev, inv_inv, map_mul, Units.val_mul, mul_comm]
    · have h' : ¬ IsUnit (((t⁻¹ : F5ˣ) : F5) * g.1 1 0) := by
        intro hu
        apply h
        have := t.isUnit.mul hu
        simpa [mul_assoc] using this
      rw [dif_neg h', dif_neg h, mul_zero]
  · intro x g
    classical
    simp only [weylVec, mul_unip_entry]

private lemma weylVec_nonzero : ∃ g : SL2F5, weylVec g ≠ 0 := by
  refine ⟨weylElem, ?_⟩
  classical
  have h : IsUnit (weylElem.1 1 0) := by
    change IsUnit (1 : F5)
    exact isUnit_one
  simp only [weylVec, dif_pos h]
  exact Units.ne_zero _

private lemma weylVec_eigen (t : F5ˣ) (g : SL2F5) :
    weylVec (g * torusElem t) = ((order4Char⁻¹ t : ℂˣ) : ℂ) * weylVec g := by
  classical
  simp only [weylVec, mul_torus_entry]
  by_cases h : IsUnit (g.1 1 0)
  · have h' : IsUnit (g.1 1 0 * (t : F5)) := h.mul t.isUnit
    rw [dif_pos h', dif_pos h]
    have hu : h'.unit = h.unit * t := by
      apply Units.ext
      simp [IsUnit.unit_spec]
    rw [hu, mul_inv_rev, map_mul, Units.val_mul]
    simp [map_inv]
  · have h' : ¬ IsUnit (g.1 1 0 * (t : F5)) := by
      intro hu
      apply h
      have := hu.mul (t⁻¹).isUnit
      simpa [mul_assoc] using this
    rw [dif_neg h', dif_neg h, mul_zero]

private def twoUnit : F5ˣ :=
  ⟨2, 3, by decide, by decide⟩

end OMA.P_mo_360559

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360559.main) := by
  intro hmain
  have heq : OMA.P_mo_360559.order4Char⁻¹ = OMA.P_mo_360559.order4Char :=
    hmain OMA.P_mo_360559.order4Char OMA.P_mo_360559.order4Char⁻¹
      OMA.P_mo_360559.weylVec OMA.P_mo_360559.weylVec_in_res
      OMA.P_mo_360559.weylVec_nonzero OMA.P_mo_360559.weylVec_eigen
  have hval := congrArg (fun χ : F5ˣ →* ℂˣ => (χ OMA.P_mo_360559.twoUnit : ℂ)) heq
  have h1 : ((OMA.P_mo_360559.order4Char OMA.P_mo_360559.twoUnit : ℂˣ) : ℂ) = Complex.I := rfl
  have h2 : ((OMA.P_mo_360559.order4Char⁻¹ OMA.P_mo_360559.twoUnit : ℂˣ) : ℂ) = -Complex.I := by
    change (((OMA.P_mo_360559.order4Char OMA.P_mo_360559.twoUnit)⁻¹ : ℂˣ) : ℂ) = -Complex.I
    rfl
  rw [h2, h1] at hval
  have hI : (2 : ℂ) * Complex.I = 0 := by
    calc (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = Complex.I - Complex.I := by rw [hval]
      _ = 0 := sub_self _
  have hI0 : Complex.I = 0 := by
    rcases mul_eq_zero.mp hI with h20 | hI0
    · exact absurd h20 (by norm_num)
    · exact hI0
  exact Complex.I_ne_zero hI0
