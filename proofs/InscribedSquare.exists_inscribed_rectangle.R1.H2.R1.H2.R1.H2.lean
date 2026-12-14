import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_R1_H2_R1_H2_R1
import Mathlib

/-!
Original proof and first-solve credit: Ian Qvist (@Genbox), PR 7117.
This replacement uses a normalized planar map and a continuous square root.
The quotient of opposite equatorial values lies in {I, -I}, hence is constant
by connectedness. Its values at opposite points multiply to 1, a contradiction.
-/

open Set Metric Complex

namespace HemisphereRoot

private noncomputable def w (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![z.re, z.im, 1 - ‖z‖]

private theorem w_ne_zero (z : ℂ) : w z ≠ 0 := by
  intro h
  have hz : z = 0 := Complex.ext
    (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h)
    (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h)
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [w, hz] at this

private noncomputable def spherePoint (z : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖w z‖⁻¹ • w z, by simp [norm_smul, w_ne_zero]⟩

private theorem point_continuous : Continuous spherePoint := by
  have hw : Continuous w := by unfold w; fun_prop
  exact Continuous.subtype_mk
    ((hw.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (w_ne_zero z))).smul hw) _

private theorem equator (z : ℂ) (hz : ‖z‖ = 1) :
    (spherePoint (-z)).val = -(spherePoint z).val := by
  have h : w (-z) = -w z := by
    ext i
    fin_cases i <;> simp [w, hz]
  change ‖w (-z)‖⁻¹ • w (-z) = -(‖w z‖⁻¹ • w z)
  simp [h]

theorem odd_zero (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (hc : Continuous f) (odd : ∀ x y, x.val = -y.val → f x = -f y) :
    ∃ x, f x = 0 := by
  by_contra! hnone
  let g : ℂ → ℂ := f ∘ spherePoint
  have hg : Continuous g := hc.comp point_continuous
  have hnonzero (z : ℂ) : g z ≠ 0 := hnone (spherePoint z)
  have hsc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨L, hL, hLift⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_univ
    hg.continuousOn (by simpa [Set.mem_image] using hnonzero) (by decide : 2 ≠ 0)
  have hLc : Continuous L := continuousOn_univ.mp hL
  have hL0 (z : ℂ) : L z ≠ 0 := by
    intro h
    exact hnonzero z (by rw [← hLift z, h, zero_pow (by decide)])
  let q (z : Circle) : ℂ := L (-(z : ℂ)) / L z
  have hq : Continuous q :=
    (hLc.comp (continuous_subtype_val.neg)).div (hLc.comp continuous_subtype_val)
      (fun z => hL0 z)
  have hsq (z : Circle) : q z ^ 2 = -1 := by
    dsimp [q]
    rw [div_pow, hLift, hLift]
    have ho := odd (spherePoint (-z)) (spherePoint z)
      (equator _ (Circle.norm_coe z))
    change f (spherePoint (-z)) / g z = -1
    rw [ho]
    exact neg_div_self (hnonzero z)
  have hm : MapsTo q univ ({I, -I} : Set ℂ) := by
    intro z _
    simpa only [mem_insert_iff, mem_singleton_iff, ← sq_eq_sq_iff_eq_or_eq_neg,
      Complex.I_sq] using hsq z
  have he : q 1 = q (-1) := isPreconnected_univ.constant_of_mapsTo
    (Set.toFinite ({I, -I} : Set ℂ)).isDiscrete hq.continuousOn hm (mem_univ _) (mem_univ _)
  have hp : q 1 * q (-1) = 1 := by
    simp only [q, Circle.coe_neg, Circle.coe_one, neg_neg]
    field_simp [hL0]
  rw [← he, ← sq, hsq] at hp
  norm_num at hp

end HemisphereRoot

theorem OMA.solution : OMA.R_InscribedSquare_exists_inscribed_rectangle_R1_H2_R1_H2_R1.H2 :=
  HemisphereRoot.odd_zero
