import OMAStatements.S_mo_228833

namespace OMA.S_mo_228833

private theorem integral_poly (a b c d l r : ℝ) :
    (∫ x in l..r, a * x ^ 3 + b * x ^ 2 + c * x + d) =
      (a / 4 * r ^ 4 + b / 3 * r ^ 3 + c / 2 * r ^ 2 + d * r) -
      (a / 4 * l ^ 4 + b / 3 * l ^ 3 + c / 2 * l ^ 2 + d * l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have h := hasDerivAt_id' x
    convert ((((h.pow 4).const_mul (a / 4)).add ((h.pow 3).const_mul (b / 3))).add
      ((h.pow 2).const_mul (c / 2))).add (h.const_mul d) using 1 <;>
      first | rfl | (funext z; simp [Pi.add_apply, Pi.pow_apply]) | ring
  · apply Continuous.intervalIntegrable
    fun_prop

private theorem integral_linear (c d l r : ℝ) :
    (∫ x in l..r, c * x + d) = c / 2 * (r ^ 2 - l ^ 2) + d * (r - l) := by
  simpa only [zero_mul, zero_add] using
    (calc
      (∫ x in l..r, 0 * x ^ 3 + 0 * x ^ 2 + c * x + d) = _ :=
        integral_poly 0 0 c d l r
      _ = c / 2 * (r ^ 2 - l ^ 2) + d * (r - l) := by ring)

private theorem energy_formula (u w : Face) :
    energy u w = 2 * (dx u * dx w + dy u * dy w) := by
  simp only [energy, areaInt, intervalIntegral.integral_const, smul_eq_mul]
  rw [show (fun y : ℝ => (1 - y / 2 - (y / 2 - 1)) * (dx u * dx w + dy u * dy w)) =
      (fun y => (-(dx u * dx w + dy u * dy w)) * y + 2 * (dx u * dx w + dy u * dy w)) by
    funext y
    ring]
  rw [integral_linear]
  ring

private theorem boundary_formula (u w : Face) : boundaryTerm u w = energy u w := by
  rw [energy_formula]
  unfold boundaryTerm
  have hb (s : ℝ) : val w (2*s-1) 0 * baseFlux u =
      ((w.right - w.left) * baseFlux u) * s + w.left * baseFlux u := by
    unfold val dx dy
    ring
  have hl (s : ℝ) : val w (s-1) (2*s) * leftFlux u =
      ((w.top - w.left) * leftFlux u) * s + w.left * leftFlux u := by
    unfold val dx dy
    ring
  have hr (s : ℝ) : val w (1-s) (2*s) * rightFlux u =
      ((w.top - w.right) * rightFlux u) * s + w.right * rightFlux u := by
    unfold val dx dy
    ring
  simp_rw [hb, hl, hr, integral_linear]
  unfold baseFlux leftFlux rightFlux dx dy
  ring

private theorem mass_pole (a : ℝ) (w : Face) :
    mass ⟨a, 0, 0⟩ w = a * (2 * w.top + w.left + w.right) / 6 := by
  unfold mass areaInt
  have h (x y : ℝ) : val ⟨a, 0, 0⟩ x y * val w x y =
      (a * y / 2 * dx w) * x + a * y / 2 * ((w.left + w.right) / 2 + dy w * y) := by
    unfold val dx dy
    dsimp
    ring
  simp_rw [h, integral_linear]
  have hy (y : ℝ) :
      a * y / 2 * dx w / 2 * ((1 - y / 2) ^ 2 - (y / 2 - 1) ^ 2) +
        a * y / 2 * ((w.left + w.right) / 2 + dy w * y) * (1 - y / 2 - (y / 2 - 1)) =
      (-a / 2 * dy w) * y ^ 3 +
        (a * dy w - a * (w.left + w.right) / 4) * y ^ 2 +
        (a * (w.left + w.right) / 2) * y + 0 := by ring
  simp_rw [hy]
  rw [integral_poly]
  unfold dy
  ring

private noncomputable def pole (a : ℝ) : Field := ⟨a, -a, fun _ => 0⟩

private theorem mass_sum (a : ℝ) (w : Field) :
    assemble mass (pole a) w = 4 * (w.north - w.south) / 3 * a := by
  unfold assemble
  change (∑ i : Fin 4, (mass ⟨a, 0, 0⟩ (cap w.north w i) +
    mass ⟨-a, 0, 0⟩ (cap w.south w i))) = _
  simp only [mass_pole, cap]
  calc
    _ = ∑ _ : Fin 4, (w.north - w.south) / 3 * a := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp; ring

private theorem energy_sum (a : ℝ) (w : Field) :
    assemble energy (pole a) w = 2 * (w.north - w.south) * a := by
  unfold assemble
  simp only [energy_formula, cap, pole, dx, dy]
  calc
    _ = ∑ _ : Fin 4, (w.north - w.south) / 2 * a := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp; ring

end OMA.S_mo_228833

open OMA.S_mo_228833 in
theorem OMA.solution : type_of% @OMA.S_mo_228833.main := by
  refine ⟨?_, ?_, boundary_formula, ?_⟩
  · intro f
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold val dx dy
      ring
    · unfold val dx dy
      ring
    · unfold val dx dy
      ring
    · intro x y
      constructor
      · simpa only [mul_one, zero_add, add_zero] using!
          (((hasDerivAt_id' x).const_mul (dx f)).const_add
            ((f.left + f.right) / 2)).add_const (dy f * y)
      · simpa only [mul_one] using!
          ((hasDerivAt_id' y).const_mul (dy f)).const_add
            ((f.left + f.right) / 2 + dx f * x)
  · intro w p s i
    constructor <;> unfold val dx dy cap <;> dsimp <;> ring
  · let e : ℝ → ℝ := fun t => Real.exp ((-3 / 2 : ℝ) * t)
    refine ⟨fun t => pole (e t), ?_, ?_⟩
    · intro w t
      simp only [mass_sum, energy_sum]
      have h := (Real.hasDerivAt_exp ((-3 / 2 : ℝ) * t)).comp t
        ((hasDerivAt_id' t).const_mul (-3 / 2 : ℝ))
      convert h.const_mul (4 * (w.north - w.south) / 3) using 1 <;>
        first | rfl | (dsimp [e, Function.comp_def]; ring)
    · intro t
      have hp : 0 < e t := Real.exp_pos _
      constructor
      · simp only [assemble, boundary_formula]
        change 0 < assemble energy (pole (e t)) (pole (e t))
        rw [energy_sum]
        change 0 < 2 * (e t - -e t) * e t
        rw [sub_neg_eq_add]
        positivity
      · intro i
        have h : rightFlux (cap (pole (e t)).north (pole (e t)) i) +
            leftFlux (cap (pole (e t)).north (pole (e t)) (i + 1)) = e t := by
          unfold rightFlux leftFlux dx dy cap pole
          dsimp
          ring
        rw [h]
        exact ne_of_gt hp
