import OMAStatements.S_mo_172342
import Mathlib

open Complex

private noncomputable def F (z : ℂ) := (Gamma z)⁻¹

private lemma sin3 : iteratedDeriv 3 Complex.sin 0 = -1 := by
  have hc : deriv Complex.cos = fun z => -Complex.sin z := funext fun _ => Complex.deriv_cos
  simp [iteratedDeriv_succ', Complex.deriv_sin, hc, deriv.fun_neg]

private noncomputable def G (z : ℂ) := F (z + 1)

private lemma smoothF {n} : ContDiff ℂ n F := differentiable_one_div_Gamma.contDiff

private lemma smoothG {n} : ContDiff ℂ n G := smoothF.comp (contDiff_id.add contDiff_const)

private lemma shift (z : ℂ) : F z = z * G z := by
  by_cases h : z = 0
  · simp [h,F,G]
  · simp [F,G,Gamma_add_one z h, mul_inv_rev, h, mul_comm, mul_left_comm]

private lemma low (n : ℕ) : iteratedDeriv n F 0 = ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) * iteratedDeriv i id (0:ℂ) * iteratedDeriv (n-i) G 0 := by
  conv_lhs => rw [show F = fun x => id x * G x from funext shift]
  exact iteratedDeriv_fun_mul contDiff_id.contDiffAt smoothG.contDiffAt

private lemma reflF : (fun z => F z * F (-z)) = fun z => (z * Complex.sin ((Real.pi : ℂ) * z)) / (-(Real.pi : ℂ)) := by
  funext z
  rw [shift (-z)]
  have h := congrArg Inv.inv (Gamma_mul_Gamma_one_sub z)
  change (Gamma z)⁻¹ * (-z * (Gamma (-z + 1))⁻¹) = _
  rw [show -z + 1 = 1-z by ring]
  simp only [mul_inv_rev, inv_div] at h
  rw [show (Gamma z)⁻¹ * (-z * (Gamma (1-z))⁻¹) = -z * ((Gamma (1-z))⁻¹ * (Gamma z)⁻¹) by ring, h]
  ring

private lemma oneF : iteratedDeriv 1 F 0 = 1 := by
  rw [low]; norm_num [Finset.sum_range_succ,iteratedDeriv_id,G,F]

private lemma Gder : deriv G 0 = (Real.eulerMascheroniConstant : ℂ) := by
  have h := (hasDerivAt_id (0 : ℂ)).add_const 1
  have hg := hasDerivAt_Gamma_one.inv (by simp)
  have hg' : HasDerivAt F (Real.eulerMascheroniConstant : ℂ) (0 + 1) := by
    change HasDerivAt (Gamma⁻¹) _ _
    simpa using hg
  change deriv (F ∘ (fun x : ℂ => id x + 1)) 0 = _
  simpa only [mul_one] using (hg'.comp 0 h).deriv

private lemma twoF : iteratedDeriv 2 F 0 = 2 * (Real.eulerMascheroniConstant : ℂ) := by
  rw [low]; norm_num [Finset.sum_range_succ,iteratedDeriv_id, Gder, Nat.choose]

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  have h := congrArg (fun f : ℂ → ℂ => iteratedDeriv 4 f 0) reflF
  change iteratedDeriv 4 (fun z => F z * F (-z)) 0 = _ at h
  rw [iteratedDeriv_fun_mul (g := fun z => F (-z)) smoothF.contDiffAt (smoothF.comp contDiff_neg).contDiffAt] at h
  change _ = iteratedDeriv 4 (fun z => (id z * Complex.sin ((Real.pi : ℂ) * z)) / (-(Real.pi : ℂ))) 0 at h
  rw [iteratedDeriv_div_const,iteratedDeriv_fun_mul (g := fun z => Complex.sin ((Real.pi : ℂ) * z)) contDiff_id.contDiffAt (Complex.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt] at h
  have hz : F 0 = 0 := by simp [F]
  norm_num [Finset.sum_range_succ, iteratedDeriv_comp_neg, iteratedDeriv_id, iteratedDeriv_comp_const_mul Complex.contDiff_sin, sin3, Nat.choose, oneF, twoF, hz, smul_eq_mul] at h
  change iteratedDeriv 0 F 0 / _ = _ ∧ iteratedDeriv 1 F 0 / _ = _ ∧ iteratedDeriv 2 F 0 / _ = _ ∧ iteratedDeriv 3 F 0 / _ = _
  norm_num [oneF,twoF,hz,Nat.factorial]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp] at h
  linear_combination (norm := ring_nf) -h / (48 * (Real.pi : ℂ))
  grind
