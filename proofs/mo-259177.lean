import OMAStatements.S_mo_259177
import Mathlib

open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by
  classical
  intro n z hn hz S hS
  letI : NeZero n := ⟨hn.ne'⟩
  let K := ℚ⟮z⟯
  let w : K := ⟨z, mem_adjoin_simple_self ℚ z⟩
  have hi : IsIntegral ℚ z := (hz.isIntegral hn).tower_top
  letI : FiniteDimensional ℚ K := (adjoin.powerBasis hi).finite
  have hd : Module.finrank ℚ K = n.totient := by
    rw [show Module.finrank ℚ K = _ from adjoin.finrank hi, ← hz.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hn), Polynomial.natDegree_cyclotomic]
  let x := ∑ i ∈ S, w ^ i.val
  let e : K →ₐ[ℚ] ℂ := K.val
  have he : e x = ∑ i ∈ S, z ^ i.val := by
    simp only [x, map_sum, map_pow]
    rfl
  have hx : x ≠ 0 := fun h => hS (by rw [← he,h,map_zero])
  have hw : w ^ n = 1 := Subtype.ext hz.pow_eq_one
  have hp (f : K →ₐ[ℚ] ℂ) : (f w)^n = 1 := by rw [← map_pow,hw,map_one]
  have hnorm (f : K →ₐ[ℚ] ℂ) : ‖f w‖ = 1 := by
    have h := congrArg norm (hp f)
    rw [norm_pow,norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h
  have hle (f : K →ₐ[ℚ] ℂ) : ‖f x‖ ≤ S.card := by
    simpa [x,map_sum,map_pow,hnorm] using norm_sum_le S (fun i => (f w)^i.val)
  have hint (f : K →ₐ[ℚ] ℂ) : IsIntegral ℤ (f x) := by
    have hf : IsIntegral ℤ (f w) := IsIntegral.of_pow hn (by rw [hp]; exact isIntegral_one)
    simp only [x,map_sum,map_pow]
    exact IsIntegral.sum _ (fun i _ => hf.pow _)
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have hiN : IsIntegral ℤ (algebraMap ℚ ℂ (Algebra.norm ℚ x)) := by
    rw [hprod]; exact IsIntegral.prod _ (fun f _ => hint f)
  have hN : IsIntegral ℤ (Algebra.norm ℚ x) := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hiN
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hN
  have ha0 : a ≠ 0 := by intro h; have : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx; apply this; rw [← ha,h,map_zero]
  have ha1 : (1:ℝ) ≤ ‖(a:ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs ha0
  have hh : (a:ℂ) = ∏ f : K →ₐ[ℚ] ℂ, f x := by rw [← hprod, ← ha]; simp
  rw [hh,norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ e)] at ha1
  rw [← he]
  refine ha1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    _ ≤ ∏ _f ∈ (Finset.univ.erase e), (S.card : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun f _ => hle f)
    _ = _ := by simp [Finset.card_erase_of_mem, AlgHom.card, hd]
