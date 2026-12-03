import OMAStatements.S_mo_344954
import Mathlib
open OMA.S_mo_344954
open Real
private lemma D (s : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh s^2) s := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
  change HasDerivAt (fun z => sinh z / cosh z) _ s at h
  simp only [← sq, cosh_sq_sub_sinh_sq] at h
  exact h
private lemma E (r s : ℝ) : HasDerivAt (fun z => r / Real.cosh z) (-(r * Real.sinh s) / Real.cosh s^2) s := by
  have h := (hasDerivAt_const s r).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
  change HasDerivAt (fun z => r / Real.cosh z) _ s at h
  simp only [zero_mul,zero_sub] at h
  exact h
private lemma cut (x y : ℝ → ℝ) (hg : ∀ t, 1 < y t → Geodesic x y t) : CutsAlong (curtain x y) x y := by
    refine ⟨?_, hg⟩
    ext p
    constructor
    · rintro ⟨⟨u,v,hu,rfl⟩,t,z,ht,h⟩
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun q : Point => q.2.1) h
      change cos v / cosh u = cos (x t) / y t at h₁
      change sin v / cosh u = sin (x t) / y t at h₂
      have hy : y t ≠ 0 := by linarith
      field_simp [hy,(cosh_pos u).ne'] at h₁ h₂
      have he : (y t)^2 = (cosh u)^2 := by
        linear_combination (cos v * y t + cos (x t) * cosh u)*h₁ + (sin v * y t + sin (x t) * cosh u)*h₂ - (y t)^2 * (sin_sq_add_cos_sq v) + (cosh u)^2 * (sin_sq_add_cos_sq (x t))
      have he' : cosh u = y t := by nlinarith [cosh_pos u]
      refine ⟨t,u,hu,he',?_⟩
      simpa [horn, embed, ← he'] using congrArg (fun q : Point => (q.1,q.2.1,u - tanh u)) h
    · rintro ⟨t,u,hu,he,rfl⟩
      exact ⟨⟨u,_,hu,rfl⟩,t,u - tanh u,he ▸ (Real.one_lt_cosh.mpr hu), by simp [horn,he]⟩
theorem OMA.solution : type_of% @OMA.S_mo_344954.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u du dv
    field_simp [ne_of_gt (cosh_pos u)]
    linear_combination (cosh u ^ 2 - 1) * du^2 * (cosh_sq_sub_sinh_sq u)
  · intro a
    apply cut
    intro t ht
    simp [Geodesic,Real.deriv_exp,sq]
  · intro a r hr
    apply cut
    intro t ht
    have hx (s : ℝ) := ((D s).const_mul r).const_add a
    have hx' : deriv (fun s => a + r * tanh s) = fun s => r * (1 / cosh s^2) := funext fun s => (hx s).deriv
    have hy' : deriv (fun s => r / cosh s) = fun s => -(r * sinh s) / cosh s^2 := funext fun s => (E r s).deriv
    have hc := (Real.hasDerivAt_cosh t).pow 2
    have hn := ((hasDerivAt_const t (1:ℝ)).div hc (pow_ne_zero _ (cosh_pos t).ne')).const_mul r
    have hm := (((Real.hasDerivAt_sinh t).const_mul r).neg).div hc (pow_ne_zero _ (cosh_pos t).ne')
    change HasDerivAt (fun s => r * (1 / cosh s^2)) _ t at hn
    change HasDerivAt (fun s => -(r * sinh s) / cosh s^2) _ t at hm
    unfold Geodesic
    rw [hx',hy',hn.deriv,hm.deriv]
    simp only [Pi.pow_apply,Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,zero_mul,zero_sub]
    constructor <;> field_simp [(cosh_pos t).ne'] <;> ring_nf <;> grind [cosh_sq_sub_sinh_sq t]
