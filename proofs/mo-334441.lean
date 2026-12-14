import OMAStatements.S_mo_334441
import Mathlib
open Bundle OMA.S_mo_334441
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_334441.main := by
  intro E _ _ _ H _ I Ω _ _ _ g sym pos sm kill
  have inv (t : ℝ) (x : Ω) (v w : ℝ × TangentSpace I x) : g t x v w = g 0 x v w := by
    apply is_const_of_deriv_eq_zero (fun s => (kill s x v w).differentiableAt) (fun s => (kill s x v w).deriv)
  constructor
  · intro unit
    let j (x : Ω) := LinearMap.inr ℝ ℝ (TangentSpace I x)
    let η (x : Ω) := (g 0 x (1,0)).comp (j x)
    let h (x : Ω) := (LinearMap.compl₂ (g 0 x) (j x)).comp (j x)
    have dec (t : ℝ) (x : Ω) (a b : ℝ) (u v : TangentSpace I x) : g t x (a,u) (b,v) = a*b + a*η x v + b*η x u + h x u v := by
      rw [inv]
      have split (c : ℝ) (z : TangentSpace I x) : (c,z) = c • ((1,0) : ℝ × TangentSpace I x) + (j x) z := by ext <;> simp [j]
      rw [split a u, split b v]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [sym 0 x (j x u) (1,0), unit]
      change _ = a*b + a*(g 0 x (1,0) (j x v)) + b*(g 0 x (1,0) (j x u)) + g 0 x (j x u) (j x v)
      ring
    have slice (a : ℝ) : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (fun p : TangentBundle I Ω => g 0 p.1 (a,p.2) (a,p.2)) := sm.comp ((contMDiff_const (c := ((0:ℝ),a))).prodMk contMDiff_id)
    refine ⟨η,h,?_,slice 0,fun x u v => sym 0 x _ _,?_,dec⟩
    · have S := (((slice 1).sub (slice 0)).sub (contMDiff_const (c := (1:ℝ)))).mul (contMDiff_const (c := (1/2:ℝ)))
      apply S.congr
      intro p
      symm
      change (g 0 p.1 (1,p.2) (1,p.2) - g 0 p.1 (0,p.2) (0,p.2) - 1) * (1/2) = _
      rw [dec, dec]; ring
    · intro x u hu
      apply pos
      intro he
      apply hu
      exact congrArg Prod.snd he
  · rintro ⟨η,h,_,_,_,_,dec⟩ t x
    simpa using dec t x 1 1 0 0
