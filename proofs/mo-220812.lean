import OMAStatements.S_mo_220812
import Mathlib.Algebra.Group.Hom.Basic

-- Crux: ∀ (D : OMA.S_mo_220812.DworkExtData) (σ : D.G) (u : D.M.G),
--   D.val u = 0 → ∃ z : D.M.G, D.val z = 0 ∧ D.norm z = D.M.one ∧
--     D.M.mul (D.F z) (D.M.inv z) = D.M.mul (D.act σ u) (D.M.inv u).

open OMA.S_mo_220812

local instance (A : AbGrp) : CommGroup A.G where
  mul := A.mul
  one := A.one
  inv := A.inv
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one a := (A.mul_comm a A.one).trans (A.one_mul a)
  inv_mul_cancel a := (A.mul_comm (A.inv a) a).trans (A.mul_inv a)
  mul_comm := A.mul_comm

private def frobenius (D : DworkExtData) : D.M.G →* D.M.G where
  toFun := D.F
  map_one' := D.F_one
  map_mul' := D.F_mul

private def action (D : DworkExtData) (σ : D.G) : D.M.G →* D.M.G where
  toFun := D.act σ
  map_one' := D.act_one σ
  map_mul' := D.act_mul σ

private def normHom (D : DworkExtData) : D.M.G →* D.M.G where
  toFun := D.norm
  map_one' := D.norm_one
  map_mul' := D.norm_mul

private def quotientHom {A : Type} [CommGroup A] (f : A →* A) : A →* A where
  toFun x := f x / x
  map_one' := by simp
  map_mul' x y := by rw [map_mul, div_mul_div_comm]

private def frobQuot (D : DworkExtData) : D.M.G →* D.M.G :=
  quotientHom (frobenius D)

private def actQuot (D : DworkExtData) (σ : D.G) : D.M.G →* D.M.G :=
  quotientHom (action D σ)

private theorem inL_iff_frobQuot (D : DworkExtData) (x : D.M.G) :
    inL D x ↔ frobQuot D x = 1 := by
  change D.F x = x ↔ D.F x / x = 1
  exact div_eq_one.symm

private theorem val_div (D : DworkExtData) (x y : D.M.G) :
    D.val (x / y) = D.val x - D.val y := by
  have h := D.val_mul (x / y) y
  change D.val ((x / y) * y) = D.val (x / y) + D.val y at h
  rw [div_mul_cancel] at h
  omega

private theorem actQuot_val (D : DworkExtData) (σ : D.G) (x : D.M.G) :
    D.val (actQuot D σ x) = 0 := by
  change D.val (D.act σ x / x) = 0
  rw [val_div, D.act_val]
  omega

private theorem actQuot_norm (D : DworkExtData) (σ : D.G) (x : D.M.G) :
    normHom D (actQuot D σ x) = 1 := by
  change normHom D (D.act σ x / x) = 1
  rw [map_div]
  change D.norm (D.act σ x) / D.norm x = 1
  rw [D.norm_act]
  exact div_eq_one.mpr rfl

private theorem frobQuot_act (D : DworkExtData) (σ : D.G) (x : D.M.G) :
    frobQuot D (D.act σ x) = D.act σ (frobQuot D x) := by
  change D.F (D.act σ x) / D.act σ x = action D σ (D.F x / x)
  rw [D.act_comm_F, map_div]
  rfl

private theorem frobQuot_lift (D : DworkExtData) (σ : D.G) (u : D.M.G)
    (hu : D.val u = 0) :
    ∃ z : D.M.G, D.val z = 0 ∧ normHom D z = 1 ∧ frobQuot D z = actQuot D σ u := by
  obtain ⟨c, _, hc⟩ := D.frob_unit_surj u hu
  change frobQuot D c = u at hc
  refine ⟨actQuot D σ c, actQuot_val D σ c, actQuot_norm D σ c, ?_⟩
  change frobQuot D (D.act σ c / c) = actQuot D σ u
  rw [map_div, frobQuot_act, hc]
  rfl


private theorem inL_mul (D : DworkExtData) {x y : D.M.G}
    (hx : inL D x) (hy : inL D y) : inL D (x * y) := by
  apply (inL_iff_frobQuot D (x * y)).2
  rw [map_mul, (inL_iff_frobQuot D x).1 hx, (inL_iff_frobQuot D y).1 hy, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_220812.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D σ p y _ hp hy
    change D.val y = 0 ∧ frobQuot D y = actQuot D σ p at hy
    constructor
    · intro x hx hF
      have hu : D.val (x / p) = 0 := by
        rw [val_div, hx, hp]
        omega
      obtain ⟨z, _, hzn, hz⟩ := frobQuot_lift D σ (x / p) hu
      have hfx : frobQuot D x = actQuot D σ x := by
        change D.F x / x = D.act σ x / x
        rw [hF]
      refine ⟨x / (y * z), ?_, ?_⟩
      · apply (inL_iff_frobQuot D _).2
        rw [map_div, map_mul, hy.2, hz, map_div, hfx,
          mul_comm (actQuot D σ p), div_mul_cancel]
        exact div_eq_one.mpr rfl
      · change normHom D x = normHom D y * normHom D (x / (y * z))
        rw [map_div, map_mul, hzn, mul_one, mul_comm (normHom D y), div_mul_cancel]
    · intro x hx hF
      have hu : D.val (p / D.F x) = 0 := by
        rw [val_div, hp, D.F_val, hx]
        omega
      obtain ⟨z, _, hzn, hz⟩ := frobQuot_lift D σ (p / D.F x) hu
      have hfx : actQuot D σ (D.F x) = (frobQuot D x)⁻¹ := by
        change D.act σ (D.F x) / D.F x = (D.F x / x)⁻¹
        rw [hF, inv_div]
      refine ⟨x * y / z, ?_, ?_⟩
      · apply (inL_iff_frobQuot D _).2
        rw [map_div, map_mul, hz, map_div, hfx, ← hy.2, div_inv_eq_mul,
          mul_comm (frobQuot D y)]
        exact div_eq_one.mpr rfl
      · change normHom D x = (normHom D y)⁻¹ * normHom D (x * y / z)
        rw [map_div, map_mul, hzn, div_one, mul_comm (normHom D x) (normHom D y),
          inv_mul_cancel_left]
  · intro D σ p y _ hp hy
    change D.val y = 0 ∧ frobQuot D y = actQuot D σ p at hy
    refine ⟨⟨?_, (fun τ => D.act_norm τ y)⟩, ?_, ?_⟩
    · apply (inL_iff_frobQuot D (D.norm y)).2
      change frobQuot D (normHom D y) = 1
      calc
        frobQuot D (normHom D y) = normHom D (frobQuot D y) := by
          change D.F (D.norm y) / D.norm y = normHom D (D.F y / y)
          rw [map_div, D.norm_comm_F]
          rfl
        _ = 1 := by rw [hy.2, actQuot_norm]
    · intro y₂ hy₂
      change D.val y₂ = 0 ∧ frobQuot D y₂ = actQuot D σ p at hy₂
      refine ⟨y / y₂, ?_, ?_⟩
      · apply (inL_iff_frobQuot D _).2
        rw [map_div, hy.2, hy₂.2]
        exact div_eq_one.mpr rfl
      · change normHom D y = normHom D y₂ * normHom D (y / y₂)
        rw [map_div, mul_comm (normHom D y₂), div_mul_cancel]
    · intro p₂ _ hp₂
      have hu : D.val (p₂ / p) = 0 := by
        rw [val_div, hp₂, hp]
        omega
      obtain ⟨z, hzv, hzn, hz⟩ := frobQuot_lift D σ (p₂ / p) hu
      refine ⟨y * z, ⟨?_, ?_⟩, ?_⟩
      · change D.val (D.M.mul y z) = 0
        rw [D.val_mul, hy.1, hzv, Int.add_zero]
      · change frobQuot D (y * z) = actQuot D σ p₂
        rw [map_mul, hy.2, hz, map_div, mul_comm (actQuot D σ p), div_mul_cancel]
      · change normHom D (y * z) = normHom D y
        rw [map_mul, hzn, mul_one]
  · intro D σ τ p y₁ y₂ hy₁ hy₂
    change D.val y₁ = 0 ∧ frobQuot D y₁ = actQuot D σ p at hy₁
    change D.val y₂ = 0 ∧ frobQuot D y₂ = actQuot D τ p at hy₂
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [D.val_mul, D.act_val, hy₂.1, hy₁.1, Int.add_zero]
    · change frobQuot D (D.act σ y₂ * y₁) = actQuot D (D.gmul σ τ) p
      rw [map_mul, frobQuot_act, hy₂.2, hy₁.2]
      change action D σ (D.act τ p / p) * (D.act σ p / p) = D.act (D.gmul σ τ) p / p
      rw [map_div, D.act_comp]
      exact div_mul_div_cancel _ _ _
    · change normHom D (D.act σ y₂ * y₁) = normHom D y₁ * normHom D y₂
      rw [map_mul]
      change D.norm (D.act σ y₂) * D.norm y₁ = D.norm y₁ * D.norm y₂
      rw [D.norm_act, mul_comm]
  · intro D
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨1, (inL_iff_frobQuot D 1).2 (map_one _), ?_⟩
      change a = a * normHom D 1
      rw [map_one, mul_one]
    · intro a b hab
      obtain ⟨l, hl, ha⟩ := hab
      change a = b * normHom D l at ha
      refine ⟨l⁻¹, ?_, ?_⟩
      · apply (inL_iff_frobQuot D _).2
        rw [map_inv, (inL_iff_frobQuot D l).1 hl, inv_one]
      · change b = a * normHom D l⁻¹
        rw [map_inv, ha, mul_assoc, mul_inv_cancel, mul_one]
    · intro a b c hab hbc
      obtain ⟨l, hl, ha⟩ := hab
      obtain ⟨m, hm, hb⟩ := hbc
      change a = b * normHom D l at ha
      change b = c * normHom D m at hb
      refine ⟨m * l, inL_mul D hm hl, ?_⟩
      change a = c * normHom D (m * l)
      rw [map_mul, ha, hb, mul_assoc]
    · intro a₁ b₁ a₂ b₂ hab₁ hab₂
      obtain ⟨l, hl, ha⟩ := hab₁
      obtain ⟨m, hm, hb⟩ := hab₂
      change a₁ = b₁ * normHom D l at ha
      change a₂ = b₂ * normHom D m at hb
      refine ⟨l * m, inL_mul D hl hm, ?_⟩
      change a₁ * a₂ = (b₁ * b₂) * normHom D (l * m)
      rw [map_mul, ha, hb, mul_mul_mul_comm]

