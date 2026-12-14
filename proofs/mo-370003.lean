import OMAStatements.S_mo_370003
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_370003

private lemma normCocycle_ext {G A : Type*} [Group G] [CommGroup A]
    {σ τ : NormCocycle G A} (h : ∀ x, σ.toFun x = τ.toFun x) : σ = τ := by
  cases σ; cases τ; congr; funext x; exact h x

private lemma cocycle_inv_eq {G A : Type*} [Group G] [CommGroup A]
    (σ : NormCocycle G A) (g : G) : σ.toFun (g⁻¹, g) = σ.toFun (g, g⁻¹) := by
  have h := σ.cocycle g⁻¹ g g⁻¹
  rw [inv_mul_cancel, mul_inv_cancel, σ.one_left, σ.one_right, mul_one, mul_one] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_370003.main := by
  intro G A _ _
  constructor
  · let oneC : NormCocycle G A :=
      ⟨fun _ => 1, fun _ _ _ => by simp, fun _ => rfl, fun _ => rfl⟩
    let mulC (σ τ : NormCocycle G A) : NormCocycle G A :=
      ⟨fun x => σ.toFun x * τ.toFun x,
       fun g h k => by
         calc σ.toFun (g, h) * τ.toFun (g, h) * (σ.toFun (g * h, k) * τ.toFun (g * h, k))
             = (σ.toFun (g, h) * σ.toFun (g * h, k)) * (τ.toFun (g, h) * τ.toFun (g * h, k)) := by
               simp only [mul_assoc, mul_left_comm]
           _ = (σ.toFun (h, k) * σ.toFun (g, h * k)) * (τ.toFun (h, k) * τ.toFun (g, h * k)) := by
               rw [σ.cocycle, τ.cocycle]
           _ = σ.toFun (h, k) * τ.toFun (h, k) * (σ.toFun (g, h * k) * τ.toFun (g, h * k)) := by
               simp only [mul_assoc, mul_left_comm],
       fun g => by simp [σ.one_left, τ.one_left],
       fun g => by simp [σ.one_right, τ.one_right]⟩
    let invC (σ : NormCocycle G A) : NormCocycle G A :=
      ⟨fun x => (σ.toFun x)⁻¹,
       fun g h k => by rw [← mul_inv, ← mul_inv, σ.cocycle],
       fun g => by simp [σ.one_left],
       fun g => by simp [σ.one_right]⟩
    let instC : CommGroup (NormCocycle G A) :=
      { mul := mulC
        one := oneC
        inv := invC
        mul_assoc := fun a b c => normCocycle_ext fun x => mul_assoc _ _ _
        one_mul := fun a => normCocycle_ext fun x => one_mul _
        mul_one := fun a => normCocycle_ext fun x => mul_one _
        inv_mul_cancel := fun a => normCocycle_ext fun x => inv_mul_cancel _
        mul_comm := fun a b => normCocycle_ext fun x => mul_comm _ _ }
    exact ⟨instC, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro σ
    let instG : Group (A × G) :=
      { mul := fun p q => (p.1 * q.1 * σ.toFun (p.2, q.2), p.2 * q.2)
        one := (1, 1)
        inv := fun p => (p.1⁻¹ * (σ.toFun (p.2, p.2⁻¹))⁻¹, p.2⁻¹)
        mul_assoc := fun ⟨a, g⟩ ⟨b, h⟩ ⟨c, k⟩ => by
          apply Prod.ext
          · change a * b * σ.toFun (g, h) * c * σ.toFun (g * h, k) =
              a * (b * c * σ.toFun (h, k)) * σ.toFun (g, h * k)
            calc a * b * σ.toFun (g, h) * c * σ.toFun (g * h, k)
                = a * b * c * (σ.toFun (g, h) * σ.toFun (g * h, k)) := by
                  simp only [mul_assoc, mul_left_comm]
              _ = a * b * c * (σ.toFun (h, k) * σ.toFun (g, h * k)) := by rw [σ.cocycle]
              _ = a * (b * c * σ.toFun (h, k)) * σ.toFun (g, h * k) := by
                  simp only [mul_assoc, mul_left_comm]
          · exact mul_assoc g h k
        one_mul := fun ⟨a, g⟩ => by
          apply Prod.ext
          · change 1 * a * σ.toFun (1, g) = a
            rw [σ.one_left, one_mul, mul_one]
          · exact one_mul g
        mul_one := fun ⟨a, g⟩ => by
          apply Prod.ext
          · change a * 1 * σ.toFun (g, 1) = a
            rw [σ.one_right, mul_one, mul_one]
          · exact mul_one g
        inv_mul_cancel := fun ⟨a, g⟩ => by
          apply Prod.ext
          · change a⁻¹ * (σ.toFun (g, g⁻¹))⁻¹ * a * σ.toFun (g⁻¹, g) = 1
            rw [cocycle_inv_eq σ g]
            calc a⁻¹ * (σ.toFun (g, g⁻¹))⁻¹ * a * σ.toFun (g, g⁻¹)
                = (a⁻¹ * a) * ((σ.toFun (g, g⁻¹))⁻¹ * σ.toFun (g, g⁻¹)) := by
                  simp only [mul_assoc, mul_left_comm]
              _ = 1 := by simp
          · exact inv_mul_cancel g }
    exact ⟨instG, rfl, fun _ _ _ _ => rfl⟩
