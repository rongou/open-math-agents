import OMAStatements.S_mo_412382
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_412382.main := by
  intro K _ a b
  let e₀ : Fin 2 → K := ![1, 0]
  let e₁ : Fin 2 → K := ![0, 1]
  have ha : a = a 0 • e₀ + a 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hb : b = b 0 • e₀ + b 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hwedge : ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b =
      (a 0 * b 1 - a 1 * b 0) • (ExteriorAlgebra.ι K e₀ * ExteriorAlgebra.ι K e₁) := by
    conv_lhs => rw [ha, hb]
    simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, ExteriorAlgebra.ι_sq_zero, smul_zero, zero_add, add_zero]
    have hanti : ExteriorAlgebra.ι K e₁ * ExteriorAlgebra.ι K e₀ =
        -(ExteriorAlgebra.ι K e₀ * ExteriorAlgebra.ι K e₁) := by
      have h : ExteriorAlgebra.ι K (e₀ + e₁) * ExteriorAlgebra.ι K (e₀ + e₁) = 0 :=
        ExteriorAlgebra.ι_sq_zero _
      rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
        zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [hanti, smul_neg, add_comm, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    ring
  have hbasis_ne : ExteriorAlgebra.ι K e₀ * ExteriorAlgebra.ι K e₁ ≠ 0 := by
    let M₀ : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of fun i j => if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0
    let M₁ : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of fun i j => if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then -1 else 0
    let f : (Fin 2 → K) →ₗ[K] Matrix (Fin 4) (Fin 4) K := {
      toFun := fun v => v 0 • M₀ + v 1 • M₁
      map_add' := fun u v => by
        ext i j; simp [Pi.add_apply]; ring
      map_smul' := fun c v => by
        ext i j; simp [Pi.smul_apply]; ring
    }
    have hf_sq : ∀ v : Fin 2 → K, f v * f v = 0 := by
      intro v
      ext i j
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_four,
        M₀, M₁]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    let Φ : ExteriorAlgebra K (Fin 2 → K) →ₐ[K] Matrix (Fin 4) (Fin 4) K :=
      ExteriorAlgebra.lift K ⟨f, hf_sq⟩
    intro hzero
    have h0 := congrArg Φ hzero
    rw [map_mul, map_zero] at h0
    have h03 := congrFun (congrFun h0 0) 3
    have hΦ0 : Φ (ExteriorAlgebra.ι K e₀) = M₀ := by
      simp [Φ, f, e₀]
    have hΦ1 : Φ (ExteriorAlgebra.ι K e₁) = M₁ := by
      simp [Φ, f, e₁]
    rw [hΦ0, hΦ1] at h03
    simp [Matrix.mul_apply, Fin.sum_univ_four, M₀, M₁] at h03
  have hwedge_iff : ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b ≠ 0 ↔
      a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    rw [hwedge]
    constructor
    · intro h hd
      exact h (by rw [hd, zero_smul])
    · intro hd h
      have h1 := congrArg (fun x => (a 0 * b 1 - a 1 * b 0)⁻¹ • x) h
      rw [smul_smul, inv_mul_cancel₀ hd, one_smul, smul_zero] at h1
      exact hbasis_ne h1
  refine ⟨?_, hwedge_iff⟩
  rw [hwedge_iff]
  constructor
  · intro hspan hd
    have he₀ : e₀ ∈ Submodule.span K ({a, b} : Set (Fin 2 → K)) := by rw [hspan]; trivial
    have he₁ : e₁ ∈ Submodule.span K ({a, b} : Set (Fin 2 → K)) := by rw [hspan]; trivial
    rw [Submodule.mem_span_pair] at he₀ he₁
    obtain ⟨c₀, c₁, hc⟩ := he₀
    obtain ⟨d₀, d₁, hd'⟩ := he₁
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    have hd0 := congrFun hd' 0
    have hd1 := congrFun hd' 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀, e₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc0 hc1 hd0 hd1
    have h1 : (1 : K) = 0 := by
      calc (1 : K)
          = (c₀ * a 0 + c₁ * b 0) * (d₀ * a 1 + d₁ * b 1) -
            (c₀ * a 1 + c₁ * b 1) * (d₀ * a 0 + d₁ * b 0) := by rw [hc0, hd1, hc1, hd0]; ring
        _ = (c₀ * d₁ - c₁ * d₀) * (a 0 * b 1 - a 1 * b 0) := by ring
        _ = 0 := by rw [hd, mul_zero]
    exact one_ne_zero h1
  · intro hd
    rw [eq_top_iff]
    intro v _
    rw [Submodule.mem_span_pair]
    refine ⟨(v 0 * b 1 - v 1 * b 0) / (a 0 * b 1 - a 1 * b 0),
            (a 0 * v 1 - a 1 * v 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
      ring
