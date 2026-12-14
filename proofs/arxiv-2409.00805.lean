import OMAStatements.S_arxiv_2409_00805
import Mathlib

/-!
The map f(s, t) = (s, t * s⁻¹) preserves SpinCenter r since (t * s⁻¹)^2 = t^2 * (s^2)⁻¹ = s^r.
It is multiplicative (ℂˣ is commutative) and an involution (s⁻¹ * s⁻¹ = (s^2)⁻¹ = 1), hence a
MulEquiv. It fixes the pairs with s = 1, and moves (-1, i^r): the second coordinate would give
-(i^r) = i^r in ℂ, impossible since i^r ≠ 0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00805.main := by
  intro r _
  have hmem : ∀ z : OMA.S_arxiv_2409_00805.SpinCenter r,
      ((z.val.1, z.val.2 * z.val.1⁻¹) : ℂˣ × ℂˣ) ∈ OMA.S_arxiv_2409_00805.SpinCenter r := by
    intro z
    have hz : z.val.1 ^ 2 = 1 ∧ z.val.2 ^ 2 = z.val.1 ^ r := z.2
    show z.val.1 ^ 2 = 1 ∧ (z.val.2 * z.val.1⁻¹) ^ 2 = z.val.1 ^ r
    refine ⟨hz.1, ?_⟩
    rw [mul_pow, inv_pow, hz.1, inv_one, mul_one, hz.2]
  let f : OMA.S_arxiv_2409_00805.SpinCenter r → OMA.S_arxiv_2409_00805.SpinCenter r :=
    fun z => ⟨(z.val.1, z.val.2 * z.val.1⁻¹), hmem z⟩
  have hsq : ∀ z : OMA.S_arxiv_2409_00805.SpinCenter r, z.val.1⁻¹ * z.val.1⁻¹ = 1 := by
    intro z
    have hz : z.val.1 ^ 2 = 1 ∧ z.val.2 ^ 2 = z.val.1 ^ r := z.2
    rw [← mul_inv, ← sq, hz.1, inv_one]
  have hinv : ∀ z, f (f z) = z := by
    intro z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show z.val.2 * z.val.1⁻¹ * z.val.1⁻¹ = z.val.2
      rw [mul_assoc, hsq z, mul_one]
  let θ : OMA.S_arxiv_2409_00805.SpinCenter r ≃* OMA.S_arxiv_2409_00805.SpinCenter r :=
    { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv,
      map_mul' := by
        intro x y
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · show x.val.2 * y.val.2 * (x.val.1 * y.val.1)⁻¹
              = x.val.2 * x.val.1⁻¹ * (y.val.2 * y.val.1⁻¹)
          rw [mul_inv, mul_mul_mul_comm] }
  refine ⟨θ, fun z => rfl, ?_, ?_⟩
  · intro z hz
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show z.val.2 * z.val.1⁻¹ = z.val.2
      rw [hz, inv_one, mul_one]
  · let u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    have hu : u ^ 2 = -1 := by
      apply Units.ext
      simp [u]
    have hm : ((-1 : ℂˣ), u ^ r) ∈ OMA.S_arxiv_2409_00805.SpinCenter r := by
      show (-1 : ℂˣ) ^ 2 = 1 ∧ (u ^ r) ^ 2 = (-1 : ℂˣ) ^ r
      refine ⟨by simp, ?_⟩
      rw [← pow_mul, mul_comm, pow_mul, hu]
    refine ⟨⟨((-1 : ℂˣ), u ^ r), hm⟩, rfl, ?_⟩
    intro h
    have h2 := congrArg (fun z : OMA.S_arxiv_2409_00805.SpinCenter r => ((z.val.2 : ℂˣ) : ℂ)) h
    change ((u ^ r * (-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) = ((u ^ r : ℂˣ) : ℂ) at h2
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one] at h2
    apply Units.ne_zero (u ^ r)
    linear_combination (-1 / 2 : ℂ) * h2
