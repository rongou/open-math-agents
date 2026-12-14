import OMAStatements.S_mo_277134
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct


theorem x198a_unit (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    IsUnit (p : ℤ_[q]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes (Fact.out) (Fact.out)).2 h.symm

theorem x198a_denom (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) :
    ∃ n : ℕ, ∃ x : ℤ_[p], a * (p : ℚ_[p]) ^ n = (x : ℚ_[p]) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ hp
  refine ⟨n, ⟨a * (p : ℚ_[p]) ^ n, ?_⟩, rfl⟩
  rw [norm_mul, norm_pow, Padic.norm_p]
  have hpos : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := by positivity
  rw [inv_pow]
  rw [mul_inv_le_iff₀ (by positivity)]
  linarith

theorem x198a_inj (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Function.Injective (OMA.S_mo_277134.canonMap p q) := by
  have := TensorProduct.map_injective_of_flat_flat_of_isDomain (R := ℤ)
    (IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]).toLinearMap
    (IsScalarTower.toAlgHom ℤ ℤ_[q] ℚ_[q]).toLinearMap
    (fun x y hxy => PadicInt.ext hxy) (fun x y hxy => PadicInt.ext hxy)
  exact this

theorem x198a_surj (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    Function.Surjective (OMA.S_mo_277134.canonMap p q) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨w₁, rfl⟩ := h₁
    obtain ⟨w₂, rfl⟩ := h₂
    exact ⟨w₁ + w₂, map_add _ _ _⟩
  | tmul a b =>
    obtain ⟨n, x, hx⟩ := x198a_denom p a
    obtain ⟨m, y, hy⟩ := x198a_denom q b
    obtain ⟨u, hu⟩ := (x198a_unit p q h).pow n
    obtain ⟨w, hw⟩ := (x198a_unit q p h.symm).pow m
    refine ⟨(x * (w⁻¹ : ℤ_[p]ˣ)) ⊗ₜ (y * (u⁻¹ : ℤ_[q]ˣ)), ?_⟩
    simp only [OMA.S_mo_277134.canonMap, Algebra.TensorProduct.map_tmul,
      IsScalarTower.toAlgHom_apply, PadicInt.algebraMap_apply, PadicInt.coe_mul]
    have hw' : ((w⁻¹ : ℤ_[p]ˣ) : ℚ_[p]) * (q : ℚ_[p]) ^ m = 1 := by
      have : ((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (q : ℤ_[p]) ^ m = 1 := by
        rw [← hw]; simp
      have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) this
      simpa using this
    have hu' : ((u⁻¹ : ℤ_[q]ˣ) : ℚ_[q]) * (p : ℚ_[q]) ^ n = 1 := by
      have : ((u⁻¹ : ℤ_[q]ˣ) : ℤ_[q]) * (p : ℤ_[q]) ^ n = 1 := by
        rw [← hu]; simp
      have := congrArg (fun t : ℤ_[q] => (t : ℚ_[q])) this
      simpa using this
    rw [← hx, ← hy]
    have e1 : a * (p : ℚ_[p]) ^ n * ((w⁻¹ : ℤ_[p]ˣ) : ℚ_[p]) =
        ((p : ℤ) ^ n) • (a * ((w⁻¹ : ℤ_[p]ˣ) : ℚ_[p])) := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [e1, TensorProduct.smul_tmul]
    have e2 : ((p : ℤ) ^ n) • (b * (q : ℚ_[q]) ^ m * ((u⁻¹ : ℤ_[q]ˣ) : ℚ_[q])) =
        ((q : ℤ) ^ m) • b := by
      rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast
      linear_combination (b * (q : ℚ_[q]) ^ m) * hu'
    rw [e2, ← TensorProduct.smul_tmul]
    congr 1
    rw [zsmul_eq_mul]; push_cast
    linear_combination a * hw'

theorem OMA.solution : type_of% @OMA.S_mo_277134.main := by
  intro p q _ _ h
  exact ⟨x198a_inj p q, x198a_surj p q h⟩
