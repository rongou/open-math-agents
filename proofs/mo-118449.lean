import OMAStatements.S_mo_118449
import Mathlib
open OMA.S_mo_118449

theorem OMA.S_mo_118449.npowG_eq {G : Type} [Group G] (g : G) : ∀ n, npowG g n = g ^ n
  | 0 => by rw [npowG, pow_zero]
  | n + 1 => by rw [npowG, OMA.S_mo_118449.npowG_eq g n, pow_succ]

theorem OMA.S_mo_118449.zpowG_eq {G : Type} [Group G] (g : G) (n : ℤ) : zpowG g n = g ^ n := by
  cases n with
  | ofNat n => simp only [zpowG, OMA.S_mo_118449.npowG_eq, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n => simp only [zpowG, OMA.S_mo_118449.npowG_eq, zpow_negSucc]

theorem OMA.S_mo_118449.tame_eq {U Kstar : Type} [CommGroup U] [CommGroup Kstar]
    (ρ : U → Kstar) (eps : Kstar) (a b : U × Int) :
    tameSymbol ρ eps a b = eps ^ (a.2 * b.2) * ρ a.1 ^ b.2 * ρ b.1 ^ (-a.2) := by
  simp only [tameSymbol, OMA.S_mo_118449.zpowG_eq]

theorem OMA.S_mo_118449.iter_inv {E : Type} (γ : E → E) (S : E → Prop)
    (h : ∀ x, S (γ x) ↔ S x) : ∀ k e, S (iter γ k e) ↔ S e
  | 0, e => Iff.rfl
  | k + 1, e => by rw [iter, h]; exact OMA.S_mo_118449.iter_inv γ S h k e

/-- Writing zpowG as zpow and passing to the additive group, the tame-symbol identities are
ℤ-linear identities (the `module` tactic); the conic splits iff α = (a₂b₁)² by comparing
coefficients; 2q² = p² contradicts irrationality of √2; the DVR identities are ring identities,
and the monodromy statement follows since S would be invariant under γᵏ yet flip under τ. -/
theorem OMA.solution : type_of% @OMA.S_mo_118449.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U Kstar _ _ ρ eps hρ heps
    have key : ∀ x y : Kstar, Additive.ofMul x = Additive.ofMul y → x = y :=
      fun x y h => Additive.ofMul.injective h
    refine ⟨fun a₁ a₂ b => ?_, fun a b₁ b₂ => ?_, fun a b => ?_, fun u w => ?_, fun a => ?_,
      fun a b c => ?_, fun u => ?_, fun u m => ?_⟩
    · simp only [OMA.S_mo_118449.tame_eq, hρ]
      apply key
      simp only [ofMul_mul, ofMul_zpow]
      module
    · simp only [OMA.S_mo_118449.tame_eq, hρ]
      apply key
      simp only [ofMul_mul, ofMul_zpow]
      module
    · refine ⟨ρ a.1 ^ b.2 * ρ b.1 ^ (-a.2), ?_⟩
      simp only [OMA.S_mo_118449.tame_eq]
      apply key
      simp only [ofMul_mul, ofMul_zpow]
      rw [mul_comm b.2 a.2]
      module
    · simp [OMA.S_mo_118449.tame_eq]
    · simp only [OMA.S_mo_118449.tame_eq, OMA.S_mo_118449.zpowG_eq]
      rw [zpow_neg, mul_assoc, mul_inv_cancel, mul_one]
    · refine ⟨eps ^ (c.2 * b.2) * ρ c.1 ^ b.2 * ρ b.1 ^ (-c.2), ?_⟩
      simp only [OMA.S_mo_118449.tame_eq, hρ]
      apply key
      simp only [ofMul_mul, ofMul_zpow]
      module
    · have h1 : ρ 1 = 1 := by
        have := hρ 1 1
        rw [mul_one] at this
        exact left_eq_mul.mp this |>.symm ▸ rfl
      refine ⟨by simp [OMA.S_mo_118449.tame_eq], ?_⟩
      have e : tameSymbol ρ eps (u, 0) (1, 1) = ρ u := by simp [OMA.S_mo_118449.tame_eq]
      rw [e]
      simp only [sameModSq, one_mul]
      exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩
    · refine ⟨ρ u ^ m, ?_⟩
      have h1 : ρ 1 = 1 := by
        have := hρ 1 1
        rw [mul_one] at this
        exact left_eq_mul.mp this |>.symm ▸ rfl
      simp only [OMA.S_mo_118449.tame_eq, h1, one_zpow, mul_one, zero_mul, zpow_zero, one_mul,
        neg_zero]
      rw [← zpow_add, two_mul]
  · intro κ _ h2 α hα
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, -, h⟩
      have e1 := h 1 0
      have e2 := h 0 1
      have e3 := h 1 1
      simp only [mul_zero, add_zero, mul_one, zero_mul, zero_add, sub_zero, one_mul] at e1 e2 e3
      refine ⟨a₂ * b₁, ?_⟩
      have hs : a₁ * b₂ + a₂ * b₁ = 0 := by linear_combination e3 - e1 - e2
      have hb : b₂ = -(a₂ ^ 2 * b₁) := by linear_combination a₂ * hs - b₂ * e1
      have : α = -(b₁ * b₂) := by linear_combination e2
      rw [this, hb]; ring
    · rintro ⟨r, hr⟩
      refine ⟨1, r, 1, -r, ?_, fun x y => by rw [← hr]; ring⟩
      have hr0 : r ≠ 0 := by rintro rfl; apply hα; rw [← hr, mul_zero]
      have : (1 : κ) * -r - 1 * r = -(2 * r) := by ring
      rw [this, neg_ne_zero]
      exact mul_ne_zero h2 hr0
  · intro p q hq h
    apply irrational_sqrt_two
    refine ⟨|(p : ℚ) / q|, ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have e : (((p : ℚ) / q : ℚ) : ℝ) ^ 2 = 2 := by
      push_cast
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hq')]
      have : ((2 * (q * q) : ℤ) : ℝ) = ((p * p : ℤ) : ℝ) := by rw [h]
      push_cast at this
      linear_combination -this
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, e]
  · intro R _ ϖ r
    refine ⟨fun u y z => by ring, fun hinj u y z => ?_, by simp [mat3Det], fun α m x y z => ?_⟩
    · constructor
      · intro h
        have : ϖ * (u * (ϖ * u + 2 * r * y) - z * z) = 0 := by linear_combination h
        exact sub_eq_zero.mp (hinj _ this)
      · intro h
        linear_combination ϖ * h
    · refine ⟨?_, by simp only [mat3Det]; ring⟩
      constructor <;> intro h <;> linear_combination h
  · refine ⟨fun E τ γ hτ _ ⟨e, k, hk⟩ ⟨S, hS, hγ⟩ => ?_, fun ⟨S, hS, hb⟩ => ?_,
      ⟨fun b => b = true, fun b => by cases b <;> simp, fun b => Iff.rfl⟩⟩
    · have h1 := OMA.S_mo_118449.iter_inv γ S hγ k e
      rw [hk] at h1
      have h2 := hS e
      tauto
    · have h1 := hS true
      have h2 := hb true
      tauto
