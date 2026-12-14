import OMAStatements.S_mo_283000
import Mathlib

open NumberField Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_283000.main := by
  intro N _ ℓ _ χ hreal K _ _ _ p hp hpN σ P hP hpP hF
  have hζ := IsCyclotomicExtension.zeta_spec N ℚ K
  -- residue characteristic
  have hunder : P.under ℤ = Ideal.span {(p : ℤ)} := by
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.ne_zero])
    refine (hmax.eq_of_le ?_ ?_).symm
    · intro h
      apply hP.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : ℤ) ∈ P.under ℤ := by rw [h]; trivial
      simpa using this
    · rw [Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simpa using hpP
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [hunder, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv]
    have : NeZero p := ⟨hp.ne_zero⟩
    simp
  have hNP : ((N : ℕ) : 𝓞 K) ∉ P := by
    intro hN
    have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)
    obtain ⟨a, b, hab⟩ := hcop
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : ((a * p + b * N : ℤ) : 𝓞 K) = 1 := by rw [hab]; simp
    rw [← this]
    push_cast
    exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hN)
  have hζ' : hζ.toInteger ^ N = 1 := by
    apply RingOfIntegers.coe_injective
    push_cast
    exact hζ.pow_eq_one
  have key := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hF hζ' hNP
  rw [hcard] at key
  have keyK : σ (IsCyclotomicExtension.zeta N ℚ K) = (IsCyclotomicExtension.zeta N ℚ K) ^ p := by
    have := congrArg (fun x : 𝓞 K => (x : K)) key
    have h2 : ((σ • hζ.toInteger : 𝓞 K) : K) = σ (IsCyclotomicExtension.zeta N ℚ K) := rfl
    simp only [MulSemiringAction.toAlgHom_apply] at this
    rw [h2] at this
    rw [this]
    rfl
  set u := hζ.autToPow ℚ σ with hu
  have hup : ((u : ZMod N)) = (p : ZMod N) := by
    have h1 := hζ.autToPow_spec ℚ σ
    have hfin : IsOfFinOrder (IsCyclotomicExtension.zeta N ℚ K) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨N, NeZero.pos N, hζ.pow_eq_one⟩
    rw [keyK, hfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at h1
    rw [← ZMod.natCast_zmod_val (u : ZMod N)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  have hrho : OMA.S_mo_283000.rho N ℓ χ K σ⁻¹ = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    unfold OMA.S_mo_283000.rho
    rw [map_inv]
  have hmul : χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * χ (u : ZMod N) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hval : χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = χ (u : ZMod N) := by
    rcases hreal (u : ZMod N) with h | h | h <;> rw [h] at hmul ⊢
    · simp at hmul
    · simpa using hmul
    · linear_combination -hmul
  rw [hrho, hval, hup]
