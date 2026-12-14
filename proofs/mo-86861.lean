import OMAStatements.S_mo_86861
import Mathlib

namespace OMA.S_mo_86861

theorem val_rename {V V' : Type} (k : V → V') (p : RPoly V) (y : V' → ℚ) :
    val (MvPolynomial.rename k p) y = val p (y ∘ k) := by
  simp [val, MvPolynomial.eval₂_rename]

theorem val_mul {V : Type} (p q : RPoly V) (y : V → ℚ) :
    val (p * q) y = val p y * val q y := by
  simp [val]

theorem val_add {V : Type} (p q : RPoly V) (y : V → ℚ) :
    val (p + q) y = val p y + val q y := by
  simp [val]

theorem val_sub {V : Type} (p q : RPoly V) (y : V → ℚ) :
    val (p - q) y = val p y - val q y := by
  simp [val]

theorem val_sq {V : Type} (p : RPoly V) (y : V → ℚ) :
    val (p ^ 2) y = val p y ^ 2 := by
  simp [val]

theorem val_one {V : Type} (y : V → ℚ) : val (1 : RPoly V) y = 1 := by
  simp [val]

theorem val_X {V : Type} (v : V) (y : V → ℚ) : val (MvPolynomial.X v : RPoly V) y = y v := by
  simp [val]

theorem key (V : Type) (c : Cond V) : ∃ (W : Type) (_ : Fintype W) (p : RPoly (V ⊕ W)),
    ∀ x : V → ℚ, holds c x ↔ ∃ w : W → ℚ, val p (Sum.elim x w) = 0 := by
  induction c with
  | zero p =>
    refine ⟨Empty, inferInstance, MvPolynomial.rename Sum.inl p, fun x => ?_⟩
    simp only [holds, val_rename, Sum.elim_comp_inl]
    exact ⟨fun h => ⟨fun e => e.elim, h⟩, fun ⟨_, h⟩ => h⟩
  | nonzero p =>
    refine ⟨Unit, inferInstance,
      MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr ()) - 1, fun x => ?_⟩
    simp only [holds, val_sub, val_mul, val_one, val_X, val_rename, Sum.elim_comp_inl,
      Sum.elim_inr]
    constructor
    · intro h
      exact ⟨fun _ => (val p x)⁻¹, by rw [mul_inv_cancel₀ h, sub_self]⟩
    · rintro ⟨w, hw⟩ h0
      rw [h0] at hw
      norm_num at hw
  | conj a b iha ihb =>
    obtain ⟨Wa, _, pa, ha⟩ := iha
    obtain ⟨Wb, _, pb, hb⟩ := ihb
    refine ⟨Wa ⊕ Wb, inferInstance, (MvPolynomial.rename (Sum.map id Sum.inl) pa) ^ 2 +
      (MvPolynomial.rename (Sum.map id Sum.inr) pb) ^ 2, fun x => ?_⟩
    have e1 : ∀ w : Wa ⊕ Wb → ℚ,
        (Sum.elim x w) ∘ (Sum.map id Sum.inl) = Sum.elim x (w ∘ Sum.inl) := by
      intro w
      funext i
      cases i <;> rfl
    have e2 : ∀ w : Wa ⊕ Wb → ℚ,
        (Sum.elim x w) ∘ (Sum.map id Sum.inr) = Sum.elim x (w ∘ Sum.inr) := by
      intro w
      funext i
      cases i <;> rfl
    simp only [holds, ha, hb, val_add, val_sq, val_rename, e1, e2]
    constructor
    · rintro ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩⟩
      refine ⟨Sum.elim wa wb, ?_⟩
      simp [hwa, hwb]
    · rintro ⟨w, hw⟩
      have h1 := sq_nonneg (val pa (Sum.elim x (w ∘ Sum.inl)))
      have h2 := sq_nonneg (val pb (Sum.elim x (w ∘ Sum.inr)))
      obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp hw
      exact ⟨⟨_, (pow_eq_zero_iff two_ne_zero).mp h3⟩, ⟨_, (pow_eq_zero_iff two_ne_zero).mp h4⟩⟩
  | disj a b iha ihb =>
    obtain ⟨Wa, _, pa, ha⟩ := iha
    obtain ⟨Wb, _, pb, hb⟩ := ihb
    refine ⟨Wa ⊕ Wb, inferInstance, (MvPolynomial.rename (Sum.map id Sum.inl) pa) *
      (MvPolynomial.rename (Sum.map id Sum.inr) pb), fun x => ?_⟩
    have e1 : ∀ w : Wa ⊕ Wb → ℚ,
        (Sum.elim x w) ∘ (Sum.map id Sum.inl) = Sum.elim x (w ∘ Sum.inl) := by
      intro w
      funext i
      cases i <;> rfl
    have e2 : ∀ w : Wa ⊕ Wb → ℚ,
        (Sum.elim x w) ∘ (Sum.map id Sum.inr) = Sum.elim x (w ∘ Sum.inr) := by
      intro w
      funext i
      cases i <;> rfl
    simp only [holds, ha, hb, val_mul, val_rename, e1, e2, mul_eq_zero]
    constructor
    · rintro (⟨wa, hwa⟩ | ⟨wb, hwb⟩)
      · exact ⟨Sum.elim wa (fun _ => 0), Or.inl (by simpa using hwa)⟩
      · exact ⟨Sum.elim (fun _ => 0) wb, Or.inr (by simpa using hwb)⟩
    · rintro ⟨w, hw | hw⟩
      · exact Or.inl ⟨_, hw⟩
      · exact Or.inr ⟨_, hw⟩

end OMA.S_mo_86861

open OMA.S_mo_86861 in
theorem OMA.solution : type_of% @OMA.S_mo_86861.main := by
  refine ⟨?_, ?_⟩
  · intro n c h
    obtain ⟨W, hW, p, hp⟩ := key _ c
    refine ⟨W, hW, p, fun t => ?_⟩
    rw [h t, not_not]
    simp only [hp]
  · intro n m c h
    obtain ⟨W, hW, p, hp⟩ := key _ c
    refine ⟨W, hW, p, fun t => ?_⟩
    rw [h t]
    simp only [hp]
