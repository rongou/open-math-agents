import OMAStatements.S_mo_403119
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

open OMA.S_mo_403119

namespace OMA.P_mo_403119

private lemma bichar_add_right {A : Type} [AddCommGroup A] {b : A → A → Circle}
    (hb : IsSymmBicharacter b) (x y z : A) : b x (y + z) = b x y * b x z := by
  rw [hb.2, hb.1, hb.2 y x, hb.2 z x]

private lemma bichar_zero_left {A : Type} [AddCommGroup A] {b : A → A → Circle}
    (hb : IsSymmBicharacter b) (y : A) : b 0 y = 1 := by
  have h := hb.1 0 0 y
  rw [zero_add] at h
  exact mul_left_cancel (a := b 0 y) (by rw [mul_one, ← h])

private lemma bichar_neg_left {A : Type} [AddCommGroup A] {b : A → A → Circle}
    (hb : IsSymmBicharacter b) (x y : A) : b (-x) y = (b x y)⁻¹ := by
  have h : b (-x) y * b x y = 1 := by
    rw [← hb.1, neg_add_cancel, bichar_zero_left hb]
  exact eq_inv_of_mul_eq_one_left h

private lemma bichar_neg_right {A : Type} [AddCommGroup A] {b : A → A → Circle}
    (hb : IsSymmBicharacter b) (x y : A) : b x (-y) = (b x y)⁻¹ := by
  rw [hb.2, bichar_neg_left hb, hb.2]

end OMA.P_mo_403119

theorem OMA.solution : type_of% @OMA.S_mo_403119.main := by
  intro A _ _ b hb
  have hratio :
      ∀ q₁ q₂ : A → Circle, IsQuadRefinement b q₁ → IsQuadRefinement b q₂ →
        (∀ a₁ a₂ : A, (q₁ (a₁ + a₂) * (q₂ (a₁ + a₂))⁻¹) =
          (q₁ a₁ * (q₂ a₁)⁻¹) * (q₁ a₂ * (q₂ a₂)⁻¹)) ∧
        (∀ a : A, (q₁ a * (q₂ a)⁻¹) ^ 2 = 1) := by
    intro q₁ q₂ hq₁ hq₂
    have hmul : ∀ a₁ a₂ : A, q₁ (a₁ + a₂) * (q₂ (a₁ + a₂))⁻¹ =
        (q₁ a₁ * (q₂ a₁)⁻¹) * (q₁ a₂ * (q₂ a₂)⁻¹) := by
      intro a₁ a₂
      have h1 := hq₁.2.2 a₁ a₂
      have h2 := hq₂.2.2 a₁ a₂
      have heq : q₁ (a₁ + a₂) * (q₁ a₁)⁻¹ * (q₁ a₂)⁻¹ = q₂ (a₁ + a₂) * (q₂ a₁)⁻¹ * (q₂ a₂)⁻¹ :=
        h1.trans h2.symm
      calc
        q₁ (a₁ + a₂) * (q₂ (a₁ + a₂))⁻¹
            = (q₁ (a₁ + a₂) * (q₁ a₁)⁻¹ * (q₁ a₂)⁻¹) * (q₂ (a₁ + a₂))⁻¹ * q₁ a₁ * q₁ a₂ := by
              rw [show (q₁ (a₁ + a₂) * (q₁ a₁)⁻¹ * (q₁ a₂)⁻¹) * (q₂ (a₁ + a₂))⁻¹ * q₁ a₁ * q₁ a₂ =
                q₁ (a₁ + a₂) * (q₂ (a₁ + a₂))⁻¹ * ((q₁ a₁)⁻¹ * q₁ a₁) * ((q₁ a₂)⁻¹ * q₁ a₂) by ac_rfl]
              simp
        _ = (q₂ (a₁ + a₂) * (q₂ a₁)⁻¹ * (q₂ a₂)⁻¹) * (q₂ (a₁ + a₂))⁻¹ * q₁ a₁ * q₁ a₂ := by
              rw [heq]
        _ = (q₁ a₁ * (q₂ a₁)⁻¹) * (q₁ a₂ * (q₂ a₂)⁻¹) := by
              rw [show (q₂ (a₁ + a₂) * (q₂ a₁)⁻¹ * (q₂ a₂)⁻¹) * (q₂ (a₁ + a₂))⁻¹ * q₁ a₁ * q₁ a₂ =
                (q₂ (a₁ + a₂) * (q₂ (a₁ + a₂))⁻¹) * ((q₁ a₁ * (q₂ a₁)⁻¹) * (q₁ a₂ * (q₂ a₂)⁻¹)) by ac_rfl]
              simp
    refine ⟨hmul, fun a => ?_⟩
    have h0 : q₁ 0 * (q₂ 0)⁻¹ = 1 := by rw [hq₁.1, hq₂.1, inv_one, mul_one]
    have hinv : (q₁ a * (q₂ a)⁻¹) * (q₁ (-a) * (q₂ (-a))⁻¹) = 1 := by
      rw [← hmul a (-a), add_neg_cancel, h0]
    rw [hq₁.2.1 a, hq₂.2.1 a, ← pow_two] at hinv
    exact hinv
  refine ⟨hratio, ?_, ?_⟩
  · intro q χ hq hχm hχ2
    have hχ0 : χ 0 = 1 := by
      have h := hχm 0 0
      rw [zero_add] at h
      exact mul_left_cancel (a := χ 0) (by rw [mul_one, ← h])
    have hχneg : ∀ a : A, χ (-a) = χ a := by
      intro a
      have h1 : χ a * χ (-a) = 1 := by rw [← hχm, add_neg_cancel, hχ0]
      have h2 : χ a * χ a = 1 := by simpa [pow_two] using hχ2 a
      exact mul_left_cancel (a := χ a) (h1.trans h2.symm)
    refine ⟨by dsimp only; rw [hq.1, hχ0, mul_one],
      fun a => by dsimp only; rw [hq.2.1 a, hχneg a], fun a₁ a₂ => ?_⟩
    dsimp only
    rw [hχm a₁ a₂, mul_inv, mul_inv]
    calc
      q (a₁ + a₂) * (χ a₁ * χ a₂) * ((q a₁)⁻¹ * (χ a₁)⁻¹) * ((q a₂)⁻¹ * (χ a₂)⁻¹)
          = q (a₁ + a₂) * (q a₁)⁻¹ * (q a₂)⁻¹ * (χ a₁ * (χ a₁)⁻¹) * (χ a₂ * (χ a₂)⁻¹) := by
            ac_rfl
      _ = b a₁ a₂ := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one, hq.2.2]
  · rintro ⟨k, hk⟩
    have hcard : ∀ a : A, (2 * k + 1) • a = 0 := by
      intro a
      rw [← hk]
      exact card_nsmul_eq_zero
    let half : A → A := fun a => -(k • a)
    have hhalf_double : ∀ a : A, half a + half a = a := by
      intro a
      have h1 : (2 * k) • a + a = 0 := by
        simpa [add_nsmul, one_nsmul] using hcard a
      have h2 : half a + half a = -((2 * k) • a) := by
        simp only [half, two_mul, add_nsmul, neg_add]
      rw [h2]
      exact eq_neg_of_add_eq_zero_right h1 |>.symm
    have hhalf_add : ∀ a₁ a₂ : A, half (a₁ + a₂) = half a₁ + half a₂ := by
      intro a₁ a₂
      simp only [half, smul_add, neg_add]
    have hhalf_neg : ∀ a : A, half (-a) = -(half a) := by
      intro a
      simp only [half, smul_neg, neg_neg]
    let q : A → Circle := fun a => b a (half a)
    have hq : IsQuadRefinement b q := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [q, OMA.P_mo_403119.bichar_zero_left hb]
      · intro a
        simp only [q, hhalf_neg, OMA.P_mo_403119.bichar_neg_left hb,
          OMA.P_mo_403119.bichar_neg_right hb, inv_inv]
      · intro a₁ a₂
        simp only [q, hhalf_add, hb.1, OMA.P_mo_403119.bichar_add_right hb]
        have hcross : b a₁ (half a₂) * b a₂ (half a₁) = b a₁ a₂ := by
          have hsym : b a₂ (half a₁) = b a₁ (half a₂) := by
            calc
              b a₂ (half a₁) = b (half a₁) a₂ := hb.2 _ _
              _ = b (half a₁) (half a₂ + half a₂) := by rw [hhalf_double]
              _ = b (half a₁) (half a₂) * b (half a₁) (half a₂) :=
                    OMA.P_mo_403119.bichar_add_right hb _ _ _
              _ = b (half a₁ + half a₁) (half a₂) := (hb.1 _ _ _).symm
              _ = b a₁ (half a₂) := by rw [hhalf_double]
          rw [hsym, ← OMA.P_mo_403119.bichar_add_right hb, hhalf_double]
        calc
          (b a₁ (half a₁) * b a₁ (half a₂)) * (b a₂ (half a₁) * b a₂ (half a₂)) *
              (b a₁ (half a₁))⁻¹ * (b a₂ (half a₂))⁻¹
              = (b a₁ (half a₂) * b a₂ (half a₁)) *
                  (b a₁ (half a₁) * (b a₁ (half a₁))⁻¹) *
                  (b a₂ (half a₂) * (b a₂ (half a₂))⁻¹) := by ac_rfl
          _ = b a₁ a₂ := by rw [hcross, mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
    refine ⟨q, hq, fun q' hq' => ?_⟩
    funext a
    have ⟨hmul, hsq⟩ := hratio q' q hq' hq
    have h1 : q' a * (q a)⁻¹ = 1 := by
      calc
        q' a * (q a)⁻¹ = q' (half a + half a) * (q (half a + half a))⁻¹ := by rw [hhalf_double]
        _ = (q' (half a) * (q (half a))⁻¹) ^ 2 := by rw [hmul, pow_two]
        _ = 1 := hsq (half a)
    exact eq_of_mul_inv_eq_one h1
