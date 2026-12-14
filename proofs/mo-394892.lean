import OMAStatements.S_mo_394892
import Mathlib

open OMA.S_mo_394892

namespace OMA.Mo394892Aux

open Polynomial

variable {K : Type} [Field K]

private noncomputable def asPoly : List K → Polynomial K
  | [] => 0
  | a :: p => C a + X * asPoly p

private theorem asPoly_coeff (p : List K) (n : ℕ) :
    (asPoly p).coeff n = polyCoeff p n := by
  cases p with
  | nil => simp [asPoly, polyCoeff]
  | cons a p =>
    cases n with
    | zero => simp [asPoly, polyCoeff]
    | succ n => simp [asPoly, polyCoeff, coeff_X_mul, asPoly_coeff p n]

private theorem equiv_iff (p q : List K) :
    polyEquiv p q ↔ asPoly p = asPoly q := by
  simp only [polyEquiv, ← asPoly_coeff, Polynomial.ext_iff]

private theorem asPoly_add (p q : List K) :
    asPoly (polyAdd p q) = asPoly p + asPoly q := by
  induction p generalizing q with
  | nil => simp [asPoly, polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [asPoly, polyAdd]
    | cons b q =>
      simp only [polyAdd, asPoly, map_add, ih]
      ring

private theorem asPoly_smul (a : K) (p : List K) :
    asPoly (polySmul a p) = C a * asPoly p := by
  induction p with
  | nil => simp [asPoly, polySmul]
  | cons b p ih =>
    simp only [polySmul, asPoly, map_mul, ih]
    ring

private theorem asPoly_mul (p q : List K) :
    asPoly (polyMul p q) = asPoly p * asPoly q := by
  induction p with
  | nil => simp [asPoly, polyMul]
  | cons a p ih =>
    simp only [polyMul, asPoly_add, asPoly_smul, asPoly, map_zero, zero_add, ih]
    ring

private theorem asPoly_X : asPoly (polyX K) = X := by
  simp [polyX, asPoly]

private theorem asPoly_surj (P : Polynomial K) : ∃ p : List K, asPoly p = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨polyAdd p q, asPoly_add p q⟩
  | monomial n a =>
    induction n with
    | zero => exact ⟨[a], by simp [asPoly]⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨0 :: p, ?_⟩
      simp [asPoly, hp, ← monomial_one_one_eq_X, monomial_mul_monomial, Nat.add_comm]

private theorem cusp_iff (p : List K) : InCuspRing p ↔ (asPoly p).coeff 1 = 0 := by
  rw [asPoly_coeff]
  rfl

private theorem cusp_closed (p q : List K) (hp : InCuspRing p) (hq : InCuspRing q) :
    InCuspRing (polyAdd p q) ∧ InCuspRing (polyMul p q) := by
  rw [cusp_iff] at hp hq
  simp [cusp_iff, asPoly_add, asPoly_mul, coeff_mul, Finset.Nat.antidiagonal_succ, hp, hq]

private theorem square_root_of_cube {U V : Polynomial K} (h : U ^ 3 = V ^ 2) :
    ∃ W : Polynomial K, W ^ 2 = U := by
  by_cases hu : U = 0
  · exact ⟨0, by simp [hu]⟩
  have hd : U ^ 2 ∣ V ^ 2 := ⟨U, by rw [← h, pow_succ]⟩
  obtain ⟨W, hW⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (show 2 ≠ 0 by decide)).mp hd
  refine ⟨W, mul_left_cancel₀ (pow_ne_zero 2 hu) ?_⟩
  rw [← mul_pow, ← hW, ← h, pow_succ]

private theorem no_cusp_iso : ¬ Nonempty (RingIsoToCusp K) := by
  rintro ⟨e⟩
  let a := polyMul (polyX K) (polyX K)
  let b := polyMul a (polyX K)
  have ha : asPoly a = (X : Polynomial K) ^ 2 := by simp [a, asPoly_mul, asPoly_X, pow_two]
  have hb : asPoly b = (X : Polynomial K) ^ 3 := by simp [b, asPoly_mul, asPoly_X, ha, pow_succ]
  have ea := (equiv_iff _ _).mp (e.right_inv a (by simp [cusp_iff, ha, coeff_X_pow]))
  have eb := (equiv_iff _ _).mp (e.right_inv b (by simp [cusp_iff, hb, coeff_X_pow]))
  have em (p q : List K) :
      asPoly (e.toFun (polyMul p q)) = asPoly (e.toFun p) * asPoly (e.toFun q) := by
    rw [← asPoly_mul]
    exact (equiv_iff _ _).mp (e.map_mul p q)
  have ei (p q : List K) (h : asPoly (e.toFun p) = asPoly (e.toFun q)) :
      asPoly p = asPoly q := by
    exact ((equiv_iff _ _).mp (e.left_inv p)).symm.trans
      (((equiv_iff _ _).mp (e.inv_equiv _ _ ((equiv_iff _ _).mpr h))).trans
        ((equiv_iff _ _).mp (e.left_inv q)))
  let u := e.invFun a
  let v := e.invFun b
  have huv : asPoly u ^ 3 = asPoly v ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, ← asPoly_mul]
    apply ei
    simp only [em, u, v, ea, eb, ha, hb]
    ring
  obtain ⟨W, hW⟩ := square_root_of_cube huv
  obtain ⟨w, rfl⟩ := asPoly_surj W
  have hw : asPoly (e.toFun w) ^ 2 = (X : Polynomial K) ^ 2 := by
    rw [pow_two, ← em, ← ha, ← ea]
    apply (equiv_iff _ _).mp
    apply e.map_equiv
    exact (equiv_iff _ _).mpr (by simpa only [asPoly_mul, pow_two] using hW)
  have hc := (cusp_iff _).mp (e.to_mem w)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with hh | hh
  · simp [hh] at hc
  · simp [hh] at hc

end OMA.Mo394892Aux

open OMA.Mo394892Aux

theorem OMA.solution : type_of% @OMA.S_mo_394892.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, v, w⟩
      simp only [OnQuadricCone, fX, gY, pX, pY, Prod.mk.injEq, eq_self, true_and, and_true]
      exact ⟨by ring, by ring, by ring⟩
    · rintro ⟨x, v, w⟩ hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [gY, fX, flopXY, flopYX, Prod.mk.injEq, eq_self, true_and, and_true] <;>
        (repeat' constructor) <;> field_simp <;> ring
    · rintro ⟨x, v, w⟩ ⟨x', v', w'⟩ hn h
      simp only [fX, Prod.mk.injEq] at h
      obtain ⟨hx, hwv, hxv, hw⟩ := h
      subst x'
      subst w'
      have hv := hn.elim (fun h => mul_left_cancel₀ h hxv) (fun h => mul_left_cancel₀ h hwv)
      subst v'
      rfl
    · rintro ⟨x, z, t⟩ ⟨x', z', t'⟩ hn h
      simp only [gY, Prod.mk.injEq] at h
      obtain ⟨hx, hzt, hz, hxt⟩ := h
      subst x'
      subst z'
      have ht := hn.elim (fun h => mul_left_cancel₀ h hxt) (fun h => mul_left_cancel₀ h hzt)
      subst t'
      rfl
    · intro v
      simp [fX]
    · intro t
      simp [gY]
  · intro K _ _
    have inj {a b : K} (hs : a * a = b * b) (hc : a * a * a = b * b * b) : a = b := by
      by_cases ha : a = 0
      · subst a
        have hb : b * b = 0 := by simpa only [zero_mul] using hs.symm
        exact ((mul_eq_zero.mp hb).elim id id).symm
      · apply mul_left_cancel₀ (mul_ne_zero ha ha)
        rwa [hs] at hc ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro τ
      simp [pX, pY, curveW, curveX, curveY]
    · intro τ _
      simp [flopXY, curveX, curveY]
    · intro a b h
      simp only [fX, curveX, zero_mul, Prod.mk.injEq, eq_self, and_true, true_and] at h
      exact inj h.1 h.2
    · intro a b h
      simp only [gY, curveY, mul_zero, Prod.mk.injEq, eq_self, and_true, true_and] at h
      exact inj h.1 h.2
    · exact ⟨rfl, rfl, cusp_closed, fun h => one_ne_zero h, by
        simp [cusp_iff, asPoly_mul, asPoly_X, ← pow_two, Polynomial.coeff_X_pow], no_cusp_iso⟩
  · intro K _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x₁ w₁ x₂ w₂ h
      simpa [fX] using h
    · intro x w _
      simp [flopXY]
    · intro x t _
      simp [flopYX]
    · simp [gY]
    · rintro ⟨P, hP⟩
      have h := hP 1 0
      cases P with
      | nil => exact zero_ne_one h
      | cons p P =>
        cases P with
        | nil => exact zero_ne_one h
        | cons q Q => exact zero_ne_one h
  · intro L _ A AX AY hAX hAY hXA hYA hX hY x
    have liftIntegral (B : SubringOfField L) (hAB : ∀ a, A.mem a → B.mem a)
        (h : IsIntegralOver A x) : IsIntegralOver B x := by
      obtain ⟨p, hp, hm, hc, he⟩ := h
      exact ⟨p, hp, hm, fun i => hAB _ (hc i), he⟩
    exact ⟨fun hx => hY x (liftIntegral AY hAY (hXA x hx)),
      fun hy => hX x (liftIntegral AX hAX (hYA x hy))⟩
