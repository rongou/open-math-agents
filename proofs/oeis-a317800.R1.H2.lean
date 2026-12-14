import OMAReductions.R_oeis_a317800_R1
import Mathlib

/-!
The odd and even parts lift coefficientwise as in reduction `oeis-a317800.R1`.
For the mod-two involution \(F=S+S^2\), the identity \(S=XF'\) and the chain rule
give \(S\circ F=X(1+S)\). Substituting into \(F\circ F=X\) gives
\(S=X(1+S)^2\), so \(H=XS\) satisfies \(H+H^2=X^2\) and \(H\circ F=F'H\).
-/

namespace OMA.A317800H2

open PowerSeries OMA.S_oeis_a317800

private theorem vectorField {F S : PowerSeries (ZMod 2)}
    (f₀ : F.constantCoeff = 0) (hF : F = S + S^2)
    (hinv : subst F F = X) (hS : X * derivative (ZMod 2) F = S) :
    ∃ H : PowerSeries (ZMod 2), H.constantCoeff = 0 ∧ H + H^2 = X^2 ∧
      subst F H = derivative (ZMod 2) F * H := by
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 :=
    charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hf := HasSubst.of_constantCoeff_zero' f₀
  let D := derivative (ZMod 2) F
  have hchain : subst F D * D = 1 := by
    have h := congrArg (derivative (ZMod 2)) hinv
    rwa [derivative_subst hf, derivative_X] at h
  have hfactor : X * (1 + S) * D = F := by
    calc
      X * (1 + S) * D = (X * D) * (1 + S) := by ring
      _ = F := by rw [hS, hF]; ring
  have hcomp : subst F S = X * (1 + S) := by
    calc
      subst F S = F * subst F D := by rw [← hS, subst_mul hf, subst_X hf]
      _ = (X * (1 + S) * D) * subst F D := congrArg (· * subst F D) hfactor.symm
      _ = X * (1 + S) := by rw [mul_assoc, mul_comm D, hchain, mul_one]
  have hadd : X * (1 + S) + (X * (1 + S))^2 = X := by
    calc
      _ = subst F (S + S^2) := by rw [subst_add hf, subst_pow hf, hcomp]
      _ = X := by rw [← hF, hinv]
  have hodd : S = X * (1 + S)^2 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ZMod 2))
    apply CharTwo.add_eq_zero.mp
    linear_combination hadd
  refine ⟨X * S, by simp, ?_, ?_⟩
  · calc
      X * S + (X * S)^2 = X^2 * ((1 + S)^2 + S^2) := by
        nth_rw 1 [hodd]
        ring
      _ = X^2 := by
        rw [CharTwo.add_sq, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero, mul_one]
  · calc
      subst F (X * S) = F * (X * (1 + S)) := by rw [subst_mul hf, subst_X hf, hcomp]
      _ = S * (X * (1 + S)^2) := by rw [hF]; ring
      _ = D * (X * S) := by rw [← hodd, ← hS]; ring

end OMA.A317800H2

open PowerSeries OMA.S_oeis_a317800 in
theorem OMA.solution : OMA.R_oeis_a317800_R1.H2 := by
  intro L h
  obtain ⟨hzero, _, heven, hinv⟩ := h
  let q := Int.castRingHom ℚ
  let z := Int.castRingHom (ZMod 2)
  let U : PowerSeries ℤ := mk fun n => if Even n then 0 else coeff n L
  let V := L - U
  let B := U - V
  let F := map z L
  let S := map z U
  have hu : map q U = oddPart (map q L) := by
    ext n
    by_cases hn : Even n <;> simp [U, oddPart, hn]
  have hv : map q V = evenPart (map q L) := by
    ext n
    by_cases hn : Even n <;> simp [V, U, evenPart, hn]
  have l₀ : L.constantCoeff = 0 := by
    apply (show Function.Injective q from Int.cast_injective)
    simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_map, map_zero] using hzero
  have f₀ : F.constantCoeff = 0 := by
    simp [F, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff, l₀]
  have hl : V = U^2 * (1 + 2 * V) := by
    apply map_injective q Int.cast_injective
    simpa only [map_mul, map_pow, map_add, map_one, map_ofNat, hu, hv] using heven
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 :=
    charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hm : map z V = S^2 := by
    simpa only [map_mul, map_pow, map_add, map_one, map_ofNat, CharTwo.two_eq_zero,
      zero_mul, add_zero, mul_one] using congrArg (map z) hl
  have hF : F = S + S^2 := by
    rw [← hm]
    change F = S + map z (L - U)
    rw [map_sub]
    change F = S + (F - S)
    ring
  have hb : HasSubst B := by
    apply HasSubst.of_constantCoeff_zero'
    have u₀ : U.constantCoeff = 0 := by
      simp [U, ← coeff_zero_eq_constantCoeff_apply]
    simp [B, V, l₀, u₀]
  have hbq : map q B = oddPart (map q L) - evenPart (map q L) := by
    change map q (U - V) = _
    rw [map_sub, hu, hv]
  have hcomp : subst B L = X := by
    apply map_injective q Int.cast_injective
    rw [show map q (subst B L) = subst (map q B) (map q L) from map_subst hb L,
      map_X, hbq]
    exact hinv
  have hbz : map z B = F := by
    change map z (U - (L - U)) = _
    simp only [map_sub, CharTwo.sub_eq_add]
    change S + (F + S) = F
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have hinv₂ : subst F F = X := by
    have h := congrArg (map z) hcomp
    rwa [show map z (subst B L) = subst (map z B) F from map_subst hb L,
      map_X, hbz] at h
  have hS : X * derivative (ZMod 2) F = S := by
    ext n
    cases n with
    | zero => simp [S, U, coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, ← Nat.cast_succ]
      by_cases hn : Even (n + 1)
      · simp [S, U, hn, hn.natCast_zmod_two]
      · have ho := (Nat.not_even_iff_odd.mp hn).natCast_zmod_two
        simp [S, U, F, hn, ho]
  exact A317800H2.vectorField f₀ hF hinv₂ hS
