import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-! Four type I polynomial identities in the reciprocal residue pairs modulo 193 and 199.
In each case f e = 5 a² d + 1 and p+f is divisible by 5ad, with the two constants f,e
interchanged for the reciprocal numerator. Each displayed witness is checked directly. -/

namespace SierpinskiReciprocalFactors

def Decomposes (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (y * z + x * z + x * y)

private theorem family1 (t : ℕ) : Decomposes (40530 * t + 35701) := by
  let b := 11339 * t + 9988
  let c := t + 1
  let p := 40530 * t + 35701
  refine ⟨1351 * b * 6 * p, 1351 * c * 6, b * c * 6, ?_, ?_, ?_, ?_⟩
  · dsimp [b, p]; positivity
  · dsimp [c]; positivity
  · dsimp [b, c]; positivity
  · dsimp [b, c, p]; ring

theorem factor1 {p : ℕ} (hmod : p % 210 = 1) (hd : 193 ∣ p + 4) :
    Decomposes p := by
  obtain ⟨k, hk⟩ := hd
  have hr : p + 193 * 1 = 189 + 193 * k := by omega
  have hq : p ≡ 35701 [MOD 193] := by
    change p % 193 = 189
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n : ℕ => n % 193) hr
  have hm : p ≡ 35701 [MOD 210] := hmod
  have hcode : p % 40530 = 35701 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (210 : ℕ).Coprime 193)).mp ⟨hm, hq⟩
  have hp : p = 40530 * (p / 40530) + 35701 := by omega
  rw [hp]
  exact family1 _

private theorem family2 (t : ℕ) : Decomposes (40530 * t + 29191) := by
  let b := 4829 * t + 3478
  let c := t + 1
  let p := 40530 * t + 29191
  refine ⟨1351 * b * 6 * p, 1351 * c * 6, b * c * 6, ?_, ?_, ?_, ?_⟩
  · dsimp [b, p]; positivity
  · dsimp [c]; positivity
  · dsimp [b, c]; positivity
  · dsimp [b, c, p]; ring

theorem factor2 {p : ℕ} (hmod : p % 210 = 1) (hd : 193 ∣ 4 * p + 1) :
    Decomposes p := by
  obtain ⟨k, hk⟩ := hd
  have hr : p + 193 * (48 * k) = 48 + 193 * p := by
    calc
      p + 193 * (48 * k) = p + 48 * (193 * k) := by ring
      _ = p + 48 * (4 * p + 1) := by rw [← hk]
      _ = 48 + 193 * p := by ring
  have hq : p ≡ 29191 [MOD 193] := by
    change p % 193 = 48
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n : ℕ => n % 193) hr
  have hm : p ≡ 29191 [MOD 210] := hmod
  have hcode : p % 40530 = 29191 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (210 : ℕ).Coprime 193)).mp ⟨hm, hq⟩
  have hp : p = 40530 * (p / 40530) + 29191 := by omega
  rw [hp]
  exact family2 _

private theorem family3 (t : ℕ) : Decomposes (13930 * t + 9941) := by
  let b := 9729 * t + 6943
  let c := t + 1
  let p := 13930 * t + 9941
  refine ⟨2786 * b * 1 * p, 2786 * c * 1, b * c * 1, ?_, ?_, ?_, ?_⟩
  · dsimp [b, p]; positivity
  · dsimp [c]; positivity
  · dsimp [b, c]; positivity
  · dsimp [b, c, p]; ring

theorem factor3 {p : ℕ} (hmod : p % 70 = 1) (hd : 199 ∣ p + 9) :
    Decomposes p := by
  obtain ⟨k, hk⟩ := hd
  have hr : p + 199 * 1 = 190 + 199 * k := by omega
  have hq : p ≡ 9941 [MOD 199] := by
    change p % 199 = 190
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n : ℕ => n % 199) hr
  have hm : p ≡ 9941 [MOD 70] := hmod
  have hcode : p % 13930 = 9941 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (70 : ℕ).Coprime 199)).mp ⟨hm, hq⟩
  have hp : p = 13930 * (p / 13930) + 9941 := by omega
  rw [hp]
  exact family3 _

private theorem family4 (t : ℕ) : Decomposes (13930 * t + 4201) := by
  let b := 3989 * t + 1203
  let c := t + 1
  let p := 13930 * t + 4201
  refine ⟨2786 * b * 1 * p, 2786 * c * 1, b * c * 1, ?_, ?_, ?_, ?_⟩
  · dsimp [b, p]; positivity
  · dsimp [c]; positivity
  · dsimp [b, c]; positivity
  · dsimp [b, c, p]; ring

theorem factor4 {p : ℕ} (hmod : p % 70 = 1) (hd : 199 ∣ 9 * p + 1) :
    Decomposes p := by
  obtain ⟨k, hk⟩ := hd
  have hr : p + 199 * (22 * k) = 22 + 199 * p := by
    calc
      p + 199 * (22 * k) = p + 22 * (199 * k) := by ring
      _ = p + 22 * (9 * p + 1) := by rw [← hk]
      _ = 22 + 199 * p := by ring
  have hq : p ≡ 4201 [MOD 199] := by
    change p % 199 = 22
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n : ℕ => n % 199) hr
  have hm : p ≡ 4201 [MOD 70] := hmod
  have hcode : p % 13930 = 4201 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (70 : ℕ).Coprime 199)).mp ⟨hm, hq⟩
  have hp : p = 13930 * (p / 13930) + 4201 := by omega
  rw [hp]
  exact family4 _

end SierpinskiReciprocalFactors

open SierpinskiReciprocalFactors in
theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro p h210 h
  have h70 : p % 70 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 70 ∣ 210), h210]
  rcases h with h | h | h | h
  · exact factor1 h210 h
  · exact factor2 h210 h
  · exact factor3 h70 h
  · exact factor4 h70 h
