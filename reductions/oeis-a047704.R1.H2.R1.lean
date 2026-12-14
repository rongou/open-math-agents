import OMAReductions.R_oeis_a047704_R1
import Mathlib

/-!
Primitive five-cube normalization and two explicit rays for A047704.
Source: https://oeis.org/A047704
-/
namespace OMA.R_oeis_a047704_R1_H2_R1
open OMA.S_oeis_a047704

private theorem explicit (m : ℕ) (h : (∃ t : ℕ, 0 < t ∧ (m = 5*t^3 ∨ m = 19*t^3))) :
    ∃ j h : ℕ, 1 ≤ h ∧ h ≤ 4 ∧ isSumOfKCubes h (8^j*m) := by
  obtain ⟨t,ht,hm⟩ := h
  rcases hm with hm | hm
  · subst m
    refine ⟨8,4,by decide,by decide,?_⟩
    unfold isSumOfKCubes
    refine ⟨![41*t,287*t,308*t,314*t], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> omega
    · simp [Fin.sum_univ_succ] <;> ring
  · subst m
    refine ⟨1,2,by decide,by decide,?_⟩
    unfold isSumOfKCubes
    refine ⟨![5*t,3*t], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> omega
    · simp [Fin.sum_univ_succ] <;> ring

private theorem scale {h n d : ℕ} (hd : 0 < d) (hn : isSumOfKCubes h n) :
    isSumOfKCubes h (d^3*n) := by
  obtain ⟨a,ha,he⟩ := hn
  refine ⟨fun i => d*a i, fun i => Nat.mul_pos hd (ha i), ?_⟩
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_pow]

/-- Primitive exceptional cores at exponent zero, outside the two explicit rays. -/
def H1 : Prop := ∀ m : ℕ, ¬ 8 ∣ m → ¬ (∃ t : ℕ, 0 < t ∧ (m = 5*t^3 ∨ m = 19*t^3)) →
  needsFiveCubes m → (∃ a : Fin 5 → ℕ, (∀ i, 0 < a i) ∧ m = (∑ i, (a i)^3) ∧ ∀ d : ℕ, 1 < d → ¬ ∀ i, d ∣ a i) →
  ∃ j h : ℕ, 1 ≤ h ∧ h ≤ 4 ∧ isSumOfKCubes h (8^j*m)

/-- Primitive exceptional terms at positive 8-adic exponent. -/
def H2 : Prop := ∀ m e : ℕ, ¬ 8 ∣ m → ¬ (∃ t : ℕ, 0 < t ∧ (m = 5*t^3 ∨ m = 19*t^3)) → 0 < e →
  needsFiveCubes (8^e*m) → (∃ a : Fin 5 → ℕ, (∀ i, 0 < a i) ∧ (8^e*m) = (∑ i, (a i)^3) ∧ ∀ d : ℕ, 1 < d → ¬ ∀ i, d ∣ a i) →
  ∃ j h : ℕ, 1 ≤ h ∧ h ≤ 4 ∧ isSumOfKCubes h (8^j*m)

/-- Cancel the common gcd of the five roots, absorbing its odd part into the core. -/
def H3 : Prop := ∀ m e : ℕ, ¬ 8 ∣ m → needsFiveCubes (8^e*m) →
  ∃ d c f : ℕ, 0 < d ∧ m = d^3*c ∧ ¬ 8 ∣ c ∧
    needsFiveCubes (8^f*c) ∧ (∃ a : Fin 5 → ℕ, (∀ i, 0 < a i) ∧ (8^f*c) = (∑ i, (a i)^3) ∧ ∀ d : ℕ, 1 < d → ¬ ∀ i, d ∣ a i)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a047704_R1.H2 := by
  intro base positive normalize m e hm hf
  obtain ⟨d,c,f,hd,eq,hc,hfive,hprim⟩ := normalize m e hm hf
  have core : ∃ j h : ℕ, 1 ≤ h ∧ h ≤ 4 ∧ isSumOfKCubes h (8^j*c) := by
    by_cases ray : (∃ t : ℕ, 0 < t ∧ (c = 5*t^3 ∨ c = 19*t^3))
    · exact explicit c ray
    by_cases zero : f = 0
    · subst f
      exact base c hc ray (by simpa using hfive) (by simpa using hprim)
    · exact positive c f hc ray (by omega) hfive hprim
  obtain ⟨j,h,hlo,hhi,rep⟩ := core
  refine ⟨j,h,hlo,hhi,?_⟩
  have scaled := scale hd rep
  rw [eq]
  convert scaled using 1 <;> ring

end OMA.R_oeis_a047704_R1_H2_R1
