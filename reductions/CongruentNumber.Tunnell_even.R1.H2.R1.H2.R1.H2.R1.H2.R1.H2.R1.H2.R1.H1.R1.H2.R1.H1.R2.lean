import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Source: reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean
namespace OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R2

open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative

private def LocalLaw (accept : ℕ → Prop) : Prop :=
  ∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  ∀ p k : ℕ, p.Prime → accept p → p ^ k ∣ m → p ^ k ∣ v.asIdeal.absNorm ^ n - 1

def H1 : Prop :=
(let R := ∀ n:ℕ+,ZMod (n:ℕ)
  let Z := (Int.castRingHom R).range.topologicalClosure
  let Ω := SeparableClosure ℚ
  let A := AdeleRing (𝓞 ℚ) ℚ
  ∃ d : Gal(Ω/ℚ) →* Multiplicative Z, Continuous d ∧ Function.Surjective d ∧
  ∃ v : Aˣ →* Multiplicative Z, Function.Surjective v ∧
    (∀ x:ℚˣ,v (Units.map (algebraMap ℚ A).toMonoidHom x)=1) ∧
    ∀ H:ClosedSubgroup Gal(Ω/ℚ), H.toSubgroup.FiniteIndex →
      let F := IntermediateField.fixedField H.toSubgroup
      (v.comp (Units.map (Algebra.norm A (S:=A ⊗[ℚ] F)))).range=H.toSubgroup.map d)

def H2 : Prop := LocalLaw (fun p => p = 2)

def H3 : Prop := LocalLaw (fun p => p ≠ 2)

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro globalLaw two odd
  refine ⟨globalLaw, ?_⟩
  intro m hm v n A z h₁ h₂ hc hv hz
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp hpk
  by_cases he : p = 2
  · exact two m hm v n z h₁ h₂ hc hv hz p k hp he hpk
  · exact odd m hm v n z h₁ h₂ hc hv hz p k hp he hpk

end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R2
