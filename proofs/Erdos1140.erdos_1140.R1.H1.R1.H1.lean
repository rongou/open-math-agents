import OMAReductions.R_Erdos1140_erdos_1140_R1_H1_R1
import Mathlib

-- Port of proofs/Erdos1140.erdos_1140.variants.at_most_one_exception.R1.H1.R1.H1.lean by @marcusbuffett (PR #4683) onto the identical hypothesis statement of this step.
/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
The quadratic field, integrality, discriminant and real-place lemmas below are adapted
from WangFrankie/QuadraticNumberFields, revision a458ae67e9a10e91355afaebfdd55ecbceebc4bc,
under the Apache 2.0 license. The application to the prime ideals of the order is original.
-/
noncomputable section
section
lemma Squarefree.not_mul_self_dvd_of_not_isUnit {R : Type*} [Monoid R]
    {r p : R} (hr : Squarefree r) (hp : ¬ IsUnit p) : ¬ p * p ∣ r := by
  intro h
  have hp2 : p ^ 2 ∣ r := by simpa [pow_two] using h
  have hsq : Squarefree (p ^ 2) := Squarefree.squarefree_of_dvd hp2 hr
  have hbad : (2 : ℕ) = 0 ∨ (2 : ℕ) = 1 :=
    Squarefree.eq_zero_or_one_of_pow_of_not_isUnit hsq hp
  omega
lemma q1 (d : ℤ) (hd : Squarefree d) : ¬ (4 : ℤ) ∣ d := by
  intro h
  exact Squarefree.not_mul_self_dvd_of_not_isUnit hd (p := (2 : ℤ))
    (fun hunit => absurd (Int.isUnit_iff.mp hunit) (by omega)) (by simpa using h)
lemma squarefree_int_emod_four (d : ℤ) (hd : Squarefree d) :
    d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by
  have hnd : ¬ (4 : ℤ) ∣ d := q1 d hd
  omega
lemma q2 {d : ℤ} (hd : Squarefree d) (hsq : IsSquare d) :
    d = 1 ∨ d = -1 := by
  obtain ⟨z, rfl⟩ := hsq
  have hsqz2 : Squarefree (z ^ 2) := by simpa [pow_two] using hd
  have huz : IsUnit z := by
    by_contra hne
    have h01 : (2 : ℕ) = 0 ∨ (2 : ℕ) = 1 :=
      Squarefree.eq_zero_or_one_of_pow_of_not_isUnit (x := z) (n := 2) hsqz2 hne
    norm_num at h01
  rcases Int.isUnit_iff.mp huz with rfl | rfl <;> simp
end

section
namespace QuadraticAlgebra

section CommSemiring

variable {R : Type*} [CommSemiring R] {a b : R}
theorem q3 (x : QuadraticAlgebra R a b) :
    Algebra.leftMulMatrix (basis a b) x = !![x.re, a * x.im; x.im, x.re + b * x.im] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    simp [QuadraticAlgebra.basis]

end CommSemiring
section Int

open Matrix
theorem q4 (a b : ℤ) (x : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (QuadraticAlgebra ℤ a b) x = 2 * x.re + b * x.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b)]
  rw [q3]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring
theorem q5 (a b : ℤ) :
    Algebra.traceMatrix ℤ (QuadraticAlgebra.basis a b) =
      !![2, b; b, 2 * a + b ^ 2] := by
  ext i j
  simp only [Algebra.traceMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [q4, QuadraticAlgebra.basis, pow_two]
theorem q6 (a b : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis a b) = 4 * a + b ^ 2 := by
  rw [Algebra.discr_def, q5]
  simp [Matrix.det_fin_two]
  ring

end Int

end QuadraticAlgebra
end

section
lemma q7 (m : ℕ)
    (hsm : Squarefree (m : ℤ)) (hsq : IsSquare (m : ℤ)) : m = 1 := by
  have hmz : (m : ℤ) = 1 ∨ (m : ℤ) = -1 :=
    q2 hsm hsq
  cases hmz with
  | inl h => exact_mod_cast h
  | inr h => omega
lemma q8 (d₁ d₂ : ℤ) (hd₂ : d₂ ≠ 0)
    (hsq_d₂ : Squarefree d₂) (hr : IsSquare ((d₁ : ℚ) / (d₂ : ℚ))) : d₂ ∣ d₁ := by
  have hsq_den_nat : IsSquare (((d₁ : ℚ) / (d₂ : ℚ)).den) := (Rat.isSquare_iff.mp hr).2
  have hsq_den_int : IsSquare ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) := by
    rcases hsq_den_nat with ⟨n, hn⟩
    refine ⟨(n : ℤ), by exact_mod_cast hn⟩
  have hden_dvd : ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) ∣ d₂ := by
    simpa [← Rat.divInt_eq_div] using (Rat.den_dvd d₁ d₂)
  have hsqf_den_int : Squarefree ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) :=
    Squarefree.squarefree_of_dvd hden_dvd hsq_d₂
  have hden1_nat : ((d₁ : ℚ) / (d₂ : ℚ)).den = 1 :=
    q7 _ hsqf_den_int hsq_den_int
  exact (Rat.den_div_intCast_eq_one_iff d₁ d₂ hd₂).1 hden1_nat
end

section
lemma Int.sq_emod_four_of_even (n : ℤ) (h : 2 ∣ n) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ := h
  ring_nf
  omega
lemma Int.sq_emod_four_of_odd (n : ℤ) (h : ¬ 2 ∣ n) : n ^ 2 % 4 = 1 := by
  set k := n / 2
  have hk : n = 2 * k + 1 := by omega
  rw [hk]
  ring_nf
  omega

private lemma q9 (a' b' d : ℤ) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔ (a' ^ 2 - d * b' ^ 2) % 4 = 0 := by
  omega

private lemma q10 (n : ℤ) (h : 2 ∣ n) :
    n ^ 2 = 4 * (n ^ 2 / 4) := by
  have hn2 : n ^ 2 % 4 = 0 := Int.sq_emod_four_of_even n h
  omega

private lemma q11 (n : ℤ) (h : ¬ 2 ∣ n) :
    n ^ 2 = 4 * (n ^ 2 / 4) + 1 := by
  have hn2 : n ^ 2 % 4 = 1 := Int.sq_emod_four_of_odd n h
  omega

private lemma q12 (n : ℤ) (h : ¬ 2 ∣ n) :
    n = 2 * (n / 2) + 1 := by
  omega

private lemma q13
    (d a' b' : ℤ) (hd : Squarefree d)
    (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : 2 ∣ a') (hb : ¬ 2 ∣ b') : False := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) := q10 a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) + 1 := q11 b' hb
  rw [hb_eq] at hmod'
  ring_nf at hmod'
  have hdvd : (4 : ℤ) ∣ d := by omega
  exact q1 d hd hdvd

private lemma q14
    (d a' b' : ℤ) (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : ¬ 2 ∣ a') (hb : 2 ∣ b') : False := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) + 1 := q11 a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) := q10 b' hb
  rw [ha_eq, hb_eq] at hmod'
  ring_nf at hmod'
  omega

private lemma q15
    (d a' b' : ℤ) (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : ¬ 2 ∣ a') (hb : ¬ 2 ∣ b') : d % 4 = 1 := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) + 1 := q11 a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) + 1 := q11 b' hb
  rw [ha_eq, hb_eq] at hmod'
  ring_nf at hmod'
  omega
theorem q16
    (d a' b' : ℤ) (hd : Squarefree d) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔
      (2 ∣ a' ∧ 2 ∣ b') ∨ (¬ 2 ∣ a' ∧ ¬ 2 ∣ b' ∧ d % 4 = 1) := by
  constructor
  · intro hdvd
    have hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0 := (q9 a' b' d).1 hdvd
    by_cases ha : 2 ∣ a' <;> by_cases hb : 2 ∣ b'
    · exact Or.inl ⟨ha, hb⟩
    · exact (q13 d a' b' hd hmod ha hb).elim
    · exact (q14 d a' b' hmod ha hb).elim
    · exact Or.inr ⟨ha, hb, q15 d a' b' hmod ha hb⟩
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hd1⟩
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      exact ⟨p ^ 2 - d * q ^ 2, by ring⟩
    · have ha_eq : a' = 2 * (a' / 2) + 1 := q12 a' ha
      have hb_eq : b' = 2 * (b' / 2) + 1 := q12 b' hb
      rw [ha_eq, hb_eq]
      ring_nf
      have hd_eq : d = 4 * (d / 4) + 1 := by omega
      rw [hd_eq]
      ring_nf
      omega
theorem q17
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1)
    (h : 4 ∣ (a' ^ 2 - d * b' ^ 2)) :
    2 ∣ a' ∧ 2 ∣ b' := by
  rcases (q16 d a' b' hd).mp h with
      hab | ⟨_, _, hd1⟩
  · exact hab
  · exact absurd hd1 hd4
theorem q18
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔ (2 ∣ a' ∧ 2 ∣ b') := by
  constructor
  · exact q17 d a' b' hd hd4
  · exact fun h => (q16 d a' b' hd).2 (Or.inl h)
end

section
abbrev Qsqrtd (d : ℚ) : Type := QuadraticAlgebra ℚ d 0
namespace Qsqrtd

open QuadraticAlgebra

variable {d : ℚ}

@[simp] theorem q19 (x : Qsqrtd d) :
    Algebra.trace ℚ (Qsqrtd d) x = x.re + (star x).re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis d 0),
    QuadraticAlgebra.q3, Matrix.trace_fin_two_of]
  simp

theorem q20 (x : Qsqrtd d) :
    Algebra.trace ℚ (Qsqrtd d) x = 2 * x.re := by
  rw [q19]
  simp
  ring

abbrev q21 {d : ℚ} (x : Qsqrtd d) : ℚ := QuadraticAlgebra.norm x

instance instFact_of_not_isSquare (d : ℚ) [Fact (¬ IsSquare d)] :
    Fact (∀ r : ℚ, r ^ 2 ≠ d + 0 * r) :=
  ⟨by intro r hr; exact (Fact.out : ¬ IsSquare d) ⟨r, by nlinarith [hr]⟩⟩

theorem q22 (d : ℚ)
    [Fact (¬ IsSquare d)] :
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra) =
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ QuadraticAlgebra.instAlgebra) := by
  symm
  refine @Algebra.finrank_eq_of_equiv_equiv ℚ (Qsqrtd d) _ _
    QuadraticAlgebra.instAlgebra ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra
    (RingEquiv.refl ℚ) (RingEquiv.refl (Qsqrtd d)) ?_
  exact RingHom.ext_rat _ _

section RatAlgebra

local instance ratAlg1140 (d:ℚ) [Fact (¬IsSquare d)] : Algebra ℚ (Qsqrtd d) := DivisionRing.toRatAlgebra

theorem q23 (d : ℚ) [Fact (¬ IsSquare d)] :
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra) = 2 := by
  rw [q22]
  exact QuadraticAlgebra.finrank_eq_two d 0

instance instRatAlgebraIsQuadraticExtension (d : ℚ) [Fact (¬ IsSquare d)] :
    Algebra.IsQuadraticExtension ℚ (Qsqrtd d) where
  finrank_eq_two' := q23 d

end RatAlgebra
end Qsqrtd

lemma q24 {d : ℤ}
    (hd : Squarefree d) (h1 : d ≠ 1) : ¬ IsSquare d := by
  intro hsq
  rcases q2 hd hsq with rfl | rfl <;> simp_all

lemma q25 {d : ℤ}
    (hd : Squarefree d) (h1 : d ≠ 1) : ¬ IsSquare ((d : ℤ) : ℚ) := by
  intro hsqQ
  exact q24 hd h1 (Rat.isSquare_intCast_iff.mp hsqQ)

instance instFact_not_isSquare_ratCast_of_squarefree_ne_one
    (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    Fact (¬ IsSquare ((d : ℤ) : ℚ)) :=
  ⟨q25
    (d := d) (Fact.out : Squarefree d) (Fact.out : d ≠ 1)⟩
end

section

class QuadraticField (K : Type*) [Field K] [Algebra ℚ K] : Prop where

  isQuadratic : Algebra.IsQuadraticExtension ℚ K

instance (K : Type*) [Field K] [Algebra ℚ K] [QuadraticField K] :
    Algebra.IsQuadraticExtension ℚ K :=
  QuadraticField.isQuadratic

namespace QuadraticField

theorem q26 (K : Type*) [Field K] [Algebra ℚ K] [QuadraticField K] :
    Module.finrank ℚ K = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ K

end QuadraticField

instance QuadraticField.instNumberField (K : Type*) [Field K] [Algebra ℚ K]
    [QuadraticField K] : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := by
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    convert FiniteDimensional.of_finrank_pos (K := ℚ) (V := K) (by
      rw [QuadraticField.q26 K]; omega) using 1
    congr 1
    exact Subsingleton.elim _ _

namespace Qsqrtd

instance instQuadraticField (d : ℚ) [Fact (¬ IsSquare d)] :
    QuadraticField (Qsqrtd d) where
  isQuadratic := inferInstance

section RatAlgebra

local instance ratAlgB1140 (d:ℚ) [Fact (¬IsSquare d)] : Algebra ℚ (Qsqrtd d) := DivisionRing.toRatAlgebra

instance instRatAlgebraQuadraticField (d : ℚ) [Fact (¬ IsSquare d)] :
    QuadraticField (Qsqrtd d) where
  isQuadratic := @Qsqrtd.instRatAlgebraIsQuadraticExtension d _

end RatAlgebra

end Qsqrtd
end

section
namespace QuadraticNumberFields

abbrev Zsqrtd (d : ℤ) : Type := QuadraticAlgebra ℤ d 0

namespace Zsqrtd

variable {d : ℤ}
theorem ext {x y : Zsqrtd d} (hre : x.re = y.re) (him : x.im = y.im) : x = y :=
  QuadraticAlgebra.ext hre him

def q27 (z : Zsqrtd d) : Qsqrtd (d : ℚ) := ⟨(z.re : ℚ), (z.im : ℚ)⟩

def q28 (d : ℤ) : Zsqrtd d →+* Qsqrtd (d : ℚ) where
  toFun := fun z => ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by
    change ({ re := ((1 : ℤ) : ℚ), im := ((0 : ℤ) : ℚ) } : Qsqrtd (d : ℚ)) = 1
    rfl
  map_mul' := by
    intro x y
    ext <;> simp [mul_assoc, mul_comm, mul_left_comm]
  map_zero' := by
    change ({ re := ((0 : ℤ) : ℚ), im := ((0 : ℤ) : ℚ) } : Qsqrtd (d : ℚ)) = 0
    rfl
  map_add' := by
    intro x y
    ext <;> simp

@[simp] theorem toQsqrtdHom_apply (d : ℤ) (z : Zsqrtd d) :
    q28 d z = q27 z := rfl

theorem q29 (d : ℤ) : Function.Injective (q28 d) := by
  intro x y hxy
  ext
  · simpa [q28] using congrArg QuadraticAlgebra.re hxy
  · simpa [q28] using congrArg QuadraticAlgebra.im hxy

def q30 (a' b' : ℤ) : Qsqrtd (d : ℚ) :=
  ⟨(a' : ℚ) / 2, (b' : ℚ) / 2⟩

theorem q31 (d a' b' : ℤ) :
    (∃ z : Zsqrtd d, q28 d z = q30 (d := d) a' b') ↔ (2 ∣ a' ∧ 2 ∣ b') := by
  constructor
  · rintro ⟨z, hz⟩
    have hm : (a' : ℚ) / 2 = z.re := by
      simpa [q28, q30] using congrArg QuadraticAlgebra.re hz.symm
    have hn : (b' : ℚ) / 2 = z.im := by
      simpa [q28, q30] using congrArg QuadraticAlgebra.im hz.symm
    refine ⟨?_, ?_⟩
    · refine ⟨z.re, ?_⟩
      have hq : (a' : ℚ) = 2 * z.re := by nlinarith [hm]
      exact_mod_cast hq
    · refine ⟨z.im, ?_⟩
      have hq : (b' : ℚ) = 2 * z.im := by nlinarith [hn]
      exact_mod_cast hq
  · rintro ⟨ha, hb⟩
    rcases ha with ⟨m, hm⟩
    rcases hb with ⟨n, hn⟩
    refine ⟨⟨m, n⟩, ?_⟩
    ext <;> simp [q28, q30, hm, hn]
end Zsqrtd
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers

abbrev q32 (d : ℤ) (a' b' : ℤ) : Qsqrtd (d : ℚ) :=
  Zsqrtd.q30 (d := d) a' b'

abbrev omegaHalf (d : ℤ) : Qsqrtd (d : ℚ) := q32 d 1 1

@[simp] theorem halfInt_re (d a' b' : ℤ) :
    (q32 d a' b').re = (a' : ℚ) / 2 := rfl

@[simp] theorem halfInt_im (d a' b' : ℤ) :
    (q32 d a' b').im = (b' : ℚ) / 2 := rfl

theorem q33 (d a' b' : ℤ) :
    Qsqrtd.q21 (q32 d a' b') = (a' ^ 2 - (d : ℚ) * b' ^ 2) / 4 := by
  simp [q32, Qsqrtd.q21, QuadraticAlgebra.norm]
  ring

end RingOfIntegers
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers
namespace TraceNorm

namespace Qsqrtd

theorem q34 {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    x + star x =
      algebraMap ℚ (Qsqrtd (d : ℚ)) (Algebra.trace ℚ (Qsqrtd (d : ℚ)) x) := by
  ext
  · simp [Qsqrtd.q19, star]
  · simp [star]

theorem q35 {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    algebraMap ℚ (Qsqrtd (d : ℚ)) (Qsqrtd.q21 x) = x * star x := by
  simpa [Qsqrtd.q21, mul_comm] using
    (QuadraticAlgebra.algebraMap_norm_eq_mul_star (a := (d : ℚ)) (b := (0 : ℚ)) x)

end Qsqrtd

private lemma q36 {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (star x) :=
  map_isIntegral_int (starRingEnd (Qsqrtd (d : ℚ))) hx

theorem q37 {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    Qsqrtd.q21 x = x.re ^ 2 - (d : ℚ) * x.im ^ 2 := by
  simp [Qsqrtd.q21, QuadraticAlgebra.norm]
  ring

private lemma q38 {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (algebraMap ℚ (Qsqrtd (d : ℚ)) (Algebra.trace ℚ (Qsqrtd d) x)) := by
  simpa [Qsqrtd.q34 x] using hx.add (q36 hx)

private lemma q39 {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (Algebra.trace ℚ (Qsqrtd d) x) :=
  (isIntegral_algHom_iff (algebraMap ℚ (Qsqrtd (d : ℚ))).toIntAlgHom
    (algebraMap ℚ (Qsqrtd (d : ℚ))).injective).1 (q38 hx)

lemma q40 {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ a' : ℤ, (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x := by
  obtain ⟨a', ha'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (q39 hx)
  exact ⟨a', by simpa using ha'⟩

private lemma q41 {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (algebraMap ℚ (Qsqrtd (d : ℚ)) (Qsqrtd.q21 x)) := by
  simpa [Qsqrtd.q35 x] using hx.mul (q36 hx)

private lemma q42 {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (Qsqrtd.q21 x) :=
  (isIntegral_algHom_iff (algebraMap ℚ (Qsqrtd (d : ℚ))).toIntAlgHom
    (algebraMap ℚ (Qsqrtd (d : ℚ))).injective).1 (q41 hx)

lemma q43 {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ n' : ℤ, (n' : ℚ) = Qsqrtd.q21 x := by
  obtain ⟨n', hn'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (q42 hx)
  exact ⟨n', by simpa using hn'⟩

lemma q44 {d : ℤ} {x : Qsqrtd (d : ℚ)} {a' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x) :
    x.re = (a' : ℚ) / 2 := by
  nlinarith [show 2 * x.re = (a' : ℚ) by
    calc
      2 * x.re = Algebra.trace ℚ (Qsqrtd d) x := (Qsqrtd.q20 x).symm
      _ = (a' : ℚ) := ha'trace.symm]

lemma q45 {q : ℚ} {k : ℤ} (hq2 : q ^ 2 = (k : ℚ)) :
    IsIntegral ℤ q := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C k,
    Polynomial.monic_X_pow_sub_C (R := ℤ) (n := 2) k (by decide), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp [hq2]

private lemma q46
    (d : ℤ) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.q21 x) :
    (d : ℚ) * (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) := by
  have hre : x.re = (a' : ℚ) / 2 := q44 ha'trace
  have hnorm' :
      (n' : ℚ) = ((a' : ℚ) / 2) ^ 2 - (d : ℚ) * x.im ^ 2 := by
    calc
      (n' : ℚ) = Qsqrtd.q21 x := hn'norm
      _ = x.re ^ 2 - (d : ℚ) * x.im ^ 2 := q37 x
      _ = ((a' : ℚ) / 2) ^ 2 - (d : ℚ) * x.im ^ 2 := by simp [hre]
  have haux : (a' : ℚ) ^ 2 - 4 * (n' : ℚ) = 4 * (d : ℚ) * x.im ^ 2 := by
    nlinarith [hnorm']
  have hmcast : ((a' ^ 2 - 4 * n' : ℤ) : ℚ) = (a' : ℚ) ^ 2 - 4 * (n' : ℚ) := by
    norm_cast
  calc
    (d : ℚ) * (2 * x.im) ^ 2 = 4 * (d : ℚ) * x.im ^ 2 := by ring
    _ = (a' : ℚ) ^ 2 - 4 * (n' : ℚ) := by linarith [haux]
    _ = (a' ^ 2 - 4 * n' : ℤ) := hmcast.symm

private lemma q47
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.q21 x) :
    (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) := by
  calc
    (2 * x.im) ^ 2 = ((d : ℚ) * (2 * x.im) ^ 2) / (d : ℚ) := by field_simp [hd0Q]
    _ = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) := by
      simp [q46 d ha'trace hn'norm]

private lemma q48
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.q21 x) :
    IsSquare ((a' ^ 2 - 4 * n' : ℤ) / (d : ℚ)) :=
  ⟨2 * x.im, by simpa [pow_two] using (q47 d hd0Q ha'trace hn'norm).symm⟩

private lemma q49
    (d : ℤ) (hd0 : d ≠ 0) (hd_sf : Squarefree d) (hd0Q : (d : ℚ) ≠ 0)
    {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.q21 x) :
    d ∣ (a' ^ 2 - 4 * n') :=
  q8 (a' ^ 2 - 4 * n') d hd0 hd_sf
    (q48 d hd0Q ha'trace hn'norm)

private lemma q50
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' k : ℤ}
    (hk : a' ^ 2 - 4 * n' = d * k)
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.q21 x) :
    (2 * x.im) ^ 2 = (k : ℚ) := by
  have hmk : ((a' ^ 2 - 4 * n' : ℤ) : ℚ) = (d : ℚ) * k := by
    exact_mod_cast hk
  calc
    (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) :=
      q47 d hd0Q ha'trace hn'norm
    _ = ((d : ℚ) * k) / (d : ℚ) := by simp [hmk]
    _ = (k : ℚ) := by field_simp [hd0Q]

private lemma q51 {q : ℚ} (hq : IsIntegral ℤ q) :
    ∃ b' : ℤ, (b' : ℚ) = q := by
  obtain ⟨b', hb'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 hq
  exact ⟨b', by simpa using hb'⟩

private lemma q52 {d : ℤ} {x : Qsqrtd (d : ℚ)} {b' : ℤ}
    (hb' : (b' : ℚ) = 2 * x.im) :
    x.im = (b' : ℚ) / 2 := by
  nlinarith [hb']

lemma q53
    (d : ℤ) (hd_sf : Squarefree d) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.q21 x) :
    ∃ b' : ℤ, x.im = (b' : ℚ) / 2 := by
  have hd0 : d ≠ 0 := hd_sf.ne_zero
  have hd0Q : (d : ℚ) ≠ 0 := by
    exact_mod_cast hd0
  rcases q49 d hd0 hd_sf hd0Q ha'trace hn'norm with ⟨k, hk⟩
  rcases q51
      (q45 (q50 d hd0Q hk ha'trace hn'norm)) with
    ⟨b', hb'⟩
  exact ⟨b', q52 hb'⟩

lemma q54
    (a' b' d n' : ℤ)
    (hnorm :
      (n' : ℚ) = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ))) :
    (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) :=
  (Rat.den_div_intCast_eq_one_iff (a' ^ 2 - d * b' ^ 2) 4 (by norm_num)).1 <| by
    rw [← hnorm]
    simp

end TraceNorm
end RingOfIntegers
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers

open scoped NumberField

section RingOfIntegersEquiv

noncomputable def q55
    (K : Type*) [Field K] (R : Type*) [CommRing R] [Algebra R K] [IsIntegralClosure R ℤ K] :
    𝓞 K ≃+* R :=
  NumberField.RingOfIntegers.equiv (K := K) (R := R)

@[simp]
lemma q56
    {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra R K] [IsIntegralClosure R ℤ K]
    (α : 𝓞 K) :
    algebraMap R K (q55 K R α) = (algebraMap (𝓞 K) K) α := by
  change algebraMap R K ((IsIntegralClosure.equiv ℤ R K (𝓞 K)).symm α) =
    algebraMap (𝓞 K) K α
  have key := IsIntegralClosure.algebraMap_equiv ℤ R K (𝓞 K)
    ((IsIntegralClosure.equiv ℤ R K (𝓞 K)).symm α)
  rw [(IsIntegralClosure.equiv ℤ R K (𝓞 K)).apply_symm_apply α] at key
  exact key.symm

noncomputable def q57
    (K : Type*) [Field K]
    (R : Type*) [CommRing R]
    (φ : R →+* K)
    (h_inj : Function.Injective φ)
    (h_exists : ∀ x : K, IsIntegral ℤ x → ∃ z : R, φ z = x)
    (h_integral : ∀ z : R, IsIntegral ℤ (φ z)) :
    𝓞 K ≃+* R :=
  letI : Algebra R K := φ.toAlgebra
  letI : IsIntegralClosure R ℤ K :=
    { algebraMap_injective := by
        exact h_inj
      isIntegral_iff := by
        intro x
        refine ⟨fun hx => ?_, ?_⟩
        · rcases h_exists x hx with ⟨z, hz⟩
          exact ⟨z, hz⟩
        · rintro ⟨z, rfl⟩
          exact h_integral z }
  q55 K R

lemma ringOfIntegers_equiv_of_embedding_apply
    {K : Type*} [Field K]
    {R : Type*} [CommRing R]
    (φ : R →+* K)
    (h_inj : Function.Injective φ)
    (h_exists : ∀ x : K, IsIntegral ℤ x → ∃ z : R, φ z = x)
    (h_integral : ∀ z : R, IsIntegral ℤ (φ z))
    (α : 𝓞 K) :
    φ (q57 K R φ h_inj h_exists h_integral α) = (α : K) := by
  letI : Algebra R K := φ.toAlgebra
  letI : IsIntegralClosure R ℤ K :=
    { algebraMap_injective := h_inj
      isIntegral_iff := by
        intro x
        refine ⟨fun hx => ?_, ?_⟩
        · rcases h_exists x hx with ⟨z, hz⟩
          exact ⟨z, hz⟩
        · rintro ⟨z, rfl⟩
          exact h_integral z }
  change algebraMap R K _ = algebraMap (𝓞 K) K α
  exact q56 (R := R) α

end RingOfIntegersEquiv

theorem q58
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔
      ∃ z : Zsqrtd d, Zsqrtd.q28 d z = Zsqrtd.q30 (d := d) a' b' := by
  rw [q18 d a' b' hd hd4,
    (Zsqrtd.q31 d a' b').symm]

theorem q59
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1)
    (hdiv : 4 ∣ (a' ^ 2 - d * b' ^ 2)) :
    ∃ z : Zsqrtd d, Zsqrtd.q28 d z = Zsqrtd.q30 (d := d) a' b' :=
  (q58 d a' b' hd hd4).1 hdiv
private lemma q60
    (R S : Type*) [CommRing R] [CommRing S]
    [Algebra.IsIntegral ℤ R] (φ : R →+* S) (z : R) :
    IsIntegral ℤ (φ z) :=
  map_isIntegral_int φ (Algebra.IsIntegral.isIntegral (R := ℤ) z)

lemma q61 (d : ℤ) (z : Zsqrtd d) :
    IsIntegral ℤ (Zsqrtd.q28 d z) :=
  q60 (Zsqrtd d) (Qsqrtd (d : ℚ)) (Zsqrtd.q28 d) z

private lemma q62
    (d a' b' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hre : x.re = (a' : ℚ) / 2) (him : x.im = (b' : ℚ) / 2) :
    x = Zsqrtd.q30 (d := d) a' b' := by
  ext <;> simp [Zsqrtd.q30, hre, him]

private lemma q63
    (d a' b' n' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hxHalf : x = Zsqrtd.q30 (d := d) a' b')
    (hn'norm : (n' : ℚ) = Qsqrtd.q21 x) :
    (n' : ℚ) = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ)) := by
  calc
    (n' : ℚ) = Qsqrtd.q21 x := hn'norm
    _ = Qsqrtd.q21 (Zsqrtd.q30 (d := d) a' b') := by simp [hxHalf]
    _ = (a' ^ 2 - (d : ℚ) * b' ^ 2) / 4 := q33 d a' b'
    _ = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ)) := by norm_num

private lemma q64
    (d a' b' n' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hxHalf : x = Zsqrtd.q30 (d := d) a' b')
    (hn'norm : (n' : ℚ) = Qsqrtd.q21 x) :
    (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) :=
  TraceNorm.q54 a' b' d n'
    (q63 d a' b' n' hxHalf hn'norm)

lemma q65
    (d : ℤ) (hd_sf : Squarefree d) (_hd_ne : d ≠ 1)
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ a' b' : ℤ,
      x = Zsqrtd.q30 (d := d) a' b' ∧
      (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) := by
  obtain ⟨a', ha'trace⟩ := TraceNorm.q40 hx
  obtain ⟨n', hn'norm⟩ := TraceNorm.q43 hx
  obtain ⟨b', him⟩ := TraceNorm.q53 d hd_sf ha'trace hn'norm
  have hxHalf : x = Zsqrtd.q30 (d := d) a' b' :=
    q62 d a' b'
      (TraceNorm.q44 ha'trace) him
  exact ⟨a', b', hxHalf, q64 d a' b' n' hxHalf hn'norm⟩

private lemma q66
    (d : ℤ) (hd_sf : Squarefree d) (hd_ne : d ≠ 1)
    (R : Type*) [CommRing R]
    (φ : R →+* Qsqrtd (d : ℚ))
    (h_lift :
      ∀ a' b' : ℤ, 4 ∣ (a' ^ 2 - d * b' ^ 2) →
        ∃ z : R, φ z = Zsqrtd.q30 (d := d) a' b')
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ z : R, φ z = x := by
  rcases q65 d hd_sf hd_ne (x := x) hx with
    ⟨a', b', hxHalf, hdiv⟩
  rcases h_lift a' b' hdiv with ⟨z, hz⟩
  exact ⟨z, by simpa [hxHalf] using hz⟩

lemma q67
    (d : ℤ) (hd_sf : Squarefree d) (hd_ne : d ≠ 1) (hd4 : d % 4 ≠ 1)
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ z : Zsqrtd d, Zsqrtd.q28 d z = x :=
  q66 d hd_sf hd_ne (Zsqrtd d) (Zsqrtd.q28 d)
    (fun a' b' hdiv =>
      q59 d a' b' hd_sf hd4 hdiv)
    hx
end RingOfIntegers
end QuadraticNumberFields
end

section
open scoped NumberField

namespace QuadraticNumberFields
namespace RingOfIntegers

section SquarefreeIntegerParameter

variable (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]

noncomputable def q68 (hd4 : d % 4 ≠ 1) :
    𝓞 (Qsqrtd (d : ℚ)) ≃+* Zsqrtd d :=
  let hd_sf : Squarefree d := Fact.out
  let hd_ne : d ≠ 1 := Fact.out
  q57 (Qsqrtd (d : ℚ)) (Zsqrtd d)
    (Zsqrtd.q28 d)
    (Zsqrtd.q29 d)
    (fun _ hx => q67 d hd_sf hd_ne hd4 hx)
    (fun z => q61 d z)

end SquarefreeIntegerParameter

end RingOfIntegers
end QuadraticNumberFields
end

section
open scoped NumberField
namespace QuadraticNumberFields.RingOfIntegers

open Module

variable {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]

def q69 {R S : Type*} [CommRing R] [Algebra ℤ R]
    [CommRing S] [Algebra ℤ S] (e : R ≃+* S) : R ≃ₐ[ℤ] S :=
  AlgEquiv.ofRingEquiv (f := e) fun n => by
    simp only [eq_intCast, map_intCast]

end QuadraticNumberFields.RingOfIntegers
end

section
open scoped NumberField

namespace QuadraticNumberFields
namespace RingOfIntegers

theorem q70 (d : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis d 0 :
      Module.Basis (Fin 2) ℤ (Zsqrtd d)) = 4 * d := by
  rw [QuadraticAlgebra.q6]
  ring
section SquarefreeIntegerParameter

variable (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]

theorem q71 (hd4 : d % 4 ≠ 1) :
    NumberField.discr (Qsqrtd (d : ℚ)) = 4 * d := by
  let e := q68 d hd4
  let f : Zsqrtd d ≃ₐ[ℤ] 𝓞 (Qsqrtd (d : ℚ)) :=
    q69 e.symm
  let b' : Module.Basis (Fin 2) ℤ (𝓞 (Qsqrtd (d : ℚ))) :=
    (QuadraticAlgebra.basis d 0).map f.toLinearEquiv
  rw [← NumberField.discr_eq_discr (Qsqrtd (d : ℚ)) b']
  change Algebra.discr ℤ (⇑f ∘ ⇑(QuadraticAlgebra.basis d 0)) = 4 * d
  rw [← Algebra.discr_eq_discr_of_algEquiv _ f]
  exact q70 d

end SquarefreeIntegerParameter

end RingOfIntegers
end QuadraticNumberFields
end

section

namespace Qsqrtd
section InternalLemmas

variable {d : ℤ} [Fact (¬ IsSquare ((d : ℤ) : ℚ))]

instance : Algebra.IsQuadraticExtension ℚ (Qsqrtd (d : ℚ)) where
  finrank_eq_two' := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0

theorem q72
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    v.embedding QuadraticAlgebra.omega ^ 2 = ((d : ℚ) : ℂ) := by
  rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_add]
  simp [Algebra.smul_def]

private theorem q73
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    (v.embedding QuadraticAlgebra.omega).re ^ 2 -
    (v.embedding QuadraticAlgebra.omega).im ^ 2 = (d : ℝ) := by
  have := congr_arg Complex.re (q72 v)
  simp [sq, Complex.mul_re] at this; linarith

private theorem q74
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    2 * (v.embedding QuadraticAlgebra.omega).re *
    (v.embedding QuadraticAlgebra.omega).im = 0 := by
  have := congr_arg Complex.im (q72 v)
  simp [sq, Complex.mul_im] at this; linarith

private theorem q75
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ)))
    (hd : 0 < d) :
    (v.embedding QuadraticAlgebra.omega).im = 0 := by
  have hre := q73 v
  have him := q74 v
  rcases mul_eq_zero.mp him with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · rw [h] at hre; simp at hre
      nlinarith [sq_nonneg (v.embedding QuadraticAlgebra.omega).im,
                 (show (d : ℝ) > 0 from by exact_mod_cast hd)]
  · exact h

private theorem q76
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ)))
    (hω_im : (v.embedding QuadraticAlgebra.omega).im = 0) :
    NumberField.ComplexEmbedding.conjugate v.embedding = v.embedding := by
  rw [← @RingHom.toRatAlgHom_toRingHom (Qsqrtd (d : ℚ)) ℂ _ _ _ _
    (NumberField.ComplexEmbedding.conjugate v.embedding),
    ← @RingHom.toRatAlgHom_toRingHom (Qsqrtd (d : ℚ)) ℂ _ _ _ _
    v.embedding]
  congr 1
  apply QuadraticAlgebra.algHom_ext
  change (NumberField.ComplexEmbedding.conjugate v.embedding).toRatAlgHom
    QuadraticAlgebra.omega = v.embedding.toRatAlgHom QuadraticAlgebra.omega
  simp only [RingHom.toRatAlgHom_apply, NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact Complex.conj_eq_iff_im.mpr hω_im

end InternalLemmas

section InfinitePlaceClassification

variable (d : ℤ) [Fact (¬ IsSquare ((d : ℤ) : ℚ))]

theorem q77 (hd : 0 < d) :
    NumberField.IsTotallyReal (Qsqrtd (d : ℚ)) := {
    isReal := fun v => by
      rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
      simpa using q76 v (q75 v hd)
  }

theorem q78 (hd : 0 < d) :
    NumberField.InfinitePlace.nrComplexPlaces (Qsqrtd (d : ℚ)) = 0 := by
  haveI := q77 d hd
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (Qsqrtd (d : ℚ))

end InfinitePlaceClassification

end Qsqrtd
end

end
open NumberField Ideal
namespace SmallPrimes1140
noncomputable section
lemma q79 {K : Type} [Field K] [NumberField K] {I J:Ideal (𝓞 K)}
    (ij:I≤J) (h:I.absNorm=J.absNorm) (nz:J.absNorm≠0) : I=J := by
  obtain ⟨D,e⟩ := Ideal.dvd_iff_le.mpr ij
  have eq : J.absNorm * D.absNorm=J.absNorm*1 := by simpa only [e,map_mul,mul_one] using h
  have one : D.absNorm=1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nz) eq
  simpa [Ideal.absNorm_eq_one_iff.mp one] using e

end
end SmallPrimes1140
open scoped nonZeroDivisors
open Ideal
namespace ClassGroup

section General

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- If every nonzero prime ideal divisor of a nonzero ideal has class in a subgroup
of the class group, then the ideal's class also lies in that subgroup. -/
theorem q80
    (H : Subgroup (ClassGroup R)) (I : Ideal R) (hI0 : I ≠ 0)
    (h : ∀ P : (Ideal R)⁰, (P : Ideal R).IsPrime → (P : Ideal R) ∣ I →
      mk0 P ∈ H) :
    mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩ ∈ H := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
      exact (hI0 rfl).elim
  | h₂ J hJ =>
      have hJtop : J = ⊤ := Ideal.isUnit_iff.mp hJ
      subst J
      have hmk : mk0 ⟨(⊤ : Ideal R), mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩ = 1 := by
        rw [mk0_eq_one_iff]
        exact ⟨1, Ideal.span_singleton_one.symm⟩
      rw [hmk]
      exact H.one_mem
  | h₃ J P _hJ hP ih =>
      have hP0 : P ≠ 0 := hP.ne_zero
      have hJ0 : J ≠ 0 := right_ne_zero_of_mul hI0
      have hPmem : mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ ∈ H :=
        h ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
          (Ideal.isPrime_of_prime hP) (dvd_mul_right P J)
      have hJmem : mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩ ∈ H :=
        ih hJ0 fun Q hQ hQdvd => h Q hQ (hQdvd.mul_left P)
      have hmul := H.mul_mem hPmem hJmem
      rw [← map_mul (mk0 : (Ideal R)⁰ →* ClassGroup R)] at hmul
      simpa using hmul

end General

end ClassGroup
namespace NearSquare1140
lemma q81 {t:ℕ} (ht:2≤t) (x y:ℤ) : (x^2-((t:ℤ)^2+1)*y^2).natAbs≠2 := by
  have go : ∀ b a:ℕ, ((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2).natAbs≠2 := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a eq
      have e : (a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2=2 ∨ (a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2= -2 := by omega
      by_cases bz:b=0
      · subst b; simp at e
        rcases e with e|e
        · have : (a:ℤ)≤1 := by nlinarith [show (0:ℤ)≤a by positivity]
          have aa : a≤1 := by omega
          interval_cases a <;> norm_num at e
        · nlinarith [sq_nonneg (a:ℤ)]
      have bpos : (1:ℤ)≤b := by omega
      have tpos : (2:ℤ)≤t := by omega
      have b2 : (1:ℤ)≤(b:ℤ)^2 := by nlinarith
      have gap := mul_le_mul_of_nonneg_left b2 (by positivity : (0:ℤ)≤t)
      have lo : ((t:ℤ)-1)*b<a := by
        by_contra! hh
        have h := (sq_le_sq₀ (by positivity : (0:ℤ)≤a) (mul_nonneg (by omega) (by positivity) : 0≤((t:ℤ)-1)*b)).mpr hh
        rcases e with e|e <;> nlinarith
      have hi : (a:ℤ)<((t:ℤ)+1)*b := by
        by_contra! hh
        have h := (sq_le_sq₀ (by positivity : (0:ℤ)≤((t:ℤ)+1)*b) (by positivity : (0:ℤ)≤a)).mpr hh
        rcases e with e|e <;> nlinarith
      let A:ℤ := ((t:ℤ)^2+1)*b-t*a
      let B:ℤ := t*b-a
      have bsmall : B.natAbs<b := by dsimp [B]; ring_nf at lo hi; omega
      apply ih B.natAbs bsmall A.natAbs
      have E : A^2-((t:ℤ)^2+1)*B^2= -((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2) := by dsimp [A,B]; ring
      simpa only [Int.natCast_natAbs,sq_abs] using (show (A^2-((t:ℤ)^2+1)*B^2).natAbs=2 by rw [E,Int.natAbs_neg,eq])
  simpa only [Int.natCast_natAbs,sq_abs] using go y.natAbs x.natAbs
end NearSquare1140


open NumberField Ideal
open scoped nonZeroDivisors
namespace NearSquare1140
noncomputable section
lemma q82 {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (a b:ℤ) :
    Algebra.norm ℤ (j ⟨a,b⟩)=a^2-d*b^2 := by
  rw [Algebra.norm_eq_of_algEquiv j,Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis d 0),QuadraticAlgebra.q3,Matrix.det_fin_two]
  simp; ring

lemma q83 {K:Type} [Field K] [NumberField K] (P:Ideal (𝓞 K)) {p:ℕ} (hp:p.Prime) (norm:P.absNorm=p) :
    ∃ f:𝓞 K →+* ZMod p, ∀ z, f z=0 ↔ z∈P := by
  letI := (Ideal.absNorm_ne_zero_iff P).mp (norm ▸ hp.ne_zero)
  letI := Fintype.ofFinite (𝓞 K ⧸ P)
  let u := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by rw [←Nat.card_eq_fintype_card]; exact norm)
  refine ⟨u.symm.toRingHom.comp (Ideal.Quotient.mk P),fun z => ?_⟩
  change u.symm (Ideal.Quotient.mk P z)=0 ↔ _
  rw [map_eq_zero_iff _ u.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

lemma q84 {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (f:𝓞 K→+*ZMod p) (a b:ℤ) :
    f (j ⟨a,b⟩)=(a:ZMod p)+(b:ZMod p)*f (j QuadraticAlgebra.omega) := by
  have z : (⟨a,b⟩:QuadraticAlgebra ℤ d 0)=(a:QuadraticAlgebra ℤ d 0)+(b:QuadraticAlgebra ℤ d 0)*QuadraticAlgebra.omega := by
    ext <;> simp
  rw [z]; simp only [map_add,map_mul,map_intCast]

lemma q85 {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (f:𝓞 K→+*ZMod p) :
    f (j QuadraticAlgebra.omega)^2=(d:ZMod p) := by
  have z : (QuadraticAlgebra.omega:QuadraticAlgebra ℤ d 0)^2=d := by ext <;> simp [pow_two]
  simpa only [map_pow,map_intCast] using congrArg (fun x => f (j x)) z

lemma q86 {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (even:(d:ZMod 2)=0) :
    ∃ Q:(Ideal (𝓞 K))⁰,Q.val.absNorm=2 ∧ ∀ D:Ideal (𝓞 K), D.absNorm=2 → D=Q.val := by
  classical
  let h : QuadraticAlgebra ℤ d 0 →+* ZMod 2 := {
    toFun := fun z => z.re
    map_one' := by change ((1:ℤ):ZMod 2)=1; norm_num
    map_zero' := by simp
    map_add' := by intro a b; simp
    map_mul' := by intro a b; simp [even] }
  let f := h.comp j.symm.toRingHom
  have sur : Function.Surjective f := fun z => ⟨(z.val:ℕ),by simp⟩
  have size : (RingHom.ker f).absNorm=2 := (Nat.card_congr (f.quotientKerEquivOfSurjective sur).toEquiv).trans (by simp [Nat.card_eq_fintype_card])
  refine ⟨⟨RingHom.ker f,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)⟩,size,?_⟩
  intro D norm
  obtain ⟨g,hg⟩ := q83 D Nat.prime_two norm
  have gz : g (j QuadraticAlgebra.omega)=0 := by simpa only [even,pow_eq_zero_iff (by decide : 2≠0)] using q85 j g
  ext x
  obtain ⟨⟨a,b⟩,rfl⟩ := j.surjective x
  rw [←hg,q84 j g,gz,mul_zero,add_zero]
  change (a:ZMod 2)=0 ↔ h (j.symm (j ⟨a,b⟩))=0
  rw [j.symm_apply_apply]; rfl

end
end NearSquare1140


open NumberField Ideal
open scoped nonZeroDivisors
namespace NearSquare1140
noncomputable section
lemma q87 {K:Type} [Field K] [NumberField K] (Q:(Ideal (𝓞 K))⁰)
    (unique : ∀ D:Ideal (𝓞 K), D.absNorm=2 → D=Q.val)
    (P:(Ideal (𝓞 K))⁰) (x:𝓞 K) (mem:x∈P.val)
    (norm :(Ideal.span {x}).absNorm=P.val.absNorm*2) :
    ClassGroup.mk0 P=(ClassGroup.mk0 Q)⁻¹ := by
  obtain ⟨D,hd⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr mem)
  have h : D=Q.val := unique D (Nat.eq_of_mul_eq_mul_left (Ideal.absNorm_pos_of_nonZeroDivisors P) (by simpa only [hd,map_mul] using norm))
  apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
  refine ⟨x,?_,by simpa only [h] using hd.symm⟩
  intro hx; simp [hx] at norm
  exact (Nat.ne_of_gt (Ideal.absNorm_pos_of_nonZeroDivisors P)) (by omega)

lemma q88 {K:Type} [Field K] [NumberField K] (Q:(Ideal (𝓞 K))⁰)
    (nontrivial : ¬ Q.val.IsPrincipal) (selfinv:ClassGroup.mk0 Q=(ClassGroup.mk0 Q)⁻¹)
    (M:ℕ) (mink : ∀ c:ClassGroup (𝓞 K), ∃ I:(Ideal (𝓞 K))⁰,ClassGroup.mk0 I=c ∧ I.val.absNorm≤M)
    (small : ∀ P:(Ideal (𝓞 K))⁰, P.val.IsPrime → P.val.absNorm≤M →
      ClassGroup.mk0 P=1 ∨ ClassGroup.mk0 P=ClassGroup.mk0 Q) : NumberField.classNumber K=2 := by
  classical
  let g:=ClassGroup.mk0 Q
  have inv:g⁻¹=g := selfinv.symm
  have gs:g*g=1 := (congrArg (g*·) inv.symm).trans (mul_inv_cancel g)
  let H:Subgroup (ClassGroup (𝓞 K)) := {
    carrier := {x | x=1 ∨ x=g}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [gs]
    inv_mem' := by rintro _ (rfl|rfl) <;> simp [inv] }
  have all (c:ClassGroup (𝓞 K)) : c∈H := by
    obtain ⟨I,hi,hB⟩ := mink c
    rw [←hi]
    apply ClassGroup.q80 H I.val (nonZeroDivisors.coe_ne_zero I)
    intro P hp dvd
    exact small P hp ((Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd dvd))).trans hB)
  change Fintype.card (ClassGroup (𝓞 K))=2
  rw [←Nat.card_eq_fintype_card,Nat.card_eq_two_iff' 1]
  exact ⟨g,fun e => nontrivial ((ClassGroup.mk0_eq_one_iff Q.prop).mp e), fun c hc => (show c=1 ∨ c=g from all c).resolve_left hc⟩
end
end NearSquare1140

open NumberField Ideal
open scoped nonZeroDivisors
namespace NearSquare1140
set_option maxHeartbeats 1800000 in
lemma q89 (n t:ℕ) (pn:n.Prime) (pt:t.Prime) (ot:Odd t) (shape:2*n=t^2+1)
    (inert:∀ q:ℕ,q.Prime → 2<q → q<t → ¬ IsSquare ((2*n:ℕ):ZMod q)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (s : K),
      s^2=((t^2+1:ℕ):K) ∧ Algebra.adjoin ℚ ({s}:Set K)=⊤ ∧ NumberField.classNumber K=2 := by
  classical
  have tl : 3≤t := by have := pt.two_le; obtain ⟨u,e⟩ := ot; omega
  have oddn : n%2=1 := by
    obtain ⟨u,e⟩ := ot
    rw [e] at shape
    have he : n=2*u^2+2*u+1 := by nlinarith
    omega
  let d:ℤ := 2*n
  have sf : Squarefree (2*n) := (Nat.squarefree_mul (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).mpr ⟨Nat.prime_two.squarefree,pn.squarefree⟩
  letI : Fact (Squarefree d) := ⟨by dsimp [d]; exact_mod_cast (Int.squarefree_natCast.mpr sf)⟩
  letI : Fact (d≠1) := ⟨by dsimp [d]; omega⟩
  have pos : 0<d := by dsimp [d]; omega
  have md : d%4≠1 := by dsimp [d]; omega
  have form : d=(t:ℤ)^2+1 := by dsimp [d]; exact_mod_cast shape
  let K:=Qsqrtd (d:ℚ)
  let s:K:=QuadraticAlgebra.omega
  refine ⟨K,inferInstance,inferInstance,s,?_,?_,?_⟩
  · rw [←shape]
    change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (d:ℚ) 0)^2=((2*n:ℕ):QuadraticAlgebra ℚ (d:ℚ) 0)
    ext <;> simp [pow_two,d,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  · apply top_unique
    rintro ⟨a,b⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton s)) b)
  let e := QuadraticNumberFields.RingOfIntegers.q68 d md
  let j : QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K := QuadraticNumberFields.RingOfIntegers.q69 e.symm
  have rk := Qsqrtd.q23 (d:ℚ)
  obtain ⟨Q,qn,uni⟩ := q86 j (by simp [d,show (2:ZMod 2)=0 from rfl])
  have notp : ¬Q.val.IsPrincipal := by
    rintro ⟨x,hx⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := j.surjective x
    apply q81 (show 2≤t by omega) a b
    rw [submodule_span_eq] at hx
    simpa only [hx,Ideal.absNorm_span_singleton,q82,form] using qn
  have qinv : ClassGroup.mk0 Q=(ClassGroup.mk0 Q)⁻¹ := by
    apply q87 Q uni Q (2:𝓞 K)
    · simpa only [qn,Nat.cast_ofNat] using Ideal.absNorm_mem Q.val
    · change (Ideal.span {((2:ℕ):𝓞 K)}).absNorm=_
      rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,rk,qn]; decide
  apply q88 Q notp qinv t
  · intro c
    obtain ⟨I,hc,B⟩ := NumberField.exists_ideal_in_class_of_norm_le c
    refine ⟨I,hc,?_⟩
    rw [show NumberField.InfinitePlace.nrComplexPlaces K=0 from Qsqrtd.q78 d pos,rk,
      show NumberField.discr K=4*d from QuadraticNumberFields.RingOfIntegers.q71 d md] at B
    have dp : (0:ℝ)≤d := by exact_mod_cast pos.le
    norm_num [abs_of_nonneg dp,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at B
    have aux : ((I.val.absNorm:ℝ))^2≤d := by nlinarith [Real.sq_sqrt dp,Nat.cast_nonneg (α:=ℝ) I.val.absNorm, Real.sqrt_nonneg (d:ℝ)]
    have ee : (d:ℝ)=(t:ℝ)^2+1 := by exact_mod_cast form
    have bound : I.val.absNorm^2≤t^2+1 := by exact_mod_cast (aux.trans_eq ee)
    by_contra! no; nlinarith [Nat.pow_le_pow_left (show t+1≤I.val.absNorm by omega) 2]
  · intro P hP bound
    letI : P.val.IsMaximal := hP.isMaximal (nonZeroDivisors.coe_ne_zero P)
    obtain ⟨p,i,_,pm,hp,_⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val
    have le : Ideal.span {(p:𝓞 K)}≤P.val := (Ideal.span_singleton_le_iff_mem _).mpr pm
    have size : (Ideal.span {(p:𝓞 K)}).absNorm=p^2 := by rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,rk]
    obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow hp).mp (size ▸ Ideal.absNorm_dvd_absNorm_of_le le)
    interval_cases k
    · exact (hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using eq))).elim
    · have nP : P.val.absNorm=p := by simpa using eq
      by_cases two : p=2
      · right; have ePQ : P=Q := Subtype.ext (uni P.val (nP.trans two)); rw [ePQ]
      obtain ⟨f,hf⟩ := q83 P.val hp nP
      letI : Fact p.Prime := ⟨hp⟩
      let u:=f (j QuadraticAlgebra.omega)
      have ur : u^2=((2*n:ℕ):ZMod p) := by simpa only [d,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] using q85 j f
      have eqp : p=t := by
        by_contra! hn
        exact inert p hp (by have := hp.two_le; omega) (by omega) ⟨u,by simpa [sq] using ur.symm⟩
      have tp : (t:ZMod p)=0 := by rw [←eqp]; exact ZMod.natCast_self _
      have u1 : u^2=1 := by rw [ur,shape]; push_cast; simp [tp]
      obtain ⟨b,hb,hz⟩ : ∃ b:ℤ, b^2=1 ∧ ((t:ZMod p)+1)+(b:ZMod p)*u=0 := by
        rcases sq_eq_one_iff.mp u1 with v|v
        · exact ⟨-1,by norm_num,by simp [v,tp]⟩
        · exact ⟨1,by norm_num,by simp [v,tp]⟩
      let x:=j ⟨(t:ℤ)+1,b⟩
      have mem : x∈P.val := (hf x).mp (by simpa only [x,q84,Int.cast_add,Int.cast_natCast,Int.cast_one,u] using hz)
      right
      rw [qinv]
      apply q87 Q uni P x mem
      rw [Ideal.absNorm_span_singleton,q82,nP,eqp]
      have nx : ((t:ℤ)+1)^2-d*b^2=2*t := by rw [form,hb]; ring
      rw [nx,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_comm 2 t
    · left; apply (ClassGroup.mk0_eq_one_iff P.prop).mpr
      exact ⟨(p:𝓞 K),(SmallPrimes1140.q79 le (size.trans eq.symm) (Nat.ne_of_gt (Ideal.absNorm_pos_of_nonZeroDivisors P))).symm⟩
end NearSquare1140


theorem OMA.solution : OMA.R_Erdos1140_erdos_1140_R1_H1_R1.H1 := by
  intro n t pn pt ot shape sieve _
  exact NearSquare1140.q89 n t pn pt ot shape sieve
