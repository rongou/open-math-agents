import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! The odd-prime modular equations are due to Nicolas and Serre, Théorème 3.1,
<https://doi.org/10.1016/j.crma.2012.03.013>. Their Δ is the formal odd-square
series. The Eisenstein coefficients are from Ono and Swaminathan, §4.2,
<https://arxiv.org/html/2509.09553v4#S4.SS2>. The registered parent and its
power-series Frobenius calculation are due to @justusklocke-cloud (PR 18755).
Reducing a monic equation after a positive dilation preserves its leading coefficient.
The finite sum then descends through an Artin–Schreier equation. -/

open Finset Polynomial
open scoped LaurentSeries

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1

/-- The mod-two modular equation for an odd prime dilation of the odd-square
series, in the form proved by Nicolas and Serre in Theorem 3.1. -/
def H1 : Prop := by
  classical
  let J : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0
  exact ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (Polynomial.aeval J).toRingHom (J.expand p hp.ne_zero) = 0

/-- The divisor sum obeys an Artin–Schreier equation whose right side is the
odd-square series. -/
def H2 : Prop := by
  classical
  let S : PowerSeries (ZMod 2) := PowerSeries.mk fun n => ∑ m ∈ n.divisors, (m : ZMod 2)
  let J : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0
  exact S^2 + S = J

theorem algebraic_of_square_add {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) (h : IsAlgebraic K (x^2 + x)) : IsAlgebraic K x := by
  let P : K[X] := X^2 + X
  have hdeg : P.natDegree = 2 := by
    dsimp [P]
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have monic : P.Monic := monic_X_pow_add (by simp)
  apply IsAlgebraic.of_aeval P (by rw [hdeg]; decide)
  · rw [monic.leadingCoeff]
    exact one_mem _
  · simpa [P] using h

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1.H2 := by
  classical
  let sigmaSeries : PowerSeries (ZMod 2) := PowerSeries.mk fun n => ∑ m ∈ n.divisors, (m : ZMod 2)
  let oddTheta : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0
  let eisenstein (D : ℕ) : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    ∑ d ∈ D.divisors, if d ∣ n then
      (∑ m ∈ (n/d).divisors, (m : ZMod 2)) +
        (if 3 ∣ n/d then ∑ m ∈ (n/d/3).divisors, (m : ZMod 2) else 0)
    else 0
  let thetaField := IntermediateField.adjoin (ZMod 2) {(oddTheta : (ZMod 2)⸨X⸩)}
  intro equations arithmetic D _ _ _
  change IsAlgebraic thetaField ((eisenstein D : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)
  have algebraic_dilation_step (m p : ℕ) (hm : m ≠ 0) (hp : p ≠ 0)
      (P : Polynomial (Polynomial (ZMod 2))) (monic : P.Monic)
      (root : P.eval₂ (Polynomial.aeval oddTheta).toRingHom (oddTheta.expand p hp) = 0)
      (known : IsAlgebraic thetaField ((oddTheta.expand m hm : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)) :
      IsAlgebraic thetaField ((oddTheta.expand (m*p) (Nat.mul_ne_zero hm hp) :
        PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩) := by
    let A := algebraicClosure thetaField ((ZMod 2)⸨X⸩)
    let h := (algebraMap (PowerSeries (ZMod 2)) ((ZMod 2)⸨X⸩)).comp
      (PowerSeries.expand m hm (R := ZMod 2)).toRingHom
    let x : A := ⟨h oddTheta, mem_algebraicClosure_iff.mpr known⟩
    let f := (algebraMap thetaField A).comp (algebraMap (ZMod 2) thetaField)
    let g := Polynomial.eval₂RingHom f x
    have coeff_eq : (algebraMap A ((ZMod 2)⸨X⸩)).comp g =
        h.comp (Polynomial.aeval oddTheta).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c
        change (algebraMap A _) (Polynomial.eval₂ f x (Polynomial.C c)) =
          h (Polynomial.aeval oddTheta (Polynomial.C c))
        rw [Polynomial.eval₂_C, Polynomial.aeval_C]
        fin_cases c
        · change (algebraMap A _) (f 0) = h (algebraMap _ _ 0)
          simp
        · change (algebraMap A _) (f 1) = h (algebraMap _ _ 1)
          simp
      · simp [g, x]
    have integral : IsIntegral A (h (oddTheta.expand p hp)) := by
      refine ⟨P.map g, monic.map _, ?_⟩
      rw [eval₂_map, coeff_eq, ← hom_eval₂, root, map_zero]
    rw [PowerSeries.expand_mul]
    exact integral.isAlgebraic.restrictScalars thetaField
  have theta_expansions_of_prime_equations (equations : H1)
      (m : ℕ) (hm : m ≠ 0) :
      IsAlgebraic thetaField
        ((oddTheta.expand m hm : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩) := by
    classical
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases one : m = 1
      · subst m
        rw [PowerSeries.expand_one_apply]
        exact isAlgebraic_algebraMap
          (⟨oddTheta, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ : thetaField)
      obtain ⟨p, hp, d, rfl⟩ := Nat.ne_one_iff_exists_prime_dvd.mp one
      have hd : d ≠ 0 := right_ne_zero_of_mul hm
      have smaller : d < p*d := by
        have := Nat.mul_le_mul_right d hp.two_le
        omega
      have known := ih d smaller hd
      by_cases two : p = 2
      · subst p
        have sq := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := oddTheta.expand d hd)
        rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at sq
        rw [PowerSeries.expand_mul 2 (by decide) d hd]
        change IsAlgebraic thetaField
          ((algebraMap (PowerSeries (ZMod 2)) ((ZMod 2)⸨X⸩)) ((oddTheta.expand d hd).expand 2 (by decide)))
        rw [show (oddTheta.expand d hd).expand 2 (by decide) = (oddTheta.expand d hd)^2 from sq, map_pow]
        exact (known.isIntegral.pow 2).isAlgebraic
      · obtain ⟨P, monic, root⟩ := equations p hp two
        simpa only [Nat.mul_comm d p] using algebraic_dilation_step d p hd hp.ne_zero P monic root known
  have theta_alg := theta_expansions_of_prime_equations equations
  have sigma_eq : sigmaSeries^2 + sigmaSeries = oddTheta := arithmetic
  let inc := algebraMap (PowerSeries (ZMod 2)) ((ZMod 2)⸨X⸩)
  let S := sigmaSeries
  have sigma_alg (m : ℕ) (hm : m ≠ 0) : IsAlgebraic thetaField (inc (S.expand m hm)) := by
    apply algebraic_of_square_add
    have ht := congrArg (fun f : PowerSeries (ZMod 2) => inc (f.expand m hm)) sigma_eq
    change IsAlgebraic thetaField (inc (sigmaSeries.expand m hm)^2 + inc (sigmaSeries.expand m hm))
    simp only [map_add, map_pow] at ht
    rw [ht]
    exact theta_alg m hm
  let B (d : ℕ) : PowerSeries (ZMod 2) := if hd : d ≠ 0 then
    (S + S.expand 3 (by decide)).expand d hd else 0
  have heq : eisenstein D = ∑ d ∈ D.divisors, B d := by
    apply PowerSeries.ext
    intro n
    rw [map_sum]
    simp only [eisenstein, PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    by_cases hdn : d ∣ n <;>
      simp [B, hd0, PowerSeries.coeff_expand, S, sigmaSeries, hdn]
  change IsAlgebraic thetaField (inc (eisenstein D))
  rw [heq, map_sum, ← mem_algebraicClosure_iff]
  apply (algebraicClosure thetaField ((ZMod 2)⸨X⸩)).sum_mem
  intro d hd
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  simp only [B, dif_pos hd0, map_add]
  apply add_mem
  · exact mem_algebraicClosure_iff.mpr (sigma_alg d hd0)
  · rw [← PowerSeries.expand_mul]
    exact mem_algebraicClosure_iff.mpr (sigma_alg _ (Nat.mul_ne_zero hd0 (by decide)))

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1


namespace OMACombCase1


-- Step PartitionParity.ono_swaminathan.quadratic.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction PartitionParity.ono_swaminathan.quadratic.R2.H2.R1.H2.R1
-- Credit: @illya-naumov

/-!
# Nicolas-Serre Theorem 3.1: Mod-2 modular equation for odd prime dilations of J

We establish the mod-2 modular equation for odd prime dilations `J.expand p` of the
odd-square series `J = ∑_{k ≥ 0} X^{(2k+1)²}` in `PowerSeries (ZMod 2)`:
1. Derive the integral q-expansions of `E₄`, `E₆`, and `ModularForm.discriminant` (`Δ`),
   and show `Δ mod 2 = S + S² = J`.
2. Prove the integral Miller expansion on `ModularForm 𝒮ℒ (12 * r)` by dividing out `Δ` via
   `CuspForm.discriminantEquiv`, showing mod-2 reductions lie in `𝔽₂[J]`.
3. Construct the `p + 1` conjugates `f_p` of weight 12 via `GL₂(ℝ)⁺` slash actions, verify
   their permutation under `S` and `T`, and build the elementary symmetric modular forms
   `E_r : ModularForm 𝒮ℒ (12 * r)`.
4. Compute period-`p` q-expansions of `f_p` and `E_r`, and prove via cyclotomic trace
   averaging in `ℚ` and `Int.isIntegrallyClosed` that `qExpansion 1 E_r` has integer coefficients.
5. Expand `∏_i (f_p none - f_p i) = 0` by Vieta's identity, descend to `PowerSeries ℤ`, and
   reduce modulo 2.
-/

namespace NicolasSerreProof

open UpperHalfPlane ModularForm SlashInvariantForm ModularFormClass MatrixGroups
  EisensteinSeries Finset Polynomial Filter Function
open scoped BigOperators Nat ArithmeticFunction.sigma Manifold ModularForm

/- ## Part A: Integral q-expansions of E₄, E₆, Δ, and Δ mod 2 = J -/

private lemma bernoulli_coeff_four : -(2 * ((4 : ℕ) : ℂ) / (bernoulli 4 : ℂ)) = 240 := by
  have h1 := EisensteinSeries.E_qExpansion_coeff (k := 4) (by decide) ⟨2, rfl⟩ 1
  rw [ModularForm.E₄_qExpansion_coeff_one] at h1
  have hs : (ArithmeticFunction.sigma 3 1 : ℂ) = 1 := by simp
  simpa [hs] using h1.symm

private lemma bernoulli_coeff_six : -(2 * ((6 : ℕ) : ℂ) / (bernoulli 6 : ℂ)) = -504 := by
  have h1 := EisensteinSeries.E_qExpansion_coeff (k := 6) (by decide) ⟨3, rfl⟩ 1
  rw [ModularForm.E₆_qExpansion_coeff_one] at h1
  have hs : (ArithmeticFunction.sigma 5 1 : ℂ) = 1 := by simp
  simpa [hs] using h1.symm

private noncomputable def Aℤ : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma 3 m : ℤ)

private noncomputable def Bℤ : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma 5 m : ℤ)

private noncomputable def E₄ℤ : PowerSeries ℤ :=
  1 + PowerSeries.C (240 : ℤ) * Aℤ

private noncomputable def E₆ℤ : PowerSeries ℤ :=
  1 - PowerSeries.C (504 : ℤ) * Bℤ

private lemma Aℤ_coeff (m : ℕ) :
    Aℤ.coeff m = if m = 0 then 0 else (ArithmeticFunction.sigma 3 m : ℤ) := by
  simp [Aℤ]

private lemma Bℤ_coeff (m : ℕ) :
    Bℤ.coeff m = if m = 0 then 0 else (ArithmeticFunction.sigma 5 m : ℤ) := by
  simp [Bℤ]

private lemma E₄_qExpansion_eq :
    qExpansion 1 ModularForm.E₄ = E₄ℤ.map (Int.castRingHom ℂ) := by
  ext m
  rw [PowerSeries.coeff_map, E₄ℤ]
  by_cases hm : m = 0
  · subst hm
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_one, map_mul,
      PowerSeries.constantCoeff_C, E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩]
    have hA0 : PowerSeries.constantCoeff Aℤ = 0 := by
      simp [← PowerSeries.coeff_zero_eq_constantCoeff, Aℤ_coeff]
    simp [hA0]
  · have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by decide) ⟨2, rfl⟩ m
    rw [if_neg hm, bernoulli_coeff_four] at hc
    rw [map_add, PowerSeries.coeff_one, if_neg hm, zero_add, PowerSeries.coeff_C_mul, Aℤ_coeff,
      if_neg hm]
    simpa [hm] using hc

private lemma E₆_qExpansion_eq :
    qExpansion 1 ModularForm.E₆ = E₆ℤ.map (Int.castRingHom ℂ) := by
  ext m
  rw [PowerSeries.coeff_map, E₆ℤ]
  by_cases hm : m = 0
  · subst hm
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_C, E_qExpansion_coeff_zero (by decide : 3 ≤ 6) ⟨3, rfl⟩]
    have hB0 : PowerSeries.constantCoeff Bℤ = 0 := by
      simp [← PowerSeries.coeff_zero_eq_constantCoeff, Bℤ_coeff]
    simp [hB0]
  · have hc := EisensteinSeries.E_qExpansion_coeff (k := 6) (by decide) ⟨3, rfl⟩ m
    rw [if_neg hm, bernoulli_coeff_six] at hc
    rw [map_sub, PowerSeries.coeff_one, if_neg hm, zero_sub, PowerSeries.coeff_C_mul, Bℤ_coeff,
      if_neg hm]
    simpa [hm, neg_mul] using hc

private lemma mod24_helper (d : ℕ) :
    (5 * d ^ 3 + 7 * d ^ 5) % 24 = if d % 2 = 0 then 0 else 12 := by
  have hr : d % 24 < 24 := Nat.mod_lt d (by decide)
  have hd2 : d % 2 = (d % 24) % 2 := by omega
  have hpow3 : d ^ 3 % 24 = (d % 24) ^ 3 % 24 := Nat.pow_mod d 3 24
  have hpow5 : d ^ 5 % 24 = (d % 24) ^ 5 % 24 := Nat.pow_mod d 5 24
  have hmod : (5 * d ^ 3 + 7 * d ^ 5) % 24 = (5 * (d % 24) ^ 3 + 7 * (d % 24) ^ 5) % 24 := by
    rw [Nat.add_mod, Nat.mul_mod 5, hpow3, ← Nat.mul_mod 5, Nat.mul_mod 7, hpow5, ← Nat.mul_mod 7,
      ← Nat.add_mod]
  rw [hmod, hd2]
  interval_cases (d % 24) <;> decide

private lemma dvd_twelve_linear_comb (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  set n := 5 * d ^ 3 + 7 * d ^ 5
  have h := mod24_helper d
  have hdiv : 24 * (n / 24) + n % 24 = n := Nat.div_add_mod n 24
  by_cases hd : d % 2 = 0
  · rw [if_pos hd] at h
    exact ⟨2 * (n / 24), by omega⟩
  · rw [if_neg hd] at h
    exact ⟨2 * (n / 24) + 1, by omega⟩

private lemma linear_comb_div_twelve_mod_two (d : ℕ) :
    ((5 * d ^ 3 + 7 * d ^ 5) / 12) % 2 = d % 2 := by
  set n := 5 * d ^ 3 + 7 * d ^ 5
  have h := mod24_helper d
  have hdiv : 24 * (n / 24) + n % 24 = n := Nat.div_add_mod n 24
  by_cases hd : d % 2 = 0
  · rw [if_pos hd] at h
    have hn : n = 12 * (2 * (n / 24)) := by omega
    rw [hn, Nat.mul_div_right _ (by decide)]
    omega
  · rw [if_neg hd] at h
    have hn : n = 12 * (2 * (n / 24) + 1) := by omega
    rw [hn, Nat.mul_div_right _ (by decide)]
    omega

private noncomputable def Lℤ : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 0
    else ∑ d ∈ m.divisors, (((5 * d ^ 3 + 7 * d ^ 5) / 12 : ℕ) : ℤ)

private lemma Lℤ_coeff (m : ℕ) :
    Lℤ.coeff m =
      if m = 0 then 0 else ∑ d ∈ m.divisors, (((5 * d ^ 3 + 7 * d ^ 5) / 12 : ℕ) : ℤ) := by
  simp [Lℤ]

private lemma twelve_mul_Lℤ :
    PowerSeries.C (12 : ℤ) * Lℤ = PowerSeries.C (5 : ℤ) * Aℤ + PowerSeries.C (7 : ℤ) * Bℤ := by
  ext m
  simp only [map_add, PowerSeries.coeff_C_mul, Lℤ_coeff, Aℤ_coeff, Bℤ_coeff]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm, if_neg hm, if_neg hm]
    simp only [ArithmeticFunction.sigma_apply]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd := dvd_twelve_linear_comb d
    have hnat : 12 * ((5 * d ^ 3 + 7 * d ^ 5) / 12) = 5 * d ^ 3 + 7 * d ^ 5 :=
      Nat.mul_div_cancel' hd
    exact_mod_cast hnat

private noncomputable def Δℤ : PowerSeries ℤ :=
  Lℤ + PowerSeries.C (100 : ℤ) * Aℤ ^ 2 + PowerSeries.C (8000 : ℤ) * Aℤ ^ 3 -
    PowerSeries.C (147 : ℤ) * Bℤ ^ 2

private lemma Δℤ_coeff_zero : Δℤ.coeff 0 = 0 := by
  have hA0 : PowerSeries.constantCoeff Aℤ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Aℤ_coeff]; simp
  have hB0 : PowerSeries.constantCoeff Bℤ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Bℤ_coeff]; simp
  have hL0 : PowerSeries.constantCoeff Lℤ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Lℤ_coeff]; simp
  rw [Δℤ, PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_add, map_add, map_mul, map_mul,
    map_mul, map_pow, map_pow, map_pow, hA0, hB0, hL0]
  ring

private lemma Δℤ_relation :
    PowerSeries.C (1728 : ℤ) * Δℤ = E₄ℤ ^ 3 - E₆ℤ ^ 2 := by
  have h12 := twelve_mul_Lℤ
  have h1728 : (PowerSeries.C (1728 : ℤ) : PowerSeries ℤ) =
      PowerSeries.C (144 : ℤ) * PowerSeries.C (12 : ℤ) := by
    rw [← map_mul]; norm_num
  have h100 : PowerSeries.C (1728 : ℤ) * PowerSeries.C (100 : ℤ) = PowerSeries.C (172800 : ℤ) := by
    rw [← map_mul]; norm_num
  have h8000 : PowerSeries.C (1728 : ℤ) * PowerSeries.C (8000 : ℤ) = PowerSeries.C (13824000 : ℤ) := by
    rw [← map_mul]; norm_num
  have h147 : PowerSeries.C (1728 : ℤ) * PowerSeries.C (147 : ℤ) = PowerSeries.C (254016 : ℤ) := by
    rw [← map_mul]; norm_num
  calc
    PowerSeries.C (1728 : ℤ) * Δℤ
        = PowerSeries.C (144 : ℤ) * (PowerSeries.C (12 : ℤ) * Lℤ) +
            PowerSeries.C (172800 : ℤ) * Aℤ ^ 2 + PowerSeries.C (13824000 : ℤ) * Aℤ ^ 3 -
            PowerSeries.C (254016 : ℤ) * Bℤ ^ 2 := by
          rw [Δℤ, mul_sub, mul_add, mul_add, ← mul_assoc (PowerSeries.C 1728), h100,
            ← mul_assoc (PowerSeries.C 1728), h8000, ← mul_assoc (PowerSeries.C 1728), h147,
            h1728, mul_assoc (PowerSeries.C 144)]
    _ = PowerSeries.C (144 : ℤ) * (PowerSeries.C (5 : ℤ) * Aℤ + PowerSeries.C (7 : ℤ) * Bℤ) +
            PowerSeries.C (172800 : ℤ) * Aℤ ^ 2 + PowerSeries.C (13824000 : ℤ) * Aℤ ^ 3 -
            PowerSeries.C (254016 : ℤ) * Bℤ ^ 2 := by
          rw [h12]
    _ = (1 + PowerSeries.C (240 : ℤ) * Aℤ) ^ 3 - (1 - PowerSeries.C (504 : ℤ) * Bℤ) ^ 2 := by
          have hc1 : PowerSeries.C (144 : ℤ) * PowerSeries.C (5 : ℤ) = PowerSeries.C (720 : ℤ) := by
            rw [← map_mul]; norm_num
          have hc2 : PowerSeries.C (144 : ℤ) * PowerSeries.C (7 : ℤ) = PowerSeries.C (1008 : ℤ) := by
            rw [← map_mul]; norm_num
          have hc3 : (3 : PowerSeries ℤ) * PowerSeries.C (240 : ℤ) = PowerSeries.C (720 : ℤ) := by
            rw [← map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ), ← map_mul]; norm_num
          have hc4 : (3 : PowerSeries ℤ) * PowerSeries.C (240 : ℤ) ^ 2 = PowerSeries.C (172800 : ℤ) := by
            rw [← map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ), ← map_pow, ← map_mul]; norm_num
          have hc5 : PowerSeries.C (240 : ℤ) ^ 3 = PowerSeries.C (13824000 : ℤ) := by
            rw [← map_pow]; norm_num
          have hc6 : (2 : PowerSeries ℤ) * PowerSeries.C (504 : ℤ) = PowerSeries.C (1008 : ℤ) := by
            rw [← map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ), ← map_mul]; norm_num
          have hc7 : PowerSeries.C (504 : ℤ) ^ 2 = PowerSeries.C (254016 : ℤ) := by
            rw [← map_pow]; norm_num
          rw [mul_add, ← mul_assoc, ← mul_assoc, hc1, hc2, ← hc3, ← hc4, ← hc5, ← hc6, ← hc7]
          ring
    _ = E₄ℤ ^ 3 - E₆ℤ ^ 2 := rfl

private lemma delta_qExpansion_eq :
    qExpansion 1 ModularForm.discriminant = Δℤ.map (Int.castRingHom ℂ) := by
  let G : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
      ModularForm.mcast (by decide) (ModularForm.E₆.pow 2)
  have hG_apply : ∀ z : ℍ, G z = (1728 : ℂ) * ModularForm.discriminant z := by
    intro z
    change (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) = 1728 * ModularForm.discriminant z
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
    ring
  have hqG : qExpansion 1 G =
      ((qExpansion 1 ModularForm.E₄) ^ 3 - (qExpansion 1 ModularForm.E₆) ^ 2) := by
    dsimp [G]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.coe_mcast, ModularForm.coe_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hG_smul : (G : ℍ → ℂ) = (1728 : ℂ) • (ModularForm.discriminant : ℍ → ℂ) := by
    ext z; exact hG_apply z
  have hΔ_smul : qExpansion 1 ((1728 : ℂ) • (ModularForm.discriminant : ℍ → ℂ)) =
      (1728 : ℂ) • qExpansion 1 ModularForm.discriminant :=
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL 1728 CuspForm.discriminant
  have h1728 : (1728 : ℂ) • qExpansion 1 ModularForm.discriminant =
      (1728 : ℂ) • Δℤ.map (Int.castRingHom ℂ) := by
    calc (1728 : ℂ) • qExpansion 1 ModularForm.discriminant
        = qExpansion 1 G := by rw [← hΔ_smul, ← hG_smul]
      _ = (E₄ℤ ^ 3 - E₆ℤ ^ 2).map (Int.castRingHom ℂ) := by
          rw [hqG, E₄_qExpansion_eq, E₆_qExpansion_eq, map_sub, map_pow, map_pow]
      _ = (PowerSeries.C (1728 : ℤ) * Δℤ).map (Int.castRingHom ℂ) := by rw [← Δℤ_relation]
      _ = (1728 : ℂ) • Δℤ.map (Int.castRingHom ℂ) := by
          ext m
          rw [map_mul, PowerSeries.map_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul,
            PowerSeries.coeff_map, smul_eq_mul, eq_intCast, Int.cast_ofNat]
  ext m
  have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff m) h1728
  simp only [PowerSeries.coeff_smul, smul_eq_mul] at hm
  exact mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) hm

private lemma delta_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ => (Δℤ.coeff n : ℂ) • Periodic.qParam (1 : ℝ) τ ^ n)
      (ModularForm.discriminant τ) := by
  have h := UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
    CuspForm.discriminant.holo'
    (by
      have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
        ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
      exact ModularFormClass.bdd_at_infty CuspForm.discriminant)
    τ
  rw [CuspForm.coe_discriminant, delta_qExpansion_eq] at h
  simpa only [PowerSeries.coeff_map, eq_intCast] using h

private lemma Δℤ_coeff_one : Δℤ.coeff 1 = 1 := by
  have h := congr_arg (fun f : PowerSeries ℂ => f.coeff 1) delta_qExpansion_eq
  rw [ModularForm.discriminant_qExpansion_coeff_one, PowerSeries.coeff_map, eq_intCast] at h
  exact_mod_cast h.symm

private lemma E₄ℤ_mod2 : E₄ℤ.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext m
  rw [E₄ℤ, map_add, map_one, map_mul, PowerSeries.map_C]
  have h240 : Int.castRingHom (ZMod 2) (240 : ℤ) = 0 := by decide
  rw [h240, map_zero, zero_mul, add_zero]

private noncomputable def S₂ : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d : ZMod 2)

private lemma Δℤ_mod2_eq_S₂ :
    Δℤ.map (Int.castRingHom (ZMod 2)) = S₂ + S₂ ^ 2 := by
  have hL : Lℤ.map (Int.castRingHom (ZMod 2)) = S₂ := by
    ext n
    simp only [PowerSeries.coeff_map, Lℤ_coeff, S₂, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (((((5 * d ^ 3 + 7 * d ^ 5) / 12 : ℕ) : ℤ) : ZMod 2)) = (d : ZMod 2)
      rw [Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
      exact linear_comb_div_twelve_mod_two d
  have hB : Bℤ.map (Int.castRingHom (ZMod 2)) = S₂ := by
    ext n
    simp only [PowerSeries.coeff_map, Bℤ_coeff, S₂, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn, ArithmeticFunction.sigma_apply, Nat.cast_sum]
      simp only [Nat.cast_pow, map_sum, map_pow]
      refine Finset.sum_congr rfl fun d _ => ?_
      change ((d : ZMod 2) ^ 5) = (d : ZMod 2)
      have hpow5 : ∀ x : ZMod 2, x ^ 5 = x := fun x => by fin_cases x <;> rfl
      exact hpow5 (d : ZMod 2)
  have h100 : Int.castRingHom (ZMod 2) (100 : ℤ) = 0 := by decide
  have h8000 : Int.castRingHom (ZMod 2) (8000 : ℤ) = 0 := by decide
  have h147 : Int.castRingHom (ZMod 2) (147 : ℤ) = 1 := by decide
  simp only [Δℤ, map_sub, map_add, map_mul, map_pow, PowerSeries.map_C, h100, h8000, h147,
    map_zero, map_one, zero_mul, add_zero, one_mul, hL, hB]
  ext m
  rw [map_sub, map_add, sub_eq_add_neg]
  congr 1
  have hneg : ∀ x : ZMod 2, -x = x := fun x => by fin_cases x <;> rfl
  exact hneg _

private lemma odd_divisors_card_mod2 {u : ℕ} (hu : Odd u) :
    ((u.divisors.card : ℕ) : ZMod 2) = if IsSquare u then 1 else 0 := by
  classical
  have hu0 : u ≠ 0 := hu.pos.ne'
  let fixed := u.divisors.filter (fun d => d * d = u)
  let nonfixed := u.divisors.filter (fun d => d * d ≠ u)
  have hpart : u.divisors.card = fixed.card + nonfixed.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun d => d * d = u)]
  let low := nonfixed.filter (fun d => d < u / d)
  let high := nonfixed.filter (fun d => u / d < d)
  have hnf_split : nonfixed.card = low.card + high.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun d => d < u / d) (s := nonfixed)]
    congr 2
    ext d
    simp only [Finset.mem_filter, high, nonfixed]
    constructor
    · rintro ⟨⟨hd, hne⟩, hnlt⟩
      refine ⟨⟨hd, hne⟩, ?_⟩
      have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hd
      have hmul : d * (u / d) = u := Nat.mul_div_cancel' hd_dvd
      by_contra hnot
      have heq : d = u / d := by omega
      apply hne
      conv_rhs => rw [← hmul]
      rw [← heq]
    · rintro ⟨⟨hd, hne⟩, hgt⟩
      exact ⟨⟨hd, hne⟩, by omega⟩
  have div_div_dvd : ∀ {d : ℕ}, d ∣ u → u / (u / d) = d := by
    intro d hd_dvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hu.pos
    have hq_pos : 0 < u / d := Nat.div_pos (Nat.le_of_dvd hu.pos hd_dvd) hd_pos
    exact Nat.div_eq_of_eq_mul_left hq_pos (Nat.mul_div_cancel' hd_dvd).symm
  have hcard_lh : low.card = high.card := by
    refine Finset.card_bij (fun d _ => u / d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, low, nonfixed] at hd
      rcases hd with ⟨⟨hdu, hne⟩, hlt⟩
      have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hdu
      have hq_mem : u / d ∈ u.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hu0⟩
      have hq_pos : 0 < u / d := Nat.div_pos (Nat.le_of_dvd hu.pos hd_dvd) (Nat.pos_of_mem_divisors hdu)
      have hdiv_div : u / (u / d) = d := div_div_dvd hd_dvd
      have hmul : (u / d) * d = u := Nat.div_mul_cancel hd_dvd
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq_mem, fun hsq => hne ?_⟩, ?_⟩
      · have hqd : u / d = d := Nat.eq_of_mul_eq_mul_left hq_pos (hsq.trans hmul.symm)
        nlinarith
      · rw [hdiv_div]; exact hlt
    · intro a ha b hb hab
      simp only [Finset.mem_filter, low, nonfixed] at ha hb
      have had : a ∣ u := Nat.dvd_of_mem_divisors ha.1.1
      have hbd : b ∣ u := Nat.dvd_of_mem_divisors hb.1.1
      rw [← div_div_dvd had, ← div_div_dvd hbd, hab]
    · intro q hq
      simp only [Finset.mem_filter, high, nonfixed] at hq
      rcases hq with ⟨⟨hqu, hne⟩, hgt⟩
      have hq_dvd : q ∣ u := Nat.dvd_of_mem_divisors hqu
      have hd_mem : u / q ∈ u.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hq_dvd, hu0⟩
      have hd_pos : 0 < u / q := Nat.div_pos (Nat.le_of_dvd hu.pos hq_dvd) (Nat.pos_of_mem_divisors hqu)
      have hdiv_div : u / (u / q) = q := div_div_dvd hq_dvd
      have hmul : (u / q) * q = u := Nat.div_mul_cancel hq_dvd
      refine ⟨u / q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd_mem, fun hsq => hne ?_⟩, ?_⟩, hdiv_div⟩
      · have hqd : u / q = q := Nat.eq_of_mul_eq_mul_left hd_pos (hsq.trans hmul.symm)
        nlinarith
      · rw [hdiv_div]; exact hgt
  have hnf_mod2 : ((nonfixed.card : ℕ) : ZMod 2) = 0 := by
    rw [hnf_split, hcard_lh, Nat.cast_add]
    have hadd_self : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
    exact hadd_self _
  have hfix_sub : fixed.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨_, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hb2⟩ := Finset.mem_filter.mp hb
    nlinarith
  rw [hpart, Nat.cast_add, hnf_mod2, add_zero]
  split_ifs with hex
  · obtain ⟨k, hk⟩ := hex
    have hk0 : k ≠ 0 := by
      rintro rfl; simp at hk; exact absurd hk hu0
    have hmem : k ∈ fixed :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨k, hk⟩, hu0⟩, hk.symm⟩
    have hpos : 0 < fixed.card := Finset.card_pos.mpr ⟨k, hmem⟩
    have heq1 : fixed.card = 1 := by omega
    simp [heq1]
  · have hempty : fixed = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      exact hex ⟨d, (Finset.mem_filter.mp hd).2.symm⟩
    simp [hempty]

open Classical in
private lemma S₂_coeff (m : ℕ) :
    S₂.coeff m = if ∃ a k : ℕ, Odd k ∧ m = 2 ^ a * k ^ 2 then 1 else 0 := by
  simp only [S₂, PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0
    have hex : ¬ ∃ a k : ℕ, Odd k ∧ (0 : ℕ) = 2 ^ a * k ^ 2 := by
      rintro ⟨a, k, hk, heq⟩
      have hkpos : 0 < k := hk.pos
      have hpos : 0 < 2 ^ a * k ^ 2 := by positivity
      omega
    rw [if_neg hex]
    simp
  · obtain ⟨a, u, hu_odd, hu_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 2 Nat.prime_two.ne_one
    have hu_odd' : Odd u := Nat.odd_iff.mpr (by omega)
    have hm_eq : m = 2 ^ a * u := by rw [hu_eq]
    have hsplit : (∑ d ∈ m.divisors, (d : ZMod 2)) = ((u.divisors.card : ℕ) : ZMod 2) := by
      have hodd_divs : m.divisors.filter Odd = u.divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, hm_eq]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hdodd⟩
          have hcop : Nat.Coprime d (2 ^ a) :=
            ((Nat.prime_two.coprime_iff_not_dvd.mpr hdodd.not_two_dvd_nat).pow_left a).symm
          exact ⟨hcop.dvd_of_dvd_mul_left hdvd, hu_odd'.pos.ne'⟩
        · rintro ⟨hdvd, _⟩
          have hd_odd : Odd d := hu_odd'.of_dvd_nat hdvd
          exact ⟨⟨dvd_mul_of_dvd_right hdvd _, by omega⟩, hd_odd⟩
      calc (∑ d ∈ m.divisors, (d : ZMod 2))
          = ∑ d ∈ m.divisors.filter Odd, (d : ZMod 2) +
              ∑ d ∈ m.divisors.filter (fun d => ¬ Odd d), (d : ZMod 2) :=
            (Finset.sum_filter_add_sum_filter_not m.divisors Odd (fun d => (d : ZMod 2))).symm
        _ = ∑ _d ∈ u.divisors, (1 : ZMod 2) + 0 := by
            congr 1
            · rw [hodd_divs]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_odd : Odd d := hu_odd'.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
              exact hd_odd.natCast_zmod_two
            · refine Finset.sum_eq_zero fun d hd => ?_
              have hne : Even d := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hd).2
              exact hne.natCast_zmod_two
        _ = ((u.divisors.card : ℕ) : ZMod 2) := by simp
    rw [hsplit, odd_divisors_card_mod2 hu_odd']
    have hequiv : IsSquare u ↔ ∃ a k : ℕ, Odd k ∧ m = 2 ^ a * k ^ 2 := by
      constructor
      · rintro ⟨k, hk⟩
        have hk_odd : Odd k := hu_odd'.of_dvd_nat ⟨k, hk⟩
        exact ⟨a, k, hk_odd, by rw [hm_eq, hk, sq]⟩
      · rintro ⟨b, k, hk_odd, hmb⟩
        have hcop : Nat.Coprime (2 ^ a) (k ^ 2) :=
          ((Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd.not_two_dvd_nat).pow_right 2).pow_left a
        have ha_dvd : 2 ^ a ∣ 2 ^ b * k ^ 2 := by
          rw [← hmb, hm_eq]; exact dvd_mul_right _ _
        have hb_dvd : 2 ^ b ∣ 2 ^ a * u := by
          rw [← hm_eq, hmb]; exact dvd_mul_right _ _
        have ha_le_b : 2 ^ a ∣ 2 ^ b := hcop.dvd_of_dvd_mul_right ha_dvd
        have hcop2 : Nat.Coprime (2 ^ b) u :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd'.not_two_dvd_nat).pow_left b
        have hb_le_a : 2 ^ b ∣ 2 ^ a := hcop2.dvd_of_dvd_mul_right hb_dvd
        have heq_pow : 2 ^ a = 2 ^ b := Nat.dvd_antisymm ha_le_b hb_le_a
        rw [hm_eq, ← heq_pow] at hmb
        have hu_sq : u = k ^ 2 := Nat.eq_of_mul_eq_mul_left (by positivity) hmb
        exact ⟨k, by rw [hu_sq, sq]⟩
    by_cases hsq : IsSquare u
    · rw [if_pos hsq, if_pos (hequiv.mp hsq)]
    · rw [if_neg hsq, if_neg (fun h => hsq (hequiv.mpr h))]

private lemma S₂_sq_coeff (m : ℕ) :
    (S₂ ^ 2).coeff m = if 2 ∣ m then S₂.coeff (m / 2) else 0 := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  have hadd_self : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  by_cases hm : 2 ∣ m
  · obtain ⟨k, rfl⟩ := hm
    have hk_div : 2 * k / 2 = k := by omega
    rw [if_pos (dvd_mul_right 2 k), hk_div]
    have hsplit : Finset.range (2 * k + 1) =
        insert k (Finset.range k ∪ (Finset.Ioc k (2 * k))) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    have hmem : k ∉ Finset.range k ∪ Finset.Ioc k (2 * k) := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range k) (Finset.Ioc k (2 * k)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_range, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert hmem, Finset.sum_union hdisj]
    have hsym : ∑ i ∈ Finset.Ioc k (2 * k), S₂.coeff i * S₂.coeff (2 * k - i) =
        ∑ i ∈ Finset.range k, S₂.coeff i * S₂.coeff (2 * k - i) := by
      refine Finset.sum_bij (fun i _ => 2 * k - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj hij
        simp only [Finset.mem_Ioc] at hi hj
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨2 * k - j, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        rw [mul_comm, show 2 * k - (2 * k - i) = i by omega]
    rw [hsym, add_comm (S₂.coeff k * S₂.coeff (2 * k - k)), hadd_self, zero_add]
    have hmid : 2 * k - k = k := by omega
    rw [hmid]
    generalize S₂.coeff k = c
    fin_cases c <;> rfl
  · rw [if_neg hm]
    have hpart : Finset.range (m + 1) = Finset.range (m / 2 + 1) ∪ Finset.Ioc (m / 2) m := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (m / 2 + 1)) (Finset.Ioc (m / 2) m) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_range, Finset.mem_Ioc]; omega
    rw [hpart, Finset.sum_union hdisj]
    have hsym : ∑ i ∈ Finset.Ioc (m / 2) m, S₂.coeff i * S₂.coeff (m - i) =
        ∑ i ∈ Finset.range (m / 2 + 1), S₂.coeff i * S₂.coeff (m - i) := by
      refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj hij
        simp only [Finset.mem_Ioc] at hi hj
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨m - j, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        rw [mul_comm, show m - (m - i) = i by omega]
    rw [hsym, hadd_self]

open Classical in
private lemma S₂_add_sq_eq_J :
    S₂ + S₂ ^ 2 = PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0 := by
  ext n
  simp only [map_add, PowerSeries.coeff_mk]
  rw [S₂_sq_coeff]
  have hadd_self : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  by_cases hn2 : 2 ∣ n
  · rw [if_pos hn2]
    have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hn2)
    rw [if_neg (fun h => hnot_odd h.1)]
    by_cases hn0 : n = 0
    · subst hn0
      rw [Nat.zero_div, S₂_coeff 0]
      exact hadd_self _
    · obtain ⟨k, rfl⟩ := hn2
      have hdiv : 2 * k / 2 = k := by omega
      rw [hdiv, S₂_coeff (2 * k), S₂_coeff k]
      have heq_ex : (∃ a m : ℕ, Odd m ∧ 2 * k = 2 ^ a * m ^ 2) ↔
          (∃ a m : ℕ, Odd m ∧ k = 2 ^ a * m ^ 2) := by
        constructor
        · rintro ⟨a, m, hm, hmk⟩
          cases a with
          | zero =>
            have : Even (m ^ 2) := even_iff_two_dvd.mpr ⟨k, by simpa using hmk.symm⟩
            exact absurd (hm.pow) (Nat.not_odd_iff_even.mpr this)
          | succ a' =>
            refine ⟨a', m, hm, ?_⟩
            rw [pow_succ', mul_assoc] at hmk
            exact Nat.eq_of_mul_eq_mul_left (by decide) hmk
        · rintro ⟨a, m, hm, hkm⟩
          exact ⟨a + 1, m, hm, by rw [pow_succ', mul_assoc, hkm]⟩
      rw [heq_ex]
      exact hadd_self _
  · rw [if_neg hn2, add_zero, S₂_coeff n]
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hequiv : (∃ a k : ℕ, Odd k ∧ n = 2 ^ a * k ^ 2) ↔ (Odd n ∧ IsSquare n) := by
      constructor
      · rintro ⟨a, k, _, heq⟩
        cases a with
        | zero => exact ⟨hn_odd, ⟨k, by simpa [sq] using heq⟩⟩
        | succ a' =>
          exfalso
          apply hn2
          rw [heq, pow_succ', mul_assoc]
          exact dvd_mul_right _ _
      · rintro ⟨_, ⟨k, hk⟩⟩
        have hk_odd : Odd k := hn_odd.of_dvd_nat ⟨k, hk⟩
        exact ⟨0, k, hk_odd, by simpa [sq] using hk⟩
    by_cases h : Odd n ∧ IsSquare n
    · rw [if_pos h, if_pos (hequiv.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hequiv.mp h'))]

open Classical in
private lemma Δℤ_mod2_eq_J :
    Δℤ.map (Int.castRingHom (ZMod 2)) =
      PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0 := by
  rw [Δℤ_mod2_eq_S₂, S₂_add_sq_eq_J]

/- ## Part B: Integral Miller Expansion on ModularForm 𝒮ℒ (12 * r) -/

private lemma exists_integral_quot_of_delta_mul (gℤ : PowerSeries ℤ) (hℂ : PowerSeries ℂ)
    (hmul : gℤ.map (Int.castRingHom ℂ) = Δℤ.map (Int.castRingHom ℂ) * hℂ) :
    ∃ hℤ : PowerSeries ℤ, hℂ = hℤ.map (Int.castRingHom ℂ) := by
  have hcoeff : ∀ n : ℕ, ∃ z : ℤ, hℂ.coeff n = (z : ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hmn := congr_arg (fun s : PowerSeries ℂ => s.coeff (n + 1)) hmul
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmn
      have hsplit : Finset.range (n + 2) =
          insert 0 (insert 1 (Finset.Icc 2 (n + 1))) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hmn
      have h0 : (Δℤ.map (Int.castRingHom ℂ)).coeff 0 = 0 := by
        rw [PowerSeries.coeff_map, Δℤ_coeff_zero, map_zero]
      have h1 : (Δℤ.map (Int.castRingHom ℂ)).coeff 1 = 1 := by
        rw [PowerSeries.coeff_map, Δℤ_coeff_one, map_one]
      dsimp only at hmn
      rw [h0, zero_mul, zero_add, h1, one_mul, show n + 1 - 1 = n by omega] at hmn
      have hex : ∀ x ∈ Finset.Icc 2 (n + 1), ∃ z : ℤ, hℂ.coeff (n + 1 - x) = (z : ℂ) := by
        intro x hx
        simp only [Finset.mem_Icc] at hx
        exact ih (n + 1 - x) (by omega)
      let f (x : ℕ) : ℤ := if hx : x ∈ Finset.Icc 2 (n + 1) then Classical.choose (hex x hx) else 0
      have hf : ∀ x ∈ Finset.Icc 2 (n + 1), hℂ.coeff (n + 1 - x) = (f x : ℂ) := by
        intro x hx
        simp only [f, dif_pos hx]
        exact Classical.choose_spec (hex x hx)
      let S : ℤ := ∑ x ∈ Finset.Icc 2 (n + 1), Δℤ.coeff x * f x
      have hS : (∑ x ∈ Finset.Icc 2 (n + 1),
          (Δℤ.map (Int.castRingHom ℂ)).coeff x * hℂ.coeff (n + 1 - x)) = (S : ℂ) := by
        simp only [S, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [PowerSeries.coeff_map, eq_intCast, hf x hx]
      rw [hS] at hmn
      refine ⟨gℤ.coeff (n + 1) - S, ?_⟩
      push_cast
      linear_combination -hmn
  choose f hf using hcoeff
  refine ⟨PowerSeries.mk f, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast, hf n]

open Classical in
private theorem levelOne_mod2_mem_adjoin_J :
    ∀ (r : ℕ) (f : ModularForm 𝒮ℒ (12 * (r : ℤ))) (fℤ : PowerSeries ℤ),
      qExpansion 1 f = fℤ.map (Int.castRingHom ℂ) →
      ∃ A : Polynomial (ZMod 2), fℤ.map (Int.castRingHom (ZMod 2)) =
        Polynomial.aeval (PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0) A := by
  intro r
  induction r with
  | zero =>
    intro f fℤ hf
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
    have hf_eq : qExpansion 1 f = PowerSeries.C c := by
      have hc_fun : (f : ℍ → ℂ) = c • (1 : ℍ → ℂ) := by
        ext z; simp [hc]
      rw [show qExpansion 1 (f : ℍ → ℂ) = qExpansion 1 (c • (1 : ℍ → ℂ)) by rw [hc_fun]]
      rw [UpperHalfPlane.qExpansion_smul (by
        have h1 : ((1 : ModularForm 𝒮ℒ 0) : ℍ → ℂ) = 1 := ModularForm.one_coe_eq_one
        rw [← h1]
        exact ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL) c]
      rw [UpperHalfPlane.qExpansion_one, Algebra.smul_def, mul_one]
      rfl
    rw [hf_eq] at hf
    have hcoeff_zero : ∀ m : ℕ, 1 ≤ m → fℤ.coeff m = 0 := by
      intro m hm
      have h := congr_arg (fun s : PowerSeries ℂ => s.coeff m) hf
      rw [PowerSeries.coeff_map, PowerSeries.coeff_C, if_neg (by omega), eq_intCast] at h
      exact_mod_cast h.symm
    refine ⟨Polynomial.C (fℤ.coeff 0 : ZMod 2), ?_⟩
    ext m
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_smul,
      PowerSeries.coeff_one, PowerSeries.coeff_map, eq_intCast]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm, smul_zero, hcoeff_zero m (Nat.one_le_iff_ne_zero.mpr hm), Int.cast_zero]
  | succ r ih =>
    intro f fℤ hf
    let c : ℤ := fℤ.coeff 0
    let E4p : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) :=
      ModularForm.mcast (by push_cast; ring) (ModularForm.E₄.pow (3 * (r + 1)))
    let g : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) := f - (c : ℂ) • E4p
    let gℤ : PowerSeries ℤ := fℤ - PowerSeries.C c * E₄ℤ ^ (3 * (r + 1))
    have hqE4p : qExpansion 1 E4p = (E₄ℤ ^ (3 * (r + 1))).map (Int.castRingHom ℂ) := by
      dsimp [E4p]
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        E₄_qExpansion_eq, map_pow]
    have hqg : qExpansion 1 g = gℤ.map (Int.castRingHom ℂ) := by
      dsimp [g, gℤ]
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        hf, hqE4p, map_sub, map_mul, PowerSeries.map_C]
      congr 1
      ext m
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul, eq_intCast]
    have hgℤ0 : gℤ.coeff 0 = 0 := by
      have hE40 : (E₄ℤ ^ (3 * (r + 1))).coeff 0 = 1 := by
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, E₄ℤ, map_add, map_one, map_mul]
        have hA0 : PowerSeries.constantCoeff Aℤ = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, Aℤ_coeff]; simp
        simp [hA0]
      simp only [gℤ, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_C, c]
      simp only [← PowerSeries.coeff_zero_eq_constantCoeff, hE40, mul_one, sub_self]
    have hcusp : (qExpansion 1 g).coeff 0 = 0 := by
      rw [hqg, PowerSeries.coeff_map, hgℤ0, map_zero]
    let gf : CuspForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) := ModularForm.toCuspForm g hcusp
    let h' : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12) := CuspForm.discriminantEquiv gf
    let h : ModularForm 𝒮ℒ (12 * (r : ℤ)) := ModularForm.mcast (by push_cast; ring) h'
    have hmul : gℤ.map (Int.castRingHom ℂ) =
        Δℤ.map (Int.castRingHom ℂ) * qExpansion 1 h := by
      rw [← hqg, ← delta_qExpansion_eq,
        ModularForm.qExpansion_eq_qExpansion_discriminant_mul g hcusp]
      rfl
    obtain ⟨hℤ, hhℤ⟩ := exists_integral_quot_of_delta_mul gℤ (qExpansion 1 h) hmul
    obtain ⟨Q, hQ⟩ := ih h hℤ hhℤ
    have hgℤ_eq : gℤ = Δℤ * hℤ := by
      have hℂ_eq : gℤ.map (Int.castRingHom ℂ) = (Δℤ * hℤ).map (Int.castRingHom ℂ) := by
        rw [map_mul, ← hhℤ, hmul]
      ext m
      have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff m) hℂ_eq
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast] at hm
      exact_mod_cast hm
    have hfℤ_eq : fℤ = PowerSeries.C c * E₄ℤ ^ (3 * (r + 1)) + Δℤ * hℤ := by
      rw [← hgℤ_eq]; ring
    refine ⟨Polynomial.C (c : ZMod 2) + Polynomial.X * Q, ?_⟩
    rw [hfℤ_eq, map_add, map_mul, map_pow, PowerSeries.map_C, E₄ℤ_mod2, one_pow, mul_one,
      map_mul, Δℤ_mod2_eq_J, hQ, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl

/- ## Helper Matrices and Vieta Identity (outside PrimeSection) -/

private lemma coe_SL_toGL_apply (A : SL(2, ℤ)) (r c : Fin 2) :
    (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) r c : ℝ) :=
  rfl

private noncomputable def mkGL2Pos (a b c d : ℝ) (h : 0 < a * d - b * c) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)
    (by
      change Matrix.det (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0
      rw [Matrix.det_fin_two]
      simpa using h.ne')

private lemma mkGL2Pos_det_pos (a b c d : ℝ) (h : 0 < a * d - b * c) :
    0 < (mkGL2Pos a b c d h).det.val := by
  have hd : (mkGL2Pos a b c d h).det.val =
      Matrix.det (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  rw [hd, Matrix.det_fin_two]
  simpa using h

private lemma mkGL2Pos_coe (a b c d : ℝ) (h : 0 < a * d - b * c) :
    ((mkGL2Pos a b c d h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d] :=
  rfl

private lemma vieta_prod_sub {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (v : ι → R) (x : R) :
    (∏ i : ι, (x - v i)) = ∑ r ∈ Finset.range (Fintype.card ι + 1),
      (-1 : R) ^ r * (∑ s ∈ (Finset.univ : Finset ι).powersetCard r, ∏ i ∈ s, v i) *
        x ^ (Fintype.card ι - r) := by
  classical
  have hgen : ∀ (U : Finset ι),
      (∏ i ∈ U, (x - v i)) = ∑ r ∈ Finset.range (U.card + 1),
        (-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card - r) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      simp
    | @insert a U haU ih =>
      rw [Finset.prod_insert haU, ih, Finset.card_insert_of_notMem haU, sub_mul]
      have hx : x * ∑ r ∈ Finset.range (U.card + 1),
          (-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card - r) =
          ∑ r ∈ Finset.range (U.card + 1),
            (-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card + 1 - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrle : r ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [show U.card + 1 - r = (U.card - r) + 1 by omega, pow_succ']
        ring
      have hv : v a * ∑ r ∈ Finset.range (U.card + 1),
          (-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card - r) =
          -∑ r ∈ Finset.Icc 1 (U.card + 1),
            (-1 : R) ^ r * (∑ s ∈ (U.powersetCard (r - 1)).image (insert a), ∏ i ∈ s, v i) *
              x ^ (U.card + 1 - r) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro r₁ _ r₂ _ h; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr
          simp only [Finset.mem_range] at hr
          have hsub : r + 1 - 1 = r := by omega
          have hsub2 : U.card + 1 - (r + 1) = U.card - r := by omega
          rw [hsub, hsub2, Finset.sum_image (by
            intro s₁ hs₁ s₂ hs₂ heq
            have ha1 : a ∉ s₁ := fun ha => haU ((Finset.mem_powersetCard.mp hs₁).1 ha)
            have ha2 : a ∉ s₂ := fun ha => haU ((Finset.mem_powersetCard.mp hs₂).1 ha)
            ext y
            have hy := Finset.ext_iff.mp heq y
            simp only [Finset.mem_insert] at hy
            by_cases hya : y = a
            · subst hya; simp [ha1, ha2]
            · simpa [hya] using hy)]
          have hprod_sum : ∑ s ∈ U.powersetCard r, ∏ i ∈ insert a s, v i =
              v a * ∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs => ?_
            have ha : a ∉ s := fun ha => haU ((Finset.mem_powersetCard.mp hs).1 ha)
            exact Finset.prod_insert ha
          rw [hprod_sum, pow_succ]
          ring
      rw [hx, hv, sub_neg_eq_add]
      have hsplit_lhs : Finset.range (U.card + 1) = insert 0 (Finset.Icc 1 U.card) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hsplit_rhs : Finset.Icc 1 (U.card + 1) = insert (U.card + 1) (Finset.Icc 1 U.card) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit_full : Finset.range (U.card + 2) =
          insert 0 (insert (U.card + 1) (Finset.Icc 1 U.card)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit_lhs, Finset.sum_insert (by simp), hsplit_rhs,
        Finset.sum_insert (by simp), hsplit_full, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
      have h0 : (insert a U).powersetCard 0 = U.powersetCard 0 := by simp
      have hfull : (insert a U).powersetCard (U.card + 1) =
          (U.powersetCard U.card).image (insert a) := by
        have h1 : (insert a U).powersetCard (insert a U).card = {insert a U} := Finset.powersetCard_self _
        have h2 : U.powersetCard U.card = {U} := Finset.powersetCard_self _
        rw [Finset.card_insert_of_notMem haU] at h1
        rw [h1, h2, Finset.image_singleton]
      rw [h0, hfull]
      have hmid : ∑ r ∈ Finset.Icc 1 U.card,
          (-1 : R) ^ r * (∑ s ∈ (insert a U).powersetCard r, ∏ i ∈ s, v i) *
            x ^ (U.card + 1 - r) =
          ∑ r ∈ Finset.Icc 1 U.card,
            ((-1 : R) ^ r * (∑ s ∈ U.powersetCard r, ∏ i ∈ s, v i) * x ^ (U.card + 1 - r) +
              (-1 : R) ^ r * (∑ s ∈ (U.powersetCard (r - 1)).image (insert a), ∏ i ∈ s, v i) *
                x ^ (U.card + 1 - r)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_Icc] at hr
        have hpr : (insert a U).powersetCard r =
            U.powersetCard r ∪ (U.powersetCard (r - 1)).image (insert a) := by
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          rw [Nat.succ_sub_one]
          exact Finset.powersetCard_succ_insert haU r'
        have hdisj : Disjoint (U.powersetCard r) ((U.powersetCard (r - 1)).image (insert a)) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          rw [Finset.mem_powersetCard] at hs1
          rw [Finset.mem_image] at hs2
          obtain ⟨s', _, rfl⟩ := hs2
          exact haU (hs1.1 (Finset.mem_insert_self a s'))
        rw [hpr, Finset.sum_union hdisj]
        ring
      rw [hmid, Finset.sum_add_distrib, show U.card + 1 - 1 = U.card by omega]
      ring
  exact hgen Finset.univ

private lemma hasSum_comp_mul {α : Type*} [TopologicalSpace α] [AddCommMonoid α]
    (g : ℕ → α) (s : α) (k : ℕ) (hk : k ≠ 0) (hg : ∀ n, ¬ k ∣ n → g n = 0)
    (hm : HasSum (fun m => g (k * m)) s) : HasSum g s :=
  (mul_right_injective₀ hk).hasSum_iff (fun n hn => hg n (fun ⟨m, h⟩ => hn ⟨m, h.symm⟩)) |>.mp hm

private lemma qExpansion_eq_of_hasSum {h : ℝ} {f : ℍ → ℂ} {S : PowerSeries ℂ}
    (hh : 0 < h) (hfanalytic : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m : ℕ => S.coeff m • Periodic.qParam h τ ^ m) (f τ)) :
    qExpansion h f = S := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction hh hfanalytic hf).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (UpperHalfPlane.cuspFunction h f)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (qExpansion h f).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using hfanalytic.hasFPowerSeriesAt
  have heq := h1.eq_formalMultilinearSeries h2
  ext m
  have hm := congr_arg (FormalMultilinearSeries.coeff · m) heq
  simpa using hm.symm

/- ## Part C: Conjugates f_p, S/T Permutation Invariance, Elementary Symmetric Forms E_r -/

section PrimeSection

variable (p : ℕ) (hp : p.Prime)
include hp

private noncomputable def M_p (i : Option (Fin p)) : GL (Fin 2) ℝ :=
  match i with
  | none => mkGL2Pos (p : ℝ) 0 0 1 (by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith)
  | some b => mkGL2Pos 1 (b.val : ℝ) 0 (p : ℝ) (by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith)

private lemma M_p_det_pos (i : Option (Fin p)) : 0 < (M_p p hp i).det.val := by
  cases i with
  | none => exact mkGL2Pos_det_pos (p : ℝ) 0 0 1 (by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith)
  | some b => exact mkGL2Pos_det_pos 1 (b.val : ℝ) 0 (p : ℝ) (by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith)

private lemma M_p_1_0 (i : Option (Fin p)) : (M_p p hp i : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  cases i <;> rfl

private noncomputable def f_p (i : Option (Fin p)) : ℍ → ℂ :=
  (p : ℂ) • ((ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] (M_p p hp i))

private lemma f_p_holo (i : Option (Fin p)) : MDiff (f_p p hp i) :=
  (CuspForm.discriminant.holo'.slash (12 : ℤ) (M_p p hp i)).const_smul (p : ℂ)

private lemma f_p_isZeroAtImInfty (i : Option (Fin p)) : IsZeroAtImInfty (f_p p hp i) := by
  have hz : IsZeroAtImInfty ((ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] (M_p p hp i)) :=
    UpperHalfPlane.IsZeroAtImInfty.slash (12 : ℤ) (M_p_1_0 p hp i)
      ModularForm.discriminant_isZeroAtImInfty
  rw [IsZeroAtImInfty, ZeroAtFilter] at hz ⊢
  have hfun : (f_p p hp i) =
      fun x => (p : ℂ) * ((ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] M_p p hp i) x :=
    rfl
  rw [hfun]
  simpa only [mul_zero] using hz.const_mul (p : ℂ)

private lemma f_p_isBoundedAtImInfty (i : Option (Fin p)) :
    IsBoundedAtImInfty (f_p p hp i) :=
  (f_p_isZeroAtImInfty p hp i).boundedAtFilter

private def π_T : Option (Fin p) ≃ Option (Fin p) where
  toFun
    | none => none
    | some b => some (b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩)
  invFun
    | none => none
    | some b => some (b - ⟨1 % p, Nat.mod_lt 1 hp.pos⟩)
  left_inv x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    cases x with
    | none => rfl
    | some b => exact congrArg some (add_sub_cancel_right b _)
  right_inv x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    cases x with
    | none => rfl
    | some b => exact congrArg some (sub_add_cancel b _)

private lemma SL_slash_f_p_eq (i j : Option (Fin p)) (γ A : SL(2, ℤ))
    (hmat : M_p p hp i * (γ : GL (Fin 2) ℝ) = (A : GL (Fin 2) ℝ) * M_p p hp j) :
    (f_p p hp i) ∣[(12 : ℤ)] γ = f_p p hp j := by
  have hA : ((ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] (A : GL (Fin 2) ℝ)) =
      ModularForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' _ ⟨A, rfl⟩
  rw [f_p, f_p, SL_smul_slash, SL_slash, ← SlashAction.slash_mul, hmat, SlashAction.slash_mul, hA]

private lemma M_p_mul_T (i : Option (Fin p)) :
    ∃ A : SL(2, ℤ),
      M_p p hp i * (ModularGroup.T : GL (Fin 2) ℝ) =
        (A : GL (Fin 2) ℝ) * M_p p hp (π_T p hp i) := by
  have helper_T (k : ℤ) :
      ∃ A : SL(2, ℤ), (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] :=
    ⟨⟨(!![1, k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ), by
      change Matrix.det (!![1, k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1
      rw [Matrix.det_fin_two]
      simp⟩, rfl⟩
  have hT_mat : ((ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 1; 0, 1] := by
    ext r c
    rw [coe_SL_toGL_apply]
    fin_cases r <;> fin_cases c <;> simp [ModularGroup.T]
  cases i with
  | none =>
    obtain ⟨A, hA⟩ := helper_T (p : ℤ)
    refine ⟨A, Units.ext (Matrix.ext fun r c => ?_)⟩
    change ((M_p p hp none : Matrix (Fin 2) (Fin 2) ℝ) *
        ((ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
      (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (M_p p hp (π_T p hp none) : Matrix (Fin 2) (Fin 2) ℝ)) r c
    have hAr : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(1 : ℝ), (p : ℝ); 0, 1] := by
      ext a b
      rw [coe_SL_toGL_apply, hA]
      fin_cases a <;> fin_cases b <;> simp
    rw [hT_mat, hAr]
    have hπ : π_T p hp none = none := rfl
    rw [hπ, M_p, mkGL2Pos_coe]
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  | some b =>
    let k : ℕ := (b.val + 1) / p
    obtain ⟨A, hA⟩ := helper_T (k : ℤ)
    refine ⟨A, Units.ext (Matrix.ext fun r c => ?_)⟩
    change ((M_p p hp (some b) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
      (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (M_p p hp (π_T p hp (some b)) : Matrix (Fin 2) (Fin 2) ℝ)) r c
    have hAr : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(1 : ℝ), (k : ℝ); 0, 1] := by
      ext a b'
      rw [coe_SL_toGL_apply, hA]
      fin_cases a <;> fin_cases b' <;> simp
    have hmod_eq : b.val + 1 = k * p + (b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩).val := by
      have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
      have hfin : (b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩).val = (b.val + 1 % p) % p := rfl
      rw [hfin, h1p]
      have hdiv := Nat.div_add_mod (b.val + 1) p
      rw [mul_comm p] at hdiv
      exact hdiv.symm
    have hmod_real : (b.val : ℝ) + 1 = (k : ℝ) * (p : ℝ) +
        ((b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩).val : ℝ) := by
      exact_mod_cast hmod_eq
    have hπ : π_T p hp (some b) = some (b + ⟨1 % p, Nat.mod_lt 1 hp.pos⟩) := rfl
    rw [hT_mat, hAr, hπ, M_p, mkGL2Pos_coe, M_p, mkGL2Pos_coe]
    (fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]); linarith

private lemma f_p_T_action (i : Option (Fin p)) :
    (f_p p hp i) ∣[(12 : ℤ)] ModularGroup.T = f_p p hp (π_T p hp i) := by
  obtain ⟨A, hA⟩ := M_p_mul_T p hp i
  exact SL_slash_f_p_eq p hp i (π_T p hp i) ModularGroup.T A hA

private noncomputable def π_S_fun : Option (Fin p) → Option (Fin p)
  | none => some ⟨0, hp.pos⟩
  | some b =>
    if b.val = 0 then none
    else
      let _ : Fact p.Prime := ⟨hp⟩
      some ⟨(-(b.val : ZMod p)⁻¹).val, ZMod.val_lt _⟩

private lemma π_S_involutive : Function.Involutive (π_S_fun p hp) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro x
  cases x with
  | none =>
    simp [π_S_fun]
  | some b =>
    by_cases hb : b.val = 0
    · simp only [π_S_fun, hb, ↓reduceIte]
      congr 1
      exact Fin.ext hb.symm
    · simp only [π_S_fun, hb, ↓reduceIte]
      have hb_ne : (b.val : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ b.val := (ZMod.natCast_eq_zero_iff b.val p).mp h
        exact hb (Nat.eq_zero_of_dvd_of_lt hdvd b.isLt)
      have hcinv_ne : (-(b.val : ZMod p)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb_ne)
      have hc0 : (-(b.val : ZMod p)⁻¹).val ≠ 0 := by
        intro h0
        apply hcinv_ne
        rw [← ZMod.natCast_zmod_val (-(b.val : ZMod p)⁻¹), h0, Nat.cast_zero]
      simp only [hc0, ↓reduceIte]
      congr 1
      apply Fin.ext
      change (-(((-(b.val : ZMod p)⁻¹).val : ℕ) : ZMod p)⁻¹).val = b.val
      rw [ZMod.natCast_zmod_val, inv_neg, neg_neg, inv_inv, ZMod.val_natCast,
        Nat.mod_eq_of_lt b.isLt]

private noncomputable def π_S : Option (Fin p) ≃ Option (Fin p) :=
  (π_S_involutive p hp).toPerm (π_S_fun p hp)

private lemma M_p_mul_S (i : Option (Fin p)) :
    ∃ A : SL(2, ℤ),
      M_p p hp i * (ModularGroup.S : GL (Fin 2) ℝ) =
        (A : GL (Fin 2) ℝ) * M_p p hp (π_S p hp i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hS_mat : ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -1; 1, 0] := by
    ext a b
    rw [coe_SL_toGL_apply]
    fin_cases a <;> fin_cases b <;> simp [ModularGroup.S]
  cases i with
  | none =>
    refine ⟨ModularGroup.S, Units.ext (Matrix.ext fun r c => ?_)⟩
    change ((M_p p hp none : Matrix (Fin 2) (Fin 2) ℝ) *
        ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
      (((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (M_p p hp (π_S p hp none) : Matrix (Fin 2) (Fin 2) ℝ)) r c
    have hπ : π_S p hp none = some ⟨0, hp.pos⟩ := rfl
    rw [hπ, hS_mat, M_p, mkGL2Pos_coe, M_p, mkGL2Pos_coe]
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  | some b =>
    by_cases hb : b.val = 0
    · refine ⟨ModularGroup.S, Units.ext (Matrix.ext fun r c => ?_)⟩
      change ((M_p p hp (some b) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r c =
        (((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (M_p p hp (π_S p hp (some b)) : Matrix (Fin 2) (Fin 2) ℝ)) r c
      have hπ : π_S p hp (some b) = none := by
        simp [π_S, Function.Involutive.toPerm, π_S_fun, hb]
      rw [hπ, hS_mat, M_p, mkGL2Pos_coe, M_p, mkGL2Pos_coe, hb]
      fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · let c_fin : Fin p := ⟨(-(b.val : ZMod p)⁻¹).val, ZMod.val_lt _⟩
      have hπ : π_S p hp (some b) = some c_fin := by
        simp [π_S, Function.Involutive.toPerm, π_S_fun, hb, c_fin]
      have hb_ne : (b.val : ZMod p) ≠ 0 := by
        intro h
        exact hb (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff b.val p).mp h) b.isLt)
      have hz : ((b.val * c_fin.val + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        change (b.val : ZMod p) * (-(b.val : ZMod p)⁻¹).val + 1 = 0
        rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hb_ne]
        ring
      have hdvd : p ∣ b.val * c_fin.val + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hz
      let k : ℕ := (b.val * c_fin.val + 1) / p
      have hk : b.val * c_fin.val + 1 = k * p := by
        exact (Nat.div_mul_cancel hdvd).symm
      have hk_int : (k : ℤ) * (p : ℤ) - (b.val : ℤ) * (c_fin.val : ℤ) = 1 := by
        have hk' : (b.val : ℤ) * (c_fin.val : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
        linarith
      let A : SL(2, ℤ) := ⟨(!![(b.val : ℤ), -(k : ℤ); (p : ℤ), -(c_fin.val : ℤ)] :
        Matrix (Fin 2) (Fin 2) ℤ), by
        change Matrix.det (!![(b.val : ℤ), -(k : ℤ); (p : ℤ), -(c_fin.val : ℤ)] :
          Matrix (Fin 2) (Fin 2) ℤ) = 1
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith⟩
      refine ⟨A, Units.ext (Matrix.ext fun r' c' => ?_)⟩
      change ((M_p p hp (some b) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) r' c' =
        (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (M_p p hp (π_S p hp (some b)) : Matrix (Fin 2) (Fin 2) ℝ)) r' c'
      have hAr : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          !![(b.val : ℝ), -(k : ℝ); (p : ℝ), -(c_fin.val : ℝ)] := by
        ext x y
        rw [coe_SL_toGL_apply]
        fin_cases x <;> fin_cases y <;> simp [A]
      have hk_real : (b.val : ℝ) * (c_fin.val : ℝ) - (k : ℝ) * (p : ℝ) = -1 := by
        exact_mod_cast (show (b.val : ℤ) * (c_fin.val : ℤ) - (k : ℤ) * (p : ℤ) = -1 by linarith)
      rw [hπ, hS_mat, hAr, M_p, mkGL2Pos_coe, M_p, mkGL2Pos_coe]
      fin_cases r' <;> fin_cases c' <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma f_p_S_action (i : Option (Fin p)) :
    (f_p p hp i) ∣[(12 : ℤ)] ModularGroup.S = f_p p hp (π_S p hp i) := by
  obtain ⟨A, hA⟩ := M_p_mul_S p hp i
  exact SL_slash_f_p_eq p hp i (π_S p hp i) ModularGroup.S A hA

private noncomputable def eFun (r : ℕ) (τ : ℍ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r, ∏ i ∈ s, f_p p hp i τ

private lemma prod_slash_SL (s : Finset (Option (Fin p))) (γ : SL(2, ℤ))
    (π : Option (Fin p) ≃ Option (Fin p))
    (hact : ∀ i, (f_p p hp i) ∣[(12 : ℤ)] γ = f_p p hp (π i)) :
    (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) ∣[(12 * (s.card : ℤ))] γ =
      fun τ : ℍ => ∏ i ∈ s, f_p p hp (π i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Finset.prod_empty]
    exact ModularForm.is_invariant_one γ
  | @insert a s has ih =>
    have hcard : (12 : ℤ) * ((insert a s).card : ℤ) = (12 : ℤ) + (12 * (s.card : ℤ)) := by
      rw [Finset.card_insert_of_notMem has, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcard]
    have hfun : (fun τ : ℍ => ∏ i ∈ insert a s, f_p p hp i τ) =
        (f_p p hp a) * (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) := by
      ext τ; simp [Finset.prod_insert has]
    rw [hfun, SL_slash, ModularForm.mul_slash]
    have hdet : |((γ : GL (Fin 2) ℝ).det : ℝ)| = 1 := by
      change |((Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val)| = 1
      simp
    rw [hdet, one_smul, ← SL_slash, ← SL_slash, hact a, ih]
    ext τ
    simp [Finset.prod_insert has]

private lemma eFun_slash_SL (r : ℕ) (γ : SL(2, ℤ))
    (π : Option (Fin p) ≃ Option (Fin p))
    (hact : ∀ i, (f_p p hp i) ∣[(12 : ℤ)] γ = f_p p hp (π i)) :
    (eFun p hp r) ∣[(12 * (r : ℤ))] γ = eFun p hp r := by
  ext τ
  have hsum_eq : eFun p hp r =
      ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r,
        (fun x : ℍ => ∏ i ∈ s, f_p p hp i x) := by
    ext x; simp [eFun]
  rw [hsum_eq, SlashAction.sum_slash]
  simp only [Finset.sum_apply]
  trans ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r,
      ∏ i ∈ s, f_p p hp (π i) τ
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hsc : s.card = r := (Finset.mem_powersetCard.mp hs).2
    have hps := congr_fun (prod_slash_SL p hp s γ π hact) τ
    simpa [hsc] using hps
  · refine Finset.sum_bij (fun s _ => s.map π.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.subset_univ _, by simp [hs.2]⟩
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective π.toEmbedding h
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t.map π.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [ht.2]⟩, ?_⟩
      ext x; simp
    · intro s _; simp

private lemma eFun_holo (r : ℕ) : MDiff (eFun p hp r) := by
  classical
  have hprod : ∀ s : Finset (Option (Fin p)), MDiff (fun x : ℍ => ∏ i ∈ s, f_p p hp i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact fun _ => mdifferentiableAt_const
    | @insert a s has ih =>
      have hfun : (fun x : ℍ => ∏ i ∈ insert a s, f_p p hp i x) =
          (f_p p hp a) * (fun x : ℍ => ∏ i ∈ s, f_p p hp i x) := by
        ext x; simp [Finset.prod_insert has]
      rw [hfun]
      exact fun τ => (f_p_holo p hp a τ).mul (ih τ)
  have hsum : ∀ S : Finset (Finset (Option (Fin p))),
      MDiff (fun x : ℍ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i x) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact fun _ => mdifferentiableAt_const
    | @insert a S haS ih =>
      have hfun : (fun x : ℍ => ∑ s ∈ insert a S, ∏ i ∈ s, f_p p hp i x) =
          (fun x : ℍ => ∏ i ∈ a, f_p p hp i x) + (fun x : ℍ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i x) := by
        ext x; simp [Finset.sum_insert haS]
      rw [hfun]
      exact fun τ => (hprod a τ).add (ih τ)
  exact hsum _

private lemma eFun_isBoundedAtImInfty (r : ℕ) : IsBoundedAtImInfty (eFun p hp r) := by
  have hprod : ∀ s : Finset (Option (Fin p)),
      IsBoundedAtImInfty (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact const_boundedAtFilter atImInfty 1
    | @insert a s has ih =>
      have hfun : (fun τ : ℍ => ∏ i ∈ insert a s, f_p p hp i τ) =
          (f_p p hp a) * (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) := by
        ext τ; simp [Finset.prod_insert has]
      rw [hfun]
      exact (f_p_isBoundedAtImInfty p hp a).mul ih
  have hsum : ∀ (S : Finset (Finset (Option (Fin p)))),
      IsBoundedAtImInfty (fun τ : ℍ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact const_boundedAtFilter atImInfty 0
    | @insert a S haS ih =>
      have hfun : (fun τ : ℍ => ∑ s ∈ insert a S, ∏ i ∈ s, f_p p hp i τ) =
          (fun τ : ℍ => ∏ i ∈ a, f_p p hp i τ) +
            (fun τ : ℍ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ) := by
        ext τ; simp [Finset.sum_insert haS]
      rw [hfun]
      exact (hprod a).add ih
  exact hsum _

private noncomputable def E_r (r : ℕ) : ModularForm 𝒮ℒ (12 * (r : ℤ)) where
  toFun := eFun p hp r
  slash_action_eq' _ hγ := by
    obtain ⟨γ, rfl⟩ := hγ
    exact slash_action_generators_SL2Z
      (eFun_slash_SL p hp r ModularGroup.S (π_S p hp) (f_p_S_action p hp))
      (eFun_slash_SL p hp r ModularGroup.T (π_T p hp) (f_p_T_action p hp)) γ
  holo' := eFun_holo p hp r
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z
      (eFun_slash_SL p hp r ModularGroup.S (π_S p hp) (f_p_S_action p hp))
      (eFun_slash_SL p hp r ModularGroup.T (π_T p hp) (f_p_T_action p hp)) γ]
    exact eFun_isBoundedAtImInfty p hp r

private lemma E_r_zero : (E_r p hp 0 : ℍ → ℂ) = 1 := by
  ext τ
  change eFun p hp 0 τ = 1
  simp [eFun]

/- ## Part D: Period-p q-expansions & Integrality of qExpansion 1 (E_r) -/

private lemma M_p_none_smul (τ : ℍ) : ((M_p p hp none • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  rw [coe_smul_of_det_pos (M_p_det_pos p hp none)]
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, M_p, mkGL2Pos_coe]
  simp

private lemma M_p_some_smul (b : Fin p) (τ : ℍ) :
    ((M_p p hp (some b) • τ : ℍ) : ℂ) = ((τ : ℂ) + (b.val : ℂ)) / (p : ℂ) := by
  rw [coe_smul_of_det_pos (M_p_det_pos p hp (some b))]
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, M_p, mkGL2Pos_coe]
  simp

private lemma f_p_none_apply (τ : ℍ) :
    f_p p hp none τ = (p : ℂ) ^ 12 * ModularForm.discriminant (M_p p hp none • τ) := by
  rw [f_p, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply]
  have hdet : |(M_p p hp none).det.val| = (p : ℝ) := by
    rw [abs_of_pos (M_p_det_pos p hp none)]
    change Matrix.det (!![(p : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = p
    rw [Matrix.det_fin_two]
    simp
  have hpos : 0 < ((M_p p hp none : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det :=
    M_p_det_pos p hp none
  have hσ : ∀ x : ℂ, UpperHalfPlane.σ (M_p p hp none) x = x := fun x => by
    simp [UpperHalfPlane.σ, hpos]
  have hdenom : UpperHalfPlane.denom (M_p p hp none) τ = 1 := by
    rw [UpperHalfPlane.denom, M_p, mkGL2Pos_coe]
    simp
  rw [hσ, hdet, hdenom, one_zpow, mul_one]
  have hp11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ 11 := by
    rw [show (12 : ℤ) - 1 = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.ofReal_natCast]
  rw [hp11]
  ring

private lemma f_p_some_apply (b : Fin p) (τ : ℍ) :
    f_p p hp (some b) τ = ModularForm.discriminant (M_p p hp (some b) • τ) := by
  rw [f_p, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply]
  have hdet : |(M_p p hp (some b)).det.val| = (p : ℝ) := by
    rw [abs_of_pos (M_p_det_pos p hp (some b))]
    change Matrix.det (!![1, (b.val : ℝ); 0, (p : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) = p
    rw [Matrix.det_fin_two]
    simp
  have hpos : 0 < ((M_p p hp (some b) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det :=
    M_p_det_pos p hp (some b)
  have hσ : ∀ x : ℂ, UpperHalfPlane.σ (M_p p hp (some b)) x = x := fun x => by
    simp [UpperHalfPlane.σ, hpos]
  have hdenom : UpperHalfPlane.denom (M_p p hp (some b)) τ = (p : ℂ) := by
    rw [UpperHalfPlane.denom, M_p, mkGL2Pos_coe]
    simp
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hσ, hdet, hdenom]
  have hp11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ 11 := by
    rw [show (12 : ℤ) - 1 = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.ofReal_natCast]
  have hp12 : (p : ℂ) ^ (-(12 : ℤ)) = ((p : ℂ) ^ 12)⁻¹ := by
    rw [show -(12 : ℤ) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  rw [hp11, hp12]
  field_simp [hpne]

private noncomputable def ζ_p : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma ζ_p_pow_p : ζ_p p ^ p = 1 := by
  rw [ζ_p, ← Complex.exp_nat_mul]
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [mul_div_cancel₀ _ hpne, Complex.exp_two_pi_mul_I]

private lemma ζ_p_pow_eq_one_iff (d : ℕ) : ζ_p p ^ d = 1 ↔ p ∣ d := by
  rw [ζ_p, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmul : (d : ℂ) * (2 * Real.pi * Complex.I) =
        (n : ℤ) * (p : ℂ) * (2 * Real.pi * Complex.I) := by
      have h' := congr_arg (· * (p : ℂ)) hn
      rw [mul_assoc, div_mul_cancel₀ _ hpne] at h'
      rw [h']
      ring
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcn : (d : ℂ) = (n : ℤ) * (p : ℂ) := mul_right_cancel₀ hpi hmul
    have hzn : (d : ℤ) = n * (p : ℤ) := by exact_mod_cast hcn
    have hzdvd : (p : ℤ) ∣ (d : ℤ) := ⟨n, by linarith⟩
    exact Int.natCast_dvd_natCast.mp hzdvd
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    push_cast
    have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hpne]

private lemma f_p_periodic (i : Option (Fin p)) :
    Function.Periodic (f_p p hp i ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
  intro z
  change f_p p hp i (UpperHalfPlane.ofComplex (z + ((p : ℝ) : ℂ))) =
    f_p p hp i (UpperHalfPlane.ofComplex z)
  by_cases hz : 0 < z.im
  · have hzp : 0 < (z + (p : ℝ)).im := by simp [hz]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hzp]
    have hdel : ∀ k : ℕ, ∀ w w' : ℍ, (w' : ℂ) = (w : ℂ) + (k : ℂ) →
        ModularForm.discriminant w' = ModularForm.discriminant w := by
      intro k w w' hww'
      have hq : Periodic.qParam (1 : ℝ) w' = Periodic.qParam (1 : ℝ) w := by
        simp only [Periodic.qParam, Complex.ofReal_one, div_one, hww', mul_add, Complex.exp_add]
        have he : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
          rw [show (2 * Real.pi * Complex.I * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
          exact Complex.exp_nat_mul_two_pi_mul_I k
        rw [he, mul_one]
      have hs1 := delta_hasSum w
      have hs2 := delta_hasSum w'
      simp_rw [hq] at hs2
      exact hs2.unique hs1
    cases i with
    | none =>
      rw [f_p_none_apply, f_p_none_apply]
      refine congrArg ((p : ℂ) ^ 12 * ·) (hdel (p ^ 2) _ _ ?_)
      rw [M_p_none_smul, M_p_none_smul]
      change (p : ℂ) * (z + ((p : ℝ) : ℂ)) = (p : ℂ) * z + ((p ^ 2 : ℕ) : ℂ)
      push_cast
      ring
    | some b =>
      rw [f_p_some_apply, f_p_some_apply]
      refine hdel 1 _ _ ?_
      rw [M_p_some_smul, M_p_some_smul]
      change (z + ((p : ℝ) : ℂ) + (b.val : ℂ)) / (p : ℂ) =
        (z + (b.val : ℂ)) / (p : ℂ) + ((1 : ℕ) : ℂ)
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast
      field_simp [hpne]
      ring
  · have hzp : ¬ 0 < (z + (p : ℝ)).im := by simp [hz]
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hzp)]

private lemma f_p_analytic (i : Option (Fin p)) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (f_p p hp i)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos)
    (f_p_periodic p hp i) (f_p_holo p hp i) (f_p_isBoundedAtImInfty p hp i)

private lemma qParam_one_eq_qParam_p_pow (τ : ℍ) :
    Periodic.qParam (1 : ℝ) τ = Periodic.qParam (p : ℝ) τ ^ p := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_natCast,
    ← Complex.exp_nat_mul]
  congr 1
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hpne]

private lemma f_p_none_qExpansion :
    qExpansion (p : ℝ) (f_p p hp none) =
      ((p : ℂ) ^ 12) • ((Δℤ.map (Int.castRingHom ℂ)).expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)) := by
  let S : PowerSeries ℂ :=
    ((p : ℂ) ^ 12) • ((Δℤ.map (Int.castRingHom ℂ)).expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => S.coeff n • Periodic.qParam (p : ℝ) τ ^ n) (f_p p hp none τ) := by
    intro τ
    have hd := (delta_hasSum (M_p p hp none • τ)).mul_left ((p : ℂ) ^ 12)
    rw [← f_p_none_apply p hp τ] at hd
    have hq : Periodic.qParam (1 : ℝ) ((M_p p hp none • τ : ℍ) : ℂ) =
        Periodic.qParam (p : ℝ) τ ^ (p ^ 2) := by
      rw [M_p_none_smul]
      simp only [Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_natCast,
        ← Complex.exp_nat_mul]
      congr 1
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast
      field_simp [hpne]
    refine hasSum_comp_mul _ (f_p p hp none τ) (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ?_ ?_
    · intro n hndvd
      simp [S, PowerSeries.coeff_expand_of_not_dvd (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hndvd]
    · refine hd.congr_fun fun m => ?_
      simp only [S, PowerSeries.coeff_smul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map,
        eq_intCast, smul_eq_mul, hq, ← pow_mul]
      ring
  exact qExpansion_eq_of_hasSum (by exact_mod_cast hp.pos) (f_p_analytic p hp none) hsum

private lemma f_p_some_qExpansion (b : Fin p) :
    qExpansion (p : ℝ) (f_p p hp (some b)) =
      PowerSeries.mk fun n => (Δℤ.coeff n : ℂ) * ζ_p p ^ (b.val * n) := by
  let S : PowerSeries ℂ := PowerSeries.mk fun n => (Δℤ.coeff n : ℂ) * ζ_p p ^ (b.val * n)
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => S.coeff n • Periodic.qParam (p : ℝ) τ ^ n)
      (f_p p hp (some b) τ) := by
    intro τ
    have hd := delta_hasSum (M_p p hp (some b) • τ)
    rw [← f_p_some_apply p hp b τ] at hd
    have hq : Periodic.qParam (1 : ℝ) ((M_p p hp (some b) • τ : ℍ) : ℂ) =
        Periodic.qParam (p : ℝ) τ * ζ_p p ^ b.val := by
      rw [M_p_some_smul]
      simp only [Periodic.qParam, ζ_p, Complex.ofReal_one, div_one, Complex.ofReal_natCast,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hpne]
    refine hd.congr_fun fun n => ?_
    simp only [S, PowerSeries.coeff_mk, smul_eq_mul, hq, mul_pow, ← pow_mul]
    ring
  exact qExpansion_eq_of_hasSum (by exact_mod_cast hp.pos) (f_p_analytic p hp (some b)) hsum

private lemma E_r_qExpansion_p_eq_expand (r : ℕ) :
    qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) = (qExpansion 1 (E_r p hp r : ℍ → ℂ)).expand p hp.ne_zero := by
  have hc : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  have hper1 : Function.Periodic ((E_r p hp r : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (E_r p hp r) one_mem_strictPeriods_SL
  have hperp : Function.Periodic ((E_r p hp r : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
    simpa [nsmul_eq_mul, mul_one] using hper1.nsmul p
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (E_r p hp r : ℍ → ℂ)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hperp
      (E_r p hp r).holo' (ModularFormClass.bdd_at_infty (E_r p hp r))
  let S : PowerSeries ℂ := (qExpansion 1 (E_r p hp r : ℍ → ℂ)).expand p hp.ne_zero
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => S.coeff n • Periodic.qParam (p : ℝ) τ ^ n) (E_r p hp r τ) := by
    intro τ
    have h1 := UpperHalfPlane.hasSum_qExpansion one_pos hper1 (E_r p hp r).holo'
      (ModularFormClass.bdd_at_infty (E_r p hp r)) τ
    refine hasSum_comp_mul _ (E_r p hp r τ) p hp.ne_zero ?_ ?_
    · intro n hndvd
      rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hndvd, zero_smul]
    · refine h1.congr_fun fun m => ?_
      rw [PowerSeries.coeff_expand_mul, qParam_one_eq_qParam_p_pow p hp τ, ← pow_mul]
  exact qExpansion_eq_of_hasSum (by exact_mod_cast hp.pos) han hsum

private lemma E_r_qExpansion_p_eq_sum_prod (r : ℕ) :
    qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) =
      ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r,
        ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp i) := by
  have han_prod : ∀ s : Finset (Option (Fin p)),
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (fun τ => ∏ i ∈ s, f_p p hp i τ)) 0 ∧
      qExpansion (p : ℝ) (fun τ => ∏ i ∈ s, f_p p hp i τ) =
        ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      constructor
      · have hp1 : Function.Periodic ((1 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
          intro z; rfl
        have hb1 : IsBoundedAtImInfty (1 : ℍ → ℂ) := const_boundedAtFilter atImInfty 1
        have hm1 : MDiff (1 : ℍ → ℂ) := fun _ => mdifferentiableAt_const
        exact UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hp1 hm1 hb1
      · exact UpperHalfPlane.qExpansion_one (p : ℝ)
    | @insert a s has ih =>
      have hfun : (fun τ : ℍ => ∏ i ∈ insert a s, f_p p hp i τ) =
          (f_p p hp a) * (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ) := by
        ext τ; simp [Finset.prod_insert has]
      rw [hfun]
      have hmul_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ)
          ((f_p p hp a) * (fun τ : ℍ => ∏ i ∈ s, f_p p hp i τ))) 0 := by
        rw [UpperHalfPlane.cuspFunction_mul (f_p_analytic p hp a).continuousAt ih.1.continuousAt]
        exact (f_p_analytic p hp a).mul ih.1
      refine ⟨hmul_an, ?_⟩
      rw [UpperHalfPlane.qExpansion_mul (f_p_analytic p hp a) ih.1, ih.2, Finset.prod_insert has]
  have han_sum : ∀ S : Finset (Finset (Option (Fin p))),
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ) (fun τ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ)) 0 ∧
      qExpansion (p : ℝ) (fun τ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ) =
        ∑ s ∈ S, ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp i) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      constructor
      · have hp0 : Function.Periodic ((0 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
          intro z; rfl
        have hb0 : IsBoundedAtImInfty (0 : ℍ → ℂ) := const_boundedAtFilter atImInfty 0
        have hm0 : MDiff (0 : ℍ → ℂ) := fun _ => mdifferentiableAt_const
        exact UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hp.pos) hp0 hm0 hb0
      · exact UpperHalfPlane.qExpansion_zero (p : ℝ)
    | @insert a S haS ih =>
      have hfun : (fun τ : ℍ => ∑ s ∈ insert a S, ∏ i ∈ s, f_p p hp i τ) =
          (fun τ => ∏ i ∈ a, f_p p hp i τ) + (fun τ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ) := by
        ext τ; simp [Finset.sum_insert haS]
      rw [hfun]
      have hadd_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (p : ℝ)
          ((fun τ => ∏ i ∈ a, f_p p hp i τ) + (fun τ => ∑ s ∈ S, ∏ i ∈ s, f_p p hp i τ))) 0 := by
        rw [UpperHalfPlane.cuspFunction_add (han_prod a).1.continuousAt ih.1.continuousAt]
        exact (han_prod a).1.add ih.1
      refine ⟨hadd_an, ?_⟩
      rw [UpperHalfPlane.qExpansion_add (han_prod a).1 ih.1, (han_prod a).2, ih.2,
        Finset.sum_insert haS]
  have he_eq : (E_r p hp r : ℍ → ℂ) =
      fun τ => ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r, ∏ i ∈ s, f_p p hp i τ := by
    ext τ; rfl
  rw [he_eq]
  exact (han_sum _).2

private noncomputable def G_p (i : Option (Fin p)) : PowerSeries (Polynomial ℤ) :=
  match i with
  | none => PowerSeries.C (Polynomial.C ((p : ℤ) ^ 12)) *
      ((Δℤ.map (Polynomial.C : ℤ →+* Polynomial ℤ)).expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero))
  | some b => PowerSeries.mk fun n =>
      Polynomial.C (Δℤ.coeff n) * (Polynomial.X : Polynomial ℤ) ^ (b.val * n)

private noncomputable def Φ_r (r : ℕ) : PowerSeries (Polynomial ℤ) :=
  ∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r, ∏ i ∈ s, G_p p hp i

private lemma G_p_eval (u : ℕ) (i : Option (Fin p)) :
    (G_p p hp i).map (Polynomial.aeval (ζ_p p ^ u)).toRingHom =
      qExpansion (p : ℝ) (f_p p hp (match i with
        | none => none
        | some b => some ⟨(u * b.val) % p, Nat.mod_lt _ hp.pos⟩)) := by
  cases i with
  | none =>
    rw [f_p_none_qExpansion p hp]
    dsimp [G_p]
    rw [map_mul, PowerSeries.map_C, PowerSeries.map_expand]
    ext m
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul, RingHom.coe_coe,
      eq_intCast, Int.cast_pow, Int.cast_natCast, PowerSeries.coeff_expand, PowerSeries.coeff_map]
    split_ifs <;> simp
  | some b =>
    rw [f_p_some_qExpansion p hp]
    ext m
    simp only [G_p, PowerSeries.coeff_map, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    congr 1
    rw [← pow_mul]
    have hdiv := Nat.div_add_mod (u * b.val) p
    set q := (u * b.val) / p
    set r := (u * b.val) % p
    have hmul : u * b.val * m = p * (q * m) + r * m := by
      calc u * b.val * m = (p * q + r) * m := by rw [hdiv]
        _ = p * (q * m) + r * m := by ring
    rw [← mul_assoc, hmul, pow_add, pow_mul, ζ_p_pow_p p hp, one_pow, one_mul]

private lemma Φ_r_eval (r u : ℕ) (hu1 : 1 ≤ u) (hup : u < p) :
    (Φ_r p hp r).map (Polynomial.aeval (ζ_p p ^ u)).toRingHom =
      qExpansion (p : ℝ) (E_r p hp r : ℍ → ℂ) := by
  rw [Φ_r, E_r_qExpansion_p_eq_sum_prod p hp r, map_sum]
  let mulFin : Fin p ≃ Fin p :=
    let _ : Fact p.Prime := ⟨hp⟩
    have hu_nz : (u : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ u := (ZMod.natCast_eq_zero_iff u p).mp h
      exact absurd (Nat.le_of_dvd hu1 hdvd) (not_le_of_gt hup)
    { toFun := fun b => ⟨(u * b.val) % p, Nat.mod_lt _ hp.pos⟩
      invFun := fun b => ⟨((u : ZMod p)⁻¹.val * b.val) % p, Nat.mod_lt _ hp.pos⟩
      left_inv := fun b => by
        ext
        change ((u : ZMod p)⁻¹.val * ((u * b.val) % p)) % p = b.val
        have h : (((u : ZMod p)⁻¹.val * ((u * b.val) % p) : ℕ) : ZMod p) = (b.val : ZMod p) := by
          push_cast
          rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
            inv_mul_cancel₀ hu_nz, one_mul]
        have hv := congr_arg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at hv
        exact hv
      right_inv := fun b => by
        ext
        change (u * (((u : ZMod p)⁻¹.val * b.val) % p)) % p = b.val
        have h : ((u * (((u : ZMod p)⁻¹.val * b.val) % p) : ℕ) : ZMod p) = (b.val : ZMod p) := by
          push_cast
          rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
            mul_inv_cancel₀ hu_nz, one_mul]
        have hv := congr_arg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at hv
        exact hv }
  let perm : Option (Fin p) ≃ Option (Fin p) := Equiv.optionCongr mulFin
  have hprod_eval : ∀ s : Finset (Option (Fin p)),
      (∏ i ∈ s, G_p p hp i).map (Polynomial.aeval (ζ_p p ^ u)).toRingHom =
        ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp (perm i)) := by
    intro s
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hG := G_p_eval p hp u i
    cases i with
    | none => simpa [perm] using hG
    | some b => simpa [perm, mulFin] using hG
  refine Finset.sum_bij (fun s _ => s.map perm.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by simp [hs.2]⟩
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective perm.toEmbedding h
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨t.map perm.symm.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [ht.2]⟩, ?_⟩
    ext x; simp
  · intro s _
    rw [hprod_eval s, Finset.prod_map]
    rfl

private lemma cyclotomic_sum_powers (d : ℕ) :
    (∑ u ∈ Finset.Ico 1 p, ζ_p p ^ (u * d)) =
      if p ∣ d then ((p : ℂ) - 1) else -1 := by
  have hsplit : ∑ u ∈ Finset.range p, (ζ_p p ^ d) ^ u =
      1 + ∑ u ∈ Finset.Ico 1 p, ζ_p p ^ (u * d) := by
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := hp.pos; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← pow_mul, mul_comm d u]
  by_cases hd : p ∣ d
  · rw [if_pos hd]
    have hzd : ζ_p p ^ d = 1 := (ζ_p_pow_eq_one_iff p hp d).mpr hd
    have hsum_all : (∑ u ∈ Finset.range p, (ζ_p p ^ d) ^ u) = (p : ℂ) := by
      simp [hzd]
    rw [hsum_all] at hsplit
    linear_combination -hsplit
  · rw [if_neg hd]
    have hzd : ζ_p p ^ d ≠ 1 := by
      intro h; exact hd ((ζ_p_pow_eq_one_iff p hp d).mp h)
    have hgeom := geom_sum_eq hzd p
    have hzp : (ζ_p p ^ d) ^ p = 1 := by
      rw [← pow_mul, mul_comm d p, pow_mul, ζ_p_pow_p p hp, one_pow]
    rw [hzp, sub_self, zero_div] at hgeom
    linear_combination hgeom - hsplit

private lemma E_r_qExpansion_coeff_int (r m : ℕ) :
    ∃ z : ℤ, (qExpansion 1 (E_r p hp r : ℍ → ℂ)).coeff m = (z : ℂ) := by
  let Q : Polynomial ℤ := (Φ_r p hp r).coeff (p * m)
  let α : ℂ := (qExpansion 1 (E_r p hp r : ℍ → ℂ)).coeff m
  have hval : ∀ u ∈ Finset.Ico 1 p, Polynomial.aeval (ζ_p p ^ u) Q = α := by
    intro u hu
    simp only [Finset.mem_Ico] at hu
    have hΦ := congr_arg (fun s : PowerSeries ℂ => s.coeff (p * m)) (Φ_r_eval p hp r u hu.1 hu.2)
    rw [PowerSeries.coeff_map, E_r_qExpansion_p_eq_expand p hp r, PowerSeries.coeff_expand_mul] at hΦ
    exact hΦ
  have htrace : (((p - 1 : ℕ) : ℂ)) * α =
      ∑ d ∈ Q.support, (Q.coeff d : ℂ) * (∑ u ∈ Finset.Ico 1 p, ζ_p p ^ (u * d)) := by
    calc (((p - 1 : ℕ) : ℂ)) * α
        = ∑ _u ∈ Finset.Ico 1 p, α := by simp [Nat.card_Ico]
      _ = ∑ u ∈ Finset.Ico 1 p, Polynomial.aeval (ζ_p p ^ u) Q := by
          refine Finset.sum_congr rfl fun u hu => (hval u hu).symm
      _ = ∑ u ∈ Finset.Ico 1 p, ∑ d ∈ Q.support, (Q.coeff d : ℂ) * (ζ_p p ^ u) ^ d := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
          simp [Polynomial.sum_def, eq_intCast]
      _ = ∑ d ∈ Q.support, ∑ u ∈ Finset.Ico 1 p, (Q.coeff d : ℂ) * ζ_p p ^ (u * d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u _ => ?_
          rw [← pow_mul]
      _ = ∑ d ∈ Q.support, (Q.coeff d : ℂ) * (∑ u ∈ Finset.Ico 1 p, ζ_p p ^ (u * d)) := by
          refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  let N : ℤ := ∑ d ∈ Q.support, Q.coeff d * (if p ∣ d then (p : ℤ) - 1 else -1)
  have htrace_int : (((p - 1 : ℕ) : ℂ)) * α = (N : ℂ) := by
    rw [htrace]
    simp only [N, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [cyclotomic_sum_powers p hp d]
    split_ifs <;> simp
  have hp1_pos : (0 : ℚ) < (p - 1 : ℕ) := by
    have := hp.two_le
    exact_mod_cast (by omega : 0 < p - 1)
  let q : ℚ := (N : ℚ) / ((p - 1 : ℕ) : ℚ)
  have hq : (q : ℂ) = α := by
    have hp1c : (((p - 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hp1_pos.ne'
    have hmul : (((p - 1 : ℕ) : ℂ)) * (q : ℂ) = (((p - 1 : ℕ) : ℂ)) * α := by
      rw [htrace_int]
      have hq' : (((p - 1 : ℕ) : ℚ) * q = N) := mul_div_cancel₀ _ hp1_pos.ne'
      exact_mod_cast hq'
    exact mul_left_cancel₀ hp1c hmul
  have hint_ζ : IsIntegral ℤ (ζ_p p) := by
    refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.ne_zero, ?_⟩
    simp [ζ_p_pow_p p hp]
  have hint_α : IsIntegral ℤ α := by
    have hu1 : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩
    have hα_eq : Polynomial.aeval (ζ_p p) Q = α := by
      simpa using hval 1 hu1
    rw [← hα_eq, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_induction _ (fun x : ℂ => IsIntegral ℤ x)
      (fun _ _ ha hb => ha.add hb) isIntegral_zero fun i _ => ?_
    rw [zsmul_eq_mul]
    exact (isIntegral_algebraMap : IsIntegral ℤ ((Q.coeff i : ℤ) : ℂ)).mul (hint_ζ.pow i)
  have hint_qC : IsIntegral ℤ (algebraMap ℚ ℂ q) := by
    simpa [hq] using hint_α
  have hint_q : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hint_qC
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  refine ⟨z, ?_⟩
  change α = (z : ℂ)
  rw [← hq, ← hz]
  rfl

private noncomputable def E_rℤ (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => Classical.choose (E_r_qExpansion_coeff_int p hp r m)

private lemma E_r_qExpansion_eq (r : ℕ) :
    qExpansion 1 (E_r p hp r : ℍ → ℂ) = (E_rℤ p hp r).map (Int.castRingHom ℂ) := by
  ext m
  rw [PowerSeries.coeff_map, eq_intCast, E_rℤ, PowerSeries.coeff_mk]
  exact Classical.choose_spec (E_r_qExpansion_coeff_int p hp r m)

private lemma E_rℤ_zero : E_rℤ p hp 0 = 1 := by
  have hℂ : (E_rℤ p hp 0).map (Int.castRingHom ℂ) = (1 : PowerSeries ℤ).map (Int.castRingHom ℂ) := by
    rw [← E_r_qExpansion_eq p hp 0, E_r_zero p hp, UpperHalfPlane.qExpansion_one, map_one]
  ext m
  have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff m) hℂ
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast] at hm
  exact_mod_cast hm

/- ## Part E: Mod-2 Modular Equation via Vieta -/

open Classical in
private theorem nicolas_serre_mod2 (hp2 : p ≠ 2) :
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (Polynomial.aeval (PowerSeries.mk fun n =>
          if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0)).toRingHom
        ((PowerSeries.mk fun n =>
          if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0).expand p hp.ne_zero) = 0 := by
  let J : PowerSeries (ZMod 2) :=
    PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0
  have hvieta := vieta_prod_sub (fun i => qExpansion (p : ℝ) (f_p p hp i))
    (qExpansion (p : ℝ) (f_p p hp none))
  have hlhs : (∏ i : Option (Fin p),
      (qExpansion (p : ℝ) (f_p p hp none) - qExpansion (p : ℝ) (f_p p hp i))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ none) (sub_self _)
  rw [hlhs] at hvieta
  have hcard : Fintype.card (Option (Fin p)) = p + 1 := by simp
  rw [hcard] at hvieta
  let baseℤ : PowerSeries ℤ := PowerSeries.C ((p : ℤ) ^ 12) * Δℤ.expand p hp.ne_zero
  have hbase_ℂ : qExpansion (p : ℝ) (f_p p hp none) =
      (baseℤ.map (Int.castRingHom ℂ)).expand p hp.ne_zero := by
    rw [f_p_none_qExpansion p hp]
    dsimp [baseℤ]
    rw [map_mul, PowerSeries.map_C, PowerSeries.map_expand]
    ext m
    simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_expand,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_map, eq_intCast, Int.cast_pow, Int.cast_natCast]
    by_cases hm1 : p ∣ m
    · rw [if_pos hm1]
      by_cases hm2 : p ∣ m / p
      · have hm_sq : p ^ 2 ∣ m := by
          obtain ⟨k, hk⟩ := hm1
          rw [hk, Nat.mul_div_cancel_left k hp.pos] at hm2
          obtain ⟨j, hj⟩ := hm2
          exact ⟨j, by rw [hk, hj, sq, mul_assoc]⟩
        rw [if_pos hm_sq, if_pos hm2]
        have hdiv : m / p ^ 2 = m / p / p := by rw [sq, Nat.div_div_eq_div_mul]
        rw [hdiv]
      · have hm_sq : ¬ p ^ 2 ∣ m := by
          intro hsq
          apply hm2
          obtain ⟨j, hj⟩ := hsq
          refine ⟨j, ?_⟩
          rw [hj, sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
        rw [if_neg hm_sq, if_neg hm2, mul_zero]
    · have hm_sq : ¬ p ^ 2 ∣ m := fun hsq => hm1 (dvd_trans ⟨p, sq p⟩ hsq)
      rw [if_neg hm1, if_neg hm_sq, mul_zero]
  have hsum_eq : (∑ r ∈ Finset.range (p + 2),
      (-1 : PowerSeries ℂ) ^ r *
        (∑ s ∈ (Finset.univ : Finset (Option (Fin p))).powersetCard r,
          ∏ i ∈ s, qExpansion (p : ℝ) (f_p p hp i)) *
        qExpansion (p : ℝ) (f_p p hp none) ^ (p + 1 - r)) =
      ((∑ r ∈ Finset.range (p + 2),
        (-1 : PowerSeries ℤ) ^ r * E_rℤ p hp r * baseℤ ^ (p + 1 - r)).map
          (Int.castRingHom ℂ)).expand p hp.ne_zero := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← E_r_qExpansion_p_eq_sum_prod p hp r, E_r_qExpansion_p_eq_expand p hp r,
      E_r_qExpansion_eq p hp r, hbase_ℂ]
    simp only [map_mul, map_pow, map_neg, map_one]
  rw [hsum_eq] at hvieta
  have hℤ_rel : ∑ r ∈ Finset.range (p + 2),
      (-1 : PowerSeries ℤ) ^ r * E_rℤ p hp r * baseℤ ^ (p + 1 - r) = 0 := by
    ext m
    have hm := congr_arg (fun s : PowerSeries ℂ => s.coeff (p * m)) hvieta.symm
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, eq_intCast] at hm
    simp only [map_zero] at hm
    exact_mod_cast hm
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : ((p : ℤ) : ZMod 2) = 1 := by
    rw [Int.cast_natCast]
    exact hp_odd.natCast_zmod_two
  have hbase_mod2 : baseℤ.map (Int.castRingHom (ZMod 2)) = J.expand p hp.ne_zero := by
    dsimp [baseℤ]
    rw [map_mul, PowerSeries.map_C, PowerSeries.map_expand, eq_intCast, Int.cast_pow,
      hp_mod2, one_pow, map_one, one_mul, Δℤ_mod2_eq_J]
  have hcoeff_poly : ∀ r : ℕ, ∃ A : Polynomial (ZMod 2),
      (E_rℤ p hp r).map (Int.castRingHom (ZMod 2)) = Polynomial.aeval J A := by
    intro r
    exact levelOne_mod2_mem_adjoin_J r (E_r p hp r) (E_rℤ p hp r) (E_r_qExpansion_eq p hp r)
  let A : ℕ → Polynomial (ZMod 2) := fun r =>
    if r = 0 then 1 else Classical.choose (hcoeff_poly r)
  have hA : ∀ r : ℕ, (E_rℤ p hp r).map (Int.castRingHom (ZMod 2)) = Polynomial.aeval J (A r) := by
    intro r
    by_cases hr : r = 0
    · subst hr
      simp [A, E_rℤ_zero]
    · simp only [A, if_neg hr]
      exact Classical.choose_spec (hcoeff_poly r)
  have hneg1_mod2 : ((-1 : PowerSeries ℤ).map (Int.castRingHom (ZMod 2))) = 1 := by
    rw [map_neg, map_one]
    ext m
    rw [map_neg, PowerSeries.coeff_one]
    split_ifs <;> decide
  have hmod2_sum : ∑ r ∈ Finset.range (p + 2),
      Polynomial.aeval J (A r) * (J.expand p hp.ne_zero) ^ (p + 1 - r) = 0 := by
    have h := congr_arg (PowerSeries.map (Int.castRingHom (ZMod 2))) hℤ_rel
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hneg1_mod2, one_pow, one_mul, hA r, hbase_mod2]
  let P : Polynomial (Polynomial (ZMod 2)) :=
    Polynomial.X ^ (p + 1) +
      ∑ r ∈ Finset.Icc 1 (p + 1), Polynomial.C (A r) * Polynomial.X ^ (p + 1 - r)
  refine ⟨P, ?_, ?_⟩
  · have hmonicX : (Polynomial.X ^ (p + 1) : Polynomial (Polynomial (ZMod 2))).Monic :=
      Polynomial.monic_X_pow (p + 1)
    have hdeg_sum : (∑ r ∈ Finset.Icc 1 (p + 1),
        Polynomial.C (A r) * (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (p + 1 - r)).natDegree <
        p + 1 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.succ_pos p, fun r hr => ?_⟩
      simp only [Finset.mem_Icc] at hr
      calc (Polynomial.C (A r) * (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (p + 1 - r)).natDegree
          ≤ (Polynomial.C (A r)).natDegree +
              ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (p + 1 - r)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (p + 1 - r) := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ < p + 1 := by omega
    have hdeg_lt : (∑ r ∈ Finset.Icc 1 (p + 1),
        Polynomial.C (A r) * (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (p + 1 - r)).degree <
        (Polynomial.X ^ (p + 1) : Polynomial (Polynomial (ZMod 2))).degree := by
      refine (Polynomial.degree_le_natDegree).trans_lt ?_
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hdeg_sum
    exact hmonicX.add_of_left hdeg_lt
  · have hsplit : Finset.range (p + 2) = insert 0 (Finset.Icc 1 (p + 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hmod2_sum
    have hA0 : A 0 = 1 := by simp [A]
    rw [hA0, map_one, one_mul, Nat.sub_zero] at hmod2_sum
    simpa [P, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C] using hmod2_sum

end PrimeSection

end NicolasSerreProof

theorem PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_case1Proof : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H1 := by
  classical
  change ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (Polynomial.aeval (PowerSeries.mk fun n =>
        if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0)).toRingHom
        ((PowerSeries.mk fun n =>
          if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0).expand p hp.ne_zero) = 0
  intro p hp hp2
  exact NicolasSerreProof.nicolas_serre_mod2 p hp hp2

end OMACombCase1


namespace OMACombCase2


namespace A8PP

lemma two_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

lemma cast_odd {d : ℕ} (hd : Odd d) : (d : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod, Nat.odd_iff.mp hd, Nat.cast_one]

lemma sum_odd (n : ℕ) :
    ∑ d ∈ n.divisors, (d : ZMod 2) = ∑ d ∈ n.divisors.filter Odd, (d : ZMod 2) := by
  refine (Finset.sum_filter_of_ne fun d _ hd => ?_).symm
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  exact hd ((ZMod.natCast_eq_zero_iff d 2).2 (even_iff_two_dvd.mp hodd))

lemma odd_div_double (m : ℕ) : (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hm⟩, hodd⟩
    refine ⟨⟨?_, by omega⟩, hodd⟩
    have hnd : ¬ 2 ∣ d := by
      have := Nat.odd_iff.mp hodd
      omega
    have hc : Nat.Coprime d 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd).symm
    exact hc.dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, hm⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hodd⟩

lemma card_div_parity (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (1 : ZMod 2) = if IsSquare n then 1 else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d * d = n)]
  have h2 : ∑ d ∈ n.divisors.filter (fun d => ¬ d * d = n), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro a _
      decide
    · intro a ha _ heq
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      obtain ⟨⟨hd, -⟩, hne⟩ := ha
      apply hne
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' hd
      rw [heq] at h1
      exact h1
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨hd, hn0⟩, hne⟩ := ha
      refine ⟨⟨Nat.div_dvd_of_dvd hd, hn0⟩, ?_⟩
      intro h
      apply hne
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' hd
      have hq : 0 < n / a := Nat.pos_of_ne_zero (fun h0 => hn0 (by rw [← h1, h0, mul_zero]))
      have hae : a = n / a := Nat.eq_of_mul_eq_mul_right hq (h1.trans h.symm)
      calc a * a = a * (n / a) := by rw [← hae]
        _ = n := h1
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      exact Nat.div_div_self ha.1.1 ha.1.2
  rw [h2, add_zero]
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := hsq
    have hfil : n.divisors.filter (fun d => d * d = n) = {r} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hd⟩
        rw [hr] at hd
        exact Nat.mul_self_inj.mp hd
      · intro h
        rw [h]
        exact ⟨⟨⟨r, hr⟩, hn⟩, hr.symm⟩
    rw [hfil, Finset.sum_singleton]
  · have hfil : n.divisors.filter (fun d => d * d = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d _ hd
      exact hsq ⟨d, hd.symm⟩
    rw [hfil, Finset.sum_empty]

end A8PP

open A8PP in
theorem PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_case2Proof : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H2 := by
  unfold OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H2
  intro S J
  have sq := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := S)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at sq
  have hsq : S ^ 2 = S.expand 2 (by decide) :=
    (show S.expand 2 (by decide) = S ^ 2 from sq).symm
  rw [hsq]
  ext n
  rw [map_add, PowerSeries.coeff_expand]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · have hdiv : 2 ∣ m + m := ⟨m, by ring⟩
    rw [if_pos hdiv, show (m + m) / 2 = m by omega]
    have hS : PowerSeries.coeff (m + m) S = PowerSeries.coeff m S := by
      simp only [S, PowerSeries.coeff_mk]
      rw [sum_odd, sum_odd m, show m + m = 2 * m by ring, odd_div_double]
    have hJ : PowerSeries.coeff (m + m) J = 0 := by
      simp only [J, PowerSeries.coeff_mk]
      rw [if_neg]
      rintro ⟨hodd, -⟩
      exact (Nat.not_odd_iff_even.2 ⟨m, rfl⟩) hodd
    rw [hS, hJ, two_add_self]
  · have hnd : ¬ 2 ∣ n := by
      have := Nat.odd_iff.mp hodd
      omega
    rw [if_neg hnd, zero_add]
    have hn0 : n ≠ 0 := by
      have := Nat.odd_iff.mp hodd
      omega
    simp only [S, J, PowerSeries.coeff_mk]
    have h1 : ∑ d ∈ n.divisors, (d : ZMod 2) = ∑ d ∈ n.divisors, (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact cast_odd (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_divisors hd))
    rw [h1, card_div_parity n hn0]
    by_cases hs : IsSquare n <;> simp [hs, hodd]

end OMACombCase2


theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1.H2 :=
  OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.main OMACombCase1.PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_case1Proof OMACombCase2.PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_case2Proof
