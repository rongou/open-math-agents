import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R3
import Mathlib

/-!
# The second averaging step for infinitely many Carmichael numbers

The prime count at a common endpoint uses the effective Landau–Page estimate
with one exceptional prime. The Brun–Titchmarsh bound controls the sum of
losses from multipliers divisible by designated prime factors.

Alford, Granville and Pomerance, *There are infinitely many Carmichael
numbers*, Theorem 3.1. https://doi.org/10.2307/2118576
The parent R3 reduction is credited to @mucoucah.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1

/-- Common-endpoint weighted progression discrepancy outside one exceptional prime. -/
def H1 : Prop :=
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧
      ∀ᶠ x : ℕ in Filter.atTop, ∃ E : ℕ, (E = 1 ∨ E.Prime) ∧
        (E : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) ∧
        ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) →
          d.Coprime E → ∀ y ≤ x,
          |(∑ n ∈ (Finset.Ioc 0 y).filter (fun n => n % d = 1 % d), ArithmeticFunction.vonMangoldt n) -
              Chebyshev.psi (y : ℝ) / (d.totient : ℝ)| ≤
            C * (x : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) +
              Real.log (d : ℝ) * Real.log (y : ℝ) / Real.log 2

/-- Brun–Titchmarsh upper bound for prime counts in arithmetic progressions. -/
def H2 : Prop :=
  ∀ (x q a : ℕ), 1 ≤ q → q < x →
    (((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ 170 * x / (q.totient * Real.log ((x : ℝ) / q))

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1


/-
The divisor family for the second AGP averaging step. Excluding one prescribed
prime and one factor to make every divisor proper leaves exponentially many
choices. The shifted-prime hypothesis makes their common modulus small on the
logarithmic scale needed by the progression estimate.
-/

namespace AGPDivisorFamily

open Finset

/-- An exceptional prime can be removed at the cost of at most two factors,
including the factor removed to make all divisors proper. -/
theorem exists_proper_divisors (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hNonempty : Q.Nonempty) (E : ℕ) (hE : E = 1 ∨ E.Prime) :
    ∃ D : Finset ℕ, 2 ^ (Q.card - 2) ≤ D.card ∧ ∀ d ∈ D,
      0 < d ∧ d < ∏ q ∈ Q, q ∧ d ∣ ∏ q ∈ Q, q ∧ d.Coprime E := by
  obtain ⟨q₀, hq₀⟩ := hNonempty
  let P := (Q.erase q₀).erase E
  let D := P.powerset.image fun S : Finset ℕ => ∏ q ∈ S, q
  have sub (S : Finset ℕ) (hS : S ∈ P.powerset) : S ⊆ Q.erase q₀ :=
    (mem_powerset.mp hS).trans (erase_subset _ _)
  have primes (S : Finset ℕ) (hS : S ∈ P.powerset) (q : ℕ) (hq : q ∈ S) : q.Prime :=
    hQ q (mem_of_mem_erase (sub S hS hq))
  have inject : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) (P.powerset : Set (Finset ℕ)) := by
    intro S hS T hT eq
    change (∏ q ∈ S, q) = (∏ q ∈ T, q) at eq
    rw [← Nat.primeFactors_prod (primes S hS), ← Nat.primeFactors_prod (primes T hT), eq]
  have card : D.card = 2 ^ P.card := by
    dsimp only [D]
    rw [card_image_of_injOn inject, card_powerset]
  have erase_one (A : Finset ℕ) (q : ℕ) : A.card ≤ (A.erase q).card + 1 := by
    by_cases h : q ∈ A
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]
      omega
  have hP : Q.card - 2 ≤ P.card := by
    have a := erase_one Q q₀
    have b := erase_one (Q.erase q₀) E
    dsimp [P]
    omega
  refine ⟨D, by rw [card]; exact Nat.pow_le_pow_right (by decide) hP, ?_⟩
  intro d hd
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
  have hdiv : (∏ q ∈ S, q) ∣ ∏ q ∈ Q.erase q₀, q := prod_dvd_prod_of_subset _ _ _ (sub S hS)
  have hp : 0 < (∏ q ∈ Q.erase q₀, q) := prod_pos fun q hq => (hQ q (mem_of_mem_erase hq)).pos
  have hs : (∏ q ∈ Q.erase q₀, q) < ∏ q ∈ Q, q := by
    have eq : (∏ q ∈ Q.erase q₀, q)*q₀ = ∏ q ∈ Q, q := prod_erase_mul Q id hq₀
    rw [← eq]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (hQ q₀ hq₀).one_lt hp
  refine ⟨prod_pos (fun q hq => (primes S hS q hq).pos), (Nat.le_of_dvd hp hdiv).trans_lt hs,
    prod_dvd_prod_of_subset _ _ _ ((sub S hS).trans (erase_subset _ _)), ?_⟩
  rcases hE with rfl | hpE
  · exact Nat.coprime_one_right _
  · apply Nat.Coprime.symm (hpE.coprime_iff_not_dvd.mpr ?_)
    intro hdvd
    obtain ⟨q, hq, hEq⟩ := (hpE.prime.dvd_finsetProd_iff id).mp hdvd
    have eq : E = q := ((Nat.dvd_prime (primes S hS q hq)).mp hEq).resolve_left hpE.ne_one
    subst q
    exact (notMem_erase E (Q.erase q₀)) (mem_powerset.mp hS hq)

/-- The AGP hypotheses control both the largest shifted prime and the logarithm
of their product in terms of the number of primes. -/
theorem log_size (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {W : ℕ} (hW : 0 < W)
    (hShift : ∀ q ∈ Q, q-1 ∣ W) (hLog : (1+Real.log (W : ℝ))^3 ≤ (Q.card : ℝ)) :
    4*Real.log (W : ℝ) ≤ (Q.card : ℝ) ∧ (∀ q ∈ Q, q ≤ W+1) ∧
      Real.log ((∏ q ∈ Q, q : ℕ) : ℝ) ≤ (Q.card : ℝ) * ((Q.card : ℝ)/4+1) := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have nonneg : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg hw
  have hfour : 4*Real.log (W : ℝ) ≤ (Q.card : ℝ) := by
    apply le_trans _ hLog
    nlinarith only [sq_nonneg (Real.log (W : ℝ)-1),
      mul_nonneg nonneg (sq_nonneg (1+Real.log (W : ℝ)))]
  have each (q : ℕ) (hq : q ∈ Q) : q ≤ W+1 := by
    have := Nat.le_of_dvd hW (hShift q hq)
    omega
  refine ⟨hfour, each, ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hQ p hp).ne_zero)]
  have step (q : ℕ) (hq : q ∈ Q) : Real.log (q : ℝ) ≤ (Q.card : ℝ)/4+1 := by
    have upto : (q : ℝ) ≤ 2*(W : ℝ) := by
      have := (show (q : ℝ) ≤ (W : ℝ)+1 by exact_mod_cast each q hq)
      linarith
    have h := Real.log_le_log (show (0 : ℝ) < q by exact_mod_cast (hQ q hq).pos) upto
    rw [Real.log_mul (by norm_num) (by linarith : (W : ℝ) ≠ 0)] at h
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    _ ≤ ∑ _q ∈ Q, ((Q.card : ℝ)/4+1) := sum_le_sum step
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]


/-- The large-shift hypothesis makes the total reciprocal mass small. -/
theorem reciprocal_sum_le (Q : Finset ℕ) (hQ : Q.Nonempty)
    (hLarge : ∀ q ∈ Q, Q.card^2 ≤ q) :
    ∑ q ∈ Q, (1 : ℝ)/q ≤ 1/(Q.card : ℝ) := by
  have hpos : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.mpr hQ
  calc
    _ ≤ ∑ _q ∈ Q, (1 : ℝ)/(Q.card : ℝ)^2 := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hLarge q hq)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      field_simp



end AGPDivisorFamily

namespace AGPSmallFactorSieve

open Finset

/-- Brun–Titchmarsh applied to the multiples of a designated prime in the multiplier interval. -/
theorem progression_count
    (bt : ∀ (x q : ℕ), 1 ≤ q → q < x →
      (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = 1 % q)).card : ℝ)
        ≤ 170 * x / (q.totient * Real.log ((x : ℝ) / q)))
    {X d q : ℕ} (hX : 2 ≤ X) (hd : 0 < d) (hq : q.Prime) (hqX : q ^ 2 ≤ X) :
    (((Icc 1 X).filter (fun k => q ∣ k ∧ (d * k + 1).Prime)).card : ℝ)
      ≤ (2720 * ((d : ℝ) / (d.totient : ℝ)) * X / Real.log ((X : ℝ) + 2)) *
        (1 / (q : ℝ)) := by
  have hqle : q ≤ X := (by nlinarith [hq.two_le] : q ≤ q ^ 2).trans hqX
  have hdq_pos : 0 < d * q := Nat.mul_pos hd hq.pos
  have hdq : d * q < d * X + 1 := Nat.lt_succ_of_le (Nat.mul_le_mul_left d hqle)
  let A := (Icc 1 X).filter fun k => q ∣ k ∧ (d * k + 1).Prime
  let P := (range (d * X + 1 + 1)).filter
    fun p => p.Prime ∧ p % (d * q) = 1 % (d * q)
  have card_le : A.card ≤ P.card := by
    apply card_le_card_of_injOn (fun k => d * k + 1)
    · intro k hk
      obtain ⟨hkIcc, hkq, hkp⟩ := mem_filter.mp (mem_coe.mp hk : k ∈ A)
      have hkle := (mem_Icc.mp hkIcc).2
      have hcap : d * k + 1 < d * X + 1 + 1 :=
        Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.mul_le_mul_left _ hkle))
      have hkmod : 1 ≡ d * k + 1 [MOD d * q] :=
        (Nat.modEq_iff_dvd' (show 1 ≤ d * k + 1 by omega)).mpr
          (by simpa only [Nat.add_sub_cancel] using Nat.mul_dvd_mul_left d hkq)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr hcap, hkp, hkmod.symm⟩)
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.succ.inj hab)
  have hP := bt (d * X + 1) (d * q) hdq_pos hdq
  have hA : (A.card : ℝ) ≤ P.card := by exact_mod_cast card_le
  let r : ℝ := ((d * X + 1 : ℕ) : ℝ) / ((d * q : ℕ) : ℝ)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hrX : (X : ℝ) ≤ r * q := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    dsimp [r]
    push_cast
    field_simp [hdpos.ne', hqne]
    nlinarith
  have hr : 1 < r := by
    apply (lt_div_iff₀ (show (0 : ℝ) < (d * q : ℕ) by exact_mod_cast hdq_pos)).mpr
    rw [one_mul]
    exact_mod_cast hdq
  have hqX' : (q : ℝ) ^ 2 ≤ X := by exact_mod_cast hqX
  have hqr : (q : ℝ) ≤ r := by
    apply le_of_mul_le_mul_right ?_ hqpos
    simpa only [pow_two] using hqX'.trans hrX
  have hr2 : (X : ℝ) ≤ r ^ 2 :=
    hrX.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hqr (by linarith))
  have hX2 : (X : ℝ) + 2 ≤ (X : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hlog : Real.log ((X : ℝ) + 2) ≤ 4 * Real.log r := by
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hupper₁ := Real.log_le_log (by positivity : 0 < (X : ℝ) + 2) hX2
    have hupper₂ := Real.log_le_log hXpos hr2
    rw [Real.log_pow] at hupper₁ hupper₂
    norm_num at hupper₁ hupper₂
    linarith
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog_pos : 0 < Real.log ((X : ℝ) + 2) := Real.log_pos (by linarith)
  have hφpos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hqφ : (q : ℝ) / 2 ≤ q.totient := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    linarith
  have hφmul : (d.totient : ℝ) * (q.totient : ℝ) ≤ (d * q).totient := by
    exact_mod_cast Nat.totient_super_multiplicative d q
  have hden : (d.totient : ℝ) * (q / 2) * (Real.log ((X : ℝ) + 2) / 4) ≤
      ((d * q).totient : ℝ) * Real.log r := by
    apply mul_le_mul
    · exact (mul_le_mul_of_nonneg_left hqφ hφpos.le).trans hφmul
    · linarith
    · positivity
    · positivity
  have hnum : ((d * X + 1 : ℕ) : ℝ) ≤ 2 * d * X := by
    have : (1 : ℝ) ≤ ((d * X : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos hd (show 0 < X by omega))
    push_cast at this ⊢
    linarith
  calc (A.card : ℝ) ≤ 170 * ((d * X + 1 : ℕ) : ℝ) /
        (((d * q).totient : ℝ) * Real.log r) := hA.trans hP
    _ ≤ (170 * (2 * d * X)) /
        ((d.totient : ℝ) * (q / 2) * (Real.log ((X : ℝ) + 2) / 4)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
        (by positivity) hden
    _ = _ := by ring

end AGPSmallFactorSieve


/-
Alford, Granville and Pomerance, *There are infinitely many Carmichael
numbers*, Sections 3 and 4. https://doi.org/10.2307/2118576

The second averaging step uses a double sum over proper divisors and the
prime factors of the squarefree modulus. This file accounts for the two
losses and keeps the lower bound on each progression as an explicit input.
-/

namespace AGPDoubleSieve

open Finset

private theorem card_multiples_le (hBT : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1.H2)
    {d X q : ℕ} (hX : 2 ≤ X) (hd : 0 < d)
    (hq : q.Prime) (hqX : q ^ 2 ≤ X) :
    (((Ioc 0 (X/q)).filter fun k => ((d*q)*k+1).Prime).card : ℝ) ≤
      (2720 * ((d : ℝ) / d.totient) * X / Real.log ((X : ℝ)+2)) * (1/(q : ℝ)) := by
  let target := (Icc 1 X).filter (fun k => q ∣ k ∧ (d*k+1).Prime)
  have inject : ((Ioc 0 (X/q)).filter fun k => ((d*q)*k+1).Prime).card ≤ target.card := by
    apply card_le_card_of_injOn (fun k => q*k)
    · intro k hk
      have hm := mem_filter.mp (mem_coe.mp hk)
      have hr := mem_Ioc.mp hm.1
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq.pos hr.1, ?_⟩, ?_, ?_⟩)
      · change q*k ≤ X
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hq.pos).mp hr.2
      · exact dvd_mul_right q k
      · simpa only [mul_assoc] using hm.2
    · intro a _ b _ e
      exact Nat.eq_of_mul_eq_mul_left hq.pos e
  have castInject : (((Ioc 0 (X/q)).filter fun k => ((d*q)*k+1).Prime).card : ℝ) ≤ target.card := by exact_mod_cast inject
  exact castInject.trans (AGPSmallFactorSieve.progression_count
    (fun x q hq hqx => hBT x q 1 hq hqx)
    hX hd hq hqX)

private theorem row_le_interval (d Y : ℕ) : ((Ioc 0 Y).filter fun k => (d*k+1).Prime).card ≤ Y := by
  exact (card_filter_le _ _).trans (by simp)

/-- The full inequality in the second AGP averaging step, including small
multipliers and all prime-divisor losses. Only the per-progression prime
lower bound and the displayed size inequalities are hypotheses. -/
theorem inequality_of_progressions (hBT : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1.H2) (Q D : Finset ℕ) {X Y B : ℕ} {c : ℝ}
    (hc : 0 < c) (hX : 2 ≤ X) (hd : ∀ d ∈ D, 0 < d)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q^2 ≤ X) (hRecip : ∑ q ∈ Q, (1 : ℝ)/q ≤ c/10880)
    (hY : (Y : ℝ) ≤ (c/4)*X/Real.log ((X : ℝ)+2))
    (hB : (B : ℝ) ≤ (c/2)*D.card/Real.log ((X : ℝ)+2))
    (hRows : ∀ d ∈ D, c*((d : ℝ)/d.totient)*X/Real.log ((X : ℝ)+2) ≤ (((Ioc 0 X).filter fun k => (d*k+1).Prime).card : ℝ)) :
    (X-Y)*B + (∑ d ∈ D, ((Ioc 0 Y).filter fun k => (d*k+1).Prime).card) + (∑ d ∈ D, ∑ q ∈ Q, ((Ioc 0 (X/q)).filter fun k => ((d*q)*k+1).Prime).card)
      ≤ ∑ d ∈ D, ((Ioc 0 X).filter fun k => (d*k+1).Prime).card := by
  let ℓ := Real.log ((X : ℝ)+2)
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hp : (0 : ℝ) < ℓ := Real.log_pos (by linarith)
  have scale (d : ℕ) (h : 0 < d) : (1 : ℝ) ≤ (d : ℝ)/d.totient := by
    apply (one_le_div (show (0 : ℝ) < d.totient by exact_mod_cast Nat.totient_pos.mpr h)).mpr
    exact_mod_cast Nat.totient_le d
  let benefit (d : ℕ) : ℝ := ((d : ℝ)/d.totient)*X/ℓ
  have uniform (d : ℕ) (h : 0 < d) : (X : ℝ)/ℓ ≤ benefit d := by
    unfold benefit
    rw [mul_div_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (scale d h) (by positivity : 0 ≤ (X : ℝ)/ℓ)
  have loss (d : ℕ) (hin : d ∈ D) :
      (((Ioc 0 Y).filter fun k => (d*k+1).Prime).card : ℝ) + (∑ q ∈ Q, (((Ioc 0 (X/q)).filter fun k => ((d*q)*k+1).Prime).card : ℝ)) + (c/2)*X/ℓ ≤ (((Ioc 0 X).filter fun k => (d*k+1).Prime).card : ℝ) := by
    have hb := uniform d (hd d hin)
    have early : (((Ioc 0 Y).filter fun k => (d*k+1).Prime).card : ℝ) ≤ (c/4)*benefit d := by
      refine (show (((Ioc 0 Y).filter fun k => (d*k+1).Prime).card : ℝ) ≤ Y by exact_mod_cast row_le_interval d Y).trans (hY.trans ?_)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    have sifted : (∑ q ∈ Q, (((Ioc 0 (X/q)).filter fun k => ((d*q)*k+1).Prime).card : ℝ)) ≤ (c/4)*benefit d := by
      calc
        _ ≤ ∑ q ∈ Q, (2720 * ((d : ℝ) / d.totient) * X / ℓ) * (1/(q : ℝ)) :=
          sum_le_sum fun q hq => card_multiples_le hBT hX (hd d hin) (hQ q hq).1 (hQ q hq).2
        _ = (2720*benefit d) * ∑ q ∈ Q, (1 : ℝ)/q := by
          rw [mul_sum]
          apply sum_congr rfl
          intro q _
          dsimp [benefit]
          ring
        _ ≤ (2720*benefit d)*(c/10880) := mul_le_mul_of_nonneg_left hRecip (by positivity)
        _ = _ := by ring
    have half : (c/2)*X/ℓ ≤ (c/2)*benefit d := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    have lower := hRows d hin
    change c*((d : ℝ)/d.totient)*X/ℓ ≤ (((Ioc 0 X).filter fun k => (d*k+1).Prime).card : ℝ) at lower
    rw [mul_assoc c, mul_div_assoc c] at lower
    change c*benefit d ≤ (((Ioc 0 X).filter fun k => (d*k+1).Prime).card : ℝ) at lower
    linarith only [early, sifted, half, lower]
  have hbX : (↑((X-Y)*B) : ℝ) ≤ (D.card : ℝ)*((c/2)*X/ℓ) := by
    calc
      _ ≤ ((X*B : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right B (Nat.sub_le X Y)
      _ = (X : ℝ)*B := by simp only [Nat.cast_mul]
      _ ≤ (X : ℝ)*((c/2)*D.card/ℓ) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by ring
  have summed := sum_le_sum loss
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at summed
  exact_mod_cast (show (↑((X-Y)*B) : ℝ) + (∑ d ∈ D, (((Ioc 0 Y).filter fun k => (d*k+1).Prime).card : ℝ)) +
      (∑ d ∈ D, ∑ q ∈ Q, (((Ioc 0 (X/q)).filter fun k => ((d*q)*k+1).Prime).card : ℝ)) ≤ (∑ d ∈ D, (((Ioc 0 X).filter fun k => (d*k+1).Prime).card : ℝ)) by
    linarith only [hbX, summed])


end AGPDoubleSieve

/- Deweight a progression estimate at the common AGP endpoint. -/

namespace AGPProgressionLower

open Finset
open scoped ArithmeticFunction

/-- A common endpoint `x` controls the error at the progression-specific
endpoint `d*X+1`. The Chebyshev bound and a prime-power upper bound then give
a prime count of the scale `X*(d/φ(d))/log X`. -/
theorem lower_of_weighted {d X x : ℕ} (hd : 0 < d) (hX : 2 ≤ X)
    (hx : d*X+1 ≤ x) (hLog : Real.log (x : ℝ) ≤ 2*Real.log ((X : ℝ)+2))
    (hGlobal : ((d*X+1 : ℕ) : ℝ)/2 ≤ Chebyshev.psi ((d*X+1 : ℕ) : ℝ))
    (hPowers : Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) ≤ (X : ℝ)/8)
    (hError : |(∑ p ∈ (Ioc 0 (d*X+1)).filter (fun p => p % d = 1 % d), Λ p) -
      Chebyshev.psi ((d*X+1 : ℕ) : ℝ)/d.totient|
      ≤ (X : ℝ)/8) :
    (1/8 : ℝ)*((d : ℝ)/d.totient)*X/Real.log ((X : ℝ)+2)
      ≤ (((Ioc 0 X).filter (fun k => (d*k+1).Prime)).card : ℝ) := by
  let y := d*X+1
  let A := (Ioc 0 y).filter (fun p => p % d = 1 % d)
  let P := A.filter Nat.Prime
  let T := (Ioc 0 X).filter (fun k => (d*k+1).Prime)
  let f (p : ℕ) := (p-1)/d
  have recover (p : ℕ) (hp : p ∈ P) : d*f p+1 = p := by
    have hr := mem_filter.mp (mem_filter.mp hp).1
    have hprime := (mem_filter.mp hp).2
    have hmod : 1 ≡ p [MOD d] := hr.2.symm
    have dvd : d ∣ p-1 := (Nat.modEq_iff_dvd' hprime.one_lt.le).mp hmod
    calc
      d*f p+1 = (p-1)+1 := by
        change d*((p-1)/d)+1 = (p-1)+1
        rw [mul_comm d, Nat.div_mul_cancel dvd]
      _ = p := Nat.sub_add_cancel hprime.one_lt.le
  have card : P.card ≤ T.card := by
    apply card_le_card_of_injOn f
    · intro p hp
      have hp' : p ∈ P := hp
      have hpr := (mem_filter.mp hp').2
      have hpy := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp').1).1).2
      have hrec := recover p hp'
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩)
      · by_contra! h
        have hz : f p = 0 := by omega
        rw [hz, mul_zero, zero_add] at hrec
        exact hpr.ne_one hrec.symm
      · have : d*f p ≤ d*X := by dsimp [y] at hpy; omega
        exact Nat.le_of_mul_le_mul_left this hd
      · rwa [hrec]
    · intro p hp q hq eq
      exact (recover p hp).symm.trans (eq ▸ recover q hq)
  have split : (∑ p ∈ A, Λ p) =
      ∑ p ∈ P, Real.log p + ∑ p ∈ A.filter (fun p => ¬p.Prime), Λ p := by
    rw [← sum_filter_add_sum_filter_not A Nat.Prime]
    congr 1
    apply sum_congr rfl
    intro p hp
    exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2
  have hpowers : ∑ p ∈ A.filter (fun p => ¬p.Prime), Λ p ≤ (X : ℝ)/8 := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hPowers
    apply le_trans _ hPowers
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp', hnp⟩ := mem_filter.mp hp
      obtain ⟨hpY, _⟩ := mem_filter.mp hp'
      obtain ⟨hp0, hpy⟩ := mem_Ioc.mp hpY
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0, hpy.trans hx⟩, hnp⟩
    · intro p _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hxpos : (1 : ℝ) < x := by
    have hdx : X ≤ d*X := calc
      X = 1*X := (one_mul X).symm
      _ ≤ d*X := Nat.mul_le_mul_right X hd
    exact_mod_cast (show 1 < x by omega)
  have hXreal : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have logpos : 0 < Real.log ((X : ℝ)+2) := Real.log_pos (by linarith)
  have hsum : ∑ p ∈ P, Real.log p ≤ (T.card : ℝ)*Real.log (x : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ P, Real.log (x : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpY, _⟩ := mem_filter.mp (mem_filter.mp hp).1
        obtain ⟨hp0, hpy⟩ := mem_Ioc.mp hpY
        exact Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hpy.trans hx)
      _ = (P.card : ℝ)*Real.log (x : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (Real.log_pos hxpos).le
  have φpos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have ratio : (1 : ℝ) ≤ (d : ℝ)/d.totient :=
    (one_le_div φpos).mpr (by exact_mod_cast Nat.totient_le d)
  have ratioX : (X : ℝ) ≤ ((d : ℝ)/d.totient)*X := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg X)
  have main : ((d : ℝ)/d.totient)*X/2 ≤ Chebyshev.psi (y : ℝ)/d.totient := by
    rw [div_mul_eq_mul_div, div_right_comm]
    refine div_le_div_of_nonneg_right (le_trans ?_ hGlobal) φpos.le
    push_cast
    linarith
  have error := (abs_le.mp hError).1
  change -((X : ℝ)/8) ≤ (∑ p ∈ A, Λ p) - Chebyshev.psi (y : ℝ)/d.totient at error
  rw [split] at error
  have lower : ((d : ℝ)/d.totient)*X/4 ≤ (T.card : ℝ)*Real.log (x : ℝ) := by
    linarith only [ratioX, main, error, hpowers, hsum]
  have upper := lower.trans (mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg T.card))
  apply (div_le_iff₀ logpos).mpr
  linarith only [upper]


/-- The elementary Chebyshev estimate is sufficient for the untwisted term. -/
theorem psi_ge_half {n : ℕ} (hn : 100 ≤ n) : (n : ℝ)/2 ≤ Chebyshev.psi (n : ℝ) := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have xn : (0 : ℝ) < (n : ℝ)+1 := by linarith
  have step := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/20 by positivity)
  rw [Real.log_div xn.ne' (by norm_num)] at step
  have log20 : Real.log 20 ≤ 5 := by
    have hl := Real.log_le_log (show (0 : ℝ) < 20 by norm_num) (show (20 : ℝ) ≤ 2^5 by norm_num)
    rw [Real.log_pow] at hl
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hl hu
    linarith
  have logn : Real.log ((n : ℝ)+1) ≤ (n : ℝ)/10 := by linarith
  have lo : (3/5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have main := Chebyshev.psi_ge n
  have scaled := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) n)
  linarith only [logn, main, scaled]



end AGPProgressionLower

/- Assemble the finite certificate in the second AGP averaging step. -/

namespace AGPSecondAveraging

open Finset
open scoped ArithmeticFunction

/-- The arithmetic part of the second averaging step. The endpoint assumptions
are certified by Landau–Page and the estimates on the chosen cutoff. -/
theorem certificate (hBT : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1.H2) (Q : Finset ℕ) {W X Y B E : ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hQCard : 87040 ≤ Q.card) (hLarge : ∀ q ∈ Q, Q.card^2 ≤ q)
    (hE : E = 1 ∨ E.Prime) (hX : 100 ≤ X) (hYX : Y < X)
    (hQY : ∀ q ∈ Q, q ≤ Y) (hY2 : Y^2 ≤ X)
    (hThreshold : (W : ℝ) * (1 + Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ B)
    (hY : (Y : ℝ) ≤ (1/32)*X/Real.log ((X : ℝ)+2))
    (hB : (B : ℝ) ≤ (1/16)*(2 : ℝ)^(Q.card-2)/Real.log ((X : ℝ)+2))
    (hLog : Real.log (((∏ q ∈ Q, q : ℕ)*X+1 : ℕ) : ℝ) ≤ 2*Real.log ((X : ℝ)+2))
    (hPowers : Chebyshev.psi (((∏ q ∈ Q, q : ℕ)*X+1 : ℕ) : ℝ) -
      Chebyshev.theta (((∏ q ∈ Q, q : ℕ)*X+1 : ℕ) : ℝ) ≤ (X : ℝ)/8)
    (hAP : ∀ d : ℕ, 0 < d → d ∣ ∏ q ∈ Q, q → d.Coprime E →
      |(∑ p ∈ (Ioc 0 (d*X+1)).filter (fun p => p % d = 1 % d), Λ p) -
        Chebyshev.psi ((d*X+1 : ℕ) : ℝ)/d.totient| ≤ (X : ℝ)/8) :
    ∃ (D : Finset ℕ) (B Y X : ℕ),
      (∀ d ∈ D, 0 < d ∧ d < ∏ q ∈ Q, q ∧ d ∣ ∏ q ∈ Q, q) ∧
      Y < X ∧ (∀ q ∈ Q, q ≤ Y) ∧
      (W : ℝ) * (1 + Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ (B : ℝ) ∧
      (X - Y) * B + (∑ d ∈ D, ((Ioc 0 Y).filter fun m => (d*m+1).Prime).card) +
          (∑ d ∈ D, ∑ q ∈ Q,
            ((Ioc 0 (X/q)).filter fun m => (d*q*m+1).Prime).card)
        ≤ ∑ d ∈ D, ((Ioc 0 X).filter fun m => (d*m+1).Prime).card := by
  let L : ℕ := ∏ q ∈ Q, q
  have hNonempty : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨D, large, eligible⟩ := AGPDivisorFamily.exists_proper_divisors Q hQ hNonempty E hE
  have hQsq (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ q^2 ≤ X :=
    ⟨hQ q hq, (Nat.pow_le_pow_left (hQY q hq) 2).trans hY2⟩
  have hRecip : ∑ q ∈ Q, (1 : ℝ)/q ≤ (1/8 : ℝ)/10880 := by
    refine (AGPDivisorFamily.reciprocal_sum_le Q hNonempty hLarge).trans ?_
    have hcard : (87040 : ℝ) ≤ Q.card := by exact_mod_cast hQCard
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 87040) hcard).trans (by norm_num)
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hLogX : 0 < Real.log ((X : ℝ)+2) := Real.log_pos (by linarith)
  have hB' : (B : ℝ) ≤ (1/8 : ℝ)/2*D.card/Real.log ((X : ℝ)+2) := by
    refine hB.trans (div_le_div_of_nonneg_right ?_ hLogX.le)
    norm_num
    exact_mod_cast large
  have apRows (d : ℕ) (hd : d ∈ D) :
      (1/8 : ℝ)*((d : ℝ)/d.totient)*X/Real.log ((X : ℝ)+2) ≤ (((Ioc 0 X).filter fun k => (d*k+1).Prime).card : ℝ) := by
    obtain ⟨hd0, hlt, hdiv, hcop⟩ := eligible d hd
    have hdx : X ≤ d*X := calc
      _ = 1*X := (one_mul X).symm
      _ ≤ _ := Nat.mul_le_mul_right X hd0
    have hdx1 : 100 ≤ d*X+1 := by omega
    have hle : d*X+1 ≤ L*X+1 := Nat.succ_le_succ (Nat.mul_le_mul_right X hlt.le)
    exact AGPProgressionLower.lower_of_weighted hd0 (by omega) hle hLog
      (AGPProgressionLower.psi_ge_half hdx1) hPowers (hAP d hd0 hdiv hcop)
  have inequality := AGPDoubleSieve.inequality_of_progressions hBT Q D (X := X) (Y := Y) (B := B)
    (c := (1/8 : ℝ)) (by norm_num) (by omega) (fun d hd => (eligible d hd).1)
    hQsq hRecip (by rw [show (1/8 : ℝ)/4 = 1/32 by norm_num]; exact hY) hB' apRows
  exact ⟨D, B, Y, X, fun d hd => ⟨(eligible d hd).1, (eligible d hd).2.1, (eligible d hd).2.2.1⟩,
    hYX, hQY, hThreshold, inequality⟩


end AGPSecondAveraging

/-
# Simultaneous numerical cutoffs for the AGP construction

The estimates are uniform in the size and modulus parameters once the size of
the prime set is sufficiently large. One exponential bound on a polynomial
controls all polynomial prefactors.
-/

open Filter

namespace AGPCutoffBounds

private theorem eventually_poly_le_exp (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, K * (m : ℝ) ^ 8 ≤ Real.exp ((m : ℝ) / 4) := by
  have hlim := (tendsto_exp_mul_div_rpow_atTop (8 : ℝ) (1 / 4 : ℝ)
    (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 hlim) K, eventually_ge_atTop (1 : ℕ)] with m hm hm₁
  change K ≤ Real.exp ((1 / 4 : ℝ) * m) / (m : ℝ) ^ (8 : ℝ) at hm
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h := (le_div_iff₀ (pow_pos hmpos 8)).1 hm
  rwa [show (1 / 4 : ℝ) * m = (m : ℝ) / 4 by ring] at h

/-- Uniform cutoffs with an arbitrary nonnegative coefficient on the logarithmic error. -/
theorem eventually_bounds_of_error_coefficient {c₁ c₂ C D : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC : 0 < C) (hD : 0 ≤ D) :
    ∀ᶠ m : ℕ in atTop, ∀ W L : ℕ, 1 ≤ W → 1 ≤ L →
      Real.log (W : ℝ) ≤ (m : ℝ) / 4 →
      Real.log (L : ℝ) ≤ (m : ℝ) * ((m : ℝ) / 4 + 1) →
      let X : ℕ := 2 ^ (m ^ 6)
      let x : ℕ := L * X + 1
      let Y : ℕ := W + 1
      let B : ℕ := ⌈(W : ℝ) * (1 + Real.log (L : ℝ))⌉₊
      2 ≤ X ∧ Y < X ∧ Y ^ 2 ≤ X ∧
      Real.log (x : ℝ) ≤ 2 * Real.log ((X : ℝ) + 2) ∧
      (L : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) ∧
      2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ (X : ℝ) / 8 ∧
      C * x * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) +
          D * Real.log (L : ℝ) * Real.log (x : ℝ) ≤ (X : ℝ) / 8 ∧
      (Y : ℝ) ≤ (1 / 32 : ℝ) * X / Real.log ((X : ℝ) + 2) ∧
      (B : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (m - 2 : ℕ) / Real.log ((X : ℝ) + 2) := by
  let a := Real.log 2
  have ha₂ : (2 / 3 : ℝ) ≤ a := by
    change (2 / 3 : ℝ) ≤ Real.log 2
    linarith only [Real.log_two_gt_d9]
  have ha₁ : a ≤ 1 := by
    change Real.log 2 ≤ (1 : ℝ)
    linarith only [Real.log_two_lt_d9]
  have ha₀ : 0 < a := by linarith
  let T := max 8 (max (1 / (c₁ * Real.sqrt a)) (2 / (c₂ * Real.sqrt a)))
  let K := max 128 (max (32 * C) (32 * D))
  have hthreshold : ∀ᶠ m : ℕ in atTop, T ≤ (m : ℝ) :=
    tendsto_atTop.1 tendsto_natCast_atTop_atTop T
  filter_upwards [hthreshold, eventually_poly_le_exp K] with m hm hpoly
  intro W L hW hL hlogW hlogL
  dsimp only
  let t : ℝ := m
  let X : ℕ := 2 ^ (m ^ 6)
  let x : ℕ := L * X + 1
  let Y : ℕ := W + 1
  let B : ℕ := ⌈(W : ℝ) * (1 + Real.log (L : ℝ))⌉₊
  change 2 ≤ X ∧ Y < X ∧ Y ^ 2 ≤ X ∧
    Real.log (x : ℝ) ≤ 2 * Real.log ((X : ℝ) + 2) ∧
    (L : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) ∧
    2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ (X : ℝ) / 8 ∧
    C * x * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) +
        D * Real.log (L : ℝ) * Real.log (x : ℝ) ≤ (X : ℝ) / 8 ∧
    (Y : ℝ) ≤ (1 / 32 : ℝ) * X / Real.log ((X : ℝ) + 2) ∧
    (B : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (m - 2 : ℕ) / Real.log ((X : ℝ) + 2)
  have ht₈ : 8 ≤ t := (le_max_left _ _).trans hm
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have ht₂ : t ≤ t ^ 2 := by nlinarith [mul_nonneg ht₀.le (sub_nonneg.mpr ht₁)]
  have ht₂₁ : 1 ≤ t ^ 2 := ht₁.trans ht₂
  have hlarge : 8 * t ^ 2 ≤ a * t ^ 6 := by
    have h₄ : (16 : ℝ) ≤ t ^ 4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show 2 ≤ t by linarith) 4
      norm_num at h
      exact h
    have h₆ : 16 * t ^ 2 ≤ t ^ 6 := by
      calc
        _ ≤ t ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg t)
        _ = _ := by ring
    calc
      _ ≤ a * (16 * t ^ 2) := by
        nlinarith only [mul_nonneg (show 0 ≤ a - 1 / 2 by linarith) (sq_nonneg t)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₆ ha₀.le
  have hroom : a + t ^ 2 + 2 * t ≤ a * t ^ 6 := by
    linarith only [ha₁, ht₂, ht₂₁, hlarge]
  have hpolyk {M : ℝ} (hM : 0 ≤ M) (hMK : M ≤ K) {n : ℕ} (hn : n ≤ 8) :
      M * t ^ n ≤ Real.exp (t / 4) := by
    calc
      _ ≤ M * t ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht₁ hn) hM
      _ ≤ K * t ^ 8 := mul_le_mul_of_nonneg_right hMK (by positivity)
      _ ≤ _ := hpoly
  have h128 : (128 : ℝ) ≤ K := le_max_left _ _
  have hC32 : 32 * C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hD32 : 32 * D ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hexpt : Real.exp (t / 4) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  have hdecay_prod {u : ℝ} (hu : u ≤ Real.exp t) : u * Real.exp (-t) ≤ 1 := by
    calc
      _ ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hXexp : (X : ℝ) = Real.exp (a * t ^ 6) := by
    simp only [X, Nat.cast_pow, Nat.cast_ofNat, t, a]
    rw [mul_comm, ← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hXlog : Real.log (X : ℝ) = a * t ^ 6 := by rw [hXexp, Real.log_exp]
  have hXreal : (2 : ℝ) ≤ X := by
    rw [hXexp, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by change a ≤ a * t ^ 6; linarith only [hroom, ht₀, sq_nonneg t])
  have hXpos : (0 : ℝ) < X := by linarith
  have hXge : 2 ≤ X := by exact_mod_cast hXreal
  have hWreal : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hLreal : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hWpos : 0 < (W : ℝ) := by linarith
  have hLpos : 0 < (L : ℝ) := by linarith
  have hlogL₀ : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hLreal
  have hlogL₂ : Real.log (L : ℝ) ≤ t ^ 2 := by
    change Real.log (L : ℝ) ≤ t * (t / 4 + 1) at hlogL
    nlinarith only [hlogL, mul_nonneg ht₀.le (show 0 ≤ 3 * t / 4 - 1 by linarith)]
  have hLexp : (L : ℝ) ≤ Real.exp (t ^ 2) := (Real.log_le_iff_le_exp hLpos).mp hlogL₂
  have hWexp : (W : ℝ) ≤ Real.exp (t / 4) := (Real.log_le_iff_le_exp hWpos).mp hlogW
  have hLX : (X : ℝ) ≤ (L : ℝ) * X := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hLreal hXpos.le
  have hxLower : (X : ℝ) ≤ x := by
    push_cast [x]
    linarith
  have hx₀ : 0 < (x : ℝ) := hXpos.trans_le hxLower
  have hxTwo : (x : ℝ) ≤ 2 * (L : ℝ) * X := by
    push_cast [x]
    linarith only [hLX, hXreal]
  have hxUpper : (x : ℝ) ≤ Real.exp (a + t ^ 2 + a * t ^ 6) := by
    calc
      _ ≤ 2 * (L : ℝ) * X := hxTwo
      _ ≤ 2 * Real.exp (t ^ 2) * X := by gcongr
      _ = _ := by rw [Real.exp_add, Real.exp_add, hXexp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hlogxLower : a * t ^ 6 ≤ Real.log (x : ℝ) := by
    rw [← hXlog]
    exact Real.log_le_log hXpos hxLower
  have hlogxUpper : Real.log (x : ℝ) ≤ 2 * (a * t ^ 6) := by
    have h := (Real.log_le_iff_le_exp hx₀).mpr hxUpper
    linarith only [h, hroom, ht₀]
  have hlogxUpper' : Real.log (x : ℝ) ≤ 2 * t ^ 6 := by
    have h := mul_le_mul_of_nonneg_right ha₁ (show 0 ≤ t ^ 6 by positivity)
    linarith only [hlogxUpper, h]
  have hlogx₀ : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith only [hxLower, hXreal])
  have hLogPlus : Real.log ((X : ℝ) + 2) ≤ 2 * t ^ 6 := by
    have h := Real.log_le_log (by positivity : 0 < (X : ℝ) + 2)
      (show (X : ℝ) + 2 ≤ 2 * (X : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hXpos.ne', hXlog] at h
    change Real.log ((X : ℝ) + 2) ≤ a + a * t ^ 6 at h
    have h' := mul_le_mul_of_nonneg_right ha₁ (show 0 ≤ t ^ 6 by positivity)
    have h'' : 1 ≤ t ^ 6 := one_le_pow₀ ht₁
    linarith only [h, h', h'', ha₁]
  have hLogPlusPos : 0 < Real.log ((X : ℝ) + 2) := Real.log_pos (by linarith)
  have hlogComp : Real.log (x : ℝ) ≤ 2 * Real.log ((X : ℝ) + 2) := by
    have h := Real.log_le_log hXpos (show (X : ℝ) ≤ (X : ℝ) + 2 by linarith)
    rw [hXlog] at h
    linarith only [hlogxUpper, h]
  have hSqrtLog : Real.sqrt a * t ^ 3 ≤ Real.sqrt (Real.log (x : ℝ)) := by
    calc
      _ = Real.sqrt (a * t ^ 6) := by
        rw [Real.sqrt_mul ha₀.le, show t ^ 6 = (t ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      _ ≤ _ := Real.sqrt_le_sqrt hlogxLower
  have hcoef₁ : 1 ≤ c₁ * Real.sqrt a * t := by
    have ht : 1 / (c₁ * Real.sqrt a) ≤ t :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hm)
    have hc := (div_le_iff₀ (mul_pos hc₁ (Real.sqrt_pos.2 ha₀))).mp ht
    simpa only [mul_comm t] using hc
  have hcoef₂ : 2 ≤ c₂ * Real.sqrt a * t := by
    have ht : 2 / (c₂ * Real.sqrt a) ≤ t :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hm)
    have hc := (div_le_iff₀ (mul_pos hc₂ (Real.sqrt_pos.2 ha₀))).mp ht
    simpa only [mul_comm t] using hc
  have hLrange : (L : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) := by
    apply hLexp.trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hcoef₁ (sq_nonneg t)
    have h' := mul_le_mul_of_nonneg_left hSqrtLog hc₁.le
    nlinarith only [h, h']
  have hSqrtx : Real.sqrt (x : ℝ) ≤ (X : ℝ) * Real.exp (-t) := by
    have h : (x : ℝ) ≤ ((X : ℝ) * Real.exp (-t)) ^ 2 := by
      apply hxUpper.trans
      rw [hXexp, ← Real.exp_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hroom]
    have hh := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by positivity)] at hh
  have hPowerError : 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ (X : ℝ) / 8 := by
    have hdec := hdecay_prod ((hpolyk (by norm_num : (0 : ℝ) ≤ 32)
      (by linarith only [h128]) (by decide : 6 ≤ 8)).trans hexpt)
    calc
      _ ≤ 2 * ((X : ℝ) * Real.exp (-t)) * (2 * t ^ 6) := by gcongr
      _ = ((X : ℝ) / 8) * ((32 * t ^ 6) * Real.exp (-t)) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ (X : ℝ) / 8)
  have hCError : C * x * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) ≤ (X : ℝ) / 16 := by
    have hExpDecay : t ^ 2 - c₂ * Real.sqrt (Real.log (x : ℝ)) ≤ -t := by
      have h := mul_le_mul_of_nonneg_right hcoef₂ (sq_nonneg t)
      have h' := mul_le_mul_of_nonneg_left hSqrtLog hc₂.le
      nlinarith only [h, h', ht₂]
    have hCexp : 32 * C ≤ Real.exp t := by
      have h := hpolyk (by positivity : 0 ≤ 32 * C) hC32 (by decide : 0 ≤ 8)
      exact (by simpa only [pow_zero, mul_one] using h : 32 * C ≤ Real.exp (t / 4)).trans hexpt
    calc
      _ ≤ C * (2 * (L : ℝ) * X) * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) := by gcongr
      _ ≤ C * (2 * Real.exp (t ^ 2) * X) * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) := by gcongr
      _ = (X : ℝ) / 16 * (32 * C * Real.exp (t ^ 2 - c₂ * Real.sqrt (Real.log (x : ℝ)))) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
      _ ≤ (X : ℝ) / 16 * (32 * C * Real.exp (-t)) := by gcongr
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hdecay_prod hCexp) (by positivity : 0 ≤ (X : ℝ) / 16)
  have hXExpT : Real.exp t ≤ (X : ℝ) := by
    rw [hXexp]
    exact Real.exp_le_exp.mpr (by linarith only [hroom, ha₀, ht₀, sq_nonneg t])
  have hDError : D * Real.log (L : ℝ) * Real.log (x : ℝ) ≤ (X : ℝ) / 16 := by
    have hd := ((hpolyk (by positivity : 0 ≤ 32 * D) hD32 (le_refl 8)).trans hexpt).trans hXExpT
    calc
      _ ≤ D * t ^ 2 * (2 * t ^ 6) := by gcongr
      _ ≤ _ := by nlinarith only [hd]
  have hExpQuarter : 1 ≤ Real.exp (t / 4) := Real.one_le_exp (by positivity)
  have hYexp : (Y : ℝ) ≤ 2 * Real.exp (t / 4) := by
    push_cast [Y]
    linarith only [hWexp, hExpQuarter]
  have hYSqR : (Y : ℝ) ^ 2 ≤ X := by
    calc
      _ ≤ (2 * Real.exp (t / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) hYexp 2
      _ = Real.exp (a + t / 4) ^ 2 := by
        rw [Real.exp_add, show Real.exp a = 2 from Real.exp_log (by norm_num)]
      _ = Real.exp (2 * a + t / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ ≤ _ := by rw [hXexp]; exact Real.exp_le_exp.mpr (by linarith only [hlarge, ht₂, ht₂₁, ha₁])
  have hYSq : Y ^ 2 ≤ X := by exact_mod_cast hYSqR
  have hYlt : Y < X := by
    have hY₂ : 2 ≤ Y := by omega
    have hYsq' : Y < Y ^ 2 := by
      simpa only [pow_two, mul_one] using
        Nat.mul_lt_mul_of_pos_left (show 1 < Y by omega) (show 0 < Y by omega)
    exact hYsq'.trans_le hYSq
  have hHalf : Real.exp (t / 4) * Real.exp (t / 4) = Real.exp (t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hYtiny : (Y : ℝ) ≤ (1 / 32 : ℝ) * X / Real.log ((X : ℝ) + 2) := by
    have h := hpolyk (by norm_num : (0 : ℝ) ≤ 128) h128 (by decide : 6 ≤ 8)
    have hy : 32 * (Y : ℝ) * Real.log ((X : ℝ) + 2) ≤ X := calc
      _ ≤ 32 * (2 * Real.exp (t / 4)) * (2 * t ^ 6) := by gcongr
      _ = (128 * t ^ 6) * Real.exp (t / 4) := by ring
      _ ≤ Real.exp (t / 4) * Real.exp (t / 4) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.exp (t / 2) := hHalf
      _ ≤ (X : ℝ) := (Real.exp_le_exp.mpr (by linarith : t / 2 ≤ t)).trans hXExpT
    apply (le_div_iff₀ hLogPlusPos).2
    linarith only [hy]
  have hBexp : (B : ℝ) ≤ 3 * t ^ 2 * Real.exp (t / 4) := by
    calc
      _ ≤ (W : ℝ) * (1 + Real.log (L : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ Real.exp (t / 4) * (1 + t ^ 2) + Real.exp (t / 4) := by gcongr
      _ = (t ^ 2 + 2) * Real.exp (t / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [ht₂₁]) (by positivity)
  have hBtiny : (B : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (m - 2 : ℕ) / Real.log ((X : ℝ) + 2) := by
    have h := hpolyk (by norm_num : (0 : ℝ) ≤ 96) (by linarith only [h128]) (le_refl 8)
    have ham : t / 2 ≤ a * (t - 2) := by
      have hh := mul_le_mul_of_nonneg_right ha₂ (show 0 ≤ t - 2 by linarith)
      linarith only [hh, ht₈]
    have h2nat : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ (m : ℝ) by linarith)
    have hpow : Real.exp (a * (t - 2)) = (2 : ℝ) ^ (m - 2 : ℕ) := by
      change Real.exp (a * ((m : ℝ) - ((2 : ℕ) : ℝ))) = _
      rw [← Nat.cast_sub h2nat]
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hb : 16 * (B : ℝ) * Real.log ((X : ℝ) + 2) ≤ (2 : ℝ) ^ (m - 2 : ℕ) := calc
      _ ≤ 16 * (3 * t ^ 2 * Real.exp (t / 4)) * (2 * t ^ 6) := by gcongr
      _ = (96 * t ^ 8) * Real.exp (t / 4) := by ring
      _ ≤ Real.exp (t / 4) * Real.exp (t / 4) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.exp (t / 2) := hHalf
      _ ≤ (2 : ℝ) ^ (m - 2 : ℕ) := (Real.exp_le_exp.mpr ham).trans_eq hpow
    apply (le_div_iff₀ hLogPlusPos).2
    linarith only [hb]
  exact ⟨hXge, hYlt, hYSq, hlogComp, hLrange, hPowerError, by linarith only [hCError, hDError],
    hYtiny, hBtiny⟩

/-- The simultaneous cutoffs for the progression error with coefficient `1 / log 2`. -/
theorem eventually_bounds {c₁ c₂ C : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ W L : ℕ, 1 ≤ W → 1 ≤ L →
      Real.log (W : ℝ) ≤ (m : ℝ) / 4 →
      Real.log (L : ℝ) ≤ (m : ℝ) * ((m : ℝ) / 4 + 1) →
      let X : ℕ := 2 ^ (m ^ 6)
      let x : ℕ := L * X + 1
      let Y : ℕ := W + 1
      let B : ℕ := ⌈(W : ℝ) * (1 + Real.log (L : ℝ))⌉₊
      2 ≤ X ∧ Y < X ∧ Y ^ 2 ≤ X ∧
      Real.log (x : ℝ) ≤ 2 * Real.log ((X : ℝ) + 2) ∧
      (L : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) ∧
      2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ (X : ℝ) / 8 ∧
      C * x * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) +
          Real.log (L : ℝ) * Real.log (x : ℝ) / Real.log 2 ≤ (X : ℝ) / 8 ∧
      (Y : ℝ) ≤ (1 / 32 : ℝ) * X / Real.log ((X : ℝ) + 2) ∧
      (B : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (m - 2 : ℕ) / Real.log ((X : ℝ) + 2) := by
  have hD : 0 ≤ (1 : ℝ) / Real.log 2 := by positivity
  filter_upwards [eventually_bounds_of_error_coefficient hc₁ hc₂ hC hD] with m hm
  intro W L hW hL hlogW hlogL
  obtain ⟨hX, hY, hYSq, hlog, hLrange, hpow, herr, hYtiny, hBtiny⟩ := hm W L hW hL hlogW hlogL
  refine ⟨hX, hY, hYSq, hlog, hLrange, hpow, ?_, hYtiny, hBtiny⟩
  convert herr using 1
  ring

end AGPCutoffBounds

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1

open Finset Filter
open scoped ArithmeticFunction

/-- in the project's third AGP reduction. -/
theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3.H2 := by
  intro hAP hBT
  obtain ⟨c₁, c₂, C, hc₁, hc₁₂, hC, hProgressions⟩ := hAP
  have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
  obtain ⟨n₀, hProgressions⟩ := eventually_atTop.mp hProgressions
  obtain ⟨m₀, hFixed⟩ := eventually_atTop.mp (AGPCutoffBounds.eventually_bounds hc₁ hc₂ hC)
  refine ⟨max 87040 (max m₀ (max n₀ 100)), ?_⟩
  intro Q W hPrime hMin hW hShift hLog hLarge
  let m := Q.card
  let L : ℕ := ∏ q ∈ Q, q
  let X : ℕ := 2 ^ (m ^ 6)
  let x : ℕ := L*X+1
  let Y : ℕ := W+1
  let B : ℕ := ⌈(W : ℝ)*(1+Real.log (L : ℝ))⌉₊
  have high : max 87040 (max m₀ (max n₀ 100)) ≤ m := hMin
  have hL : 0 < L := prod_pos fun q hq => (hPrime q hq).pos
  obtain ⟨logW, qle, logL⟩ := AGPDivisorFamily.log_size Q hPrime hW hShift hLog
  obtain ⟨hX, hYX, hY2, hLogX, hModuli, hPrimePowers, hSmallError, hSmallY, hSmallB⟩ :=
    hFixed m (by omega) W L hW hL (by linarith) logL
  have hmX : m ≤ X := calc
    m ≤ 2 ^ m := (show m < 2 ^ m from Nat.lt_two_pow_self).le
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_self_pow (by omega : 1 ≤ m) (by decide : (6 : ℕ) ≠ 0))
  have hxX : X ≤ x := calc
    X = 1*X := (one_mul X).symm
    _ ≤ L*X := Nat.mul_le_mul_right X (show 1 ≤ L from hL)
    _ ≤ x := Nat.le_succ _
  obtain ⟨E, hE, _, accurate⟩ := hProgressions x (by omega)
  have hRealx : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have cutoffPowers : Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) ≤ (X : ℝ)/8 :=
    (Chebyshev.psi_sub_theta_le hRealx).trans hPrimePowers
  have exactRows (d : ℕ) (hd : 0 < d) (hdL : d ∣ L) (hdE : d.Coprime E) :
      |(∑ p ∈ (Ioc 0 (d*X+1)).filter (fun p => p % d = 1 % d), Λ p) -
          Chebyshev.psi ((d*X+1 : ℕ) : ℝ)/d.totient| ≤ (X : ℝ)/8 := by
    have hdle := Nat.le_of_dvd hL hdL
    have hdx : d*X+1 ≤ x := Nat.succ_le_succ (Nat.mul_le_mul_right X hdle)
    have bound := accurate d hd ((show (d : ℝ) ≤ L by exact_mod_cast hdle).trans hModuli) hdE (d*X+1) hdx
    refine bound.trans (le_trans ?_ hSmallError)
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    apply mul_le_mul
    · exact Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hdle)
    · exact Real.log_le_log (by exact_mod_cast Nat.succ_pos (d*X)) (by exact_mod_cast hdx)
    · exact Real.log_natCast_nonneg _
    · exact Real.log_natCast_nonneg _
  exact AGPSecondAveraging.certificate hBT Q (W := W) (X := X) (Y := Y) (B := B) hPrime (by omega)
    hLarge hE (by omega) hYX qle hY2 (Nat.le_ceil _) hSmallY hSmallB hLogX cutoffPowers exactRows

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1
