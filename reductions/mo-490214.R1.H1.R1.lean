import OMAReductions.R_mo_490214_R1
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.R_mo_490214_R1_H1_R1

noncomputable section
open Polynomial OMA.S_mo_490214

/-- Localize every extra common root of two centered even Bernoulli
polynomials in size, dyadic scale, and its two distances to the endpoints. -/
def H1 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N →
    ∀ z : AlgebraicClosure ℚ_[2],
      aeval z (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval z (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0 →
      z ≠ 0 → z ≠ 1 →
      N < 12*M ∧ padicValNat 2 M = padicValNat 2 N ∧
        spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) z = 1 ∧
        spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-z) = 1

/-- Exclude localized common roots at a common dyadic valuation at least two. -/
def H2 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N → N < 12*M →
      padicValNat 2 M = padicValNat 2 N → 2 ≤ padicValNat 2 M →
    ∀ z : AlgebraicClosure ℚ_[2],
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) z = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-z) = 1 →
      aeval z (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval z (Polynomial.bernoulli N - C (_root_.bernoulli N)) ≠ 0

/-- Exclude localized common roots when both dyadic valuations are one. -/
def H3 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N → N < 12*M →
      padicValNat 2 M = 1 → padicValNat 2 N = 1 →
    ∀ z : AlgebraicClosure ℚ_[2],
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) z = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-z) = 1 →
      aeval z (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval z (Polynomial.bernoulli N - C (_root_.bernoulli N)) ≠ 0

section

private theorem standard_monic : (X^2*(X-1)^2 : ℚ[X]).Monic := by
  have h : (X-1 : ℚ[X]).Monic := by simpa using (monic_X_sub_C (1:ℚ))
  exact (monic_X.pow _).mul (h.pow _)

private theorem coeff0_rationalP (n : ℕ) : (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 0 = 0 := by
  simp [Polynomial.coeff_bernoulli]

private theorem coeff1_rationalP_even (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 1 = 0 := by
  rcases he with ⟨k,hk⟩
  have hodd : Odd (n-1) := ⟨k-1, by omega⟩
  have hb := _root_.bernoulli_eq_zero_of_odd hodd (by omega : 1<n-1)
  simp [Polynomial.coeff_bernoulli, show 1≤n by omega, hb]

private theorem coeff2_rationalP_even_ne (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 2 ≠ 0 := by
  rcases he with ⟨k,hk⟩
  have hForm : n-2 = 2*(k-1) := by omega
  have hb : _root_.bernoulli (n-2) ≠ 0 := by
    rw [hForm]
    exact OMA.R_mo_490214_R1.bernoulli_two_mul_ne_zero (by omega)
  have hc : (n.choose 2 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2≤n)).ne'
  simpa [Polynomial.coeff_bernoulli, show 2≤n by omega] using mul_ne_zero hb hc

private theorem rationalP_even_ne_zero (n : ℕ) (hn : 4≤n) (he : Even n) : (Polynomial.bernoulli n - C (_root_.bernoulli n)) ≠ 0 := by
  intro h
  exact coeff2_rationalP_even_ne n hn he (by simp [h])

private theorem rootMultiplicity_rationalP_zero (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 = 2 := by
  have hp := rationalP_even_ne_zero n hn he
  have hd2 : X^2 ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i
    · exact coeff0_rationalP n
    · exact coeff1_rationalP_even n hn he
  have lower : 2 ≤ (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff hp).2 (by simpa using hd2)
  have upper : ¬ 3 ≤ (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 := by
    intro h
    have hd3 : X^3 ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
      simpa using (le_rootMultiplicity_iff hp).1 h
    exact coeff2_rationalP_even_ne n hn he ((X_pow_dvd_iff.mp hd3) 2 (by decide))
  omega

private theorem rationalP_even_reflect (n : ℕ) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).comp (1-X) = (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
  have hsgn : (-1 : ℚ[X])^n = 1 := he.neg_one_pow
  simp [sub_comp, Polynomial.bernoulli_comp_one_sub_X, hsgn]

private theorem rootMultiplicity_rationalP_one (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 1 = 2 := by
  have hArg : C (-1 : ℚ) * (X : ℚ[X]) + C 1 = 1-X := by
    norm_num
    ring
  have h := rootMultiplicity_comp_C_mul_X_add_C (Polynomial.bernoulli n - C (_root_.bernoulli n))
    (-1 : ℚ) 1 0 (by exact isUnit_one.neg)
  rw [hArg, rationalP_even_reflect n he] at h
  simpa using h.symm.trans (rootMultiplicity_rationalP_zero n hn he)

private theorem standardFactor_dvd_rationalP (n : ℕ) (hn : 4≤n) (he : Even n) :
    (X^2 * (X-1)^2 : ℚ[X]) ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
  have hp := rationalP_even_ne_zero n hn he
  have h0 := (le_rootMultiplicity_iff hp).1 (by rw [rootMultiplicity_rationalP_zero n hn he])
  have h1 := (le_rootMultiplicity_iff hp).1 (by rw [rootMultiplicity_rationalP_one n hn he])
  have hc : IsCoprime (X : ℚ[X]) (X-1) := ⟨1,-1, by ring⟩
  exact (hc.pow (m:=2) (n:=2)).mul_dvd (by simpa using h0) (by simpa using h1)

private theorem factor_rationalP_even (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)) = (X^2 * (X-1)^2 : ℚ[X]) * ((Polynomial.bernoulli n - C (_root_.bernoulli n)) /ₘ (X^2 * (X-1)^2 : ℚ[X])) := by
  have h0 : (Polynomial.bernoulli n - C (_root_.bernoulli n)) %ₘ (X^2 * (X-1)^2 : ℚ[X]) = 0 :=
    (modByMonic_eq_zero_iff_dvd standard_monic).2 (standardFactor_dvd_rationalP n hn he)
  have hT := modByMonic_add_div (Polynomial.bernoulli n - C (_root_.bernoulli n)) (X^2 * (X-1)^2 : ℚ[X])
  rw [h0,zero_add] at hT
  exact hT.symm

/-- Removal of the full forced endpoint factor leaves no rational endpoint root. -/
private theorem rationalRest_endpoint_nonzero {n : ℕ} (hn : 4≤n) (he : Even n)
    (a : ℚ) (ha : a=0 ∨ a=1) : ((Polynomial.bernoulli n - C (_root_.bernoulli n)) /ₘ (X^2 * (X-1)^2 : ℚ[X])).eval a ≠ 0 := by
  let p := (Polynomial.bernoulli n - C (_root_.bernoulli n))
  let q := ((Polynomial.bernoulli n - C (_root_.bernoulli n)) /ₘ (X^2 * (X-1)^2 : ℚ[X]))
  have hfac : p=(X^2 * (X-1)^2 : ℚ[X])*q := factor_rationalP_even n hn he
  have hp : p≠0 := rationalP_even_ne_zero n hn he
  have hp' : (X^2 * (X-1)^2 : ℚ[X])*q≠0 := hfac ▸ hp
  have hq : q≠0 := right_ne_zero_of_mul hp'
  have hroot : p.rootMultiplicity a = 2 := by
    rcases ha with rfl|rfl
    · exact rootMultiplicity_rationalP_zero n hn he
    · exact rootMultiplicity_rationalP_one n hn he
  have hs : 2 ≤ (X^2 * (X-1)^2 : ℚ[X]).rootMultiplicity a := by
    apply (le_rootMultiplicity_iff standard_monic.ne_zero).2
    rcases ha with rfl|rfl
    · simpa [] using (dvd_mul_right ((X : ℚ[X])^2) ((X-1)^2))
    · simpa [] using (dvd_mul_left ((X : ℚ[X])-1)^2 ((X : ℚ[X])^2))
  rw [hfac,rootMultiplicity_mul hp'] at hroot
  have hqmult : q.rootMultiplicity a=0 := by omega
  intro hbad
  have hpos : 0 < q.rootMultiplicity a := (rootMultiplicity_pos hq).2 hbad
  omega

/-- A checked endpoint-only assertion about centered Bernoulli roots yields
coprimality of their rational quotients by the full endpoint factor. -/

private theorem rationalRest_coprime_of_no_extra {M N : ℕ}
    (hM : 4≤M) (hN : 4≤N) (heM : Even M) (heN : Even N)
    (hOnly : ∀ x : AlgebraicClosure ℚ_[2], aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M))=0 →
      aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N))=0 → x=0 ∨ x=1) :
    IsCoprime ((Polynomial.bernoulli M - C (_root_.bernoulli M)) /ₘ (X^2 * (X-1)^2 : ℚ[X])) ((Polynomial.bernoulli N - C (_root_.bernoulli N)) /ₘ (X^2 * (X-1)^2 : ℚ[X])) := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ (AlgebraicClosure ℚ_[2]) _ _).2
  intro x
  by_contra hbad
  push Not at hbad
  have hE {n : ℕ} (hn : 4≤n) (he : Even n) (hh : (aeval x) ((Polynomial.bernoulli n - C (_root_.bernoulli n)) /ₘ (X^2 * (X-1)^2 : ℚ[X]))=0) :
      (aeval x) (Polynomial.bernoulli n - C (_root_.bernoulli n))=0 := by
    rw [factor_rationalP_even n hn he,map_mul,hh,mul_zero]
  have hroot := hOnly x (hE hM heM hbad.1) (hE hN heN hbad.2)
  have hFail (a : ℚ) (ha : a=0 ∨ a=1)
      (hx : x=(algebraMap ℚ (AlgebraicClosure ℚ_[2])) a) : False := by
    have hz := hbad.1
    rw [hx,aeval_def,eval₂_at_apply] at hz
    exact rationalRest_endpoint_nonzero hM heM a ha
      ((algebraMap ℚ (AlgebraicClosure ℚ_[2])).injective (hz.trans (map_zero _).symm))
  rcases hroot with h0|h1
  · exact hFail 0 (Or.inl rfl) (by simpa only [map_zero] using h0)
  · exact hFail 1 (Or.inr rfl) (by simpa only [map_one] using h1)

private theorem faulhaber_odd_quotient_eq (m : ℕ) (hm : 3≤m) (ho : m%2=1) :
    faulhaber m / faulhaber 3 =
      C (4 / (((m+1 : ℕ) : ℚ))) * ((Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))) /ₘ (X^2 * (X-1)^2 : ℚ[X])).comp (X+1) := by
  have he : Even (m+1) := even_iff_two_dvd.mpr ⟨(m+1)/2,by omega⟩
  have hbase :
      faulhaber m = C (((m + 1 : ℕ) : ℚ)⁻¹) * (Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))).comp (X+1) := by
    rw [faulhaber,sub_comp,C_comp,Polynomial.bernoulli_eval_one,
      OMA.R_mo_490214_R1.bernoulli_eq_bernoulli'_of_ne_one (by omega : m+1≠1)]
  have h3 : faulhaber 3 ≠ 0 := by
    rw [OMA.R_mo_490214_R1.faulhaber_three]
    exact mul_ne_zero (by simp) (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (monic_X_add_C (1:ℚ)).ne_zero))
  have hfac : faulhaber m=faulhaber 3 *
      (C (4 / (((m+1 : ℕ) : ℚ))) * ((Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))) /ₘ (X^2 * (X-1)^2 : ℚ[X])).comp (X+1)) := by
    conv_lhs => rw [hbase,factor_rationalP_even _ (by omega) he]
    rw [mul_comp, mul_comp,
      pow_comp,pow_comp,X_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right,OMA.R_mo_490214_R1.faulhaber_three]
    have hc : C (1/4:ℚ) * C (4 / (((m+1 : ℕ):ℚ))) = C ((((m+1 : ℕ):ℚ))⁻¹) := by
      rw [←map_mul,div_eq_mul_inv]
      congr 1
      ring
    rw [←hc]
    ring
  rw [hfac,mul_div_cancel_left₀ _ h3]

/-- Transfer from the centered rational quotients to the literal registered
Faulhaber quotients via a ring homomorphism and two nonzero scalars. -/
private theorem faulhaber_odd_coprime_of_centered {m n : ℕ} (hm : 3≤m) (hn : 3≤n)
    (hmo : m%2=1) (hno : n%2=1)
    (hcop : IsCoprime ((Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))) /ₘ (X^2 * (X-1)^2 : ℚ[X])) ((Polynomial.bernoulli (n+1) - C (_root_.bernoulli (n+1))) /ₘ (X^2 * (X-1)^2 : ℚ[X]))) :
    IsCoprime (faulhaber m / faulhaber 3) (faulhaber n / faulhaber 3) := by
  rw [faulhaber_odd_quotient_eq _ hm hmo,faulhaber_odd_quotient_eq _ hn hno]
  have hm0 : (4 / (((m+1 : ℕ) : ℚ))) ≠ 0 := by positivity
  have hn0 : (4 / (((n+1 : ℕ) : ℚ))) ≠ 0 := by positivity
  apply (isCoprime_mul_unit_left_left ((hm0.isUnit).map C) _ _).2
  apply (isCoprime_mul_unit_left_right ((hn0.isUnit).map C) _ _).2
  exact hcop.map (Polynomial.compRingHom (X+1))

end

theorem main : H1 → H2 → H3 → OMA.R_mo_490214_R1.H1 := by
  intro hLocal hHigh hOne m n hm hmn hmo hno
  have heM : Even (m+1) := even_iff_two_dvd.mpr ⟨(m+1)/2,by omega⟩
  have heN : Even (n+1) := even_iff_two_dvd.mpr ⟨(n+1)/2,by omega⟩
  have hM : 4 ≤ m+1 := by omega
  have hN : 4 ≤ n+1 := by omega
  have hMN : m+1 < n+1 := by omega
  apply faulhaber_odd_coprime_of_centered (by omega) (by omega) hmo hno
  apply rationalRest_coprime_of_no_extra hM hN heM heN
  intro z hzM hzN
  by_contra hends
  push Not at hends
  obtain ⟨hR,hV,hzU,hzU'⟩ := hLocal (m+1) (n+1) hM hMN heM heN z hzM hzN hends.1 hends.2
  by_cases hBig : 2 ≤ padicValNat 2 (m+1)
  · exact (hHigh (m+1) (n+1) hM hMN heM heN hR hV hBig z hzU hzU' hzM) hzN
  · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hDiv : 2^1 ∣ m+1 := by simpa only [pow_one] using even_iff_two_dvd.mp heM
    have hVal : 1 ≤ padicValNat 2 (m+1) := (padicValNat_dvd_iff_le (by omega)).1 hDiv
    have hV1 : padicValNat 2 (m+1) = 1 := by omega
    exact (hOne (m+1) (n+1) hM hMN heM heN hR hV1 (hV.symm.trans hV1) z hzU hzU' hzM) hzN

end

end OMA.R_mo_490214_R1_H1_R1
