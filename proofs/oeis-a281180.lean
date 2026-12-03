import OMAStatements.S_oeis_a281180
import Mathlib

/-!
# A281180: Bala's totient-square period conjecture

Source of the Lean proof: the-omega-institute/trureturing, file(s)
D5/S1/Recurrence/Residue/IntegralEGFComposition.lean and
D5/S1/Recurrence/Periodic/AutonomousDerivationTotientSquarePeriod.lean and
D5/S1/Recurrence/Residue/QuarticEGFFixedPoint.lean and
D5/S1/Recurrence/Periodic/BalaA281180TotientSquarePeriod.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: modules concatenated, the ring argument of PowerSeries.derivative made explicit for the pinned Mathlib, imports, options, metadata comments and axiom printouts removed, and a final bridge to the statement added.
-/

section
open PowerSeries Finset

namespace D5.S1.Recurrence.Residue.IntegralEGFComposition

/-- Factorial-normalized coefficient of a rational formal power series. -/
noncomputable def eCoeff (f : PowerSeries ℚ) (n : ℕ) : ℚ := n.factorial * coeff n f

@[simp] theorem eCoeff_zero (f : PowerSeries ℚ) : eCoeff f 0 = constantCoeff f := by
  simp [eCoeff, coeff_zero_eq_constantCoeff]

@[simp] theorem eCoeff_derivative (f : PowerSeries ℚ) (n : ℕ) :
    eCoeff (PowerSeries.derivative (R := ℚ) f) n = eCoeff f (n + 1) := by
  simp [eCoeff, coeff_derivative, Nat.factorial_succ]
  ring

theorem eCoeff_mul (f g : PowerSeries ℚ) (n : ℕ) :
    eCoeff (f * g) n =
      ∑ i ∈ range (n + 1), (n.choose i : ℚ) * eCoeff f i * eCoeff g (n - i) := by
  rw [eCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g) n, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : (n.choose i : ℚ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)
  dsimp [eCoeff]
  rw [← h]
  ring

@[simp] theorem eCoeff_X_mul (f : PowerSeries ℚ) (n : ℕ) :
    eCoeff (X * f) (n + 1) = (n + 1 : ℚ) * eCoeff f n := by
  simp [eCoeff, Nat.factorial_succ, mul_assoc]

@[simp] theorem eCoeff_exp (n : ℕ) : eCoeff (exp ℚ) n = 1 := by
  simp [eCoeff, coeff_exp, Nat.factorial_ne_zero]

@[simp] theorem eCoeff_X (n : ℕ) : eCoeff (X : PowerSeries ℚ) n = if n = 1 then 1 else 0 := by
  by_cases h : n = 1 <;> simp [eCoeff, coeff_X, h]

/-- The integral chain-rule recurrence; the inner sequence has implicit constant term zero. -/
def composition {R : Type*} [CommSemiring R] (f g : ℕ → R) : ℕ → R
  | 0 => f 0
  | n + 1 => ∑ i : Fin (n + 1), (n.choose i : R) *
      composition (fun j => f (j + 1)) g i * g (n - i + 1)
termination_by n => n

theorem composition_congr {R : Type*} [CommSemiring R] {f f' g g' : ℕ → R}
    {n : ℕ} (hf : ∀ i ≤ n, f i = f' i) (hg : ∀ i ≤ n, g i = g' i) :
    composition f g n = composition f' g' n := by
  induction n using Nat.strong_induction_on generalizing f f' with
  | h n ih =>
    cases n with
    | zero => simpa only [composition] using hf 0 (by omega)
    | succ n =>
      simp only [composition]
      apply sum_congr rfl
      intro i _
      rw [ih i i.isLt (fun j hj => hf (j + 1) (by omega))
        (fun j hj => hg j (by omega)), hg (n - i + 1) (by omega)]

/-- Natural integral EGF coefficients, independent of any congruence assertion. -/
def Natural (f : PowerSeries ℚ) : Prop := ∀ n, ∃ a : ℕ, eCoeff f n = a

/-- Integral EGF coefficients, allowing subtraction and halving of even coefficients. -/
def Integral (f : PowerSeries ℚ) : Prop := ∀ n, ∃ a : ℤ, eCoeff f n = a

end D5.S1.Recurrence.Residue.IntegralEGFComposition

end

section

namespace D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod
open scoped Classical

open Finset
namespace BalaCharP
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
theorem iterate_leibniz [Module R A] (d : Derivation R A A) (n : ℕ) (f g : A) :
    d^[n] (f*g) = ∑ k ∈ range (n+1), n.choose k • (d^[n-k] f * d^[k] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      d^[n+1] (f*g) = d (∑ k ∈ range (n+1), n.choose k • (d^[n-k] f*d^[k] g)) := by
        rw [Function.iterate_succ_apply', ih]
      _ = (∑ k ∈ range (n+1), n.choose k • (d^[n-k+1] f*d^[k] g)) +
          ∑ k ∈ range (n+1), n.choose k • (d^[n-k] f*d^[k+1] g) := by
        simp only [map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
          Function.iterate_succ_apply', nsmul_add, sum_add_distrib]
        simp only [mul_comm, add_comm]
      _ = (∑ k ∈ range (n+1), n.choose (k+1) • (d^[n-k] f*d^[k+1] g)) +
          1 • (d^[n+1] f*d^[0] g) +
          ∑ k ∈ range (n+1), n.choose k • (d^[n-k] f*d^[k+1] g) := by
        congr 1
        refine (sum_range_succ' _ _).trans (congrArg₂ (·+·) ?_ ?_)
        · rw [sum_range_succ, Nat.choose_succ_self, zero_smul, add_zero]
          apply sum_congr rfl
          intro k hk
          rw [mem_range] at hk
          rw [show n - (k+1)+1 = n-k by omega]
        · rw [Nat.choose_zero_right, Nat.sub_zero]
      _ = ((∑ k ∈ range (n+1), n.choose k • (d^[n-k] f*d^[k+1] g)) +
          ∑ k ∈ range (n+1), n.choose (k+1) • (d^[n-k] f*d^[k+1] g)) +
          1 • (d^[n+1] f*d^[0] g) := by abel
      _ = (∑ k ∈ range (n+1), (n+1).choose (k+1) •
          (d^[n+1-(k+1)] f*d^[k+1] g)) + 1 • (d^[n+1] f*d^[0] g) := by
        simp_rw [Nat.choose_succ_succ, Nat.add_sub_add_right, add_smul, sum_add_distrib]
      _ = ∑ k ∈ range (n+1+1), (n+1).choose k •
          (d^[n+1-k] f*d^[k] g) := by
        rw [sum_range_succ' _ (n+1), Nat.choose_zero_right, Nat.sub_zero]
private theorem iterate_prime_leibniz {p : ℕ} [CharP A p] (hp : p.Prime)
    (d : Derivation R A A) (f g : A) :
    d^[p] (f*g) = d^[p] f * g + f * d^[p] g := by
  rw [iterate_leibniz, sum_range_succ]
  have hmid : (∑ k ∈ range p, p.choose k • (d^[p-k] f*d^[k] g)) = d^[p] f*g := by
    rw [sum_eq_single 0]
    · simp
    · intro k hk hk0
      have hz : (p.choose k : A) = 0 :=
        (CharP.cast_eq_zero_iff A p _).mpr (hp.dvd_choose_self hk0 (mem_range.mp hk))
      simp [nsmul_eq_mul,hz]
    · simp [hp.pos]
  rw [hmid]
  simp
private noncomputable def primeIterate {p : ℕ} [CharP A p] (hp : p.Prime)
    (d : Derivation R A A) : Derivation R A A where
  toLinearMap := d.toLinearMap ^ p
  map_one_eq_zero' := by
    simp only [Module.End.pow_apply, Derivation.coeFn_coe]
    change d^[p] 1 = 0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hm, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    simp only [iterate_map_zero]
  leibniz' f g := by
    simp only [Module.End.pow_apply, Derivation.coeFn_coe]
    change d^[p] (f*g) = _
    rw [iterate_prime_leibniz hp]
    simp [smul_eq_mul,add_comm,mul_comm]
private theorem primeIterate_apply {p : ℕ} [CharP A p] (hp : p.Prime)
    (d : Derivation R A A) (f : A) : primeIterate hp d f = d^[p] f := by
  exact Module.End.pow_apply d.toLinearMap p f
private theorem restricted_power_scalar {p : ℕ} [CharP A p] (hp : p.Prime)
    (y : A) (d d0 : Derivation R A A)
    (hext : ∀ d e : Derivation R A A, d y = e y → d = e)
    (hd0 : d0 y = 1)
    (hker : ∀ f : A, d0 f = 0 → ∃ a : R, f = algebraMap R A a)
    (hu : IsUnit (d y)) :
    ∃ a : R, primeIterate hp d = a • d := by
  obtain ⟨u,hu⟩ := hu
  let e := primeIterate hp d
  let B : A := (↑u⁻¹ : A) * e y
  have he : e = B • d := by
    apply hext
    simp [B,Derivation.smul_apply,smul_eq_mul,←hu,mul_comm,mul_left_comm]
  have hd : d = d y • d0 := by
    apply hext
    simp [Derivation.smul_apply,hd0,smul_eq_mul]
  have hcomm : d (e y) = e (d y) := by
    dsimp [e]
    rw [primeIterate_apply,primeIterate_apply]
    exact (Function.iterate_succ_apply' (⇑d) p y).symm.trans
      (Function.iterate_succ_apply (⇑d) p y)
  have hB : d B = 0 := by
    rw [he,Derivation.smul_apply,Derivation.smul_apply,smul_eq_mul,
      smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hcomm
    have hz : d y * d B = 0 := add_eq_left.mp hcomm
    apply u.isUnit.mul_left_cancel
    simpa [hu] using hz
  have hB0 : d0 B = 0 := by
    have hz : d y * d0 B = 0 := by
      have hh := congrArg (fun D : Derivation R A A => D B) hd
      simpa only [hB,Derivation.smul_apply,smul_eq_mul] using hh.symm
    apply u.isUnit.mul_left_cancel
    simpa [hu] using hz
  obtain ⟨a,ha⟩ := hker B hB0
  refine ⟨a, ?_⟩
  rw [show primeIterate hp d = e by rfl,he,ha]
  ext f
  simp [Derivation.smul_apply,Algebra.smul_def]
end BalaCharP
open Polynomial
namespace BalaJets
noncomputable section
variable {R : Type*} [CommRing R]
theorem root_pow_zero (L : ℕ) : (AdjoinRoot.root (X^L : Polynomial R))^L = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow]
  exact AdjoinRoot.mk_self
private theorem jet_derivation_stable (L : ℕ) (hL : (L:R) = 0) (P f : Polynomial R)
    (hf : AdjoinRoot.mk (X^L : Polynomial R) f = 0) :
    AdjoinRoot.mk (X^L : Polynomial R) (Polynomial.mkDerivation R P f) = 0 := by
  apply AdjoinRoot.mk_eq_zero.mpr
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_eq_zero.mp hf
  simp only [Polynomial.mkDerivation_apply, smul_eq_mul, derivative_mul,
    derivative_X_pow, hL, C_0, zero_mul, zero_add]
  exact dvd_mul_right _ _ |>.mul_right _
theorem existsJetDerivation (L : ℕ) (hL : (L:R) = 0) (P : Polynomial R) :
    ∃ d : Derivation R (AdjoinRoot (X^L : Polynomial R)) (AdjoinRoot (X^L : Polynomial R)),
      ∀ f : Polynomial R, d (AdjoinRoot.mk (X^L : Polynomial R) f) =
        AdjoinRoot.mk (X^L : Polynomial R) (f.derivative * P) := by
  refine ⟨Derivation.liftOfSurjective (f := AdjoinRoot.mkₐ (X^L : Polynomial R))
    AdjoinRoot.mk_surjective (jet_derivation_stable L hL P), ?_⟩
  intro f
  exact Derivation.liftOfSurjective_apply
    (f := AdjoinRoot.mkₐ (X^L : Polynomial R)) AdjoinRoot.mk_surjective
    (jet_derivation_stable L hL P) f
noncomputable def jetDerivation (L : ℕ) (hL : (L:R) = 0) (P : Polynomial R) :
    Derivation R (AdjoinRoot (Polynomial.X ^ L : Polynomial R)) (AdjoinRoot (Polynomial.X ^ L : Polynomial R)) :=
  Classical.choose (existsJetDerivation L hL P)
private theorem jetDerivation_mk (L : ℕ) (hL : (L:R) = 0) (P f : Polynomial R) :
    jetDerivation L hL P (AdjoinRoot.mk (X^L : Polynomial R) f) =
      AdjoinRoot.mk (X^L : Polynomial R) (f.derivative * P) := by
  exact Classical.choose_spec (existsJetDerivation L hL P) f
theorem jetDerivation_root (L : ℕ) (hL : (L:R) = 0) (P : Polynomial R) :
    jetDerivation L hL P (AdjoinRoot.root (X^L : Polynomial R)) =
      AdjoinRoot.mk (X^L : Polynomial R) P := by
  rw [← AdjoinRoot.mk_X, jetDerivation_mk, derivative_X, one_mul]
private theorem jet_derivation_ext (L : ℕ)
    {d e : Derivation R (AdjoinRoot (Polynomial.X ^ L : Polynomial R)) (AdjoinRoot (Polynomial.X ^ L : Polynomial R))}
    (h : d (AdjoinRoot.root (X^L : Polynomial R)) = e (AdjoinRoot.root (X^L : Polynomial R))) :
    d = e := by
  exact Derivation.ext_of_adjoin_eq_top _ AdjoinRoot.adjoinRoot_eq_top (Set.eqOn_singleton.2 h)
private theorem jet_unit_of_constant_one (L : ℕ) (P : Polynomial R) (hP : P.coeff 0 = 1) :
    IsUnit (AdjoinRoot.mk (X^L : Polynomial R) P) := by
  have hd : (X : Polynomial R) ∣ P-1 := by
    rw [X_dvd_iff]
    simp [hP]
  obtain ⟨Q,hQ⟩ := hd
  have he : AdjoinRoot.mk (X^L : Polynomial R) P =
      1 + AdjoinRoot.root (X^L : Polynomial R) * AdjoinRoot.mk (X^L : Polynomial R) Q := by
    have h := congrArg (AdjoinRoot.mk (X^L : Polynomial R)) hQ
    simpa [map_sub, map_mul, AdjoinRoot.mk_X, sub_eq_iff_eq_add, add_comm] using h
  rw [he]
  apply IsNilpotent.isUnit_one_add
  refine ⟨L, ?_⟩
  rw [mul_pow, root_pow_zero, zero_mul]
section CharP
variable [IsDomain R] {p : ℕ} [CharP R p]
private theorem polynomial_constant_of_derivative_zero (hp : p.Prime) (f : Polynomial R)
    (hdeg : f.natDegree < p) (hd : f.derivative = 0) : f = C (f.coeff 0) := by
  have he := Polynomial.expand_contract p hd hp.ne_zero
  have hmul : (contract p f).natDegree * p < p := by
    rw [← Polynomial.natDegree_expand, he]
    exact hdeg
  have hc0 : (contract p f).natDegree = 0 := by
    by_contra hn
    have hle : p ≤ (contract p f).natDegree * p := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right p (Nat.one_le_iff_ne_zero.mpr hn)
    omega
  calc
    f = expand R p (contract p f) := he.symm
    _ = expand R p (C ((contract p f).coeff 0)) :=
      congrArg (expand R p) (eq_C_of_natDegree_eq_zero hc0)
    _ = C (f.coeff 0) := by simp [coeff_contract hp.ne_zero]

private theorem jet_derivative_kernel (hp : p.Prime) (f : AdjoinRoot (Polynomial.X ^ p : Polynomial R))
    (hf : jetDerivation p (CharP.cast_eq_zero R p) 1 f = 0) :
    ∃ a : R, f = algebraMap R (AdjoinRoot (Polynomial.X ^ p : Polynomial R)) a := by
  let g := AdjoinRoot.modByMonicHom (monic_X_pow p : (X^p : Polynomial R).Monic) f
  have hmk : AdjoinRoot.mk (X^p : Polynomial R) g = f := AdjoinRoot.mk_leftInverse _ f
  have hdeg : g.natDegree < p := by
    obtain ⟨g0,hg0⟩ := AdjoinRoot.mk_surjective f
    dsimp [g]
    rw [← hg0, AdjoinRoot.modByMonicHom_mk]
    simpa using natDegree_modByMonic_lt g0 (monic_X_pow p)
      (by
        intro he
        have hh := congrArg natDegree he
        simp only [natDegree_X_pow,natDegree_one] at hh
        exact hp.ne_zero hh)
  have hd0 : AdjoinRoot.mk (X^p : Polynomial R) g.derivative = 0 := by
    have h := jetDerivation_mk p (CharP.cast_eq_zero R p) (1 : Polynomial R) g
    rw [hmk, hf, mul_one] at h
    exact h.symm
  have hd : g.derivative = 0 := by
    by_contra hn
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow p) hn
      (by simpa using lt_of_le_of_lt ((natDegree_derivative_le g).trans (Nat.sub_le _ _)) hdeg) hd0
  refine ⟨g.coeff 0, ?_⟩
  rw [← hmk, polynomial_constant_of_derivative_zero hp g hdeg hd]
  simp only [coeff_C,ite_true]
  rfl
end CharP
end
end BalaJets
namespace BalaScalarAnnihilator
variable {R : Type*} [Ring R] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) R]
private theorem power_progression (A : R) (c : ZMod p)
    (h : A^p = c • A) (j : ℕ) :
    A^(1+j*(p-1)) = c^j • A := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  induction j with
  | zero => simp
  | succ j ih =>
    have he : 1+(j+1)*(p-1) = (1+j*(p-1))+(p-1) := by rw [Nat.add_mul,one_mul]; omega
    rw [he,pow_add,ih,smul_mul_assoc,← pow_succ',Nat.sub_add_cancel hp,h,smul_smul,←pow_succ]
private theorem local_annihilator (A : R) (c : ZMod p) (h : A^p = c • A) :
    A^p * (A^((p-1)^2)-1) = 0 := by
  by_cases hc : c=0
  · simp [h,hc]
  · have hperiod : A^((p-1)^2+1) = A := by
      have hh := power_progression A c h (p-1)
      simpa [pow_two, Nat.add_comm, ZMod.pow_card_sub_one_eq_one hc] using hh
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    calc
      A^p * (A^((p-1)^2)-1) = A^(p-1)*(A^((p-1)^2+1)-A) := by
        simp only [mul_sub,mul_one,←pow_add]
        rw [show p+((p-1)^2) = (p-1)+((p-1)^2+1) by omega,
          ← pow_succ,show (p-1)+1=p by omega]
      _ = 0 := by rw [hperiod,sub_self,mul_zero]
end BalaScalarAnnihilator
namespace BalaLocalPrime
open Polynomial BalaCharP BalaJets BalaScalarAnnihilator
noncomputable section
variable {p : ℕ} [Fact p.Prime]
private local instance jetNontrivial : Nontrivial (AdjoinRoot (Polynomial.X ^ p : Polynomial (ZMod p))) :=
  AdjoinRoot.nontrivial (X^p : Polynomial (ZMod p)) (by simpa using (Fact.out : p.Prime).ne_zero)
private local instance jetCharP : CharP (AdjoinRoot (Polynomial.X ^ p : Polynomial (ZMod p))) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (AdjoinRoot (Polynomial.X ^ p : Polynomial (ZMod p)))) p
    (Fact.out : p.Prime).ne_zero
private theorem jet_restricted_power (P : Polynomial (ZMod p)) (hP : P.coeff 0 = 1) :
    ∃ a : ZMod p,
      primeIterate (Fact.out : p.Prime) (jetDerivation p (CharP.cast_eq_zero (ZMod p) p) P) =
        a • jetDerivation p (CharP.cast_eq_zero (ZMod p) p) P := by
  apply restricted_power_scalar (Fact.out : p.Prime)
    (AdjoinRoot.root (X^p : Polynomial (ZMod p))) _
    (jetDerivation p (CharP.cast_eq_zero (ZMod p) p) 1)
  · intro d e h
    exact jet_derivation_ext p h
  · rw [jetDerivation_root,map_one]
  · intro f hf
    exact jet_derivative_kernel (Fact.out : p.Prime) f hf
  · rw [jetDerivation_root]
    exact jet_unit_of_constant_one p P hP
private theorem jet_annihilator (P : Polynomial (ZMod p)) (hP : P.coeff 0 = 1) :
    let D := (jetDerivation p (CharP.cast_eq_zero (ZMod p) p) P).toLinearMap
    D^p * (D^((p-1)^2)-1) = 0 := by
  dsimp only
  obtain ⟨a,ha⟩ := jet_restricted_power P hP
  apply local_annihilator _ a
  have hh := congrArg Derivation.toLinearMap ha
  exact hh
private theorem jet_annihilator_apply (P : Polynomial (ZMod p)) (hP : P.coeff 0 = 1)
    (f : AdjoinRoot (Polynomial.X ^ p : Polynomial (ZMod p))) :
    let D := jetDerivation p (CharP.cast_eq_zero (ZMod p) p) P
    D^[p] (D^[((p-1)^2)] f-f) = 0 := by
  have hh := congrArg (fun D : Module.End (ZMod p) (AdjoinRoot (Polynomial.X ^ p : Polynomial (ZMod p))) => D f)
    (jet_annihilator P hP)
  simpa only [Module.End.mul_apply,Module.End.pow_apply,LinearMap.sub_apply,
    Module.End.one_apply,LinearMap.zero_apply,Derivation.coeFn_coe] using hh
private theorem jet_iterate_mk {R : Type*} [CommRing R] (L : ℕ) (hL : (L:R)=0)
    (P f : Polynomial R) (n : ℕ) :
    (jetDerivation L hL P)^[n] (AdjoinRoot.mk (X^L : Polynomial R) f) =
      AdjoinRoot.mk (X^L : Polynomial R) ((Polynomial.mkDerivation R P)^[n] f) := by
  have hs : Function.Semiconj (AdjoinRoot.mk (X^L : Polynomial R))
      (Polynomial.mkDerivation R P) (jetDerivation L hL P) := by
    intro g
    exact (jetDerivation_mk L hL P g).symm
  exact (hs.iterate_right n f).symm
private theorem polynomial_annihilator_divisible (P : Polynomial (ZMod p))
    (hP : P.coeff 0 = 1) (f : Polynomial (ZMod p)) :
    (X : Polynomial (ZMod p))^p ∣
      (Polynomial.mkDerivation (ZMod p) P)^[p]
        ((Polynomial.mkDerivation (ZMod p) P)^[((p-1)^2)] f-f) := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← jet_iterate_mk p (CharP.cast_eq_zero (ZMod p) p),map_sub,
    ← jet_iterate_mk p (CharP.cast_eq_zero (ZMod p) p)]
  exact jet_annihilator_apply P hP _
end
end BalaLocalPrime
namespace BalaFiltration
open Polynomial BalaLocalPrime
noncomputable section
variable {p : ℕ} [Fact p.Prime]
private local instance polynomialEndCharP :
    CharP (Module.End (ZMod p) (Polynomial (ZMod p))) p :=
  CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) (Module.End (ZMod p) (Polynomial (ZMod p)))) p
    (Fact.out : p.Prime).ne_zero
private def Q (D : Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))) :
    Module.End (ZMod p) (Polynomial (ZMod p)) :=
  D.toLinearMap^p * (D.toLinearMap^((p-1)^2)-1)
private theorem Q_apply (D : Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)))
    (f : Polynomial (ZMod p)) :
    Q D f = D^[p] (D^[((p-1)^2)] f-f) := by
  simp only [Q,Module.End.mul_apply,Module.End.pow_apply,LinearMap.sub_apply,
    Module.End.one_apply,Derivation.coeFn_coe]
private theorem iterate_mul_of_derivation_zero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (a f : A) (ha : D a = 0) (n : ℕ) :
    D^[n] (a*f) = a * D^[n] f := by
  have hs : Function.Semiconj (fun g : A => a*g) D D := by
    intro g
    simp [Derivation.leibniz, ha, smul_eq_mul]
  exact (hs.iterate_right n f).symm
private theorem Q_mul_of_derivation_zero
    (D : Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)))
    (a f : Polynomial (ZMod p)) (ha : D a = 0) : Q D (a*f) = a*Q D f := by
  rw [Q_apply,Q_apply,iterate_mul_of_derivation_zero _ _ _ ha,←mul_sub,
    iterate_mul_of_derivation_zero _ _ _ ha]
private theorem derivation_X_multiple (P : Polynomial (ZMod p)) (j : ℕ) :
    Polynomial.mkDerivation (ZMod p) P (X^(p*j)) = 0 := by
  simp [Polynomial.mkDerivation_apply,derivative_X_pow,Nat.cast_mul,CharP.cast_eq_zero (ZMod p) p]
private theorem filtration_annihilator (P : Polynomial (ZMod p)) (hP : P.coeff 0 = 1)
    (f : Polynomial (ZMod p)) (h : ℕ) :
    (X : Polynomial (ZMod p))^(p*h) ∣
      (Q (Polynomial.mkDerivation (ZMod p) P))^[h] f := by
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨z,hz⟩ := polynomial_annihilator_divisible P hP g
    refine ⟨z, ?_⟩
    rw [Function.iterate_succ_apply',hg,Q_mul_of_derivation_zero _ _ _ (derivation_X_multiple P h),
      Q_apply,hz,←mul_assoc,←pow_add,Nat.mul_add,Nat.mul_one]
private theorem characteristic_power_expansion {R : Type*} [Ring R] [CharP R p]
    (A : R) (s : ℕ) :
    (A^p * (A^((p-1)^2)-1))^(p^s) =
      A^(p*p^s) * (A^(((p-1)^2)*p^s)-1) := by
  have hc : Commute (A^p) (A^((p-1)^2)-1) :=
    (Commute.pow_pow_self A _ _).sub_right (Commute.one_right _)
  rw [hc.mul_pow,←pow_mul,sub_pow_char_pow_of_commute p s (Commute.one_right _),one_pow,←pow_mul]
private theorem prime_power_filtration_divisible (P : Polynomial (ZMod p)) (hP : P.coeff 0 = 1)
    (f : Polynomial (ZMod p)) (s : ℕ) :
    let D : Module.End (ZMod p) (Polynomial (ZMod p)) :=
      (Polynomial.mkDerivation (ZMod p) P).toLinearMap
    (X : Polynomial (ZMod p))^(p^(s+1)) ∣
      ((D^(p^(s+1)) * (D^(((p-1)^2)*p^s)-1) : Module.End (ZMod p) (Polynomial (ZMod p))) f) := by
  dsimp only
  have hh := filtration_annihilator P hP f (p^s)
  rw [← Module.End.pow_apply] at hh
  rw [Q,characteristic_power_expansion,←pow_succ'] at hh
  exact hh
end
end BalaFiltration
namespace BalaOperator
variable {R : Type*} [Ring R]
private theorem commuting_prime_lift_step {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    {x y : R} (hxy : Commute x y) (h : (p : R) ^ s ∣ x - y) :
    (p : R) ^ (s + 1) ∣ x ^ p - y ^ p := by
  have hzy : Commute (x-y) y := hxy.sub_left (Commute.refl y)
  obtain ⟨b, hb⟩ := h
  obtain ⟨v, hv⟩ := hzy.exists_add_pow_prime_eq hp
  have he : x ^ p - y ^ p = (x-y) ^ p + (p : R) * (x-y) * y * v := by
    rw [sub_add_cancel] at hv
    rw [hv]
    abel
  rw [he]
  apply dvd_add
  · rw [hb, (Nat.cast_commute p b).pow_left s |>.mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) (by nlinarith [hp.two_le])) _
  · rw [hb, ← mul_assoc (p : R), ← pow_succ']
    exact dvd_mul_right _ _ |>.mul_right _ |>.mul_right _
private theorem commuting_prime_power_lift {p : ℕ} (hp : p.Prime) {x y : R}
    (hxy : Commute x y) (h : (p : R) ∣ x-y) (r : ℕ) :
    (p : R) ^ (r+1) ∣ x ^ (p ^ r) - y ^ (p ^ r) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    simpa [pow_succ, pow_mul] using
      commuting_prime_lift_step hp (by omega : 1 ≤ r+1) (hxy.pow_pow _ _) ih
private theorem operator_lift {p : ℕ} (hp : p.Prime) (A : R) (u t r : ℕ)
    (h : (p : R) ∣ A^u * (A^t-1)) :
    (p : R) ^ (r+1) ∣ A^(u*p^r) * (A^(t*p^r)-1) := by
  have he (n : ℕ) : (A^(u+t))^n - (A^u)^n = A^(u*n) * (A^(t*n)-1) := by
    rw [← pow_mul, ← pow_mul, add_mul, pow_add, mul_sub, mul_one]
  have hb : (p : R) ∣ A^(u+t) - A^u := by simpa [pow_add, mul_sub] using h
  simpa only [he] using commuting_prime_power_lift hp (Commute.pow_pow_self A _ _) hb r
end BalaOperator
namespace BalaMatrix
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem scalar_dvd_iff (p : ℕ) (C : Matrix ι ι ℤ) :
    (p : Matrix ι ι ℤ) ∣ C ↔ ∀ i j, (p : ℤ) ∣ C i j := by
  constructor
  · rintro ⟨B,hB⟩ i j
    refine ⟨B i j, ?_⟩
    rw [hB,←nsmul_eq_mul]
    simp only [Matrix.smul_apply,nsmul_eq_mul]
  · intro h
    classical
    choose B hB using h
    refine ⟨Matrix.of B, ?_⟩
    rw [←nsmul_eq_mul]
    ext i j
    exact hB i j
private theorem scalar_dvd_of_mod_zero (p : ℕ) (C : Matrix ι ι ℤ)
    (h : (Int.castRingHom (ZMod p)).mapMatrix C = 0) : (p : Matrix ι ι ℤ) ∣ C := by
  apply (scalar_dvd_iff p C).mpr
  intro i j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (C i j) p).mp
  exact congrArg (fun M : Matrix ι ι (ZMod p) => M i j) h
private theorem specified_shift_lift {p : ℕ} (hp : p.Prime) (A : Matrix ι ι ℤ) (u t r : ℕ)
    (h : ((Int.castRingHom (ZMod p)).mapMatrix A)^u *
      (((Int.castRingHom (ZMod p)).mapMatrix A)^t-1) = 0) :
    (p : Matrix ι ι ℤ)^(r+1) ∣ A^(u*p^r)*(A^(t*p^r)-1) := by
  apply BalaOperator.operator_lift hp
  apply scalar_dvd_of_mod_zero
  simpa only [map_mul,map_pow,map_sub,map_one] using h
end BalaMatrix
namespace BalaTruncated
open Polynomial BalaJets
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
private theorem encode_map (f : R →+* S) (L : ℕ) (v : Fin L → R) :
    ((Polynomial.ofFn L) v).map f = (Polynomial.ofFn L) (fun i => f (v i)) := by
  simp only [Polynomial.ofFn_eq_sum_monomial,Polynomial.map_sum,Polynomial.map_monomial]
private theorem encode_decode_quotient (L : ℕ) (f : Polynomial R) :
    AdjoinRoot.mk (X^L : Polynomial R) ((Polynomial.ofFn L) ((Polynomial.toFn L) f)) =
      AdjoinRoot.mk (X^L : Polynomial R) f := by
  apply AdjoinRoot.mk_eq_mk.mpr
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [coeff_sub,Polynomial.ofFn_coeff_eq_val_of_lt _ hn]
  simp [Polynomial.toFn]
private def intoJet (R : Type*) [CommRing R] (L : ℕ) : (Fin L → R) →ₗ[R] AdjoinRoot (Polynomial.X ^ L : Polynomial R) :=
  (AdjoinRoot.mkₐ (X^L : Polynomial R)).toLinearMap.comp ((Polynomial.ofFn L))
private theorem intoJet_injective (L : ℕ) : Function.Injective (intoJet R L) := by
  intro v w h
  have hd := X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp h)
  ext i
  have hi := hd i i.isLt
  rw [coeff_sub,Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt,
    Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt,sub_eq_zero] at hi
  exact hi
def truncation {R : Type*} [CommRing R] (L : ℕ)
    (F : Module.End R (Polynomial R)) : Module.End R (Fin L → R) :=
  ((Polynomial.toFn L)).comp (F.comp ((Polynomial.ofFn L)))
private theorem operator_natural (f : R →+* S) (L : ℕ) (P : Polynomial R) (v : Fin L → R) (i : Fin L) :
    f (truncation L (Polynomial.mkDerivation R P).toLinearMap v i) = truncation L (Polynomial.mkDerivation S (P.map f)).toLinearMap (fun j => f (v j)) i := by
  change f ((Polynomial.mkDerivation R P ((Polynomial.ofFn L) v)).coeff i) =
    (Polynomial.mkDerivation S (P.map f) ((Polynomial.ofFn L) (fun j => f (v j)))).coeff i
  rw [←coeff_map,Polynomial.mkDerivation_apply,smul_eq_mul,Polynomial.map_mul,
    ←derivative_map,encode_map,Polynomial.mkDerivation_apply,smul_eq_mul]
def matrix (R : Type*) [CommRing R] (L : ℕ) (P : Polynomial R) : Matrix (Fin L) (Fin L) R :=
  LinearMap.toMatrixAlgEquiv' (truncation L (Polynomial.mkDerivation R P).toLinearMap)
theorem matrix_natural (f : R →+* S) (L : ℕ) (P : Polynomial R) :
    f.mapMatrix (matrix R L P) = matrix S L (P.map f) := by
  ext i j
  simp only [matrix,RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrixAlgEquiv'_apply]
  change f (truncation L (Polynomial.mkDerivation R P).toLinearMap (Pi.single j 1) i) = truncation L (Polynomial.mkDerivation S (P.map f)).toLinearMap (Pi.single j 1) i
  rw [operator_natural]
  have hv : (fun k : Fin L => f ((Pi.single j (1:R) : Fin L → R) k)) = Pi.single j (1:S) := by
    ext k
    simp [Pi.single_apply]
  rw [hv]
private theorem operator_semiconj (L : ℕ) (hL : (L:R)=0) (P : Polynomial R) :
    Function.Semiconj (intoJet R L) (truncation L (Polynomial.mkDerivation R P).toLinearMap) (jetDerivation L hL P) := by
  intro v
  change AdjoinRoot.mk (X^L : Polynomial R)
      ((Polynomial.ofFn L) ((Polynomial.toFn L) (Polynomial.mkDerivation R P ((Polynomial.ofFn L) v)))) =
    jetDerivation L hL P (AdjoinRoot.mk (X^L : Polynomial R) ((Polynomial.ofFn L) v))
  rw [encode_decode_quotient,jetDerivation_mk]
  rfl
end
end BalaTruncated
namespace BalaTruncated
open Polynomial BalaJets BalaLocalPrime
noncomputable section
variable {p : ℕ} [Fact p.Prime]
private theorem jet_prime_power_annihilator (P : Polynomial (ZMod p)) (hP : P.coeff 0 = 1)
    (s : ℕ) (f : AdjoinRoot (Polynomial.X ^ (p^(s+1)) : Polynomial (ZMod p))) :
    let D := jetDerivation (p^(s+1)) (by simp [Nat.cast_pow]) P
    D^[p^(s+1)] (D^[((p-1)^2*p^s)] f-f) = 0 := by
  dsimp only
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective f
  rw [jet_iterate_mk,←map_sub,jet_iterate_mk]
  apply AdjoinRoot.mk_eq_zero.mpr
  have hh := BalaFiltration.prime_power_filtration_divisible P hP g s
  simpa only [Module.End.mul_apply,Module.End.pow_apply,LinearMap.sub_apply,
    Module.End.one_apply,Derivation.coeFn_coe] using hh
private theorem operator_prime_power_annihilator (P : Polynomial (ZMod p)) (hP : P.coeff 0 = 1)
    (s : ℕ) :
    let D := truncation (p^(s+1)) (Polynomial.mkDerivation (ZMod p) P).toLinearMap
    D^(p^(s+1)) * (D^((p-1)^2*p^s)-1) = 0 := by
  dsimp only
  apply LinearMap.ext
  intro v
  apply intoJet_injective (p^(s+1))
  have hs := operator_semiconj (p^(s+1)) (by simp [Nat.cast_pow]) P
  simp only [Module.End.mul_apply,Module.End.pow_apply,LinearMap.sub_apply,
    Module.End.one_apply,LinearMap.zero_apply,map_zero]
  rw [hs.iterate_right (p^(s+1)),map_sub,hs.iterate_right ((p-1)^2*p^s)]
  exact jet_prime_power_annihilator P hP s _
private theorem matrix_prime_power_annihilator (P : Polynomial (ZMod p)) (hP : P.coeff 0 = 1)
    (s : ℕ) :
    let A := matrix (ZMod p) (p^(s+1)) P
    A^(p^(s+1)) * (A^((p-1)^2*p^s)-1) = 0 := by
  have hh := congrArg (LinearMap.toMatrixAlgEquiv' :
      Module.End (ZMod p) (Fin (p^(s+1)) → ZMod p) ≃ₐ[ZMod p]
        Matrix (Fin (p^(s+1))) (Fin (p^(s+1))) (ZMod p))
    (operator_prime_power_annihilator P hP s)
  simpa only [map_mul,map_pow,map_sub,map_one,map_zero,matrix] using hh
theorem integer_matrix_totient_square (P : Polynomial ℤ) (hP : P.coeff 0 = 1)
    (s : ℕ) :
    (p : Matrix (Fin (p^(s+1))) (Fin (p^(s+1))) ℤ)^(s+1) ∣
      (matrix ℤ (p^(s+1)) P)^(p^(2*s+1)) *
        ((matrix ℤ (p^(s+1)) P)^((Nat.totient (p^(s+1)))^2)-1) := by
  have hP' : (P.map (Int.castRingHom (ZMod p))).coeff 0 = 1 := by simp [hP]
  have hbase := matrix_prime_power_annihilator (P.map (Int.castRingHom (ZMod p))) hP' s
  rw [← matrix_natural] at hbase
  have hlift := BalaMatrix.specified_shift_lift (Fact.out : p.Prime)
    (matrix ℤ (p^(s+1)) P) (p^(s+1)) ((p-1)^2*p^s) s hbase
  have he : p^(s+1)*p^s = p^(2*s+1) := by rw [←pow_add]; congr 1; omega
  have ht : ((p-1)^2*p^s)*p^s = (Nat.totient (p^(s+1)))^2 := by
    rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
    ring
  simpa only [he,ht] using hlift
end
end BalaTruncated
namespace BalaTruncated
open Polynomial BalaJets BalaLocalPrime
noncomputable section
private theorem derivation_map {R S : Type*} [CommRing R] [CommRing S]
    (h : R →+* S) (P f : Polynomial R) (n : ℕ) :
    ((Polynomial.mkDerivation R P)^[n] f).map h =
      (Polynomial.mkDerivation S (P.map h))^[n] (f.map h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Polynomial.mkDerivation_apply,smul_eq_mul,
      Polynomial.map_mul,←Polynomial.derivative_map,ih]
theorem jet_annihilator_of_matrix {R : Type*} [CommRing R] (L : ℕ) (hL : (L:R)=0)
    (P : Polynomial R) (u t : ℕ)
    (hA : (matrix R L P)^u*((matrix R L P)^t-1)=0) (f : Polynomial R) :
    let d := jetDerivation L hL P
    d^[u] (d^[t] (AdjoinRoot.mk (X^L : Polynomial R) f) -
      AdjoinRoot.mk (X^L : Polynomial R) f) = 0 := by
  have hD : (truncation L (Polynomial.mkDerivation R P).toLinearMap)^u*((truncation L (Polynomial.mkDerivation R P).toLinearMap)^t-1)=0 := by
    apply (LinearMap.toMatrixAlgEquiv' :
      Module.End R (Fin L → R) ≃ₐ[R] Matrix (Fin L) (Fin L) R).injective
    simpa only [map_mul,map_pow,map_sub,map_one,map_zero,matrix] using hA
  have hv : intoJet R L ((Polynomial.toFn L) f) = AdjoinRoot.mk (X^L : Polynomial R) f :=
    encode_decode_quotient L f
  have hh := congrArg (fun F : Module.End R (Fin L → R) =>
    intoJet R L (F ((Polynomial.toFn L) f))) hD
  have hs := operator_semiconj L hL P
  simp only [Module.End.mul_apply,Module.End.pow_apply,LinearMap.sub_apply,
    Module.End.one_apply,LinearMap.zero_apply,map_zero] at hh
  rw [hs.iterate_right u,map_sub,hs.iterate_right t,hv] at hh
  exact hh
private theorem coeff_zero_annihilator_of_matrix {R : Type*} [CommRing R] (L : ℕ)
    (hL : (L:R)=0) (hpos : 0<L) (P : Polynomial R) (u t : ℕ)
    (hA : (matrix R L P)^u*((matrix R L P)^t-1)=0) (f : Polynomial R) :
    ((Polynomial.mkDerivation R P)^[u]
      ((Polynomial.mkDerivation R P)^[t] f-f)).coeff 0=0 := by
  have hh := jet_annihilator_of_matrix L hL P u t hA f
  dsimp only at hh
  rw [jet_iterate_mk,←map_sub,jet_iterate_mk] at hh
  exact X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_zero.mp hh) 0 hpos
private theorem prime_power_derivative_congruence {p : ℕ} [Fact p.Prime]
    (P : Polynomial ℤ) (hP : P.coeff 0=1) (s : ℕ) (f : Polynomial ℤ) :
    Int.ModEq (p^(s+1) : ℤ)
      (((Polynomial.mkDerivation ℤ P)^[p^(2*s+1)]
        ((Polynomial.mkDerivation ℤ P)^[((Nat.totient (p^(s+1)))^2)] f-f)).coeff 0) 0 := by
  let L := p^(s+1)
  let cast := Int.castRingHom (ZMod L)
  have hd := integer_matrix_totient_square (p:=p) P hP s
  have hz : (cast.mapMatrix (matrix ℤ L P))^(p^(2*s+1))*
      ((cast.mapMatrix (matrix ℤ L P))^((Nat.totient L)^2)-1)=0 := by
    have hc : (p : Matrix (Fin L) (Fin L) ℤ)^(s+1) = (L : Matrix (Fin L) (Fin L) ℤ) := by
      simp [L]
    rw [hc] at hd
    obtain ⟨B,hB⟩ := hd
    have hh := congrArg cast.mapMatrix hB
    have hc0 : (L : Matrix (Fin L) (Fin L) (ZMod L))=0 := by
      ext i j
      simp [Matrix.natCast_apply]
    simpa only [map_mul,map_pow,map_sub,map_one,map_natCast,hc0,
      zero_mul] using hh
  rw [matrix_natural] at hz
  have hcoeff := coeff_zero_annihilator_of_matrix L (by simp [L])
    (pow_pos (Fact.out : p.Prime).pos _) (P.map cast) (p^(2*s+1))
    ((Nat.totient L)^2) hz (f.map cast)
  rw [←derivation_map,←Polynomial.map_sub,←derivation_map,Polynomial.coeff_map] at hcoeff
  apply Int.modEq_zero_iff_dvd.mpr
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp hcoeff
end
end BalaTruncated
namespace BalaTruncated
open Polynomial
noncomputable section
theorem prime_power_derivative_period {p : ℕ} [Fact p.Prime]
    (P : Polynomial ℤ) (hP : P.coeff 0=1) (s : ℕ) (f : Polynomial ℤ)
    (m : ℕ) (hm : p^(2*s+1) ≤ m) :
    Int.ModEq (p^(s+1) : ℤ)
      (((Polynomial.mkDerivation ℤ P)^[m+(Nat.totient (p^(s+1)))^2] f).coeff 0)
      (((Polynomial.mkDerivation ℤ P)^[m] f).coeff 0) := by
  let D := Polynomial.mkDerivation ℤ P
  let u := p^(2*s+1)
  let t := (Nat.totient (p^(s+1)))^2
  have hh := prime_power_derivative_congruence (p:=p) P hP s (D^[m-u] f)
  change Int.ModEq _ ((D^[u] (D^[t] (D^[m-u] f) - D^[m-u] f)).coeff 0) 0 at hh
  have hs (g h : Polynomial ℤ) : D^[u] (g-h)=D^[u] g-D^[u] h :=
    by simpa only [Module.End.pow_apply,Derivation.coeFn_coe] using
      map_sub (D.toLinearMap^u) g h
  rw [hs,Polynomial.coeff_sub,←Function.iterate_add_apply,
    ←Function.iterate_add_apply,←Function.iterate_add_apply] at hh
  have he : u+t+(m-u)=m+t := by dsimp [u] at *; omega
  have he' : u+(m-u)=m := by dsimp [u] at *; omega
  rw [he,he'] at hh
  simpa only [sub_add_cancel,zero_add] using hh.add_right ((D^[m] f).coeff 0)
end
end BalaTruncated
namespace BalaOddPrimeRoot
variable {R : Type*} [CommRing R]
end BalaOddPrimeRoot
namespace BalaLinearTruncation
open Polynomial BalaTruncated
noncomputable section
variable {R : Type*} [CommRing R]
end
end BalaLinearTruncation
namespace BalaSecondOrderMatrix
open Polynomial BalaTruncated BalaLinearTruncation
noncomputable section
end
end BalaSecondOrderMatrix
end D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod

end

section
open PowerSeries Finset
open D5.S1.Recurrence.Residue.IntegralEGFComposition

namespace D5.S1.Recurrence.Residue.QuarticEGFFixedPoint

noncomputable def encode (s : ℕ → ℚ) : PowerSeries ℚ := mk (fun n => s n / n.factorial)

@[simp] theorem eCoeff_encode (s : ℕ → ℚ) (n : ℕ) : eCoeff (encode s) n = s n := by
  simp only [encode, eCoeff, coeff_mk]
  exact mul_div_cancel₀ _ (by exact_mod_cast n.factorial_ne_zero)

theorem eCoeff_ext {f g : PowerSeries ℚ} (h : ∀ n, eCoeff f n = eCoeff g n) : f = g := by
  ext n
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) (h n)

@[simp] theorem constantCoeff_encode (s : ℕ → ℚ) : constantCoeff (encode s) = s 0 := by
  rw [← eCoeff_zero, eCoeff_encode]

def identity {R : Type*} [Zero R] [One R] (n : ℕ) : R := if n = 1 then 1 else 0

def iterate {R : Type*} [CommSemiring R] (f : ℕ → R) : ℕ → ℕ → R
  | 0 => identity
  | k + 1 => composition f (iterate f k)

theorem iterate_congr {R : Type*} [CommSemiring R] {f g : ℕ → R} {n : ℕ}
    (h : ∀ i ≤ n, f i = g i) (k : ℕ) : iterate f k n = iterate g k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    apply composition_congr h
    intro i hi
    exact ih (fun j hj => h j (hj.trans hi))

noncomputable def iterateComp (f : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => X
  | k + 1 => f.subst (iterateComp f k)

@[simp] theorem iterateComp_zero_coeff {f : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (k : ℕ) : constantCoeff (iterateComp f k) = 0 := by
  induction k with
  | zero => simp [iterateComp]
  | succ k ih => exact constantCoeff_subst_eq_zero ih f hf

def step {R : Type*} [CommSemiring R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => (n + 1 : R) * composition (fun _ => 1) (iterate f 4) n

theorem step_contract {R : Type*} [CommSemiring R] {f g : ℕ → R} {d : ℕ}
    (h : ∀ i < d, f i = g i) : ∀ i < d + 1, step f i = step g i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    simp only [step]
    congr 1
    apply composition_congr (fun _ _ => rfl)
    intro j hj
    exact iterate_congr (fun k hk => h k (by omega)) 4

def approximation : ℕ → ℕ → ℕ
  | 0 => fun n => n
  | d + 1 => step (approximation d)

theorem approximation_stable {d stage : ℕ} (h : d ≤ stage) :
    ∀ i < d, approximation d i = approximation stage i := by
  induction d generalizing stage with
  | zero => intro i hi; omega
  | succ d ih =>
    cases stage with
    | zero => omega
    | succ stage => exact step_contract (ih (by omega))

/-- The sequence is constructed in the natural numbers, without assuming integrality. -/
def a (n : ℕ) : ℕ := approximation (n + 1) n

theorem a_agrees (d : ℕ) : ∀ i < d, a i = approximation d i := by
  intro i hi
  exact approximation_stable (by omega : i + 1 ≤ d) i (by omega)

theorem a_fixed : a = step a := by
  funext n
  have h := step_contract (a_agrees (n + 1)) n (by omega)
  exact (a_agrees (n + 2) n (by omega)).trans h.symm

@[simp] theorem a_zero : a 0 = 0 := by rw [a_fixed]; rfl

noncomputable def A : PowerSeries ℚ := encode (fun n => a n)

end D5.S1.Recurrence.Residue.QuarticEGFFixedPoint

end

section

namespace D5.S1.Recurrence.Periodic.BalaA281180TotientSquarePeriod
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaCharP
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaFiltration
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaJets
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaLinearTruncation
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaLocalPrime
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaMatrix
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaOddPrimeRoot
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaOperator
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaScalarAnnihilator
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaSecondOrderMatrix
open D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaTruncated

open PowerSeries Finset
open D5.S1.Recurrence.Residue.IntegralEGFComposition
namespace BalaFlow
variable {A : Type*} [CommRing A] [Algebra ℤ A]
noncomputable def flow (d : Derivation ℤ A A) (ε : A →+* ℤ) (f : A) : PowerSeries ℚ :=
  D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.encode fun n => (ε (d^[n] f) : ℚ)
theorem eCoeff_flow (d : Derivation ℤ A A) (ε : A →+* ℤ) (f : A) (n : ℕ) :
    eCoeff (flow d ε f) n = (ε (d^[n] f) : ℚ) := by
  exact D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.eCoeff_encode
    (fun n => (ε (d^[n] f) : ℚ)) n
private theorem flow_mul (d : Derivation ℤ A A) (ε : A →+* ℤ) (f g : A) :
    flow d ε (f*g) = flow d ε f * flow d ε g := by
  apply D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.eCoeff_ext
  intro n
  rw [eCoeff_flow, eCoeff_mul]
  have hl := D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaCharP.iterate_leibniz (R:=ℤ) (A:=A) d n f g
  change d^[n] (f*g) = _ at hl
  rw [hl]
  simp only [map_sum, map_mul, eCoeff_flow, Int.cast_sum, Int.cast_mul,
    nsmul_eq_mul]
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := mem_range_succ_iff.mp hi
  simp only [Nat.add_sub_cancel_right,
    Nat.sub_sub_self hi', map_natCast, Int.cast_natCast]
  rw [Nat.choose_symm hi']
  ring
theorem flow_derivative (d : Derivation ℤ A A) (ε : A →+* ℤ) (f : A) :
    PowerSeries.derivative ℚ (flow d ε f) = flow d ε (d f) := by
  apply D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.eCoeff_ext
  intro n
  simp [eCoeff_derivative, eCoeff_flow, Function.iterate_succ_apply]
private theorem flow_zero (d : Derivation ℤ A A) (ε : A →+* ℤ) : flow d ε 0 = 0 := by
  ext n
  simp [flow, D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.encode, iterate_map_zero]
private theorem flow_one (d : Derivation ℤ A A) (ε : A →+* ℤ) : flow d ε 1 = 1 := by
  ext n
  cases n with
  | zero => simp [flow, D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.encode]
  | succ n => simp [flow, D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.encode, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero]
private theorem flow_add (d : Derivation ℤ A A) (ε : A →+* ℤ) (f g : A) :
    flow d ε (f+g) = flow d ε f + flow d ε g := by
  have hi (n : ℕ) : d^[n] (f+g) = d^[n] f + d^[n] g := by
    exact iterate_map_add d n f g
  ext n
  simp [flow, D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.encode, hi, add_div]
theorem existsFlowMap (d : Derivation ℤ A A) (ε : A →+* ℤ) :
    ∃ φ : A →+* PowerSeries ℚ, ∀ f : A, φ f = flow d ε f := by
  exact ⟨{ toFun := flow d ε
           map_zero' := flow_zero d ε
           map_one' := flow_one d ε
           map_add' := flow_add d ε
           map_mul' := flow_mul d ε }, fun _ => rfl⟩
noncomputable def flowMap (d : Derivation ℤ A A) (ε : A →+* ℤ) : A →+* PowerSeries ℚ :=
  Classical.choose (existsFlowMap d ε)
theorem flowMapApply (d : Derivation ℤ A A) (ε : A →+* ℤ) (f : A) :
    flowMap d ε f = flow d ε f := by
  exact Classical.choose_spec (existsFlowMap d ε) f
theorem constantCoeff_flow (d : Derivation ℤ A A) (ε : A →+* ℤ) (f : A) :
    constantCoeff (flow d ε f) = (ε f : ℚ) := by
  exact D5.S1.Recurrence.Residue.QuarticEGFFixedPoint.constantCoeff_encode
    (fun n => (ε (d^[n] f) : ℚ))
end BalaFlow
namespace BalaCRT
private theorem eventual_period_multiple (a : ℕ → ℤ) (k : ℤ) (N t : ℕ)
    (h : ∀ n, N ≤ n → Int.ModEq k (a (n+t)) (a n))
    (j n : ℕ) (hn : N ≤ n) : Int.ModEq k (a (n+t*j)) (a n) := by
  have hF : Function.Periodic (fun m : ℕ => a (m+N) % k) t := by
    intro m
    simpa only [Int.ModEq, Nat.add_right_comm] using h (m+N) (by omega)
  have hh := (hF.nat_mul j) (n-N)
  change a ((n-N+j*t)+N) % k = a ((n-N)+N) % k at hh
  rw [Nat.add_right_comm (n-N) (j*t) N, Nat.sub_add_cancel hn,
    Nat.mul_comm j t] at hh
  exact hh
theorem prime_power_periods_to_all_moduli (a : ℕ → ℤ)
    (h : ∀ p r : ℕ, p.Prime → 0 < r → ∀ n : ℕ, (p^r)^2 ≤ n →
      Int.ModEq (p^r : ℤ) (a (n+(Nat.totient (p^r))^2)) (a n)) :
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Int.ModEq (k:ℤ) (a (n+(Nat.totient k)^2)) (a n) := by
  intro k hk
  refine ⟨k^2+1,by omega,?_⟩
  intro n hn
  rw [Int.modEq_iff_dvd,←Int.dvd_natAbs,Int.natCast_dvd_natCast]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p r hp he
  by_cases hr : r=0
  · simp [hr]
  have hsmall : (p^r)^2 ≤ n := by
    have hle : p^r ≤ k := Nat.le_of_dvd (by omega) he
    exact (Nat.pow_le_pow_left hle 2).trans (by omega)
  have hlocal : ∀ m, (p^r)^2 ≤ m →
      Int.ModEq (p^r : ℤ) (a (m+(Nat.totient (p^r))^2)) (a m) :=
    h p r hp (by omega)
  obtain ⟨j,hj⟩ := pow_dvd_pow_of_dvd (Nat.totient_dvd_of_dvd he) 2
  have hm := eventual_period_multiple a (p^r : ℤ) ((p^r)^2)
    ((Nat.totient (p^r))^2) hlocal j n hsmall
  rw [←hj] at hm
  rw [Int.modEq_iff_dvd,←Int.dvd_natAbs] at hm
  exact_mod_cast hm
end BalaCRT

open D5.S1.Recurrence.Residue.IntegralEGFComposition
def claim : Prop :=
  ∃ S : PowerSeries ℚ,
    PowerSeries.constantCoeff S = 0 ∧
    PowerSeries.derivative ℚ S = (1 + S ^ 2) ^ 2 ∧
    ∃ a : ℕ → ℤ,
      (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = eCoeff S (2 * n - 1)) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        Int.ModEq (k : ℤ) (a (n + (Nat.totient k) ^ 2)) (a n)
open Polynomial BalaFlow
noncomputable section
private def P : Polynomial ℤ := (1+Polynomial.X^2)^2
private def sequence (n : ℕ) : ℤ := ((Polynomial.mkDerivation ℤ P)^[2*n-1] Polynomial.X).coeff 0
private theorem source_equation :
    PowerSeries.derivative ℚ (flow (Polynomial.mkDerivation ℤ P) Polynomial.constantCoeff Polynomial.X) =
      (1+(flow (Polynomial.mkDerivation ℤ P) Polynomial.constantCoeff Polynomial.X)^2)^2 := by
  rw [flow_derivative,show (Polynomial.mkDerivation ℤ P) Polynomial.X=P from Polynomial.mkDerivation_X ℤ P]
  rw [← flowMapApply (Polynomial.mkDerivation ℤ P) Polynomial.constantCoeff P]
  simp only [P,map_pow,map_add,map_one]
  simp only [flowMapApply]
private theorem prime_power_period (p r : ℕ) (hp : p.Prime) (hr : 0<r)
    (n : ℕ) (hn : (p^r)^2 ≤ n) :
    Int.ModEq (p^r : ℤ) (sequence (n+(Nat.totient (p^r))^2)) (sequence n) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  letI : Fact p.Prime := ⟨hp⟩
  change (p^(s+1))^2≤n at hn
  have hP : P.coeff 0=1 := by
    change Polynomial.constantCoeff ((1+Polynomial.X^2)^2 : Polynomial ℤ)=1
    rw [map_pow,map_add,map_one,map_pow]
    norm_num [Polynomial.constantCoeff]
  have hu : p^(2*s+1) ≤ (p^(s+1))^2 := by
    rw [←pow_mul]
    apply Nat.pow_le_pow_right hp.pos
    omega
  have hn0 : 1≤n := by
    have hh := pow_pos (pow_pos hp.pos (s+1)) 2
    omega
  have hu' : p^(2*s+1)≤n := hu.trans hn
  have hm : p^(2*s+1)≤2*n-1 := by omega
  have h1 := D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaTruncated.prime_power_derivative_period (p:=p) P hP s Polynomial.X
    (2*n-1+(Nat.totient (p^(s+1)))^2) (by omega)
  have h2 := D5.S1.Recurrence.Periodic.AutonomousDerivationTotientSquarePeriod.BalaTruncated.prime_power_derivative_period (p:=p) P hP s Polynomial.X (2*n-1) hm
  have he : 2*(n+(Nat.totient (p^(s+1)))^2)-1 =
    (2*n-1+(Nat.totient (p^(s+1)))^2)+(Nat.totient (p^(s+1)))^2 := by omega
  simpa only [sequence,he] using h1.trans h2
theorem result : claim := by
  refine ⟨flow (Polynomial.mkDerivation ℤ P) Polynomial.constantCoeff Polynomial.X,?_,source_equation,sequence,?_,?_⟩
  · simp [constantCoeff_flow]
  · intro n _
    exact (eCoeff_flow (Polynomial.mkDerivation ℤ P) Polynomial.constantCoeff Polynomial.X (2*n-1)).symm
  · exact BalaCRT.prime_power_periods_to_all_moduli sequence prime_power_period
end
end D5.S1.Recurrence.Periodic.BalaA281180TotientSquarePeriod

end


theorem OMA.solution : type_of% @OMA.S_oeis_a281180.main :=
  D5.S1.Recurrence.Periodic.BalaA281180TotientSquarePeriod.result
