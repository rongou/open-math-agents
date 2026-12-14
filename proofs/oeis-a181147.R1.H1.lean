import OMAReductions.R_oeis_a181147_R1
import Mathlib
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.LaurentSeries

-- Derived from the complete proof of oeis-a181147 (pull request 172961).
-- The certificate lemmas come from the merged reduction R1; only the lifted
-- coefficient formula is added to its namespace.
namespace OMA.R_oeis_a181147_R1

open OMA.S_oeis_a181147
open MvPowerSeries

noncomputable def q0 (m k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 m + Finsupp.single 1 k

noncomputable def q1 : MvPowerSeries (Fin 2) ℤ := fun d =>
  if d 1 ≤ d 0 then (T (d 1) : ℤ) * (Nat.centralBinom (d 0 - d 1) : ℤ) else 0

noncomputable def q2 : MvPowerSeries (Fin 2) ℤ :=
  let u : MvPowerSeries (Fin 2) ℤ := X 0
  let v : MvPowerSeries (Fin 2) ℤ := X 1
  let r := u * v
  let ip := invOfUnit (1 + r - v) (1 : ℤˣ)
  let iq := invOfUnit (1 - 4*r + 4*r^2 + 3*v + 3*v*r) (1 : ℤˣ)
  ip*(-20*r+5*v)-iq*(-24*r^2+18*r*v-60*r+18*v)+11

set_option maxHeartbeats 1500000 in
lemma q3 (n : ℕ) :
    ((coeff (q0 (2*n+1) n) (q2 * q1) : ℤ) : ℚ) = 2*a (n+1) := by
  let ix (m k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k
  let xi : MvPowerSeries (Fin 2) ℤ := fun d =>
    if d 1 ≤ d 0 then (T (d 1) : ℤ)*(Nat.centralBinom (d 0-d 1) : ℤ) else 0
  have hxi (m k : ℕ) : coeff (ix m k) xi = if k ≤ m then (T k : ℤ)*(Nat.centralBinom (m-k) : ℤ) else 0 := by
    change (if ix m k 1 ≤ ix m k 0 then (T (ix m k 1) : ℤ)*(Nat.centralBinom (ix m k 0-ix m k 1) : ℤ) else 0) = _
    simp [ix]
  let Da : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
    (X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1 - (X 0 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 0
  let Db : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
    -((X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1)
  let u : MvPowerSeries (Fin 2) ℤ := X 0
  let v : MvPowerSeries (Fin 2) ℤ := X 1
  let r := u*v
  let p := 1+r-v
  let q := 1-4*r+4*r^2+3*v+3*v*r
  let k := 1+r
  let ip := invOfUnit p (1 : ℤˣ)
  let iq := invOfUnit q (1 : ℤˣ)
  let ik := invOfUnit k (1 : ℤˣ)
  have hp : p*ip=1 := mul_invOfUnit p 1 (by simp [p,r,u,v])
  have hq : q*iq=1 := mul_invOfUnit q 1 (by simp [q,r,u,v])
  have hk : k*ik=1 := mul_invOfUnit k 1 (by simp [k,r,u,v])
  let G := ip*(5*r+10)+iq*(1-3*r)*(12-6*r)
  let H := ik*iq*(1-2*r)*(2*r-4)*(4*r+1)-6*ik+ip*(5*r+10)
  let J := ip*(-20*r+5*v)-iq*(-24*r^2+18*r*v-60*r+18*v)+11
  let E := 44*r+v*((1-2*u)*G+(1-4*u)*Da G)+(1-r)*H+(1-2*r-3*r^2)*Db H
  let S := v*(1-4*u)*G+(1-2*r-3*r^2)*H
  have da0 : Da u = -u := Da_u Da rfl
  have da1 : Da v = v := Da_v Da rfl
  have db0 : Db u = 0 := Db_u Db rfl
  have db1 : Db v = -v := Db_v Db rfl
  have hc := rational_certificate (Base := ℤ) Da Db u v r ip iq ik rfl hp hq hk da0 da1 db0 db1
  have hJ : E=2*v*J := hc.1
  have hC : (4+u*r)*E-2*S=210*r := hc.2
  have hn := coeff_matches ix (fun _ _ => rfl) Db Da rfl rfl xi hxi G H E S rfl rfl hC n

  have he : E*xi = 2*(X 1*(J*xi)) := by rw [hJ]; change 2*X 1*J*xi= _; ring
  rw [he, coeff_num2, coeff_v_mul_succ ix (fun _ _ => rfl)] at hn
  change ((coeff (ix (2*n+1) n) (J*xi) : ℤ) : ℚ) = 2*a (n+1)
  push_cast at hn
  linarith

end OMA.R_oeis_a181147_R1


namespace A181147Lift

open Polynomial
open LaurentPolynomial (T)

noncomputable section

abbrev q4 (R : Type*) [CommRing R] := LaurentPolynomial R

def q5 (R : Type*) [CommRing R] : q4 R := T 1+2+T (-1)

def q6 (k : ℕ) (f : ℤ[X]) : ℤ :=
  ((q5 ℤ)^k * f.eval₂ LaurentPolynomial.C (q5 ℤ)).coeff 0

lemma q7 {R : Type*} [CommRing R] (f : R[X]) (k : ℕ) :
    f.toLaurent.coeff (k : ℤ)=f.coeff k := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ k

lemma q8 (R : Type*) [CommRing R] (x : q4 R) (k n : ℤ) :
    (T k*x).coeff n = x.coeff (n-k) := by
  rw [show (T k : q4 R) = AddMonoidAlgebra.single k 1 by rfl,AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  congr 1
  omega

lemma q9 (R : Type*) [CommRing R] :
    q5 R = T (-1) * ((X+1 : R[X])^2).toLaurent := by
  rw [map_pow,map_add,Polynomial.toLaurent_X,map_one]
  unfold q5
  have h : (T (-1) * T 1 : q4 R)=1 := by rw [← LaurentPolynomial.T_add]; norm_num
  calc
    T 1+2+T (-1) = ((T (-1) * T 1) * T 1+2*(T (-1) * T 1)+T (-1) : q4 R) := by rw [h]; ring
    _ = _ := by ring

lemma q10 (R : Type*) [CommRing R] (k : ℕ) :
    ((q5 R)^k).coeff 0 = (Nat.centralBinom k : R) := by
  rw [q9,mul_pow,← map_pow,← pow_mul,LaurentPolynomial.T_pow,q8]
  simp only [mul_neg_one,zero_sub,neg_neg]
  rw [q7, Polynomial.coeff_X_add_one_pow, Nat.centralBinom_eq_two_mul_choose]

@[simp] lemma binMoment_add (k : ℕ) (f g : ℤ[X]) : q6 k (f+g)=q6 k f+q6 k g := by
  simp [q6,mul_add]

@[simp] lemma binMoment_sub (k : ℕ) (f g : ℤ[X]) : q6 k (f-g)=q6 k f-q6 k g := by
  simp [q6,mul_sub]

@[simp] lemma binMoment_zero (k : ℕ) : q6 k 0=0 := by simp [q6]

lemma q11 (k : ℕ) (z : ℤ) : q6 k (C z) = z * (Nat.centralBinom k : ℤ) := by
  unfold q6
  rw [eval₂_C,mul_comm]
  rw [show LaurentPolynomial.C z=AddMonoidAlgebra.single (0 : ℤ) z by rfl,AddMonoidAlgebra.coeff_single_mul_apply]
  simp [q10]

lemma q12 (k : ℕ) (z : ℤ) (f : ℤ[X]) : q6 k (C z*f)=z*q6 k f := by
  unfold q6
  rw [eval₂_mul,eval₂_C,show LaurentPolynomial.C z=AddMonoidAlgebra.single (0 : ℤ) z by rfl,
    ← mul_left_comm,AddMonoidAlgebra.coeff_single_mul_apply]
  simp

lemma q13 (k : ℕ) (f : ℤ[X]) : q6 k (X*f)=q6 (k+1) f := by
  simp [q6,mul_assoc,pow_succ]

end

end A181147Lift

namespace A181147Lift

open OMA.S_oeis_a181147
open OMA.R_oeis_a181147_R1

noncomputable section

abbrev q14 := MvPowerSeries (Fin 2) ℤ
abbrev q15 := PowerSeries (Polynomial ℤ)
abbrev q16 := q14 × q15

def q17 : q14 := MvPowerSeries.X 1
def q18 : q14 := MvPowerSeries.X 0
def q19 : q16 := (q18*q17, PowerSeries.X)
def q20 : q16 := (q17, PowerSeries.C Polynomial.X * PowerSeries.X)
def q21 : q15 := PowerSeries.mk fun i => Polynomial.C (T i : ℤ)
def q22 : q16 := (q1,q21)

def q23 (n : ℕ) (f : q16) : Prop := ∀ k : ℕ,
  MvPowerSeries.coeff (q0 (k+n) n) f.1 = q6 k (PowerSeries.coeff n f.2)

lemma q24 (n : ℕ) : q23 n q22 := by
  intro k
  have hixi : MvPowerSeries.coeff (q0 (k+n) n) q1 =
      (T n : ℤ)*(Nat.centralBinom k : ℤ) := by
    change (if q0 (k+n) n 1 ≤ q0 (k+n) n 0 then
      (T (q0 (k+n) n 1) : ℤ)*(Nat.centralBinom (q0 (k+n) n 0-q0 (k+n) n 1) : ℤ) else 0)=_
    simp [q0]
  change MvPowerSeries.coeff (q0 (k+n) n) q1 = q6 k (PowerSeries.coeff n q21)
  rw [hixi]
  rw [show PowerSeries.coeff n q21 = Polynomial.C (T n : ℤ) by exact PowerSeries.coeff_mk _ _]
  rw [q11]

lemma q25 {n : ℕ} {a b : q16} (ha : q23 n a) (hb : q23 n b) : q23 n (a+b) := by
  intro k
  change MvPowerSeries.coeff (q0 (k+n) n) (a.1+b.1) = q6 k (PowerSeries.coeff n (a.2+b.2))
  rw [map_add,map_add,binMoment_add,ha k,hb k]

lemma q26 {n : ℕ} {a b : q16} (ha : q23 n a) (hb : q23 n b) : q23 n (a-b) := by
  intro k
  change MvPowerSeries.coeff (q0 (k+n) n) (a.1-b.1) = q6 k (PowerSeries.coeff n (a.2-b.2))
  rw [map_sub,map_sub,binMoment_sub,ha k,hb k]

lemma q27 {n : ℕ} {a : q16} (z : ℤ) (ha : q23 n a) : q23 n (z • a) := by
  intro k
  change MvPowerSeries.coeff (q0 (k+n) n) (z • a.1) = q6 k (PowerSeries.coeff n (z • a.2))
  rw [map_zsmul,map_zsmul,ha k,zsmul_eq_mul,show z • (PowerSeries.coeff n a.2) =
    Polynomial.C z * PowerSeries.coeff n a.2 by simp [zsmul_eq_mul],q12,Int.cast_id]

lemma q28 (a : q16) : q23 0 (q19*a) := by
  intro k
  change MvPowerSeries.coeff (q0 (k+0) 0) ((MvPowerSeries.X 0*MvPowerSeries.X 1)*a.1) =
    q6 k (PowerSeries.coeff 0 (PowerSeries.X*a.2))
  rw [show (MvPowerSeries.X 0*MvPowerSeries.X 1)*a.1 = MvPowerSeries.X 1*(MvPowerSeries.X 0*a.1) by ring,
    coeff_v_mul_zero q0 (fun _ _ => rfl),PowerSeries.coeff_zero_X_mul,binMoment_zero]

lemma q29 (a : q16) : q23 0 (q20*a) := by
  intro k
  change MvPowerSeries.coeff (q0 (k+0) 0) (MvPowerSeries.X 1*a.1) =
    q6 k (PowerSeries.coeff 0 ((PowerSeries.C Polynomial.X * PowerSeries.X)*a.2))
  rw [coeff_v_mul_zero q0 (fun _ _ => rfl),mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_zero_X_mul,mul_zero,binMoment_zero]

lemma q30 {a : q16} {n : ℕ} (h : q23 n a) : q23 (n+1) (q19*a) := by
  intro k
  change MvPowerSeries.coeff (q0 (k+(n+1)) (n+1)) ((MvPowerSeries.X 0*MvPowerSeries.X 1)*a.1) =
    q6 k (PowerSeries.coeff (n+1) (PowerSeries.X*a.2))
  rw [show k+(n+1)=(k+n)+1 by omega,mul_assoc,coeff_u_mul_succ q0 (fun _ _ => rfl),
    coeff_v_mul_succ q0 (fun _ _ => rfl),PowerSeries.coeff_succ_X_mul]
  exact h k

lemma q31 {a : q16} {n : ℕ} (h : q23 n a) : q23 (n+1) (q20*a) := by
  intro k
  change MvPowerSeries.coeff (q0 (k+(n+1)) (n+1)) (MvPowerSeries.X 1*a.1) =
    q6 k (PowerSeries.coeff (n+1) ((PowerSeries.C Polynomial.X * PowerSeries.X)*a.2))
  rw [coeff_v_mul_succ q0 (fun _ _ => rfl),mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul,q13,show k+(n+1)=k+1+n by omega]
  exact h (k+1)

def q32 : q16 := 1+q19-q20
def q33 : q16 := 1-4*q19+4*q19^2+3*q20+3*q20*q19

def q34 : q16 := (MvPowerSeries.invOfUnit q32.1 (1 : ℤˣ),
  PowerSeries.invOfUnit q32.2 (1 : (Polynomial ℤ)ˣ))
def q35 : q16 := (MvPowerSeries.invOfUnit q33.1 (1 : ℤˣ),
  PowerSeries.invOfUnit q33.2 (1 : (Polynomial ℤ)ˣ))

lemma q36 : q32*q34=1 := by
  apply Prod.ext
  · apply MvPowerSeries.mul_invOfUnit
    change MvPowerSeries.constantCoeff (1+q18*q17-q17) = _
    simp [q18,q17]
  · apply PowerSeries.mul_invOfUnit
    change PowerSeries.constantCoeff (1+PowerSeries.X-PowerSeries.C Polynomial.X*PowerSeries.X) = _
    simp

lemma q37 : q33*q35=1 := by
  apply Prod.ext
  · apply MvPowerSeries.mul_invOfUnit
    change MvPowerSeries.constantCoeff (1-4*(q18*q17)+4*(q18*q17)^2+3*q17+3*q17*(q18*q17)) = _
    simp [q18,q17]
  · apply PowerSeries.mul_invOfUnit
    have h : PowerSeries.constantCoeff q33.2 = (1 : Polynomial ℤ) := by
      simp [q33, q19, q20, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]
    exact h

def q38 (f : q16) : q16 := q20*f-q19*f
def q39 (f : q16) : q16 := (4 : ℤ) • (q19*f) - (4 : ℤ) • (q19*(q19*f)) -
  (3 : ℤ) • (q20*f) - (3 : ℤ) • (q19*(q20*f))

lemma q40 (n : ℕ) {a : q16} (h : ∀ j<n, q23 j a) : q23 n (q38 a) := by
  cases n with
  | zero => exact q26 (q29 a) (q28 a)
  | succ n => exact q26 (q31 (h n (by omega))) (q30 (h n (by omega)))

lemma q41 (n : ℕ) {a : q16} (h : ∀ j<n, q23 j a) : q23 n (q39 a) := by
  have hR : q23 n (q19*a) := by
    cases n with
    | zero => exact q28 _
    | succ n => exact q30 (h n (by omega))
  have hV : q23 n (q20*a) := by
    cases n with
    | zero => exact q29 _
    | succ n => exact q31 (h n (by omega))
  have hRR : q23 n (q19*(q19*a)) := by
    rcases n with _ | _ | n
    · exact q28 _
    · exact q30 (q28 _)
    · exact q30 (q30 (h n (by omega)))
  have hRV : q23 n (q19*(q20*a)) := by
    rcases n with _ | _ | n
    · exact q28 _
    · exact q30 (q29 _)
    · exact q30 (q31 (h n (by omega)))
  exact q26 (q26 (q26 (q27 4 hR) (q27 4 hRR)) (q27 3 hV)) (q27 3 hRV)

lemma q42 (update : q16 → q16)
    (hu : ∀ n a, (∀ j<n, q23 j a) → q23 n (update a))
    (a : q16) (ha : a = q22+update a) (n : ℕ) : q23 n a := by
  induction n using Nat.strong_induction_on with
  | h n ih => exact ha.symm ▸ q25 (q24 n) (hu n a ih)

lemma q43 (n : ℕ) : q23 n (q34*q22) := by
  apply q42 q38 (fun n _ h => q40 n h)
  unfold q38
  have h := q36
  unfold q32 at h
  linear_combination q22*h

lemma q44 (n : ℕ) : q23 n (q35*q22) := by
  apply q42 q39 (fun n _ h => q41 n h)
  unfold q39
  simp only [zsmul_eq_mul]
  have h := q37
  unfold q33 at h
  linear_combination q22*h

lemma q45 {a : q16} (h : ∀ n, q23 n a) (n : ℕ) : q23 n (q19*a) := by
  cases n with
  | zero => exact q28 _
  | succ n => exact q30 (h n)

lemma q46 {a : q16} (h : ∀ n, q23 n a) (n : ℕ) : q23 n (q20*a) := by
  cases n with
  | zero => exact q29 _
  | succ n => exact q31 (h n)

def q47 : q16 := (11 : ℤ) • q22 + (5 : ℤ) • (q20*(q34*q22)) - (20 : ℤ) • (q19*(q34*q22)) +
  (24 : ℤ) • (q19*(q19*(q35*q22))) - (18 : ℤ) • (q19*(q20*(q35*q22))) +
  (60 : ℤ) • (q19*(q35*q22)) - (18 : ℤ) • (q20*(q35*q22))

lemma q48 (n : ℕ) : q23 n q47 := by
  exact q26 (q25 (q26 (q25 (q26
    (q25 (q27 11 (q24 n)) (q27 5 (q46 q43 n)))
    (q27 20 (q45 q43 n))) (q27 24 (q45 (q45 q44) n)))
    (q27 18 (q45 (q46 q44) n)))
    (q27 60 (q45 q44 n))) (q27 18 (q46 q44 n))

lemma q49 : q47.1 = q2*q1 := by
  let r : q14 := q18*q17
  let ip := q34.1
  let iq := q35.1
  change (11 : ℤ) • q1 + (5 : ℤ) • (q17*(ip*q1)) - (20 : ℤ) • (r*(ip*q1)) +
    (24 : ℤ) • (r*(r*(iq*q1))) - (18 : ℤ) • (r*(q17*(iq*q1))) +
    (60 : ℤ) • (r*(iq*q1)) - (18 : ℤ) • (q17*(iq*q1)) = q2*q1
  change _ = (ip*(-20*r+5*q17)-iq*(-24*r^2+18*r*q17-60*r+18*q17)+11)*q1
  simp only [zsmul_eq_mul]
  push_cast
  ring

lemma q50 (n : ℕ) : ((q6 (n+1) (PowerSeries.coeff n q47.2) : ℤ) : ℚ) = 2*a (n+1) := by
  have h := q48 n (n+1)
  rw [q49,show n+1+n=2*n+1 by omega] at h
  rw [← h]
  exact q3 n

end

end A181147Lift

namespace A181147Lift

open scoped BigOperators
open PowerSeries

def q51 {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => a^n

@[simp] lemma coeff_linearGeom {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    coeff n (q51 a) = a^n := by simp [q51]

lemma q52 {R : Type*} [CommRing R] (a : R) :
    (1-C a*X) * q51 a = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul]; simp [pow_succ', coeff_one]

lemma q53 {R : Type*} [CommRing R] (a b : R) :
    (1-C (a+b)*X+C (a*b)*X^2) * (q51 a * q51 b) = 1 := by
  have h : (1-C (a+b)*X+C (a*b)*X^2 : PowerSeries R) = (1-C a*X)*(1-C b*X) := by
    rw [map_add, map_mul]
    ring
  rw [h, mul_mul_mul_comm, q52, q52, one_mul]

lemma q54 {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    coeff n (q51 a * q51 b) = ∑ i ∈ Finset.range (n+1), a^i*b^(n-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_linearGeom]

lemma q55 {R : Type*} [CommRing R] (a b : R) (n : ℕ)
    (f : PowerSeries R) (hf : (1-C (a+b)*X+C (a*b)*X^2) * f=1) :
    coeff n f = ∑ i ∈ Finset.range (n+1), a^i*b^(n-i) := by
  have he : f = q51 a * q51 b := by
    linear_combination (q51 a * q51 b)*hf - f * (q53 a b)
  rw [he, q54]

lemma q56 {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (a b : R) (hab : a ≠ b)
    (f : PowerSeries R) (hf : (1-C (a+b)*X+C (a*b)*X^2) * f=1) :
    coeff (p-1) f = (a-b)^(p-1) := by
  have hp := Fact.out (p := p.Prime)
  rw [q55 a b _ f hf, show p-1+1=p by have := hp.pos; omega]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hab)
  rw [geom_sum₂_mul, ← pow_succ, show p-1+1=p by have := hp.pos; omega, sub_pow_char]

lemma q57 {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (ho : Odd p) (a b : R) (hab : a ≠ b)
    (f : PowerSeries R) (hf : (1-C (a+b)*X+C (a*b)*X^2) * f=1) :
    coeff (p-1) f = ((a+b)^2-4*a*b)^((p-1)/2) := by
  rw [q56 p a b hab f hf, show (a+b)^2-4*a*b=(a-b)^2 by ring, ← pow_mul]
  have h := Nat.odd_iff.mp ho
  congr 1
  omega

def q58 {K : Type*} [Field K] (x : K) : K := 1-2/(1+x)+1/(1+3*x)

lemma q59 {K : Type*} [Field K] (x : K)
    (h1 : 1+x ≠ 0) (h3 : 1+3*x ≠ 0) :
    q58 x = x*(3*x-1)/((1+x)*(1+3*x)) := by
  apply (eq_div_iff (mul_ne_zero h1 h3)).2
  unfold q58
  have e1 := div_mul_cancel₀ (2 : K) h1
  have e3 := div_mul_cancel₀ (1 : K) h3
  linear_combination -(1+3*x)*e1 + (1+x)*e3

lemma q60 {K : Type*} [Field K] (x : K)
    (h1 : 1+x ≠ 0) (h3 : 1+3*x ≠ 0) :
    q58 x * (-1-3*x) = -(x*(3*x-1)/(1+x)) := by
  rw [q59 x h1 h3, show -1-3*x = -(1+3*x) by ring, mul_neg,
    ← div_div, div_mul_cancel₀ _ h3]

lemma q61 {K : Type*} [Field K] (x r : K) (hx : x ≠ 0) :
    1+(3*(x+2+x⁻¹)-4)*r+(3*(x+2+x⁻¹)+4)*r^2 =
      (1-(-1-3*x)*r)*(1-(-1-3*x⁻¹)*r) := by
  field_simp
  ring

lemma q62 {K : Type*} [Field K] (x r : K)
    (hx : x ≠ 0) (h1 : 1+x ≠ 0) (h3 : 1+3*x ≠ 0)
    (hi1 : 1+x⁻¹ ≠ 0) (hi3 : 1+3*x⁻¹ ≠ 0) :
    q58 x * (-1-3*x)*(1-(-1-3*x⁻¹)*r) +
      q58 x⁻¹ * (-1-3*x⁻¹)*(1-(-1-3*x)*r) =
      -((3*(x+2+x⁻¹)-10)+(3*(x+2+x⁻¹)-4)*r) := by
  have he : 1+x⁻¹ = (1+x)/x := by field_simp; ring
  rw [q60 x h1 h3, q60 x⁻¹ hi1 hi3, he]
  field_simp [h1,hx]
  ring

end A181147Lift

namespace A181147Lift

open Polynomial
open OMA.S_oeis_a181147 (T a)
open scoped BigOperators

noncomputable section

abbrev q63 := (PowerSeries.X : q15)

abbrev q64 : q15 := PowerSeries.C (5*(X-4))*q63
abbrev q65 : q15 := PowerSeries.C (60-18*X)*q63+PowerSeries.C (24-18*X)*q63^2

def q66 (n : ℕ) : ℤ[X] := (X-4)*∑ j ∈ Finset.range n, C (T j : ℤ)*(X-1)^(n-1-j)

def q67 (n : ℕ) : ℤ[X] := PowerSeries.coeff n (q65*(q35.2*q21))

lemma q68 : q34.2 = q51 (X-1 : ℤ[X]) := by
  have h : q32.2*q34.2=1 := congrArg Prod.snd q36
  have hd : q32.2=1-PowerSeries.C (X-1 : ℤ[X])*q63 := by
    change 1+q63-PowerSeries.C (X : ℤ[X])*q63 = _
    rw [map_sub,map_one]
    ring
  have hInv : q32.2*q51 (X-1 : ℤ[X])=1 := by
    rw [hd]; exact q52 (X-1 : ℤ[X])
  linear_combination q51 (X-1 : ℤ[X])*h-q34.2*hInv

lemma q69 (n : ℕ) : PowerSeries.coeff n (q64*(q34.2*q21))=5*q66 n := by
  rw [q68]
  change PowerSeries.coeff n (PowerSeries.C (5*(X-4))*q63*(q51 (X-1)*q21)) = _
  rw [mul_assoc,PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [q66]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,mul_comm (q51 _),PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [q66,Nat.succ_eq_add_one,Nat.add_sub_cancel,coeff_linearGeom,q21,PowerSeries.coeff_mk,mul_assoc]

lemma q70 : q47.2 = PowerSeries.C (11 : ℤ[X])*q21 +
    q64*(q34.2*q21) + q65*(q35.2*q21) := by
  let V := PowerSeries.C (X : ℤ[X])
  change (11 : ℤ) • q21 + (5 : ℤ) • ((V*q63)*(q34.2*q21)) - (20 : ℤ) • (q63*(q34.2*q21)) +
    (24 : ℤ) • (q63*(q63*(q35.2*q21))) - (18 : ℤ) • (q63*((V*q63)*(q35.2*q21))) +
    (60 : ℤ) • (q63*(q35.2*q21)) - (18 : ℤ) • ((V*q63)*(q35.2*q21)) = _
  change _ = _ + PowerSeries.C (5*(X-4))*q63*(q34.2*q21) +
    (PowerSeries.C (60-18*X)*q63+PowerSeries.C (24-18*X)*q63^2)*(q35.2*q21)
  simp only [zsmul_eq_mul,Int.cast_ofNat,map_mul,map_sub,map_ofNat]
  change _ = 11*q21 + 5*(V-4)*q63*(q34.2*q21) +
    ((60-18*V)*q63+(24-18*V)*q63^2)*(q35.2*q21)
  ring

lemma q71 (n : ℕ) :
    ((11*(Nat.centralBinom (n+1) : ℤ)*T n + 5*q6 (n+1) (q66 n) +
      q6 (n+1) (q67 n) : ℤ) : ℚ) = 2*a (n+1) := by
  rw [← q50 n,q70,map_add,map_add,q69]
  rw [PowerSeries.coeff_C_mul,binMoment_add,binMoment_add,← map_ofNat (C : ℤ →+* ℤ[X]) (n := 5),
    ← map_ofNat (C : ℤ →+* ℤ[X]) (n := 11),q12,q12]
  rw [show PowerSeries.coeff n q21=C (T n : ℤ) by exact PowerSeries.coeff_mk _ _,q11]
  change ((11*(Nat.centralBinom (n+1) : ℤ)*T n+5*q6 (n+1) (q66 n)+q6 (n+1) (q67 n) : ℤ) : ℚ) =
    ((11*((T n : ℤ)*(Nat.centralBinom (n+1) : ℤ))+5*q6 (n+1) (q66 n)+q6 (n+1) (q67 n) : ℤ) : ℚ)
  congr 1
  ring

end
end A181147Lift

namespace A181147Lift

open scoped BigOperators

lemma q72 (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1 : ZMod p)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : (p : ZMod p) = 0 := ZMod.natCast_self p
    have hc : (((p-1-k : ℕ) : ZMod p)) = -(↑(k+1) : ZMod p) := by
      rw [show p-1-k = p-(k+1) by omega, Nat.cast_sub hk.le, hp, zero_sub]
    have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [Nat.cast_mul] at he
    rw [hc, ih (by omega)] at he
    have hn : (↑(k+1) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hk]
      omega
    apply mul_right_cancel₀ hn
    rw [he, pow_succ]
    ring

lemma q73 (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k+1 < p) :
    ((p.choose (k+1) / p : ℕ) : ZMod p) = (-1 : ZMod p)^k / (↑(k+1) : ZMod p) := by
  have hprime := Fact.out (p := p.Prime)
  have hd : p ∣ p.choose (k+1) := hprime.dvd_choose_self (by omega) hk
  have he := Nat.add_one_mul_choose_eq (p-1) k
  rw [show p-1+1=p by omega, ← Nat.div_mul_cancel hd] at he
  have he' : (p-1).choose k = (p.choose (k+1) / p) * (k+1) := by
    apply Nat.eq_of_mul_eq_mul_left hprime.pos
    simpa [mul_assoc, mul_comm, mul_left_comm] using he
  have hn : (↑(k+1) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hk]
    omega
  apply (eq_div_iff hn).2
  rw [← Nat.cast_mul, ← he', q72 p k (by omega)]

def q74 {R : Type*} [CommRing R] (p : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Ico 1 p, -((p.choose k / p : ℕ) : R) * (-x)^k

lemma q75 {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (ho : Odd p) (x : R) :
    (p : R) * q74 p x = 1 - x^p - (1 - x)^p := by
  have h := add_pow (-x) (1 : R) p
  rw [show -x+1 = 1-x by ring] at h
  simp only [one_pow, mul_one] at h
  rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hp.pos] at h
  simp only [pow_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, mul_one, ho.neg_pow] at h
  rw [q74, Finset.mul_sum]
  have hs : (∑ k ∈ Finset.Ico 1 p, (p : R) * (-((p.choose k / p : ℕ) : R) * (-x)^k)) =
      -(∑ k ∈ Finset.Ico 1 p, (-x)^k * (p.choose k : R)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hd := hp.dvd_choose_self (by have := (Finset.mem_Ico.mp hk).1; omega)
      (Finset.mem_Ico.mp hk).2
    have he : (((p.choose k / p : ℕ) : R)) * (p : R) = (p.choose k : R) := by
      simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : R)) (Nat.div_mul_cancel hd)
    linear_combination -((-x)^k)*he
  rw [hs]
  linear_combination h

lemma q76 (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    q74 p x = ∑ k ∈ Finset.Ico 1 p, x^k / (k : ZMod p) := by
  unfold q74
  apply Finset.sum_congr rfl
  intro k hk
  have hm := Finset.mem_Ico.mp hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  rw [q73 p j hm.2, show -x = (-1)*x by simp, mul_pow, pow_succ (-1 : ZMod p) j]
  simp only [div_eq_mul_inv]
  have h : ((-1 : ZMod p)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  calc
    -((-1 : ZMod p)^j * (↑(j+1) : ZMod p)⁻¹) * ((-1)^j * -1 * x^(j+1)) =
        ((-1 : ZMod p)^j)^2 * (x^(j+1) * (↑(j+1) : ZMod p)⁻¹) := by ring
    _ = _ := by rw [h, one_mul]

lemma q77 {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0) : w^3=1 := by
  linear_combination (w-1)*hw

lemma q78 {R : Type*} [CommRing R] (p : ℕ) (w : R)
    (hw : w^2+w+1=0) (h1 : p % 6 = 1 ∨ p % 6 = 5) :
    (1-w)^p = (if p%3=1 then 1 else -1) * (-3 : R)^((p-1)/2) * (1-w^p) := by
  let m := (p-1)/2
  have hp : p = 2*m+1 := by dsimp [m]; omega
  have hs : (1-w)^2 = -3*w := by linear_combination hw
  have ha : (1-w)^p = (-3 : R)^m * w^m * (1-w) := by
    calc
      (1-w)^p = ((1-w)^2)^m * (1-w) := by rw [← pow_mul, ← pow_succ, ← hp]
      _ = _ := by rw [hs, mul_pow]
  change (1-w)^p = (if p%3=1 then 1 else -1) * (-3 : R)^m * (1-w^p)
  rw [ha, pow_eq_pow_mod m (q77 w hw), pow_eq_pow_mod p (q77 w hw)]
  rcases h1 with h | h
  · have hm : m%3=0 := by dsimp [m]; omega
    have hr : p%3=1 := by omega
    simp [hm, hr]
  · have hm : m%3=2 := by dsimp [m]; omega
    have hr : p%3=2 := by omega
    rw [hm,hr,if_neg (by decide : (2 : ℕ) ≠ 1)]
    linear_combination -((-3 : R)^m) * (q77 w hw)

lemma q79 {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : ℕ) (hp : p.Prime) (ho : Odd p) (w : R) (hw : w^2+w+1=0)
    (hm : p%3=1 ∨ p%3=2) : q74 p (-w)=0 := by
  have h := q75 p hp ho (-w)
  rw [ho.neg_pow, show 1 - -w = -(w^2) by linear_combination hw, ho.neg_pow, pow_right_comm,
    pow_eq_pow_mod p (q77 w hw)] at h
  have hs : 1 + w^(p%3) + (w^(p%3))^2 = 0 := by
    rcases hm with hm | hm
    · rw [hm, pow_one]; linear_combination hw
    · rw [hm]; linear_combination hw + w * (q77 w hw)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : R) ≠ 0)
  rw [mul_zero]
  linear_combination h + hs

lemma q80 {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (w : R) (hw : w^2+w+1=0) (hm : p%6=1 ∨ p%6=5) :
    (p : R) * q74 p w =
      (1 - (if p%3=1 then 1 else -1) * (-3 : R)^((p-1)/2)) * (1-w^p) := by
  rw [q75 p hp ho, q78 p w hw hm]
  ring

lemma q81 {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : ℕ) (hp : p.Prime) (ho : Odd p) : q74 p (1 : R)=0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : R) ≠ 0)
  simp [q75 p hp ho, hp.ne_zero]

lemma q82 {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    (p : R) * q74 p (-1 : R) = -2 * ((2 : R)^(p-1)-1) := by
  rw [q75 p hp ho, ho.neg_pow, one_pow, show 1 - (-1 : R) = 2 by ring]
  nth_rewrite 1 [show p = (p-1)+1 by have := hp.pos; omega]
  rw [pow_succ]
  ring

lemma q83 {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (x : R) :
    ((1+x+x^2)^p - (1+x^p+(x^p)^2))*(1-x^p) =
      (p : R)*((1+x+x^2)^p * q74 p x - q74 p (x^3)) := by
  have h : (1+x+x^2)^p * (1-x)^p = (1-x^3)^p := by
    rw [← mul_pow, show (1+x+x^2)*(1-x)=1-x^3 by ring]
  have he := q75 p hp ho x
  have he' := q75 p hp ho (x^3)
  have hpow : (x^3)^p = (x^p)^3 := by rw [← pow_mul, mul_comm 3 p, pow_mul]
  rw [hpow] at he'
  linear_combination h - (1+x+x^2)^p * he + he'

lemma q84 (p : ℕ) (hp : p.Prime) :
    ((2*p).choose p : ZMod (p^2)) = 2 := by
  have h := congrArg (fun n : ℕ => (n : ZMod (p^2))) (Nat.sum_range_choose_sq p)
  push_cast at h
  rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hp.pos] at h
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_pow] at h
  have hi : (∑ k ∈ Finset.Ico 1 p, (p.choose k : ZMod (p^2))^2) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hm := Finset.mem_Ico.mp hk
    rw [← Nat.cast_pow, CharP.cast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd (hp.dvd_choose_self (by omega) hm.2) 2
  rw [hi, add_zero, one_add_one_eq_two] at h
  exact h.symm

lemma q85 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    jacobiSym (p : ℤ) 3 = if p % 3 = 1 then 1 else -1 := by
  have hm : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  rw [jacobiSym.mod_left, ← Int.natCast_emod]
  split_ifs with h
  · rw [h]
    norm_num
  · have ht : p % 3 = 2 := by omega
    rw [ht]
    norm_num

lemma q86 (p : ℕ) (ho : Odd p) :
    jacobiSym (-3) p = jacobiSym (p : ℤ) 3 := by
  have ho3 : Odd (3 : ℕ) := by decide
  have h := jacobiSym.quadratic_reciprocity ho3 ho
  norm_num at h
  rw [show (-3 : ℤ) = -(3 : ℤ) by norm_num, jacobiSym.neg _ ho,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ho), h]
  have hs : ((-1 : ℤ)^(p/2))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← mul_assoc, ← pow_two, hs, one_mul]

lemma q87 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    (-3 : ZMod p)^((p-1)/2) = (jacobiSym (p : ℤ) 3 : ZMod p) := by
  have ho : Odd p := (Fact.out (p := p.Prime)).odd_of_ne_two (by omega)
  have hm := Nat.odd_iff.mp ho
  rw [show (p-1)/2=p/2 by omega, ← q86 p ho, ← jacobiSym.legendreSym.to_jacobiSym]
  simpa using (legendreSym.eq_pow p (-3)).symm

lemma q88 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    let c := jacobiSym (p : ℤ) 3
    let d := (-3 : ℤ)^((p-1)/2)
    let g := (1-c*d)/(p : ℤ)
    let q := ((3 : ℤ)^(p-1)-1)/(p : ℤ)
    (p : ℤ)*g=1-c*d ∧ (p : ℤ)*q=3^(p-1)-1 ∧
      (2 : ZMod p)*(g : ZMod p)=-(q : ZMod p) := by
  dsimp only
  let c := jacobiSym (p : ℤ) 3
  let d := (-3 : ℤ)^((p-1)/2)
  let g := (1-c*d)/(p : ℤ)
  let q := ((3 : ℤ)^(p-1)-1)/(p : ℤ)
  change (p : ℤ)*g=1-c*d ∧ (p : ℤ)*q=3^(p-1)-1 ∧ (2 : ZMod p)*(g : ZMod p)=-(q : ZMod p)
  have hh := Fact.out (p := p.Prime)
  have ho := Nat.odd_iff.mp (hh.odd_of_ne_two (by omega))
  have hcc : c^2=1 := by
    simp only [c, q85 p hh h3]
    split_ifs <;> norm_num
  have hdd : d^2=(3 : ℤ)^(p-1) := by
    dsimp [d]
    rw [← pow_mul, mul_comm, pow_mul, show (-3 : ℤ)^2=3^2 by norm_num, ← pow_mul]
    congr 1
    omega
  have hd : (d : ZMod p)=(c : ZMod p) := by
    simpa [c,d] using q87 p h3
  have hdvd : (p : ℤ) ∣ 1-c*d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [hd, ← pow_two, ← Int.cast_pow, hcc]
    simp
  have hg : (p : ℤ)*g=1-c*d := by simpa [g,mul_comm] using Int.ediv_mul_cancel hdvd
  have he : (3 : ℤ)^(p-1)-1 = (p : ℤ)*(-(g*(1+c*d))) := by
    rw [← hdd, show (p : ℤ)*(-(g*(1+c*d))) = -((p : ℤ)*g)*(1+c*d) by ring, hg]
    linear_combination -d^2*hcc
  have hq : (p : ℤ)*q=3^(p-1)-1 := by
    simpa [q,mul_comm] using Int.ediv_mul_cancel (show (p : ℤ) ∣ (3 : ℤ)^(p-1)-1 from ⟨_,he⟩)
  refine ⟨hg,hq,?_⟩
  have hq' : q=-(g*(1+c*d)) := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hh.ne_zero : (p : ℤ) ≠ 0)
    exact hq.trans he
  rw [hq']
  push_cast
  rw [hd, ← pow_two, ← Int.cast_pow, hcc, Int.cast_one]
  ring

lemma q89 (p : ℕ) (chi t P Q c twice : ZMod (p^2))
    (hc : c = 2) (ht : t = chi * (3 : ZMod (p^2)) ^ (p-1))
    (hP : P = 1 - chi - chi * ((3 : ZMod (p^2))^(p-1) - 1))
    (hQ : Q = -2 * chi * ((3 : ZMod (p^2))^(p-1) - 1))
    (hdecomp : twice = 11 * c * t + 10 * P + 12 * Q) :
    twice = 2 * (5 + 6 * chi * (2 - (3 : ZMod (p^2))^(p-1))) := by
  rw [hdecomp, hc, ht, hP, hQ]
  ring

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

def q90 {R : Type*} [CommRing R] (x : R) : R := 1+x+x^2

lemma q91 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (q90 x) = q90 (f x) := by simp [q90]

lemma q92 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : ℕ) (x : R) : f (q74 p x) = q74 p (f x) := by
  simp [q74]

lemma q93 {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) :
    q90 x ^ p = q90 (x ^ p) := by
  unfold q90
  rw [add_pow_char, add_pow_char, one_pow, pow_right_comm x 2 p]

lemma q94 (p : ℕ) [Fact p.Prime] :
    ∃ D : ℤ[X], q90 (X : ℤ[X]) ^ p - q90 (X^p) = C (p : ℤ) * D := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod p)) ((q90 (X : ℤ[X]) ^ p - q90 (X^p)).coeff j) = 0
  rw [← coeff_map]
  let f := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  change (f (q90 (X : ℤ[X])^p-q90 (X^p))).coeff j = 0
  have hX : f (X : ℤ[X]) = X := by simp [f]
  rw [map_sub,map_pow,q91,q91,map_pow,hX,q93 p,sub_self,coeff_zero]

lemma q95 (p : ℕ) [Fact p.Prime] (ho : Odd p) (D : ℤ[X])
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) :
    D.map (Int.castRingHom (ZMod p))*(1-X^p) =
      q90 ((X : (ZMod p)[X])^p)*q74 p (X : (ZMod p)[X]) -
        q74 p ((X : (ZMod p)[X])^3) := by
  have hp := Fact.out (p := p.Prime)
  have he := q83 p hp ho (X : ℤ[X])
  change (q90 (X : ℤ[X])^p-q90 (X^p))*(1-X^p) = _ at he
  have hC : (p : ℤ[X]) = C (p : ℤ) := by simp
  rw [hC,hD,mul_assoc] at he
  have hC0 : (C (p : ℤ) : ℤ[X]) ≠ 0 := by simp [hp.ne_zero]
  have he' := mul_left_cancel₀ hC0 he
  let f := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have H := congrArg f he'
  change f (D*(1-X^p)) = f (q90 (X : ℤ[X])^p * q74 p X - q74 p (X^3)) at H
  simp only [map_mul,map_sub,map_pow,map_one,q92,q91] at H
  have hX : f (X : ℤ[X]) = X := by simp [f]
  rw [hX,q93 p] at H
  exact H

lemma q96 (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    -((p.choose k / p : ℕ) : ZMod p) * (-1)^k = (k : ZMod p)⁻¹ := by
  have hm := Finset.mem_Ico.mp hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  rw [q73 p j hm.2, pow_succ (-1 : ZMod p) j, div_eq_mul_inv]
  have h : ((-1 : ZMod p)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (↑(j+1) : ZMod p)⁻¹ * h

lemma q97 (p : ℕ) [Fact p.Prime] (x : (ZMod p)[X]) :
    q74 p x = ∑ k ∈ Finset.Ico 1 p, C ((k : ZMod p)⁻¹) * x^k := by
  unfold q74
  apply Finset.sum_congr rfl
  intro k hk
  rw [show -x = C (-1 : ZMod p)*x by simp, mul_pow, ← map_pow, ← mul_assoc]
  have hC : (-((p.choose k / p : ℕ) : (ZMod p)[X])) = C (-((p.choose k / p : ℕ) : ZMod p)) := by simp
  rw [hC, ← map_mul, q96 p k hk]

lemma q98 (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (q74 p (X : (ZMod p)[X])).coeff j =
      if j ∈ Finset.Ico 1 p then (j : ZMod p)⁻¹ else 0 := by
  rw [q97, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply,coeff_C_mul,coeff_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ h; simp [Ne.symm h]
    · simp [hj]
  · apply Finset.sum_eq_zero
    intro k hk
    have h : k ≠ j := by intro e; exact hj (e ▸ hk)
    simp [Ne.symm h]

lemma q99 (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (q74 p ((X : (ZMod p)[X])^3)).coeff j =
      if 3 ∣ j then (q74 p (X : (ZMod p)[X])).coeff (j/3) else 0 := by
  have he : expand (ZMod p) 3 (q74 p (X : (ZMod p)[X])) =
      q74 p ((X : (ZMod p)[X])^3) := by
    simpa [expand_X] using q92 (expand (ZMod p) 3).toRingHom p (X : (ZMod p)[X])
  rw [← he,coeff_expand (by decide : 0 < (3 : ℕ))]

def q100 (k : ℕ) : ℤ := if 3 ∣ k then -2 else 1

lemma q101 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (j : ℕ)
    (hj : 0 < j) (hj' : j < 2*p) :
    (q74 p ((X : (ZMod p)[X])^3)).coeff j =
      if 3 ∣ j then (3 : ZMod p)*(j : ZMod p)⁻¹ else 0 := by
  rw [q99]
  by_cases h : 3 ∣ j
  · rw [if_pos h,if_pos h]
    have hm := Nat.mod_eq_zero_of_dvd h
    have hk : j/3 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr (by omega)
    rw [q98, if_pos hk]
    have he : (j : ZMod p) = 3 * (↑(j/3) : ZMod p) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n : ZMod p)) (show j=3*(j/3) by omega)
    have hz : (3 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h3]
      decide
    rw [he,mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hz, mul_one]
  · rw [if_neg h,if_neg h]

lemma q102 (p : ℕ) [Fact p.Prime] (ho : Odd p) (D : ℤ[X])
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) (j : ℕ) (hj : j < 2*p) :
    let F := q74 p (X : (ZMod p)[X])
    let G := q74 p ((X : (ZMod p)[X])^3)
    (D.coeff j : ZMod p) - (if p ≤ j then (D.coeff (j-p) : ZMod p) else 0) =
      F.coeff j + (if p ≤ j then F.coeff (j-p) else 0) - G.coeff j := by
  have H := congrArg (fun f : (ZMod p)[X] => f.coeff j) (q95 p ho D hD)
  dsimp only at H ⊢
  simp only [mul_sub,mul_one,q90,add_mul,one_mul,coeff_add,coeff_sub, ← pow_mul,
    coeff_X_pow_mul',coeff_mul_X_pow',coeff_map,Int.coe_castRingHom] at H
  rw [if_neg (by omega : ¬ p*2 ≤ j), add_zero] at H
  exact H

lemma q103 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (ho : Odd p) (D : ℤ[X])
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) (k : ℕ) (hk : 0<k) (hkp : k<p) :
    (D.coeff k : ZMod p) = (q100 k : ZMod p) * (k : ZMod p)⁻¹ := by
  have H := q102 p ho D hD k (by omega)
  simp only [if_neg (not_le.mpr hkp),sub_zero,add_zero] at H
  rw [H, q98, if_pos (Finset.mem_Ico.mpr ⟨hk,hkp⟩), q101 p h3 k hk (by omega)]
  unfold q100
  split_ifs <;> push_cast <;> ring

lemma q104 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (ho : Odd p) (D : ℤ[X])
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) (k : ℕ) (hk : 0<k) (hkp : k<p) :
    (D.coeff (p+k) : ZMod p) = ((q100 k + q100 (p+k) : ℤ) : ZMod p)*(k : ZMod p)⁻¹ := by
  have H := q102 p ho D hD (p+k) (by omega)
  simp only [if_pos (by omega : p ≤ p+k),show p+k-p=k by omega] at H
  rw [q103 p h3 ho D hD k hk hkp, q98, q98,
    if_neg (by rw [Finset.mem_Ico]; omega), if_pos (Finset.mem_Ico.mpr ⟨hk,hkp⟩),
    q101 p h3 (p+k) (by omega) (by omega), Nat.cast_add, ZMod.natCast_self, zero_add] at H
  unfold q100 at H ⊢
  split_ifs at H ⊢ <;> push_cast at H ⊢ <;> linear_combination H

end A181147Lift

namespace A181147Lift

open scoped BigOperators

abbrev q105 (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) (-1)

def q106 (R : Type*) [CommRing R] : q105 R := ⟨0,1⟩

lemma q107 (R : Type*) [CommRing R] : (q106 R)^2 + q106 R + 1 = 0 := by
  ext <;> simp [q106,pow_two,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

def q108 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : q105 R →+* q105 S where
  toFun z := ⟨f z.re,f z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] lemma mapEis_root {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    q108 f (q106 R) = q106 S := by ext <;> simp [q108,q106]

lemma q109 (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (fun z : q105 ℤ => (n : q105 ℤ)*z) := by
  intro x y h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp [QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,hn] at hre him
  exact QuadraticAlgebra.ext hre him

lemma q110 (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R] (x : R) :
    q74 p x = ∑ k ∈ Finset.Ico 1 p, algebraMap (ZMod p) R ((k : ZMod p)⁻¹)*x^k := by
  unfold q74
  apply Finset.sum_congr rfl
  intro k hk
  have h := congrArg (algebraMap (ZMod p) R) (q96 p k hk)
  simp only [map_mul,map_neg,map_natCast,map_pow,map_one] at h
  rw [← h, show -x=(-1)*x by simp,mul_pow]
  ring

lemma q111 (p : ℕ) (hp : p.Prime) (ho : Odd p) (w : q105 ℤ)
    (hw : w^2+w+1=0) (hm : p%3=1 ∨ p%3=2) : q74 p (-w)=0 := by
  have h := q75 p hp ho (-w)
  rw [ho.neg_pow, show 1 - -w = -(w^2) by linear_combination hw, ho.neg_pow, pow_right_comm,
    pow_eq_pow_mod p (q77 w hw)] at h
  have hs : 1 + w^(p%3) + (w^(p%3))^2 = 0 := by
    rcases hm with hm | hm
    · rw [hm,pow_one]; linear_combination hw
    · rw [hm]; linear_combination hw + w * (q77 w hw)
  apply q109 p hp.ne_zero
  dsimp only
  rw [mul_zero]
  linear_combination h + hs

lemma q112 (p : ℕ) (hp : p.Prime) (h3 : 3<p) : p%3=1 ∨ p%3=2 := by
  have hm : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  omega

lemma q113 (p : ℕ) [Fact p.Prime] (h3 : 3<p) (w : q105 ℤ) (hw : w^2+w+1=0) :
    let c := jacobiSym (p : ℤ) 3
    let d := (-3 : ℤ)^((p-1)/2)
    let g := (1-c*d)/(p : ℤ)
    q74 p w = (g : q105 ℤ)*(1-w^p) := by
  dsimp only
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  have hm := Nat.odd_iff.mp ho
  have ht := q112 p hp h3
  have hs : p%6=1 ∨ p%6=5 := by omega
  have h := q80 p hp ho w hw hs
  have he := (q88 p h3).1
  have he' := congrArg (Int.castRingHom (q105 ℤ)) he
  simp only [map_mul,map_sub,map_one,map_pow,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat,Int.cast_neg] at he'
  have hchi : (↑(jacobiSym (p : ℤ) 3) : q105 ℤ) = if p%3=1 then 1 else -1 := by
    rw [q85 p hp h3]; split_ifs <;> simp
  rw [hchi] at he'
  apply q109 p hp.ne_zero
  dsimp only
  linear_combination h - (1-w^p)*he'

lemma q114 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    q74 p (-1 : q105 ℤ) = -2*(q : q105 ℤ) := by
  dsimp only
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (by omega : 2<p)]
    decide
  have hd : (p : ℤ) ∣ (2 : ℤ)^(p-1)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one h2,sub_self]
  have he := congrArg (Int.castRingHom (q105 ℤ)) (Int.ediv_mul_cancel hd)
  simp only [map_mul,map_sub,map_pow,map_one,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat] at he
  apply q109 p hp.ne_zero
  dsimp only
  linear_combination (q82 p hp ho (R := q105 ℤ)) + 2*he

lemma q115 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := q105 (ZMod p)
    let w := q106 (ZMod p)
    let c := jacobiSym (p : ℤ) 3
    let d := (-3 : ℤ)^((p-1)/2)
    let g := (1-c*d)/(p : ℤ)
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    q74 p (1 : R)=0 ∧ q74 p (-1 : R) = -2*(q : R) ∧
      q74 p w = (g : R)*(1-w^p) ∧ q74 p (w^2) = (g : R)*(1-(w^2)^p) ∧
      q74 p (-w)=0 ∧ q74 p (-(w^2))=0 := by
  dsimp only
  let w := q106 ℤ
  let f := q108 (Int.castRingHom (ZMod p))
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  have hm := q112 p hp h3
  have hw : w^2+w+1=0 := q107 ℤ
  have hw' : (w^2)^2+w^2+1=0 := by linear_combination hw + w*(q77 w hw)
  have h1 := q81 p hp ho (R := ℤ)
  have he1 := congrArg (Int.castRingHom (q105 (ZMod p))) h1
  have hg1 := congrArg f (q113 p h3 w hw)
  have hg2 := congrArg f (q113 p h3 (w^2) hw')
  have hn1 := congrArg f (q111 p hp ho w hw hm)
  have hn2 := congrArg f (q111 p hp ho (w^2) hw' hm)
  have hn3 := congrArg f (q114 p h3)
  simp only [q92,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_intCast,map_ofNat,
    w] at he1 hg1 hg2 hn1 hn2 hn3
  have hr : f (q106 ℤ) = q106 (ZMod p) := mapEis_root _
  rw [hr] at hg1 hg2 hn1 hn2
  exact ⟨he1,hn3,hg1,hg2,hn1,hn2⟩

end A181147Lift

namespace A181147Lift

open scoped BigOperators

def q116 (k : ℕ) : ℤ := if k%3=1 then 1 else if k%3=2 then -1 else 0

def q117 (k : ℕ) : ℤ := if k%3=0 then 1 else if k%3=2 then -1 else 0

def q118 (p k : ℕ) : ℤ := (q100 k+q100 (p+k))*q116 k

lemma q119 (p : ℕ) (hp : p.Prime) (h3 : 3<p) : q116 p = jacobiSym (p : ℤ) 3 := by
  rw [q85 p hp h3]
  rcases q112 p hp h3 with h | h <;> simp [q116,h]

lemma q120 (k : ℕ) : q100 k = if k%3=0 then -2 else 1 := by
  simp [q100,Nat.dvd_iff_mod_eq_zero]

lemma q121 (p k : ℕ) (hp : p%3=1 ∨ p%3=2) :
    2*q118 p k = q116 p*(2-q117 k-q117 (2*k))+q116 k := by
  rcases hp with hp | hp <;> have hk := Nat.mod_lt k (by decide : 0 < (3 : ℕ)) <;>
    interval_cases h : k%3 <;>
    norm_num [q118,q116,q117,q120,Nat.add_mod,Nat.mul_mod,hp,h]

lemma q122 (p k : ℕ) (hk : k≤p) (hp : p%3=1 ∨ p%3=2) :
    q100 k * q116 (p-k) = q118 p k-2*q116 p := by
  have hm : (p-k)%3 = (p%3+3-k%3)%3 := by omega
  rcases hp with hp | hp <;> have hk' := Nat.mod_lt k (by decide : 0 < (3 : ℕ)) <;>
    interval_cases h : k%3 <;>
    norm_num [q118,q116,q120,Nat.add_mod,hp,h,hm]

lemma q123 (R : Type*) [CommRing R] (k : ℕ) :
    ((q106 R)^k).re = (q117 k : R) := by
  rw [pow_eq_pow_mod k (q77 _ (q107 R))]
  have hk := Nat.mod_lt k (by decide : 0 < (3 : ℕ))
  interval_cases h : k%3 <;>
    norm_num [q117,h,pow_two,q106,QuadraticAlgebra.re_one]

lemma q124 (R : Type*) [CommRing R] (k : ℕ) :
    ((q106 R)^k).im = (q116 k : R) := by
  rw [pow_eq_pow_mod k (q77 _ (q107 R))]
  have hk := Nat.mod_lt k (by decide : 0 < (3 : ℕ))
  interval_cases h : k%3 <;>
    norm_num [q116,h,pow_two,q106,QuadraticAlgebra.im_one]

lemma q125 (p : ℕ) [Fact p.Prime] (s : ZMod p) (x : q105 (ZMod p)) :
    (q74 p (x*algebraMap (ZMod p) (q105 (ZMod p)) s)).re =
      ∑ k ∈ Finset.Ico 1 p, (x^k).re*((k : ZMod p)⁻¹*s^k) := by
  rw [q110]
  change (QuadraticAlgebra.reₗ (-1) (-1) (∑ k ∈ Finset.Ico 1 p,
    algebraMap (ZMod p) (q105 (ZMod p)) ((k : ZMod p)⁻¹)*
      (x*algebraMap (ZMod p) (q105 (ZMod p)) s)^k)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change (algebraMap (ZMod p) (q105 (ZMod p)) ((k : ZMod p)⁻¹)*
      (x*algebraMap (ZMod p) (q105 (ZMod p)) s)^k).re = _
  simp [mul_pow,← map_pow]
  ring

lemma q126 (p : ℕ) [Fact p.Prime] (s : ZMod p) (x : q105 (ZMod p)) :
    (q74 p (x*algebraMap (ZMod p) (q105 (ZMod p)) s)).im =
      ∑ k ∈ Finset.Ico 1 p, (x^k).im*((k : ZMod p)⁻¹*s^k) := by
  rw [q110]
  change (QuadraticAlgebra.imₗ (-1) (-1) (∑ k ∈ Finset.Ico 1 p,
    algebraMap (ZMod p) (q105 (ZMod p)) ((k : ZMod p)⁻¹)*
      (x*algebraMap (ZMod p) (q105 (ZMod p)) s)^k)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change (algebraMap (ZMod p) (q105 (ZMod p)) ((k : ZMod p)⁻¹)*
      (x*algebraMap (ZMod p) (q105 (ZMod p)) s)^k).im = _
  simp [mul_pow,← map_pow]
  ring

def q127 (p : ℕ) (s : ZMod p) : ZMod p :=
  ∑ k ∈ Finset.Ico 1 p, (q118 p k : ZMod p)*((k : ZMod p)⁻¹*s^k)

lemma q128 (p : ℕ) [Fact p.Prime] (h3 : 3<p) (s : ZMod p) :
    let x := algebraMap (ZMod p) (q105 (ZMod p)) s
    let w := q106 (ZMod p)
    let f := fun z : q105 (ZMod p) => q74 p z
    2*q127 p s = (q116 p : ZMod p)*(2*(f x).re-(f (w*x)).re-(f (w^2*x)).re)+(f (w*x)).im := by
  dsimp only
  have h1 := q125 p s 1
  rw [one_mul] at h1
  rw [h1]
  rw [q125,q125,q126]
  simp only [one_pow,QuadraticAlgebra.re_one,one_mul,← pow_mul,q123,q124]
  unfold q127
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hp := q112 p (Fact.out (p := p.Prime)) h3
  have h := congrArg (Int.castRingHom (ZMod p)) (q121 p k hp)
  simp only [map_mul,map_add,map_sub,Int.coe_castRingHom,Int.cast_ofNat] at h
  linear_combination ((k : ZMod p)⁻¹*s^k)*h

lemma q129 (p : ℕ) (h3 : 3<p) : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (by omega : 2<p)]
  decide

lemma q130 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    q127 p 1 = (q116 p : ZMod p)*((((3 : ℤ)^(p-1)-1)/(p : ℤ) : ℤ) : ZMod p) := by
  have h := q128 p h3 1
  have hl := q115 p h3
  rcases hl with ⟨hl1,_,hlw,hlw2,_,_⟩
  dsimp only at h hlw hlw2
  simp only [map_one,mul_one,hl1,hlw,hlw2,QuadraticAlgebra.re_zero] at h
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,zero_mul,mul_zero,add_zero,
    zero_sub,← pow_mul,q123,q124] at h
  have hg := (q88 p h3).2.2
  apply mul_left_cancel₀ (q129 p h3)
  have hp := q112 p (Fact.out (p := p.Prime)) h3
  rcases hp with hp | hp
  · norm_num [q117,q116,hp,Nat.mul_mod] at h
    simp only [q116,hp,if_true,Int.cast_one,one_mul]
    linear_combination h - 2*hg
  · norm_num [q117,q116,hp,Nat.mul_mod] at h
    simp only [q116,hp,show (2 : ℕ) ≠ 1 by decide,if_false,if_true,Int.cast_neg,Int.cast_one]
    linear_combination h + 2*hg

lemma q131 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    q127 p (-1) = -2*(q116 p : ZMod p)*((((2 : ℤ)^(p-1)-1)/(p : ℤ) : ℤ) : ZMod p) := by
  have h := q128 p h3 (-1)
  have hl := q115 p h3
  rcases hl with ⟨_,hl1,_,_,hlw,hlw2⟩
  dsimp only at h hl1
  simp only [map_neg,map_one,mul_neg_one,hl1,hlw,hlw2,QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero] at h
  have hcast : ((-2 * (↑(((2 : ℤ)^(p-1)-1)/(p : ℤ)) : q105 (ZMod p))).re) =
      -2 * (↑(((2 : ℤ)^(p-1)-1)/(p : ℤ)) : ZMod p) := by
    rw [show (-2 : q105 (ZMod p)) = ((-2 : ℤ) : q105 (ZMod p)) by norm_num,
      ← Int.cast_mul,QuadraticAlgebra.re_intCast,Int.cast_mul]
    norm_num
  rw [hcast] at h
  apply mul_left_cancel₀ (q129 p h3)
  linear_combination h

end A181147Lift

namespace A181147Lift

open scoped BigOperators
open Polynomial

def q132 : PowerSeries ℤ := PowerSeries.mk fun n => q116 (n+1)

@[simp] lemma coeff_triInv (n : ℕ) : PowerSeries.coeff n q132 = q116 (n+1) := by
  simp [q132]

lemma q133 (n : ℕ) : q116 (n+3)+q116 (n+2)+q116 (n+1)=0 := by
  have hn := Nat.mod_lt n (by decide : 0 < (3 : ℕ))
  interval_cases h : n%3 <;> norm_num [q116,Nat.add_mod,h]

lemma q134 : q90 (PowerSeries.X : PowerSeries ℤ)*q132=1 := by
  open PowerSeries in
  ext n
  simp only [q90,add_mul,one_mul,map_add,pow_two,mul_assoc,coeff_triInv]
  rcases n with _ | _ | n
  · simp [q116]
  · simp [q116,coeff_succ_X_mul,PowerSeries.coeff_one]
  · rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul,PowerSeries.coeff_one,if_neg (by omega)]
    simp only [coeff_triInv]
    exact q133 n

lemma q135 (p k : ℕ) (hp : 0<p) :
    (q90 (Polynomial.X : ℤ[X])^(p-1)).coeff k =
      ∑ j ∈ Finset.range (k+1), (q90 (Polynomial.X : ℤ[X])^p).coeff j * q116 (k+1-j) := by
  let x : PowerSeries ℤ := PowerSeries.X
  have H : q90 x^(p-1) = q90 x^p*q132 := by
    have H' : q90 x^p = q90 x^(p-1)*q90 x := by
      rw [← pow_succ, show p-1+1=p by omega]
    rw [H',mul_assoc,q134,mul_one]
  have he (n : ℕ) : ((q90 (Polynomial.X : ℤ[X])^n : ℤ[X]) : PowerSeries ℤ) = q90 x^n := by
    simp [q90,x]
  have he' := congrArg (PowerSeries.coeff k (R := ℤ)) H
  rw [← he,← he,Polynomial.coeff_coe, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he'
  simp only [Polynomial.coeff_coe,coeff_triInv] at he'
  rw [he']
  apply Finset.sum_congr rfl
  intro j hj
  have hm := Finset.mem_range.mp hj
  rw [show k-j+1=k+1-j by omega]

lemma q136 (p n : ℕ) (hn0 : n ≠ 0) (hn1 : n ≠ p) (hn2 : n ≠ p*2)
    (D : ℤ[X]) (hD : q90 (Polynomial.X : ℤ[X])^p-q90 (Polynomial.X^p)=Polynomial.C (p : ℤ)*D) :
    (q90 (Polynomial.X : ℤ[X])^p).coeff n = (p : ℤ)*D.coeff n := by
  have h := congrArg (fun x : ℤ[X] => x.coeff n) hD
  simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul] at h
  have h0 : (q90 ((Polynomial.X : ℤ[X])^p)).coeff n = 0 := by
    simp [q90,← pow_mul, Polynomial.coeff_X_pow,Polynomial.coeff_one,hn0,hn1,hn2]
  simpa [h0] using h

lemma q137 (p : ℕ) : (q90 (Polynomial.X : ℤ[X])^p).coeff 0=1 := by
  change Polynomial.constantCoeff (q90 (Polynomial.X : ℤ[X])^p)=1
  rw [map_pow]
  simp [q90,Polynomial.coeff_X_pow]

lemma q138 (p : ℕ) (hp : 0<p) (D : ℤ[X])
    (hD : q90 (Polynomial.X : ℤ[X])^p-q90 (Polynomial.X^p)=Polynomial.C (p : ℤ)*D) :
    (q90 (Polynomial.X : ℤ[X])^(p-1)).coeff (p-1) =
      q116 p + (p : ℤ)*∑ k ∈ Finset.Ico 1 p, D.coeff k*q116 (p-k) := by
  rw [q135 _ _ hp,show p-1+1=p by omega,Finset.sum_range_eq_add_Ico _ hp]
  simp only [Nat.sub_zero,q137,one_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hm := Finset.mem_Ico.mp hk
  rw [q136 p k (by omega) (by omega) (by omega) D hD,mul_assoc]

lemma q139 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    (∑ k ∈ Finset.Ico 1 p, (k : ZMod p)⁻¹)=0 := by
  have hp := Fact.out (p := p.Prime)
  have h := congrArg (Int.castRingHom (ZMod p)) (q81 p hp (hp.odd_of_ne_two (by omega)) (R := ℤ))
  simp only [q92,map_one,map_zero,q76,one_pow,one_div] at h
  exact h

lemma q140 (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X])
    (hD : q90 (Polynomial.X : ℤ[X])^p-q90 (Polynomial.X^p)=Polynomial.C (p : ℤ)*D) :
    ((∑ k ∈ Finset.Ico 1 p, D.coeff k*q116 (p-k) : ℤ) : ZMod p) = q127 p 1 := by
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  push_cast
  have he : (∑ k ∈ Finset.Ico 1 p, (D.coeff k : ZMod p)*(q116 (p-k) : ZMod p)) =
      ∑ k ∈ Finset.Ico 1 p, ((q118 p k : ZMod p)-2*(q116 p : ZMod p))*(k : ZMod p)⁻¹ := by
    apply Finset.sum_congr rfl
    intro k hk
    have hm := Finset.mem_Ico.mp hk
    rw [q103 p h3 ho D hD k (by omega) hm.2]
    have h := congrArg (Int.castRingHom (ZMod p)) (q122 p k hm.2.le (q112 p hp h3))
    simp only [map_mul,map_sub,Int.coe_castRingHom,Int.cast_ofNat] at h
    linear_combination ((k : ZMod p)⁻¹)*h
  rw [he]
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,q139 p h3,
    mul_zero,sub_zero,q127,one_pow,mul_one]

lemma q141 (p : ℕ) (a b : ℤ) (h : (a : ZMod p)=(b : ZMod p)) :
    (((p : ℤ)*a : ℤ) : ZMod (p^2))=(((p : ℤ)*b : ℤ) : ZMod (p^2)) := by
  have he := ((ZMod.intCast_eq_intCast_iff a b p).mp h).mul_left' (c := (p : ℤ))
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by simpa [pow_two] using he)

lemma q142 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    ((q90 (Polynomial.X : ℤ[X])^(p-1)).coeff (p-1) : ZMod (p^2)) =
      (jacobiSym (p : ℤ) 3 : ZMod (p^2))*(3 : ZMod (p^2))^(p-1) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨D,hD⟩ := q94 p
  rw [q138 p hp.pos D hD,Int.cast_add]
  let q := ((3 : ℤ)^(p-1)-1)/(p : ℤ)
  have H := q140 p h3 D hD
  rw [q130 p h3,← Int.cast_mul] at H
  have HM := q141 p _ _ H
  rw [HM,show (p : ℤ)*(q116 p*q)=q116 p*((p : ℤ)*q) by ring,
    (q88 p h3).2.1, q119 p hp h3]
  push_cast
  ring

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

lemma q143 (n : ℕ) :
    (q90 (X : ℤ[X])^n).coeff n =
      ((∑ j ∈ Finset.range (n/2+1), n.choose (2*j)*(2*j).choose j : ℕ) : ℤ) := by
  have ht : q90 (X : ℤ[X]) = (X+1).comp (X^2) + X := by simp [q90]; ring
  rw [ht, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_mul_natCast]
  have he (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      ((((X+1 : ℤ[X]).comp (X^2))^k * X^(n-k)).coeff n) =
        if 2 ∣ k then (((X+1 : ℤ[X])^k).coeff (k/2)) else 0 := by
    have hl := Finset.mem_range.mp hk
    rw [coeff_mul_X_pow',if_pos (Nat.sub_le _ _),show n-(n-k)=k by omega]
    rw [← pow_comp, ← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2)]
  have hrw :
      (∑ k ∈ Finset.range (n+1), ((((X+1 : ℤ[X]).comp (X^2))^k * X^(n-k)).coeff n) * (n.choose k : ℤ)) =
        ∑ k ∈ Finset.range (n+1), (if 2 ∣ k then (k.choose (k/2) : ℤ) else 0) * (n.choose k : ℤ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [he k hk,coeff_X_add_one_pow]
  rw [hrw]
  push_cast
  have hfilter :
      (∑ k ∈ Finset.range (n+1), (if 2 ∣ k then (k.choose (k/2) : ℤ) else 0) * (n.choose k : ℤ)) =
        ∑ k ∈ (Finset.range (n+1)).filter (fun k => 2 ∣ k), (k.choose (k/2) : ℤ)*(n.choose k : ℤ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> simp
  rw [hfilter]
  apply Finset.sum_bij (fun k _ => k/2)
  · intro k hk
    have hl := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_range.mpr (by omega)
  · intro k hk l hl h
    have h1 := (Finset.mem_filter.mp hk).2
    have h2 := (Finset.mem_filter.mp hl).2
    omega
  · intro j hj
    have h := Finset.mem_range.mp hj
    exact ⟨2*j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),dvd_mul_right _ _⟩,by omega⟩
  · intro k hk
    have h := (Finset.mem_filter.mp hk).2
    rw [show 2*(k/2)=k by omega,mul_comm]

def q144 (p : ℕ) (D : ℤ[X]) (s : ℤ) : ℤ :=
  ∑ k ∈ Finset.Ico 1 p, s^k*D.coeff (p+k)*q116 k

lemma q145 (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X]) (s : ℤ)
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) :
    (q144 p D s : ZMod p) = q127 p (s : ZMod p) := by
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  unfold q144 q127
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hm := Finset.mem_Ico.mp hk
  rw [q104 p h3 ho D hD k (by omega) hm.2]
  simp only [q118,Int.cast_mul,Int.cast_add]
  ring

lemma q146 (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X])
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) :
    let q (v : ℤ) := (v^(p-1)-1)/(p : ℤ)
    ((↑((p : ℤ)*q144 p D 1) : ZMod (p^2)) = ↑((p : ℤ)*(q116 p*q 3))) ∧
    ((↑((p : ℤ)*q144 p D (-1)) : ZMod (p^2)) = ↑((p : ℤ)*(-2*q116 p*q 2))) := by
  dsimp only
  refine ⟨q141 p _ _ ?_,q141 p _ _ ?_⟩
  · simpa only [q145 p h3 D 1 hD,Int.cast_one,Int.cast_mul] using q130 p h3
  · simpa only [q145 p h3 D (-1) hD,Int.cast_neg,Int.cast_one,Int.cast_mul,Int.cast_ofNat]
      using q131 p h3

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

abbrev q147 (R : Type*) [CommRing R] (n : ℕ) := Polynomial.Chebyshev.C R (n : ℤ)
abbrev q148 (R : Type*) [CommRing R] (n : ℤ) := Polynomial.Chebyshev.S R n

lemma q149 {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    (q147 R n).eval (a+b)=a^n+b^n := by
  have h (n : ℕ) : (q147 R n).eval (a+b)=a^n+b^n ∧
      (q147 R (n+1)).eval (a+b)=a^(n+1)+b^(n+1) := by
    induction n with
    | zero => simp [q147,Polynomial.Chebyshev.C_zero,Polynomial.Chebyshev.C_one]; ring
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : q147 R (n+1+1) = X*q147 R (n+1)-q147 R n := by
        simp only [q147,Nat.cast_succ]
        rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact Polynomial.Chebyshev.C_add_two R (n : ℤ)
      rw [hn,eval_sub,eval_mul,eval_X,ih.2,ih.1,pow_succ a (n+1),pow_succ b (n+1)]
      rw [pow_succ a n,pow_succ b n]
      linear_combination (a^n+b^n)*hab
  exact (h n).1

lemma q150 {R : Type*} [CommRing R] (n : ℕ) :
    derivative (q147 R n)= C (n : R)*q148 R ((n : ℤ)-1) := by
  have h (n : ℕ) : derivative (q147 R n)= C (n : R)*q148 R ((n : ℤ)-1) ∧
      derivative (q147 R (n+1))= C (↑(n+1) : R)*q148 R ((↑(n+1) : ℤ)-1) := by
    induction n with
    | zero => simp [q147,Polynomial.Chebyshev.C_zero,Polynomial.Chebyshev.C_one,
        Polynomial.Chebyshev.S_zero, derivative_ofNat]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : q147 R (n+1+1) = X*q147 R (n+1)-q147 R n := by
        simp only [q147,Nat.cast_succ]
        rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact Polynomial.Chebyshev.C_add_two R (n : ℤ)
      rw [hn,derivative_sub,derivative_mul,derivative_X,one_mul,ih.1,ih.2]
      have hC : q147 R (n+1)=q148 R ((n:ℤ)+1)-q148 R ((n:ℤ)-1) := by
        have hs := Polynomial.Chebyshev.S_add_one R (n:ℤ)
        have ht := Polynomial.Chebyshev.C_eq_S_sub_X_mul_S R ((n:ℤ)+1)
        simp only [add_sub_cancel_right] at ht
        change q147 R (n+1)=_
        simp only [q147,Nat.cast_add,Nat.cast_one]
        linear_combination ht + hs
      rw [hC]
      push_cast
      simp only [add_sub_cancel_right,show (n:ℤ)+1+1-1=(n:ℤ)+1 by ring,map_add,map_one]
      linear_combination (C (n : R)+1)*(Polynomial.Chebyshev.S_add_one R (n:ℤ)).symm
  exact (h n).1

def q151 {R : Type*} [CommRing R] (n : ℕ) (a : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (a^(n-j))*q148 R (j : ℤ)

lemma q152 {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    q151 (n+1) a = C a*(q151 n a+q148 R (n:ℤ)) := by
  unfold q151
  rw [Finset.sum_range_succ,mul_add,Finset.mul_sum,show n+1-n=1 by omega,pow_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hm := Finset.mem_range.mp hj
  rw [show n+1-j=(n-j)+1 by omega,pow_succ',map_mul,mul_assoc]

lemma q153 {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    (X-C (a+b))*q151 n a = C a*q148 R (n:ℤ)-q148 R ((n:ℤ)-1)-C (a^(n+1)) := by
  induction n with
  | zero => simp [q151,Polynomial.Chebyshev.S_zero,Polynomial.Chebyshev.S_neg_one]
  | succ n ih =>
    rw [q152,show (X-C (a+b))*(C a*(q151 n a+q148 R (n:ℤ))) =
      C a*((X-C (a+b))*q151 n a + (X-C (a+b))*q148 R (n:ℤ)) by ring,
      ih,Nat.cast_succ,add_sub_cancel_right]
    simp only [pow_succ,map_mul,map_add]
    have he : C a*C b=(1 : R[X]) := by rw [← map_mul,hab,map_one]
    have hs := Polynomial.Chebyshev.S_add_one R (n:ℤ)
    linear_combination -C a*hs-q148 R (n:ℤ)*he

noncomputable def q154 {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (a : R) : R[X] :=
  ∑ j ∈ Finset.range (p-1), C (a^(p-1-j)*algebraMap (ZMod p) R ((↑(j+1) : ZMod p)⁻¹))*q147 R (j+1)

lemma q155 {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R] (a : R) :
    derivative (q154 (p := p) a)=q151 (p-1) a := by
  unfold q154 q151
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hm := Finset.mem_range.mp hj
  have h0 : (↑(j+1) : ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (by omega : j+1<p)]
    omega
  have hInv : algebraMap (ZMod p) R ((↑(j+1) : ZMod p)⁻¹)*(↑(j+1) : R)=1 := by
    rw [← map_natCast (algebraMap (ZMod p) R) (j+1),← map_mul,inv_mul_cancel₀ h0,map_one]
  rw [derivative_C_mul,q150,show (↑(j+1) : ℤ)-1=(j:ℤ) by omega,
    ← mul_assoc,← map_mul,mul_assoc,hInv,mul_one]

lemma q156 {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) (chi : R)
    (hchi : a^(n+1)-b^(n+1)=chi*(a-b)) :
    (X-C (a+b))*(q151 n a-q151 n b) = C (a-b)*(q148 R (n:ℤ)-C chi) := by
  have ha := q153 a b hab n
  have hb := q153 b a (by rwa [mul_comm]) n
  rw [add_comm b a] at hb
  have hh := congrArg (C : R →+* R[X]) hchi
  simp only [map_sub,map_mul] at hh ⊢
  linear_combination ha-hb-hh

lemma q157 {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (a b u v : R) (hab : a*b=1) (huv : u*v=1) :
    (q154 (p := p) a).eval (u+v)=a^p*(q74 p (b*u)+q74 p (b*v)) := by
  unfold q154
  rw [eval_finsetSum,mul_add,q110,q110]
  simp only [Finset.sum_Ico_eq_sum_range,Finset.mul_sum,← Finset.sum_add_distrib,eval_mul,eval_C,
    q149 u v huv,Nat.add_comm 1]
  apply Finset.sum_congr rfl
  intro j hj
  have hm := Finset.mem_range.mp hj
  have ha : a^p*b^(j+1) = a^(p-1-j) := by
    calc
      a^p*b^(j+1) = (a^(p-1-j)*a^(j+1))*b^(j+1) := by
        rw [← pow_add,show p-1-j+(j+1)=p by omega]
      _ = _ := by rw [mul_assoc,← mul_pow,hab,one_pow,mul_one]
  simp only [mul_pow]
  linear_combination -(algebraMap (ZMod p) R ((↑(j+1) : ZMod p)⁻¹)*(u^(j+1)+v^(j+1)))*ha

def q158 (p : ℕ) [Fact p.Prime] : (q105 (ZMod p))[X] :=
  let w := q106 (ZMod p)
  2*(q154 (p := p) w-q154 (p := p) (w^2)) +
    (q154 (p := p) (-w)-q154 (p := p) (-(w^2)))

lemma q159 {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0)
    (p : ℕ) (hm : p%3=1 ∨ p%3=2) :
    w^p-(w^2)^p=(q116 p : R)*(w-w^2) := by
  have h3 := q77 w hw
  rw [← pow_mul,pow_eq_pow_mod p h3,pow_eq_pow_mod (2*p) h3]
  rcases hm with hm | hm <;> norm_num [q116,Nat.mul_mod,hm]

lemma q160 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := q105 (ZMod p)
    let w := q106 (ZMod p)
    (X^2-1)*derivative (q158 p)=C (w-w^2)*(X-3)*(q148 R (↑(p-1) : ℤ)-C (q116 p : R)) := by
  dsimp only
  let R := q105 (ZMod p)
  let w := q106 (ZMod p)
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hw : w^2+w+1=0 := q107 _
  have hb : w*w^2=1 := by linear_combination (q77 w hw)
  have hm := q112 p hp h3
  have hf := q159 w hw p hm
  have hn : (-w)^p-(-(w^2))^p=(q116 p : R)*(-w-(-(w^2))) := by
    rw [ho.neg_pow,ho.neg_pow]
    linear_combination -hf
  have hpos := q156 w (w^2) hb (p-1) (q116 p : R)
    (by rw [show p-1+1=p by omega]; exact hf)
  have hneg := q156 (-w) (-(w^2)) (by rw [neg_mul_neg,hb]) (p-1) (q116 p : R)
    (by rw [show p-1+1=p by omega]; exact hn)
  have hs : w+w^2=(-1 : R) := by linear_combination hw
  have hs' : -w+(-(w^2))=(1 : R) := by linear_combination -hw
  rw [hs,map_neg,map_one,sub_neg_eq_add] at hpos
  rw [hs',map_one,show -w-(-(w^2)) = -(w-w^2) by ring,map_neg] at hneg
  change (X^2-1)*derivative (2*(q154 (p := p) w-q154 (p := p) (w^2)) +
    (q154 (p := p) (-w)-q154 (p := p) (-(w^2))))=_
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_ofNat,zero_mul,zero_add,q155]
  linear_combination 2*(X-1)*hpos + (X+1)*hneg

lemma q161 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := q105 (ZMod p)
    let w := q106 (ZMod p)
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    (q158 p).eval 2 - (q158 p).eval (-1) = -2*(q : R)*(q116 p : R)*(w-w^2) := by
  dsimp only
  let R := q105 (ZMod p)
  let w := q106 (ZMod p)
  let f := fun z : R => q74 p z
  let g : R := ↑((1-jacobiSym (p : ℤ) 3*(-3 : ℤ)^((p-1)/2))/(p : ℤ))
  let q : R := ↑(((2 : ℤ)^(p-1)-1)/(p : ℤ))
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hw : w^2+w+1=0 := q107 _
  have hb : w*w^2=1 := by linear_combination (q77 w hw)
  have hb' : w^2*w=1 := by rwa [mul_comm]
  have hc : w^2*w^2=w := by linear_combination w*(q77 w hw)
  have hs : w+w^2=(-1 : R) := by linear_combination hw
  have h2 (a b : R) (hab : a*b=1) :
      (q154 (p := p) a).eval 2=a^p*(f b+f b) := by
    simpa [one_add_one_eq_two,f] using q157 (p := p) a b 1 1 hab (one_mul 1)
  have h1 (a b : R) (hab : a*b=1) :
      (q154 (p := p) a).eval (-1)=a^p*(f (b*w)+f (b*w^2)) := by
    simpa only [hs,f] using q157 (p := p) a b w (w^2) hab hb
  have hn : (-w)*(-(w^2))=1 := by rw [neg_mul_neg,hb]
  have hn' : (-(w^2))*(-w)=1 := by rwa [mul_comm]
  have hn1 : (-(w^2))*w = -1 := by linear_combination -hb'
  have hn2 : (-(w^2))*(w^2) = -w := by linear_combination -hc
  have hn3 : (-w)*w = -(w^2) := by ring
  have hn4 : (-w)*(w^2) = -1 := by linear_combination -hb
  have hw2 : w*w=w^2 := by ring
  obtain ⟨hl1,hln1,hlw,hlw2,hlnw,hlnw2⟩ := q115 p h3
  change f 1=0 at hl1
  change f (-1)=-2*q at hln1
  change f w=g*(1-w^p) at hlw
  change f (w^2)=g*(1-(w^2)^p) at hlw2
  change f (-w)=0 at hlnw
  change f (-(w^2))=0 at hlnw2
  change (q158 p).eval 2 - (q158 p).eval (-1) = -2*q*(q116 p : R)*(w-w^2)
  unfold q158
  change (2*(q154 (p := p) w-q154 (p := p) (w^2)) + (q154 (p := p) (-w)-q154 (p := p) (-(w^2)))).eval 2 -
    (2*(q154 (p := p) w-q154 (p := p) (w^2)) + (q154 (p := p) (-w)-q154 (p := p) (-(w^2)))).eval (-1) = _
  simp only [eval_add,eval_sub,eval_mul,eval_ofNat,h2 _ _ hb,h2 _ _ hb',h2 _ _ hn,h2 _ _ hn',
    h1 _ _ hb,h1 _ _ hb',h1 _ _ hn,h1 _ _ hn',hb,hb',hc,hn1,hn2,hn3,hn4,hw2,
    hl1,hln1,hlw,hlw2,hlnw,hlnw2,ho.neg_pow]
  have ha : (w^p)^2=(w^2)^p := by rw [← pow_mul, mul_comm p 2, pow_mul]
  have ha' : ((w^2)^p)^2=w^p := by rw [← pow_mul,mul_comm p 2,pow_mul,show (w^2)^2=w by linear_combination w*(q77 w hw)]
  have hf := q159 w hw p (q112 p hp h3)
  linear_combination 2*g*ha - 2*g*ha' - 2*q*hf

end

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

abbrev q162 (R : Type*) [CommRing R] := PowerSeries R

def q163 {R : Type*} [CommRing R] (z : R) : q162 R :=
  PowerSeries.mk fun n => (q148 R (n : ℤ)).eval (z-1)

@[simp] lemma coeff_chebSeries {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    PowerSeries.coeff n (q163 z) = (q148 R (n : ℤ)).eval (z-1) := by
  simp [q163]

lemma q164 {R : Type*} [CommRing R] (z : R) :
    (q90 (PowerSeries.X : q162 R)-PowerSeries.C z*PowerSeries.X)*q163 z = 1 := by
  have he : q90 (PowerSeries.X : q162 R)-PowerSeries.C z*PowerSeries.X =
      1-PowerSeries.C (z-1)*PowerSeries.X+PowerSeries.X^2 := by
    simp only [q90,map_sub,map_one]
    ring
  rw [he]
  ext n
  simp only [add_mul,sub_mul,one_mul,pow_two,mul_assoc,map_add,map_sub,PowerSeries.coeff_C_mul]
  rcases n with _ | _ | n
  · simp [Polynomial.Chebyshev.S_zero]
  · simp [Polynomial.Chebyshev.S_one,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,
      Polynomial.Chebyshev.S_zero]
  · simp only [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,if_neg (by omega : n+1+1 ≠ 0),coeff_chebSeries]
    have h := congrArg (fun f : R[X] => f.eval (z-1)) (Polynomial.Chebyshev.S_add_two R (n : ℤ))
    push_cast
    simp only [eval_sub,eval_mul,eval_X] at h
    rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring,h]
    ring

lemma q165 {R : Type*} [CommRing R] (f : q162 R) (n k : ℕ) (hk : k≤n) :
    PowerSeries.coeff n (f*(PowerSeries.X : q162 R)^k)=PowerSeries.coeff (n-k) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨n,rfl⟩ : ∃ t, n=t+1 := ⟨n-1, by omega⟩
    rw [pow_succ,← mul_assoc,mul_comm _ (PowerSeries.X : q162 R),PowerSeries.coeff_succ_X_mul,
      ih _ (by omega),show n+1-(k+1)=n-k by omega]

lemma q166 {R : Type*} [CommRing R] (f : q162 R) (n k : ℕ) (hk : n<k) :
    PowerSeries.coeff n (f*(PowerSeries.X : q162 R)^k)=0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k,rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
    rw [pow_succ,← mul_assoc,mul_comm _ (PowerSeries.X : q162 R),PowerSeries.coeff_zero_X_mul]
  | succ n ih =>
    obtain ⟨k,rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
    rw [pow_succ,← mul_assoc,mul_comm _ (PowerSeries.X : q162 R),PowerSeries.coeff_succ_X_mul]
    exact ih _ (by omega)

lemma q167 {R : Type*} [CommRing R] (p : ℕ) (hp : 0<p) (z : R) :
    (∑ j ∈ Finset.range p, (q90 (X : R[X])^j).coeff j * z^(p-1-j)) =
      ∑ j ∈ Finset.range p, (q90 (X : R[X])^p).coeff j * (q148 R ((p-1-j : ℕ) : ℤ)).eval (z-1) := by
  let x : q162 R := PowerSeries.X
  let f := q90 x
  let y := PowerSeries.C z*x
  let g := q163 z
  have hInv : (f-y)*g=1 := q164 z
  have h := geom_sum₂_mul f y p
  have he : (∑ j ∈ Finset.range p, f^j*y^(p-1-j)) = f^p*g-y^p*g := by
    linear_combination -(∑ j ∈ Finset.range p, f^j*y^(p-1-j))*hInv + g*h
  have hf (n : ℕ) : (((q90 (X : R[X]))^n : R[X]) : q162 R) = f^n := by
    simp [f,x,q90]
  have he' := congrArg (PowerSeries.coeff (p-1) (R := R)) he
  simp only [map_sum,map_sub] at he'
  have hm (j : ℕ) (hj : j ∈ Finset.range p) :
      PowerSeries.coeff (p-1) (f^j*y^(p-1-j)) = (q90 (X : R[X])^j).coeff j * z^(p-1-j) := by
    have hl := Finset.mem_range.mp hj
    dsimp only [y]
    rw [mul_pow,← map_pow,show f^j*(PowerSeries.C (z^(p-1-j))*x^(p-1-j))=
      PowerSeries.C (z^(p-1-j))*(f^j*x^(p-1-j)) by ring,PowerSeries.coeff_C_mul]
    change z^(p-1-j)*PowerSeries.coeff (p-1) (f^j*(PowerSeries.X : q162 R)^(p-1-j))=_
    rw [q165 _ _ _ (by omega),show p-1-(p-1-j)=j by omega,← hf,coeff_coe,mul_comm]
  have hz : PowerSeries.coeff (p-1) (y^p*g)=0 := by
    dsimp only [y]
    rw [mul_pow,← map_pow,show PowerSeries.C (z^p)*x^p*g=PowerSeries.C (z^p)*(g*x^p) by ring,
      PowerSeries.coeff_C_mul]
    change z^p * PowerSeries.coeff (p-1) (g*(PowerSeries.X : q162 R)^p) = _
    rw [q166 _ _ _ (by omega),mul_zero]
  have hr : PowerSeries.coeff (p-1) (f^p*g) =
      ∑ j ∈ Finset.range p, (q90 (X : R[X])^p).coeff j * (q148 R ((p-1-j : ℕ) : ℤ)).eval (z-1) := by
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,show (p-1).succ=p by omega]
    simp only [← hf,coeff_coe,g,coeff_chebSeries]
  rw [Finset.sum_congr rfl hm,hz,sub_zero,hr] at he'
  exact he'

lemma q168 {R : Type*} [CommRing R] : (q90 (X : R[X])).natDegree ≤ 2 := by
  have hx := natDegree_X_le (R := R)
  have hxs : ((X : R[X])^2).natDegree ≤ 2 := (natDegree_pow_le).trans (by omega)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp) (hx.trans (by omega)))) hxs)

@[simp] lemma reflect_tri {R : Type*} [CommRing R] : (q90 (X : R[X])).reflect 2 = q90 X := by
  have h1 : (X : R[X]).reflect 2 = X := by
    simpa only [pow_one,revAt_le (by decide : 1 ≤ 2),show 2-1=1 by decide] using
      (reflect_monomial (R := R) 2 1)
  have h2 : ((X : R[X])^2).reflect 2 = 1 := by
    rw [reflect_monomial,revAt_le (le_refl 2),Nat.sub_self,pow_zero]
  simp only [q90,reflect_add,reflect_one,h1,h2]
  ring

lemma q169 {R : Type*} [CommRing R] (n : ℕ) : (q90 (X : R[X])^n).reflect (2*n) = q90 X^n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    have hn : (q90 (X : R[X])^n).natDegree ≤ 2*n := natDegree_pow_le.trans (Nat.mul_comm n 2 ▸ Nat.mul_le_mul_left n q168)
    rw [pow_succ, Nat.mul_succ,reflect_mul _ _ hn q168,ih,reflect_tri]

lemma q170 {R : Type*} [CommRing R] (n j : ℕ) (hj : j≤2*n) :
    (q90 (X : R[X])^n).coeff j = (q90 (X : R[X])^n).coeff (2*n-j) := by
  conv_lhs => rw [← q169 (R := R) n]
  rw [coeff_reflect,revAt_le hj]

def q171 {R : Type*} [CommRing R] (p : ℕ) (z : R) : R :=
  ∑ j ∈ Finset.range p, ((q90 (X : ℤ[X])^j).coeff j : R)*z^(p-1-j)

lemma q172 {R : Type*} [CommRing R] (p : ℕ) (hp : 0<p) (z : R) (D : ℤ[X])
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) :
    q171 p z = (q148 R (↑(p-1) : ℤ)).eval (z-1) +
      (p : R)*∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : R)*(q148 R (↑(k-1) : ℤ)).eval (z-1) := by
  have hmap (n j : ℕ) : ((q90 (X : ℤ[X])^n).coeff j : R)=(q90 (X : R[X])^n).coeff j := by
    change (Int.castRingHom R) ((q90 (X : ℤ[X])^n).coeff j) = _
    rw [← coeff_map]
    simp [q90]
  unfold q171
  simp_rw [hmap]
  rw [q167 p hp z,Finset.sum_range_eq_add_Ico _ hp,← hmap,q137,Int.cast_one,one_mul,Nat.sub_zero,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_nbij' (fun j => p-j) (fun k => p-k)
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intro j hj
    have hj' := Finset.mem_Ico.mp hj
    rw [show p-1-j=p-j-1 by omega,q170 p j (by omega),← hmap,
      q136 p (2*p-j) (by omega) (by omega) (by omega) D hD,
      show 2*p-j=p+(p-j) by omega,Int.cast_mul,Int.cast_natCast]
    ring

end
end A181147Lift

namespace A181147Lift

open Polynomial
open OMA.S_oeis_a181147 (T)
open scoped BigOperators

noncomputable section

def q173 {R : Type*} [CommRing R] (n : ℕ) (a : R) : R :=
  ∑ j ∈ Finset.range n, (T j : R)*a^(n-1-j)

lemma q174 {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    PowerSeries.coeff n ((PowerSeries.X : q162 R)*(q51 a*PowerSeries.mk (fun k => (T k:R)))) = q173 n a := by
  cases n with
  | zero => simp [q173]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,mul_comm (q51 a),PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [q173]

lemma q175 {R : Type*} [CommRing R] (x y : R) (hxy : x*y=1) (n : ℕ) :
    (1+x)*(q67 n).eval₂ (Int.castRingHom R) (x+y+2) =
      6*(x*(1-3*x)*q173 n (-1-3*x)+(1-3*y)*q173 n (-1-3*y)) := by
  let A := x+y+2
  let a := -1-3*x
  let b := -1-3*y
  let f := Polynomial.eval₂RingHom (Int.castRingHom R) A
  let c := (PowerSeries.C : R →+* q162 R)
  let t := (PowerSeries.X : q162 R)
  let I := PowerSeries.map f q35.2
  let G := PowerSeries.mk (fun k => (T k : R))
  let U := 1-c a*t
  let V := 1-c b*t
  have hX : f (X : ℤ[X])=A := eval₂_X _ _
  have hG : PowerSeries.map f q21=G := by
    ext k
    simp only [PowerSeries.coeff_map,q21,PowerSeries.coeff_mk,G]
    change (C (T k : ℤ)).eval₂ (Int.castRingHom R) A = _
    rw [eval₂_C]
    exact map_natCast (Int.castRingHom R) (T k)
  have hD : PowerSeries.map f q33.2 = U*V := by
    change PowerSeries.map f (1-4*q63+4*q63^2+3*(PowerSeries.C Polynomial.X*q63)+3*(PowerSeries.C Polynomial.X*q63)*q63)=_
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,PowerSeries.map_X,PowerSeries.map_C,hX]
    change 1-4*t+4*t^2+3*(c A*t)+3*(c A*t)*t=U*V
    have H := congrArg c hxy
    simp only [map_mul,map_one] at H
    simp only [U,V,A,a,b,map_add,map_sub,map_mul,map_neg,map_one,map_ofNat]
    linear_combination -9*t^2*H
  have hI : U*V*I=1 := by
    have H := congrArg (PowerSeries.map f) (congrArg Prod.snd q37)
    change (PowerSeries.map f) (q33.2*q35.2) = (PowerSeries.map f) 1 at H
    simpa only [map_mul,map_one,hD,I] using H
  have ha : U*q51 a=1 := q52 a
  have hb : V*q51 b=1 := q52 b
  have haI : V*I=q51 a := by linear_combination q51 a*hI - V*I*ha
  have hbI : U*I=q51 b := by linear_combination q51 b*hI - U*I*hb
  have hN : PowerSeries.map f q65 = c (60-18*A)*t+c (24-18*A)*t^2 := by
    change PowerSeries.map f (PowerSeries.C (60-18*X)*q63+PowerSeries.C (24-18*X)*q63^2) = _
    simp only [map_add,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C,map_sub,map_ofNat,hX]
    rfl
  have hNum : c (1+x)*(c (60-18*A)*t+c (24-18*A)*t^2)=
      c 6*t*(c (x*(1-3*x))*V+c (1-3*y)*U) := by
    have H := congrArg c hxy
    simp only [map_mul,map_one] at H
    simp only [U,V,A,a,b,map_add,map_sub,map_mul,map_neg,map_one,map_ofNat]
    linear_combination t*(-18+(18+54*c x)*t)*H
  have hEq : c (1+x)*PowerSeries.map f (q65*(q35.2*q21)) =
      c 6*(c (x*(1-3*x))*(t*(q51 a*G)) + c (1-3*y)*(t*(q51 b*G))) := by
    simp only [map_mul,hN,hG]
    change c (1+x)*((c (60-18*A)*t+c (24-18*A)*t^2)*(I*G)) = _
    rw [← mul_assoc,hNum]
    simp only [map_mul]
    linear_combination c 6*t*G*(c x*c (1-3*x)*haI+c (1-3*y)*hbI)
  have H := congrArg (PowerSeries.coeff n (R := R)) hEq
  dsimp only [c] at H
  change PowerSeries.coeff n (PowerSeries.C (1+x)*PowerSeries.map f (q65*(q35.2*q21))) = _ at H
  simp only [PowerSeries.coeff_C_mul,map_add] at H
  rw [← map_add (PowerSeries.C : R →+* q162 R),PowerSeries.coeff_C_mul,PowerSeries.coeff_map] at H
  change (1+x)*f (q67 n) = 6*(x*(1-3*x)*PowerSeries.coeff n (PowerSeries.X*(q51 a*G)) +
    (1-3*y)*PowerSeries.coeff n (PowerSeries.X*(q51 b*G))) at H
  rw [q174,q174] at H
  exact H

end
end A181147Lift

namespace A181147Lift

open Polynomial
open LaurentPolynomial (T)

noncomputable section

abbrev q176 (R : Type*) [CommRing R] := HahnSeries ℤ R

abbrev q177 {R : Type*} [CommRing R] (n : ℤ) : q176 R := HahnSeries.single n 1

def q178 (R : Type*) [CommRing R] : Multiplicative ℤ →* q176 R where
  toFun n := q177 n.toAdd
  map_one' := HahnSeries.single_zero_one
  map_mul' n m := by
    change (q177 (n.toAdd+m.toAdd) : q176 R) = q177 n.toAdd * q177 m.toAdd
    rw [HahnSeries.single_mul_single,mul_one]

def q179 (R : Type*) [CommRing R] : q4 R →+* q176 R :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C (q178 R) (fun _ _ => Commute.all _ _)

lemma q180 {R : Type*} [CommRing R] (n : ℤ) (r : R) :
    q179 R (AddMonoidAlgebra.single n r) = HahnSeries.single n r := by
  unfold q179
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  change HahnSeries.single (0 : ℤ) r * HahnSeries.single n 1 = _
  rw [HahnSeries.single_mul_single,zero_add,mul_one]

lemma q181 {R : Type*} [CommRing R] (f : q4 R) (n : ℤ) :
    (q179 R f).coeff n = f.coeff n := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => simp [map_add,AddMonoidAlgebra.coeff_add,HahnSeries.coeff_add,hg,hh]
  | single k r =>
    rw [q180,HahnSeries.coeff_single,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases h : k=n
    · subst k; simp
    · simp only [h,Ne.symm h,if_false]

@[simp] lemma laurentToHahn_T {R : Type*} [CommRing R] (n : ℤ) :
    q179 R (T n : q4 R)=q177 n := q180 n 1

@[simp] lemma laurentToHahn_C {R : Type*} [CommRing R] (r : R) :
    q179 R (LaurentPolynomial.C r)=HahnSeries.C r := q180 0 r

abbrev q182 (R : Type*) [CommRing R] : PowerSeries R →+* q176 R := HahnSeries.ofPowerSeries ℤ R

def q183 (R : Type*) [CommRing R] : q176 R := q177 1+2+q177 (-1)

lemma q184 {R : Type*} [CommRing R] (n m : ℤ) : (q177 (n+m) : q176 R)=q177 n*q177 m := by
  rw [HahnSeries.single_mul_single,mul_one]

lemma q185 {R : Type*} [CommRing R] (n : ℤ) (k : ℕ) : (q177 n : q176 R)^k=q177 (k*n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,q184]

lemma q186 {R : Type*} [CommRing R] : q183 R=q177 (-1)*(1+q177 1)^2 := by
  unfold q183
  have h : (q177 (-1) : q176 R)*q177 1=1 := by rw [← q184]; norm_num
  linear_combination -(2+q177 1)*h

lemma q187 (n : ℕ) (g : ℤ[X]) : q6 n g =
    ((q183 ℤ)^n * g.eval₂ HahnSeries.C (q183 ℤ)).coeff 0 := by
  unfold q6
  rw [← q181,map_mul,map_pow,Polynomial.hom_eval₂]
  have he : (q179 ℤ).comp LaurentPolynomial.C = HahnSeries.C := by ext r; simp
  rw [he]
  simp [q5,q183,map_ofNat]

lemma q188 {R : Type*} [CommRing R] (p : ℕ) (F : q176 R) : ((q183 R)^p*F).coeff 0 =
    (((1+q177 1)^(2*p))*F).coeff (p : ℤ) := by
  rw [q186,mul_pow,← pow_mul,q185,mul_neg_one, mul_assoc,HahnSeries.coeff_single_mul,one_mul,zero_sub,neg_neg]

lemma q189 {R : Type*} [CommRing R] (F : PowerSeries R) (m : ℤ) (n : ℕ) (h : m≤n) :
    (q177 m * q182 R F).coeff (n : ℤ) = PowerSeries.coeff ((n-m : ℤ).toNat) F := by
  rw [HahnSeries.coeff_single_mul,one_mul]
  have hn : 0 ≤ (n:ℤ)-m := by omega
  conv_lhs => rw [← Int.toNat_of_nonneg hn]
  exact LaurentSeries.coeff_coe_powerSeries _ _

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

lemma q190 (R : Type*) [CommRing R] (n : ℕ) : (q147 R n).natDegree ≤ n := by
  have hh (n : ℕ) : (q147 R n).natDegree ≤ n ∧ (q147 R (n+1)).natDegree ≤ n+1 := by
    induction n with
    | zero => simp [q147,Polynomial.Chebyshev.C_zero,Polynomial.Chebyshev.C_one,natDegree_X_le]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : q147 R (n+1+1) = X*q147 R (n+1)-q147 R n := by
        simp only [q147,Nat.cast_succ]
        rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact Polynomial.Chebyshev.C_add_two R (n : ℤ)
      rw [hn]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · have hb := natDegree_mul_le (p := (X : R[X])) (q := q147 R (n+1))
        have hx := natDegree_X_le (R := R)
        omega
      · omega
  exact (hh n).1

lemma q191 {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (a : R) : (q154 (p := p) a).natDegree ≤ p-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [q154,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,coeff_C_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [coeff_eq_zero_of_natDegree_lt (by have := q190 R (j+1); omega), mul_zero]

lemma q192 (p : ℕ) [Fact p.Prime] : (q158 p).natDegree ≤ p-1 := by
  let w := q106 (ZMod p)
  change (2*(q154 (p := p) w-q154 (p := p) (w^2)) +
    (q154 (p := p) (-w)-q154 (p := p) (-(w^2)))).natDegree ≤ p-1
  have h (a b : q105 (ZMod p)) : (q154 (p := p) a-q154 (p := p) b).natDegree ≤ p-1 :=
    (natDegree_sub_le _ _).trans (max_le (q191 a) (q191 b))
  apply (natDegree_add_le _ _).trans
  apply max_le _ (h _ _)
  have he : (2 : (q105 (ZMod p))[X]).natDegree=0 := by simp
  exact (natDegree_mul_le.trans (by rw [he,zero_add]; exact h _ _))

lemma q193 (R : Type*) [CommRing R] (G : R[X]) (k : ℕ) (hk : k>0) :
    (X*derivative G).coeff k = G.coeff k*(k : R) := by
  rw [show k=(k-1)+1 by omega,coeff_X_mul,coeff_derivative]
  simp

lemma q194 {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R] :
    q74 p (-(X : R[X])) =
      ∑ k ∈ Finset.Ico 1 p, C (algebraMap (ZMod p) R ((k : ZMod p)⁻¹)*(-1)^k)*X^k := by
  rw [q110]
  apply Finset.sum_congr rfl
  intro k hk
  have h (r : ZMod p) : algebraMap (ZMod p) R[X] r = C (algebraMap (ZMod p) R r) := rfl
  rw [h,show -(X : R[X])=C (-1 : R)*X by simp,mul_pow,← map_pow,← mul_assoc,← map_mul]

lemma q195 {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (h3 : 3<p) (G : R[X]) (hG : G.natDegree<p) :
    (q74 p (-(X : R[X]))*(X*derivative G)).coeff p = G.eval (-1)-G.eval 0 := by
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  rw [q194,Finset.sum_mul,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  have hS : (∑ k ∈ Finset.Ico 1 p,
      algebraMap (ZMod p) R ((k : ZMod p)⁻¹)*((-1)^k*
        (if k≤p then (X*derivative G).coeff (p-k) else 0))) =
      ∑ k ∈ Finset.Ico 1 p, G.coeff (p-k)*(-1 : R)^(p-k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hm := Finset.mem_Ico.mp hk
    rw [if_pos hm.2.le,q193 R G (p-k) (by omega)]
    have h0 : (k : ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt hm.2]
      omega
    have hc : (↑(p-k) : ZMod p)=-(k : ZMod p) := by
      rw [Nat.cast_sub hm.2.le,ZMod.natCast_self,zero_sub]
    have hI : algebraMap (ZMod p) R ((k : ZMod p)⁻¹)*(↑(p-k) : R)=-1 := by
      rw [← map_natCast (algebraMap (ZMod p) R) (p-k),← map_mul,hc,mul_neg,inv_mul_cancel₀ h0,map_neg,map_one]
    have hpow : (-1 : R)^(p-k) = -((-1 : R)^k) := by
      have hl := Nat.odd_iff.mp ho
      rw [neg_one_pow_eq_pow_mod_two (p-k),neg_one_pow_eq_pow_mod_two k]
      have hk2 := Nat.mod_lt k (by decide : 0<(2 : ℕ))
      interval_cases h : k%2 <;> norm_num [show (p-k)%2=1-k%2 by omega,h]
    rw [hpow]
    linear_combination G.coeff (p-k)*(-1 : R)^k*hI
  rw [hS,Finset.sum_Ico_reflect (fun j => G.coeff j*(-1 : R)^j) 1 (m := p) (n := p) (by omega)]
  simp only [show p+1-p=1 by omega,show p+1-1=p by omega]
  rw [eval_eq_sum_range' (n := p) hG,Finset.sum_range_eq_add_Ico _ hp.pos,← coeff_zero_eq_eval_zero]
  simp only [pow_zero,mul_one,add_sub_cancel_left]

lemma q196 (p : ℕ) (h3 : 3<p) : (3 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt h3]
  decide

lemma q197 (p : ℕ) [Fact p.Prime] (h3 : 3<p)
    (U : (q105 (ZMod p))[X])
    (hU : (1+X)*(1+3*X)*U = X*(3*X-1)*((q148 (q105 (ZMod p)) (↑(p-1) : ℤ)).comp (3*X+2)-C (q116 p : q105 (ZMod p)))) :
    let R := q105 (ZMod p)
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    (-(q74 p (-(X : R[X]))*U).coeff p = -2*(q : R)*(q116 p : R)) := by
  dsimp only
  let R := q105 (ZMod p)
  let w := q106 (ZMod p)
  let d := w-w^2
  let phi : R[X] := 3*X+2
  let G := (q158 p).comp phi
  let V := (q148 R (↑(p-1) : ℤ)).comp phi-C (q116 p : R)
  have hD := congrArg (compRingHom phi) (q160 p h3)
  change ((X^2-1)*derivative (q158 p)).comp phi = (C d*(X-3)*(q148 R (↑(p-1) : ℤ)-C (q116 p : R))).comp phi at hD
  simp only [mul_comp,pow_comp,sub_comp,X_comp,one_comp,ofNat_comp,C_comp] at hD
  change (1+X)*(1+3*X)*U = X*(3*X-1)*V at hU
  have hGd : derivative G = 3*(derivative (q158 p)).comp phi := by
    dsimp only [G]
    rw [derivative_comp,show derivative phi=3 by simp [phi,derivative_mul]]
  have q183 : (1+X)*(1+3*X)*(X*derivative G)=(1+X)*(1+3*X)*(C d*U) := by
    change (phi^2-1)*(derivative (q158 p)).comp phi=C d*(phi-3)*V at hD
    rw [hGd]
    dsimp [phi] at hD
    linear_combination X*hD - C d*hU
  have h3u : IsUnit (3 : R) := by
    rw [← map_ofNat (algebraMap (ZMod p) R) (n := 3)]
    exact (isUnit_iff_ne_zero.mpr (q196 p h3)).map (algebraMap (ZMod p) R)
  have h3C : IsUnit (3 : R[X]) := by
    rw [← map_ofNat (C : R →+* R[X]) (n := 3)]
    exact h3u.map (C : R →+* R[X])
  let e : R := algebraMap (ZMod p) R ((3 : ZMod p)⁻¹)
  have he : (3 : R)*e=1 := by
    dsimp [e]
    rw [← map_ofNat (algebraMap (ZMod p) R) (n := 3),← map_mul,mul_inv_cancel₀ (q196 p h3),map_one]
  have heC : (3 : R[X])*C e=1 := by
    rw [← map_ofNat (C : R →+* R[X]) (n := 3),← map_mul,he,map_one]
  have hd : (1+X)*(1+3*X) = (3 : R[X])*((X+C 1)*(X+C e)) := by
    simp only [map_one]
    linear_combination -(1+X)*heC
  have hc : X*derivative G=C d*U := by
    apply sub_eq_zero.mp
    apply ((monic_X_add_C (1 : R)).mul (monic_X_add_C e)).mul_right_eq_zero_iff.mp
    apply h3C.mul_left_cancel
    rw [mul_zero,← mul_assoc,← hd,mul_sub,q183,sub_self]
  have hdU : IsUnit d := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [show d^2=(-3 : R) by
      dsimp [d]
      linear_combination (q107 (ZMod p))+(w-2)*(q77 w (q107 (ZMod p)))]
    exact h3u.neg
  have hdg : G.natDegree<p := by
    have hphi : phi.natDegree≤1 := (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by simp [natDegree_X_le])) (by simp))
    have hn : 0<p := (Fact.out (p := p.Prime)).pos
    exact (natDegree_comp_le.trans (Nat.mul_le_mul (q192 p) hphi)).trans_lt (by omega)
  have he' := q195 (p := p) h3 G hdg
  rw [hc,show q74 p (-(X : R[X]))*(C d*U)=C d*(q74 p (-(X : R[X]))*U) by ring,coeff_C_mul] at he'
  have he0 : phi.eval 0=(2 : R) := by simp [phi]
  have he1 : phi.eval (-1)=(-1 : R) := by simp [phi]; ring
  dsimp only [G] at he'
  rw [eval_comp,eval_comp,he0,he1] at he'
  have heP := q161 p h3
  dsimp only at heP
  change (q158 p).eval 2 - (q158 p).eval (-1) = -2*(↑(((2 : ℤ)^(p-1)-1)/(p : ℤ)) : R)*(q116 p : R)*d at heP
  apply hdU.mul_left_cancel
  linear_combination -he'+heP

end

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

lemma q198 {R : Type*} [CommRing R] (n : ℕ) :
    (q148 R (n : ℤ)).eval (-1) = (q116 (n+1) : R) := by
  have h := q164 (R := R) 0
  simp only [sub_zero, map_zero,zero_mul] at h
  let r := PowerSeries.map (Int.castRingHom R) q132
  have hr : q90 (PowerSeries.X : q162 R)*r=1 := by
    have H := congrArg (PowerSeries.map (Int.castRingHom R)) q134
    simpa [r,q90] using H
  have he : q163 (0 : R)=r := by
    linear_combination r*h-q163 (0 : R)*hr
  have hn := congrArg (PowerSeries.coeff n (R := R)) he
  simpa [r,PowerSeries.coeff_map] using hn

lemma q199 {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (q148 R (n : ℤ)).eval (-t) = (-1)^n*(q148 R (n : ℤ)).eval t := by
  have hEval (n : ℕ) (u : R) : (q148 R (↑(n+1+1) : ℤ)).eval u =
      u*(q148 R (↑(n+1) : ℤ)).eval u - (q148 R (n:ℤ)).eval u := by
    have H := congrArg (fun f : R[X] => f.eval u) (Polynomial.Chebyshev.S_add_two R (n:ℤ))
    simp [Nat.cast_add,show (n:ℤ)+1+1=(n:ℤ)+2 by ring] at H ⊢
  have h (n : ℕ) : (q148 R (n:ℤ)).eval (-t) = (-1)^n*(q148 R (n:ℤ)).eval t ∧
      (q148 R (↑(n+1):ℤ)).eval (-t) = (-1)^(n+1)*(q148 R (↑(n+1):ℤ)).eval t := by
    induction n with
    | zero => simp [Polynomial.Chebyshev.S_zero,Polynomial.Chebyshev.S_one]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [hEval n (-t),hEval n t,ih.1,ih.2,pow_succ ((-1 : R)) (n+1),pow_succ ((-1 : R)) n]
      ring
  exact (h n).1

lemma q200 {R : Type*} [CommRing R] (n : ℕ) :
    (q148 R (n : ℤ)).eval 1 = (-1)^n*(q116 (n+1) : R) := by
  simpa only [neg_neg,q198] using q199 (-1 : R) n

lemma q201 {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (F : R[X]) (n : ℕ)
    (hF : F.natDegree≤n) :
    PowerSeries.coeff n (q51 a*(F : q162 R)) = a^n * F.eval b := by
  rw [mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    eval_eq_sum_range' (n := n+1) (by omega),Finset.mul_sum]
  simp only [Polynomial.coeff_coe,coeff_linearGeom]
  apply Finset.sum_congr rfl
  intro j hj
  have hl := Finset.mem_range.mp hj
  have he : a^n*b^j = a^(n-j) := by
    conv_lhs => rw [show n=n-j+j by omega, pow_add]
    rw [mul_assoc,← mul_pow,hab,one_pow,mul_one]
  linear_combination -(F.coeff j)*he

def q202 {R : Type*} [CommRing R] : q162 R := 1-2*q51 (-1)+q51 (-3)

lemma q203 {R : Type*} [CommRing R] : PowerSeries.coeff 0 (q202 : q162 R) = 0 := by
  have hg (a : R) : PowerSeries.constantCoeff (q51 a) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_linearGeom,pow_zero]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [q202,map_add,map_sub,map_mul,map_one,map_ofNat,hg,mul_one]
  ring

lemma q204 {R : Type*} [CommRing R] (u : R) (hu : (-3)*u=1) (F : R[X]) (n : ℕ)
    (hF : F.natDegree<n) :
    PowerSeries.coeff n (q202*(F : q162 R)) =
      -2*(-1 : R)^n*F.eval (-1)+(-3 : R)^n*F.eval u := by
  simp only [q202,add_mul,sub_mul,one_mul,map_add,map_sub, mul_assoc,
    show (2 : q162 R)=PowerSeries.C (2 : R) by exact (map_ofNat _ _).symm, PowerSeries.coeff_C_mul,
    q201 _ _ (by ring : (-1 : R)*(-1)=1) _ _ hF.le,
    q201 _ _ hu _ _ hF.le, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt hF]
  ring


lemma q205 {R : Type*} [CommRing R] (p : ℕ) :
    PowerSeries.coeff 0 (q74 p (-(PowerSeries.X : q162 R)))=0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold q74
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  simp [map_mul,map_pow,(show k ≠ 0 by have := (Finset.mem_Ico.mp hk).1; omega)]

lemma q206 (p : ℕ) [Fact p.Prime] (h3 : 3<p)
    (G : q162 (ZMod (p^2))) :
    let X : q162 (ZMod (p^2)) := PowerSeries.X
    PowerSeries.coeff p ((1+X)^(2*p)*G) = PowerSeries.coeff p G + 2*PowerSeries.coeff 0 G -
      2*(p : ZMod (p^2))*PowerSeries.coeff p (q74 p (-X)*G) := by
  dsimp only
  let x : q162 (ZMod (p^2)) := PowerSeries.X
  let L := q74 p (-x)
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have h := q75 p hp ho (-x)
  simp only [ho.neg_pow,sub_neg_eq_add] at h
  have h1 : (1+x)^p=1+x^p-(p : q162 (ZMod (p^2)))*L := by linear_combination h
  have hpp : ((p : q162 (ZMod (p^2))))^2=0 := by
    have hpp' : (p : ZMod (p^2))^2=0 := by
      rw [← Nat.cast_pow,ZMod.natCast_self]
    rw [← map_natCast (PowerSeries.C : ZMod (p^2) →+* q162 (ZMod (p^2))) p,← map_pow,hpp',map_zero]
  have he : (1+x)^(2*p)*G = G + 2*(G*x^p) + G*x^(2*p) -
      (2*(p : q162 (ZMod (p^2))))*(L*G) - (2*(p : q162 (ZMod (p^2))))*((L*G)*x^p) := by
    rw [mul_comm 2 p,pow_mul,h1,pow_mul]
    linear_combination L^2*G*hpp
  change PowerSeries.coeff p ((1+x)^(2*p)*G) = PowerSeries.coeff p G + 2*PowerSeries.coeff 0 G -
      2*(p : ZMod (p^2))*PowerSeries.coeff p (L*G)
  rw [he]
  simp only [map_add,map_sub,show (2 : q162 (ZMod (p^2))) = PowerSeries.C (2 : ZMod (p^2)) by
    exact (map_ofNat _ _).symm,← map_natCast (PowerSeries.C : ZMod (p^2) →+* q162 (ZMod (p^2))) p,
    ← map_mul,PowerSeries.coeff_C_mul]
  change PowerSeries.coeff p G + 2*PowerSeries.coeff p (G*(PowerSeries.X : q162 (ZMod (p^2)))^p) +
    PowerSeries.coeff p (G*PowerSeries.X^(2*p)) - 2*↑p*PowerSeries.coeff p (L*G) -
    2*↑p*PowerSeries.coeff p ((L*G)*PowerSeries.X^p) = _
  rw [q165 _ _ _ (le_refl p),q165 _ _ _ (le_refl p),
    q166 _ _ _ (by omega),Nat.sub_self]
  have hz : PowerSeries.coeff 0 (L*G)=0 := by
    have hL : PowerSeries.coeff 0 L = 0 := q205 p
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hL
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,hL,zero_mul]
  rw [hz]
  ring

lemma q207 (p : ℕ) [Fact p.Prime] (h3 : 3<p)
    (G : q162 (ZMod (p^2))) (hG : PowerSeries.coeff 0 G=0) :
    let X : q162 (ZMod (p^2)) := PowerSeries.X
    PowerSeries.coeff p ((1+X)^(2*p)*G) = PowerSeries.coeff p G -
      2*(p : ZMod (p^2))*PowerSeries.coeff p (q74 p (-X)*G) := by
  simpa only [hG,mul_zero,add_zero] using q206 p h3 G

end
end A181147Lift

namespace A181147Lift

open Polynomial

noncomputable section

lemma q208 {R : Type*} [CommRing R] :
    let x := (PowerSeries.X : q162 R)
    (1+x)*(1+3*x)*q202=x*(3*x-1) := by
  dsimp only
  let x := (PowerSeries.X : q162 R)
  have h1 := q52 (-1 : R)
  have h3 := q52 (-3 : R)
  simp only [map_neg,map_one,map_ofNat] at h1 h3
  change (1+x)*(1+3*x)*(1-2*q51 (-1)+q51 (-3))=x*(3*x-1)
  linear_combination -2*(1+3*x)*h1+(1+x)*h3

lemma q209 {R : Type*} [CommRing R] (V U : R[X])
    (hU : (1+X)*(1+3*X)*U = X*(3*X-1)*V) :
    q202*(V : q162 R)=(U : q162 R) := by
  let x := (PowerSeries.X : q162 R)
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R)) hU
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] at h
  have h' : (1+x)*(1+3*x)*(q202*(V : q162 R)-(U : q162 R))=0 := by
    linear_combination (V : q162 R)*(q208 (R := R))-h
  have h1 := q52 (-1 : R)
  have h3 := q52 (-3 : R)
  simp only [map_neg,map_one,map_ofNat] at h1 h3
  have hInv : (1+x)*(1+3*x)*(q51 (-1)*q51 (-3))=1 := by
    rw [mul_mul_mul_comm]
    change (1-(-1 : q162 R)*x)*q51 (-1)=1 at h1
    change (1-(-3 : q162 R)*x)*q51 (-3)=1 at h3
    simp only [neg_mul,one_mul,sub_neg_eq_add] at h1 h3
    rw [h1,h3,one_mul]
  apply sub_eq_zero.mp
  linear_combination (q51 (-1)*q51 (-3))*h' -
    (q202*(V : q162 R)-(U : q162 R))*hInv

def q210 {R : Type*} [CommRing R] (n : ℕ) : R[X] := (q148 R (n : ℤ)).comp (-(3*X+2))

lemma q211 {R : Type*} [CommRing R] (n : ℕ) : (q210 (R := R) n).natDegree ≤ n := by
  have hs (n : ℕ) : (q148 R (n:ℤ)).natDegree ≤ n ∧ (q148 R (↑(n+1):ℤ)).natDegree ≤ n+1 := by
    induction n with
    | zero => simp [Polynomial.Chebyshev.S_zero,Polynomial.Chebyshev.S_one,natDegree_X_le]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : q148 R (↑(n+1+1):ℤ) = X*q148 R (↑(n+1):ℤ)-q148 R (n:ℤ) := by
        simp only [Nat.cast_succ,show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact Polynomial.Chebyshev.S_add_two R (n : ℤ)
      rw [hn]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · have hb := natDegree_mul_le (p := (X : R[X])) (q := q148 R (↑(n+1):ℤ))
        have hx := natDegree_X_le (R := R)
        omega
      · omega
  unfold q210
  have hphi : (-(3*(X : R[X])+2)).natDegree ≤ 1 := by
    rw [natDegree_neg]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp [natDegree_X_le])) (by simp))
  exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul (hs n).1 hphi)

lemma q212 {R : Type*} [CommRing R] (n : ℕ) :
    (q210 (R := R) n).eval (-1) = (-1 : R)^n*(q116 (n+1) : R) := by
  unfold q210
  rw [eval_comp,show (-(3*(X : R[X])+2)).eval (-1)=(1 : R) by simp; ring,q200]

lemma q213 {R : Type*} [CommRing R] (n : ℕ) (u : R) (hu : (-3)*u=1) :
    (q210 (R := R) n).eval u = (q116 (n+1) : R) := by
  unfold q210
  rw [eval_comp,show (-(3*(X : R[X])+2)).eval u=(-1 : R) by simp; linear_combination hu,q198]

lemma q214 {R : Type*} [CommRing R] (n : ℕ) (hn : Even n) :
    q210 (R := R) n=(q148 R (n:ℤ)).comp (3*X+2) := by
  have H := q199 ((3*X+2) : R[X]) n
  have h (t : R[X]) : (q148 R[X] (n:ℤ)).eval t=(q148 R (n:ℤ)).comp t := by
    change (Polynomial.Chebyshev.S R[X] (n:ℤ)).eval t = _
    rw [← Polynomial.Chebyshev.map_S (C : R →+* R[X]),← eval₂_eq_eval_map]
    rfl
  rw [h,h,hn.neg_one_pow,one_mul] at H
  exact H

lemma q215 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    ∃ U : (ZMod p)[X], (1+X)*(1+3*X)*U = X*(3*X-1)*(q210 (p-1)-C (q116 p : ZMod p)) := by
  let R := ZMod p
  let u : R := (-3)⁻¹
  let V : R[X] := q210 (p-1)-C (q116 p : R)
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hv : Even (p-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
  have h3' : (3 : R)≠0 := q196 p h3
  have hu : (-3 : R)*u=1 := mul_inv_cancel₀ (neg_ne_zero.mpr h3')
  have hLeft : V.eval (-1)=0 := by
    simp only [V,eval_sub,eval_C,q212,hv.neg_one_pow,one_mul,show p-1+1=p by omega,sub_self]
  have hRight : V.eval u=0 := by
    simp only [V,eval_sub,eval_C,q213 _ u hu,show p-1+1=p by omega,sub_self]
  obtain ⟨L,hL⟩ := (dvd_iff_isRoot.mpr hLeft : X-C (-1 : R) ∣ V)
  have hu' : u-(-1 : R)≠0 := by
    intro h
    have he : u=(-1 : R) := sub_eq_zero.mp h
    rw [he] at hu
    have h2 : (2 : R) ≠ 0 := by
      change ((2:ℕ) : ZMod p) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (by omega : 2<p)]
      decide
    apply h2
    linear_combination hu
  have hl : L.eval u=0 := by
    rw [hL,eval_mul,eval_sub,eval_X,eval_C] at hRight
    exact (mul_eq_zero.mp hRight).resolve_left hu'
  obtain ⟨M,hM⟩ := (dvd_iff_isRoot.mpr hl : X-C u ∣ L)
  let e : R := (3 : R)⁻¹
  have he : (3 : R)*e=1 := mul_inv_cancel₀ h3'
  have heC : (3 : R[X])*C e=1 := by
    rw [← map_ofNat (C : R →+* R[X]) (n := 3),← map_mul,he,map_one]
  have hC : (3 : R[X])*C u = -1 := by
    rw [← map_ofNat (C : R →+* R[X]) (n := 3),← map_mul,
      show (3 : R)*u=-1 by linear_combination -hu,map_neg,map_one]
  refine ⟨C e*X*(3*X-1)*M,?_⟩
  change (1+X)*(1+3*X)*(C e*X*(3*X-1)*M)=X*(3*X-1)*V
  rw [hL,hM,map_neg,map_one]
  linear_combination (1+X)*X*(3*X-1)*M*(X*heC+C e*hC-C u*heC)

set_option maxHeartbeats 600000 in
lemma q216 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := ZMod p
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    PowerSeries.coeff p (q74 p (-(PowerSeries.X : q162 R)) *
      (q202 * ((q210 (p-1) - C (q116 p : R) : R[X]) : q162 R))) =
      2*(q : R)*(q116 p : R) := by
  dsimp only
  let R := ZMod p
  let E := q105 R
  let f := algebraMap R E
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hv : Even (p-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
  obtain ⟨U,hU⟩ := q215 p h3
  rw [q209 _ _ hU]
  have hU' := hU
  rw [q214 _ hv] at hU'
  have hM : (1+X)*(1+3*X)*(U.map f) = X*(3*X-1)*((q148 E (↑(p-1):ℤ)).comp (3*X+2)-C (q116 p : E)) := by
    have H := congrArg (fun G : R[X] => G.map f) hU'
    have hs : (q148 (ZMod p) (↑(p-1):ℤ)).map f = q148 E (↑(p-1):ℤ) := Polynomial.Chebyshev.map_S f _
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_ofNat,map_X,
      Polynomial.map_comp,hs,map_C,map_intCast,C_eq_intCast,Polynomial.map_intCast] using H
  have hLog := q197 p h3 (U.map f) hM
  dsimp only at hLog
  apply (QuadraticAlgebra.algebraMap_injective (R := R) (a := (-1 : R)) (b := (-1 : R)))
  have hMap : (q74 p (-(X : R[X]))).map f = q74 p (-(X : E[X])) := by
    have H : (q74 p (-(X : R[X]))).map f = q74 p ((-(X : R[X])).map f) :=
      q92 (Polynomial.mapRingHom f) p (-(X : R[X]))
    simpa only [Polynomial.map_neg,map_X] using H
  have hC : (↑(q74 p (-(X : R[X])) * U) : q162 R) = q74 p (-(PowerSeries.X : q162 R))*(U : q162 R) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_mul,q92,map_neg,
      Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]
  rw [← hC,Polynomial.coeff_coe,← coeff_map,Polynomial.map_mul,hMap]
  simp only [map_mul,map_ofNat]
  linear_combination -hLog

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

def q217 (p : ℕ) : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) _

lemma q218 (p : ℕ) [Fact p.Prime] (a b : ZMod (p^2))
    (h : q217 p a = q217 p b) : (p : ZMod (p^2))*a = (p : ZMod (p^2))*b := by
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have : NeZero (p^2) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  have hh : (a.val : ZMod p) = (b.val : ZMod p) := by
    simpa only [map_natCast] using (show q217 p (a.val : ZMod (p^2)) =
      q217 p (b.val : ZMod (p^2)) by rwa [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val])
  have H := q141 p (a.val : ℤ) (b.val : ℤ) (by exact_mod_cast hh)
  simpa only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using H

def q219 {R : Type*} [CommRing R] (p : ℕ) (D : ℤ[X]) (T : ℤ) : R[X] :=
  q210 (p-1) - C (T : R) + C (p : R)*∑ k ∈ Finset.Ico 1 p, C (D.coeff (p+k) : R)*q210 (k-1)

lemma q220 {R : Type*} [CommRing R] (p : ℕ) (hp : 0<p) (D : ℤ[X]) (T : ℤ)
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) :
    q219 (R := R) p D T = q171 p (-1-3*(X : R[X]))-C (T : R) := by
  have he (n : ℕ) : (q148 R[X] (n:ℤ)).eval (-(3*X+2))=q210 (R := R) n := by
    change (Polynomial.Chebyshev.S R[X] (n:ℤ)).eval (-(3*X+2)) = _
    rw [← Polynomial.Chebyshev.map_S (C : R →+* R[X]),← eval₂_eq_eval_map]
    rfl
  rw [q172 p hp _ D hD,show (-1-3*(X : R[X]))-1 = -(3*X+2) by ring]
  simp only [q219,he,← map_natCast (C : R →+* R[X]),← map_intCast (C : R →+* R[X])]
  ring

lemma q221 {R : Type*} [CommRing R] (p : ℕ) (D : ℤ[X]) (T : ℤ) (hp : 0<p) :
    (q219 (R := R) p D T).natDegree < p := by
  have h1 : (q210 (R := R) (p-1)-C (T:R)).natDegree ≤ p-1 :=
    (natDegree_sub_le _ _).trans (max_le (q211 _) (by simp))
  have h2 : (∑ k ∈ Finset.Ico 1 p, C (D.coeff (p+k) : R)*q210 (k-1)).natDegree ≤ p-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [← lcoeff_apply,map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [lcoeff_apply,coeff_C_mul]
    have hb := q211 (R := R) (k-1)
    have he := (Finset.mem_Ico.mp hk).2
    rw [coeff_eq_zero_of_natDegree_lt (show (q210 (R := R) (k-1)).natDegree < j by omega),mul_zero]
  have h3 : (C (p : R)*∑ k ∈ Finset.Ico 1 p, C (D.coeff (p+k) : R)*q210 (k-1)).natDegree ≤ p-1 :=
    natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using h2)
  exact ((natDegree_add_le _ _).trans (max_le h1 h3)).trans_lt (by omega)

lemma q222 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (q210 (R := R) n).map f = q210 (R := S) n := by
  unfold q210
  have hs : (q148 R (n:ℤ)).map f = q148 S (n:ℤ) := Polynomial.Chebyshev.map_S f _
  simp only [Polynomial.map_comp,hs,Polynomial.map_neg,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,map_X]

lemma q223 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) :
    PowerSeries.map f (q51 s)=q51 (f s) := by
  ext n
  simp [PowerSeries.coeff_map]

lemma q224 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (q202 : q162 R) = (q202 : q162 S) := by
  simp only [q202,map_add,map_sub,map_mul,map_one,map_ofNat,q223,map_neg]

lemma q225 (p : ℕ) [Fact p.Prime] (D : ℤ[X]) (T : ℤ)
    (hT : (T : ZMod p)=(q116 p : ZMod p)) :
    (q219 (R := ZMod (p^2)) p D T).map (q217 p)=q210 (p-1)-C (q116 p : ZMod p) := by
  let r := q217 p
  have hp : r (p : ZMod (p^2)) = 0 := by rw [map_natCast,ZMod.natCast_self]
  change (q219 (R := ZMod (p^2)) p D T).map r = _
  simp only [q219,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,map_C,q222,hp,
    C_0,zero_mul,add_zero,C_eq_intCast,Polynomial.map_intCast]
  rw [← C_eq_intCast, ← C_eq_intCast, hT]

lemma q226 (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X]) (T : ℤ)
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D)
    (hT : (T : ZMod (p^2)) = (q116 p : ZMod (p^2))*3^(p-1)) :
    let R := ZMod (p^2)
    let x := (PowerSeries.X : q162 R)
    PowerSeries.coeff p ((1+x)^(2*p)*(q202*((q219 p D T : R[X]) : q162 R))) =
      -2*(q116 p : R)*(3^(p-1)-1) := by
  dsimp only
  let R := ZMod (p^2)
  let r := q217 p
  let F : R[X] := q219 p D T
  let G : q162 R := q202*(F : q162 R)
  let q (v : ℤ) : ℤ := (v^(p-1)-1)/(p : ℤ)
  let a := q144 p D 1
  let b := q144 p D (-1)
  let c : R := (q116 p : R)
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hv : Even (p-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
  have h3' := q196 p h3
  have hBase : (3 : ZMod p)^(p-1)=1 := ZMod.pow_card_sub_one_eq_one h3'
  have hT' : (T : ZMod p) = (q116 p : ZMod p) := by
    have H := congrArg r hT
    simpa only [map_mul,map_pow,map_intCast,map_ofNat,hBase,mul_one] using H
  have hG : PowerSeries.coeff 0 G=0 := by
    have hb := q203 (R := R)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hb
    simp only [G,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,hb,zero_mul]
  have hg := q207 p h3 G hG
  dsimp only at hg
  change PowerSeries.coeff p ((1+(PowerSeries.X : q162 R))^(2*p)*G)=_
  rw [hg]
  have h3u : IsUnit (3 : R) := by
    apply (ZMod.isUnit_iff_coprime 3 (p^2)).mpr
    apply Nat.Coprime.pow_right
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h3u.neg
  have hFd : F.natDegree<p := q221 p D T hp.pos
  have hFc := q204 u hu F p hFd
  have hFa : F.eval u = c-(T : R)+(p : R)*(a : R) := by
    simp only [F,q219,eval_add,eval_sub,eval_C,eval_mul,eval_finsetSum,q213 _ u hu,show p-1+1=p by omega]
    change _ = _ + _ * (↑(q144 p D 1) : R)
    simp only [q144,one_pow,one_mul]
    congr 2
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show k-1+1=k by have := (Finset.mem_Ico.mp hk).1; omega]
  have hFb : F.eval (-1) = c-(T : R)-(p : R)*(b : R) := by
    simp only [F,q219,eval_add,eval_sub,eval_C,eval_mul,eval_finsetSum,q212,hv.neg_one_pow,one_mul,
      show p-1+1=p by omega]
    have hS : (∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : R)*((-1 : R)^(k-1)*(q116 (k-1+1) : R))) = -(b : R) := by
      dsimp only [b,q144]
      rw [Int.cast_sum]
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_Ico.mp hk
      have hk' : (-1 : R)^k = (-1)^(k-1)*(-1) := by
        conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
      rw [show k-1+1=k by omega,hk']
      ring
    rw [hS]
    change c - (T : R) + (p : R)*(-(b : R)) = c - (T : R) - (p : R)*(b : R)
    ring
  have htExact : c-(T : R) = -(p : R)*c*(q 3 : R) := by
    have H := congrArg (Int.castRingHom R) (q88 p h3).2.1
    simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at H
    change (p : R)*(q 3 : R) = 3^(p-1)-1 at H
    change (q116 p : R) - (T : R) = _
    rw [hT]
    change c - c*3^(p-1) = -(p : R)*c*(q 3:R)
    linear_combination c*H
  have q183 := (q146 p h3 D hD).1
  have hB := (q146 p h3 D hD).2
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_ofNat] at q183 hB
  change (p:R)*(a:R) = (p:R)*(c*(q 3:R)) at q183
  change (p:R)*(b:R) = (p:R)*(-2*c*(q 2:R)) at hB
  have hFa0 : F.eval u=0 := by rw [hFa,htExact,q183]; ring
  rw [hFa0,mul_zero,add_zero,ho.neg_one_pow,hFb,htExact,hB] at hFc
  have hMap : PowerSeries.map r G = q202 * ((q210 (p-1)-C (q116 p : ZMod p) : (ZMod p)[X]) : q162 (ZMod p)) := by
    rw [show G=q202*(F : q162 R) by rfl,map_mul,q224]
    congr 1
    ext n
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,← coeff_map]
    exact congrArg (fun K : (ZMod p)[X] => K.coeff n) (q225 p D T hT')
  let L : q162 R := q74 p (-PowerSeries.X)
  have hLog : r (PowerSeries.coeff p (L*G)) = r (2*(q 2:R)*c) := by
    rw [← PowerSeries.coeff_map,map_mul,hMap]
    have he : PowerSeries.map r L = q74 p (-(PowerSeries.X : q162 (ZMod p))) := by
      simpa only [map_neg,PowerSeries.map_X] using q92 (PowerSeries.map r) p (-(PowerSeries.X : q162 R))
    rw [he]
    simpa only [c,q,map_mul,map_intCast,map_ofNat] using q216 p h3
  have hLift := q218 p _ _ hLog
  have H := congrArg (Int.castRingHom R) (q88 p h3).2.1
  simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at H
  change (p : R)*(q 3 : R) = 3^(p-1)-1 at H
  change PowerSeries.coeff p G - 2*(p : R)*PowerSeries.coeff p (L*G) = -2*c*(3^(p-1)-1)
  change PowerSeries.coeff p G = _ at hFc
  linear_combination hFc - 2*hLift - 2*c*H

lemma q227 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := ZMod (p^2)
    let F : R[X] := q171 p (-1-3*X)-C ((q90 (X : ℤ[X])^(p-1)).coeff (p-1) : R)
    let x := (PowerSeries.X : q162 R)
    PowerSeries.coeff p ((1+x)^(2*p)*(q202*(F : q162 R))) = -2*(q116 p : R)*(3^(p-1)-1) := by
  dsimp only
  have hp := Fact.out (p := p.Prime)
  obtain ⟨D,hD⟩ := q94 p
  rw [← q220 p hp.pos D _ hD]
  apply q226 p h3 D _ hD
  rw [q119 p hp h3]
  exact q142 p h3

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

def q228 {R : Type*} [CommRing R] : q162 R := (1-PowerSeries.X)^2 * PowerSeries.map (Int.castRingHom R) q132

def q229 {R : Type*} [CommRing R] : q162 R := 2*q51 (-1) - (2+PowerSeries.X)*PowerSeries.map (Int.castRingHom R) q132

lemma q230 {R : Type*} [CommRing R] :
    q90 (PowerSeries.X : q162 R)*PowerSeries.map (Int.castRingHom R) q132=1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) q134
  simpa [q90] using h

lemma q231 {R : Type*} [CommRing R] :
    (q228 : q162 R) = 1 - 3*PowerSeries.X*PowerSeries.map (Int.castRingHom R) q132 := by
  unfold q228
  have h := q230 (R := R)
  unfold q90 at h
  linear_combination h

lemma q232 {R : Type*} [CommRing R] : PowerSeries.coeff 0 (q228 : q162 R)=1 := by
  rw [q231,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

lemma q233 {R : Type*} [CommRing R] (n : ℕ) (hn : 0<n) :
    PowerSeries.coeff n (q228 : q162 R) = -3*(q116 n : R) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  rw [q231,mul_assoc,map_sub,show (3 : q162 R)=PowerSeries.C (3 : R) by exact (map_ofNat _ _).symm,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_map,coeff_triInv,
    PowerSeries.coeff_one,if_neg (by omega)]
  rw [Int.coe_castRingHom]
  ring

lemma q234 {R : Type*} [CommRing R] :
    let x := (PowerSeries.X : q162 R)
    (x^2-1)*q229=x*q228 := by
  dsimp only
  let x := (PowerSeries.X : q162 R)
  let U := PowerSeries.map (Int.castRingHom R) q132
  let G := q51 (-1 : R)
  have h := q230 (R := R)
  change (1+x+x^2)*U=1 at h
  have hG := q52 (-1 : R)
  have hg : (1+x)*G=1 := by
    simpa only [G,map_neg,map_one,neg_mul,one_mul,sub_neg_eq_add] using hG
  change (x^2-1)*(2*G-(2+x)*U)=x*((1-x)^2*U)
  linear_combination 2*(x-1)*hg-2*(x-1)*h

lemma q235 {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0) :
    (q229 : q162 R)=2*q51 (-1)-q51 w-q51 (w^2) := by
  let x := (PowerSeries.X : q162 R)
  let U := PowerSeries.map (Int.castRingHom R) q132
  have hU := q230 (R := R)
  change (1+x+x^2)*U=1 at hU
  have hp := q77 w hw
  have hb : w*w^2=1 := by linear_combination hp
  have hs : w+w^2=(-1 : R) := by linear_combination hw
  have ha := q52 w
  have hb' := q52 (w^2)
  have hs' : PowerSeries.C w + PowerSeries.C (w^2)=(-1 : q162 R) := by rw [← map_add,hs,map_neg,map_one]
  have hP : (PowerSeries.C w)*(PowerSeries.C (w^2))=1 := by rw [← map_mul,hb,map_one]
  have hF : (1+x+x^2)=(1-PowerSeries.C w*x)*(1-PowerSeries.C (w^2)*x) := by
    linear_combination x*hs' - x^2*hP
  have hZ : (1+x+x^2)*(q51 w+q51 (w^2))=2+x := by
    rw [hF]
    linear_combination (1-PowerSeries.C (w^2)*x)*ha+(1-PowerSeries.C w*x)*hb' - x*hs'
  change 2*q51 (-1)-(2+x)*U = _
  linear_combination U*hZ-(q51 w+q51 (w^2))*hU

lemma q236 {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0) (n : ℕ) :
    PowerSeries.coeff n (q229 : q162 R)=2*(-1 : R)^n-w^n-(w^2)^n := by
  rw [q235 w hw]
  simp only [map_sub,show (2 : q162 R)=PowerSeries.C (2 : R) by exact (map_ofNat _ _).symm,
    PowerSeries.coeff_C_mul,coeff_linearGeom]

lemma q237 {R : Type*} [CommRing R] : PowerSeries.coeff 0 (q229 : q162 R)=0 := by
  have hg : PowerSeries.constantCoeff (q51 (-1 : R))=1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_linearGeom,pow_zero]
  have hU : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom R) q132)=1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,coeff_triInv]
    norm_num [q116]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [q229,map_add,map_mul,map_sub,map_ofNat,PowerSeries.constantCoeff_X,add_zero,hg,hU,mul_one,sub_self]

lemma q238 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (PowerSeries.map (Int.castRingHom R) q132) = PowerSeries.map (Int.castRingHom S) q132 := by
  ext n
  simp [PowerSeries.coeff_map]

lemma q239 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (q229 : q162 R)=(q229 : q162 S) := by
  simp only [q229,map_add,map_mul,map_sub,map_ofNat,q223,map_neg,map_one,PowerSeries.map_X,q238]

lemma q240 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (q228 : q162 R)=(q228 : q162 S) := by
  simp only [q228,map_mul,map_pow,map_sub,map_one,PowerSeries.map_X,q238]

lemma q241 {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    PowerSeries.coeff n ((1+(PowerSeries.X : q162 R))^n * q51 a)=(1+a)^n := by
  have hD : ((1+(X : R[X]))^n).natDegree ≤ n := by
    have h := (natDegree_add_le (1 : R[X]) X).trans (max_le (by simp) (natDegree_X_le (R := R)))
    exact natDegree_pow_le.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n h)
  have h := q201 a b hab ((1+(X : R[X]))^n) n hD
  simp only [eval_pow,eval_add,eval_one,eval_X] at h
  have hx : (((1+(X : R[X]))^n : R[X]) : q162 R)=(1+PowerSeries.X)^n := by simp
  rw [hx,mul_comm (q51 a) _] at h
  rw [h,← mul_pow,show a*(1+b)=1+a by linear_combination hab]

lemma q242 {R : Type*} [CommRing R] (p : ℕ) (hp : 0<p) (hm : p%3=1 ∨ p%3=2) :
    PowerSeries.coeff (2*p) ((1+(PowerSeries.X : q162 R))^(2*p)*q229)=1 := by
  let E := q105 R
  let f := algebraMap R E
  let w := q106 R
  have hw : w^2+w+1=0 := q107 R
  have h3 := q77 w hw
  have h12 : w*w^2=1 := by linear_combination h3
  have h21 : w^2*w=1 := by rwa [mul_comm]
  apply (QuadraticAlgebra.algebraMap_injective (R := R) (a := (-1 : R)) (b := (-1 : R)))
  change f _ = f _
  rw [← PowerSeries.coeff_map,map_mul,map_pow,map_add,map_one,PowerSeries.map_X,q239,map_one,q235 w hw]
  have h : (1+(PowerSeries.X : q162 E))^(2*p)*(2*q51 (-1)-q51 w-q51 (w^2)) =
      PowerSeries.C 2*((1+PowerSeries.X)^(2*p)*q51 (-1))-
      (1+PowerSeries.X)^(2*p)*q51 w-(1+PowerSeries.X)^(2*p)*q51 (w^2) := by
    rw [map_ofNat]
    ring
  rw [h]
  simp only [map_sub,PowerSeries.coeff_C_mul,q241 _ _ h12,q241 _ _ h21,
    q241 _ _ (by ring : (-1:E)*(-1)=1)]
  rw [show (1+(-1:E))=0 by ring,zero_pow (by omega : 2*p≠0),mul_zero,zero_sub]
  have ha : (1+w)=-(w^2) := by linear_combination hw
  have hb : (1+w^2)=-w := by linear_combination hw
  have hEven : Even (2*p) := ⟨p,by omega⟩
  rw [ha,hb,hEven.neg_pow,hEven.neg_pow,← pow_mul,pow_eq_pow_mod (2*(2*p)) h3,pow_eq_pow_mod (2*p) h3]
  rcases hm with hm | hm <;> norm_num [Nat.mul_mod,hm] <;> linear_combination -hw

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

lemma q243 (p : ℕ) [Fact p.Prime] (G : q162 (ZMod p)) :
    let x := (PowerSeries.X : q162 (ZMod p))
    PowerSeries.coeff p (q74 p (-x)*G) =
      ∑ k ∈ Finset.Ico 1 p, (k : ZMod p)⁻¹*(-1)^k * PowerSeries.coeff (p-k) G := by
  dsimp only
  let R := ZMod p
  have he : q74 p (-(PowerSeries.X : q162 R)) =
      ∑ k ∈ Finset.Ico 1 p, PowerSeries.C ((k : R)⁻¹*(-1)^k)*PowerSeries.X^k := by
    rw [q110]
    apply Finset.sum_congr rfl
    intro k hk
    have h (r : R) : algebraMap R (q162 R) r = PowerSeries.C r := rfl
    rw [h,show -(PowerSeries.X : q162 R)=PowerSeries.C (-1 : R)*PowerSeries.X by rw [map_neg,map_one]; ring,
      mul_pow,← map_pow,← mul_assoc,← map_mul]
  rw [he,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc,PowerSeries.coeff_C_mul,mul_comm (PowerSeries.X^k) G,q165 _ _ _ (Finset.mem_Ico.mp hk).2.le]

lemma q244 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    (∑ k ∈ Finset.Ico 1 p, (q117 k : ZMod p)*(k : ZMod p)⁻¹*(-1)^k)=0 ∧
    (∑ k ∈ Finset.Ico 1 p, (q117 (2*k) : ZMod p)*(k : ZMod p)⁻¹*(-1)^k)=0 := by
  let R := ZMod p
  let w := q106 R
  have hw := (q115 p h3).2.2.2.2.1
  have hw2 := (q115 p h3).2.2.2.2.2
  have h1 := q125 p (-1) w
  have h2 := q125 p (-1) (w^2)
  have hneg : algebraMap R (q105 R) (-1) = -1 := map_neg _ _ |>.trans (congrArg Neg.neg (map_one _))
  change (q74 p (w*algebraMap R (q105 R) (-1))).re = _ at h1
  change (q74 p (w^2*algebraMap R (q105 R) (-1))).re = _ at h2
  change q74 p (-w)=0 at hw
  change q74 p (-(w^2))=0 at hw2
  rw [hneg,mul_neg_one,hw,QuadraticAlgebra.re_zero] at h1
  rw [hneg,mul_neg_one,hw2,QuadraticAlgebra.re_zero] at h2
  constructor
  · simpa only [w,q123,mul_assoc] using h1.symm
  · simpa only [w,← pow_mul,q123,mul_assoc] using h2.symm

lemma q245 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    PowerSeries.coeff p (q74 p (-(PowerSeries.X : q162 (ZMod p)))*q228)=0 := by
  rw [q243]
  have hp := Fact.out (p := p.Prime)
  obtain ⟨h1,h2⟩ := q244 p h3
  have he :
      (∑ k ∈ Finset.Ico 1 p, (k : ZMod p)⁻¹*(-1)^k * PowerSeries.coeff (p-k) q228) =
      -3 * ∑ k ∈ Finset.Ico 1 p, (q116 (p-k) : ZMod p)*(k : ZMod p)⁻¹*(-1)^k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [q233 (p-k) (by have := (Finset.mem_Ico.mp hk).2; omega)]
    ring
  rw [he]
  have h (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
      q116 (p-k) = if p%3=1 then q117 k else -q117 (2*k) := by
    have hb := (Finset.mem_Ico.mp hk).2
    have hm : (p-k)%3 = (p%3+3-k%3)%3 := by omega
    have hK := Nat.mod_lt k (by decide : 0 < (3 : ℕ))
    rcases q112 p hp h3 with H | H <;>
      interval_cases hR : k%3 <;> norm_num [q116,q117,Nat.mul_mod,hm,H,hR]
  rcases q112 p hp h3 with H | H
  · have hs : (∑ k ∈ Finset.Ico 1 p, (q116 (p-k) : ZMod p)*(k : ZMod p)⁻¹*(-1)^k) = 0 := by
      rw [← h1]
      apply Finset.sum_congr rfl
      intro k hk
      rw [h k hk,if_pos H]
    rw [hs,mul_zero]
  · have hs : (∑ k ∈ Finset.Ico 1 p, (q116 (p-k) : ZMod p)*(k : ZMod p)⁻¹*(-1)^k) = 0 := by
      conv_rhs => rw [← neg_zero,← h2,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [h k hk,if_neg (by omega),Int.cast_neg,neg_mul,neg_mul]
    rw [hs,mul_zero]

lemma q246 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := ZMod (p^2)
    PowerSeries.coeff p ((1+(PowerSeries.X : q162 R))^(2*p)*q228) = 2-3*(q116 p : R) := by
  dsimp only
  let R := ZMod (p^2)
  let r := q217 p
  let L : q162 R := q74 p (-(PowerSeries.X : q162 R))
  have hc : r (PowerSeries.coeff p (L*q228))=r 0 := by
    rw [← PowerSeries.coeff_map,map_mul,q240,map_zero]
    have he : PowerSeries.map r L = q74 p (-(PowerSeries.X : q162 (ZMod p))) := by
      simpa only [map_neg,PowerSeries.map_X] using q92 (PowerSeries.map r) p (-(PowerSeries.X : q162 R))
    rw [he]
    exact q245 p h3
  have hzero := q218 p _ _ hc
  rw [mul_zero] at hzero
  have h := q206 p h3 (q228 : q162 R)
  dsimp only at h
  rw [h,show (2 : R)*(p : R)*PowerSeries.coeff p (L*q228)=2*((p : R)*PowerSeries.coeff p (L*q228)) by ring,
    hzero,q233 _ (by omega),q232]
  ring

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

def q247 (k : ℕ) : ℤ := 2*(-1)^k + q100 k

lemma q248 {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (q229 : q162 R) = (q247 n : R) := by
  cases n with
  | zero => rw [q237]; norm_num [q247,q100]
  | succ k =>
    unfold q229 q247
    rw [add_mul,map_sub,map_add,show (2 : q162 R)=PowerSeries.C (2 : R) by exact (map_ofNat _ _).symm]
    simp only [PowerSeries.coeff_C_mul,coeff_linearGeom,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_map,coeff_triInv,
      Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
    have he : -2*q116 (k+1+1)-q116 (k+1)=q100 (k+1) := by
      have hk := Nat.mod_lt k (by decide : 0 < (3 : ℕ))
      interval_cases h : k%3 <;> norm_num [q116,q120,Nat.add_mod,h]
    have H := congrArg (Int.castRingHom R) he
    simp only [map_sub,map_mul,map_neg,map_ofNat,Int.coe_castRingHom] at H
    linear_combination H

lemma q249 (p k : ℕ) (hk : k≤p) (hp : p%3=1 ∨ p%3=2) :
    q247 (p-k)-q247 (p+k)=-3*q116 p*q116 k := by
  have hParity : (p-k)%2=(p+k)%2 := by omega
  have hMod : (p-k)%3=(p%3+3-k%3)%3 := by omega
  unfold q247
  rw [neg_one_pow_eq_pow_mod_two (p-k),neg_one_pow_eq_pow_mod_two (p+k),hParity]
  have h := Nat.mod_lt k (by decide : 0 < (3 : ℕ))
  rcases hp with hp | hp <;> interval_cases H : k%3 <;>
    norm_num [q120,q116,hMod,hp,H,Nat.add_mod]

lemma q250 (p k : ℕ) [Fact p.Prime] (h3 : 3<p) (hk : 0<k) (hkp : k<p) :
    let x := (PowerSeries.X : q162 (ZMod p))
    PowerSeries.coeff (p-k) ((1+x)^(2*p)*q229) - PowerSeries.coeff (p+k) ((1+x)^(2*p)*q229) =
      (-3 : ZMod p)*(q116 p : ZMod p)*(q116 k : ZMod p)-2*(q247 k : ZMod p) := by
  dsimp only
  let x := (PowerSeries.X : q162 (ZMod p))
  let W : q162 (ZMod p) := q229
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have h := q75 p hp ho (-x)
  have h0 : (p : q162 (ZMod p))=0 := by
    rw [← map_natCast (PowerSeries.C : ZMod p →+* q162 (ZMod p)),ZMod.natCast_self,map_zero]
  simp only [h0,zero_mul,ho.neg_pow,sub_neg_eq_add] at h
  have h' : (1+x)^p=1+x^p := by linear_combination h
  have he : (1+x)^(2*p)*W = W+PowerSeries.C 2*(W*x^p)+W*x^(2*p) := by
    rw [mul_comm 2 p,pow_mul,h',pow_mul,map_ofNat]
    ring
  change PowerSeries.coeff (p-k) ((1+x)^(2*p)*W)-PowerSeries.coeff (p+k) ((1+x)^(2*p)*W)=_
  rw [he]
  simp only [map_add,PowerSeries.coeff_C_mul]
  change (PowerSeries.coeff (p-k) W+2*PowerSeries.coeff (p-k) (W*PowerSeries.X^p)+
    PowerSeries.coeff (p-k) (W*PowerSeries.X^(2*p)))-
    (PowerSeries.coeff (p+k) W+2*PowerSeries.coeff (p+k) (W*PowerSeries.X^p)+
    PowerSeries.coeff (p+k) (W*PowerSeries.X^(2*p)))=_
  rw [q166 _ (p-k) p (by omega), q166 _ (p-k) (2*p) (by omega),
    q166 _ (p+k) (2*p) (by omega), q165 _ (p+k) p (by omega),
    show p+k-p=k by omega]
  simp only [W,q248,mul_zero,add_zero]
  have H := congrArg (Int.castRingHom (ZMod p)) (q249 p k hkp.le (q112 p hp h3))
  simp only [map_sub,map_mul,map_neg,map_ofNat,Int.coe_castRingHom] at H
  linear_combination H

lemma q251 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := ZMod p
    let g : R := ↑((1-jacobiSym (p : ℤ) 3*(-3 : ℤ)^((p-1)/2))/(p : ℤ))
    ((∑ k ∈ Finset.Ico 1 p, (q117 k : R)*(k : R)⁻¹) = g*(1-(q117 p : R))) ∧
    ((∑ k ∈ Finset.Ico 1 p, (q117 (2*k) : R)*(k : R)⁻¹) = g*(1-(q117 (2*p) : R))) := by
  dsimp only
  rcases q115 p h3 with ⟨_,_,hlw,hlw2,_,_⟩
  have h1 := q125 p 1 (q106 (ZMod p))
  have h2 := q125 p 1 ((q106 (ZMod p))^2)
  simp only [map_one,mul_one,one_pow,hlw,hlw2] at h1 h2
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
    QuadraticAlgebra.re_sub,QuadraticAlgebra.re_one,mul_zero,zero_mul,add_zero,← pow_mul,q123] at h1 h2
  exact ⟨h1.symm,h2.symm⟩

lemma q252 (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X])
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) :
    (∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : ZMod p)*(q247 k : ZMod p))=0 := by
  let R := ZMod p
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨hm1,hm2⟩ := q244 p h3
  obtain ⟨hP1,hP2⟩ := q251 p h3
  have hone := q139 p h3
  let E (k : ℕ) : ℤ := q100 k+q100 (p+k)
  have hS : (∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : R)*(q247 k : R)) =
      ∑ k ∈ Finset.Ico 1 p, ((E k : R)*(q247 k : R))*(k : R)⁻¹ := by
    apply Finset.sum_congr rfl
    intro k hk
    have hl := Finset.mem_Ico.mp hk
    rw [q104 p h3 ho D hD k (by omega) hl.2]
    change (↑(E k) : R)*(k : R)⁻¹*↑(q247 k)=_
    ring
  rw [hS]
  have he (k : ℕ) : E k = if p%3=1 then q117 k-2*q117 (2*k) else -2*q117 k+q117 (2*k) := by
    have h := Nat.mod_lt k (by decide : 0 < (3 : ℕ))
    rcases q112 p hp h3 with hp | hp <;> interval_cases H : k%3 <;>
      norm_num [E,q120,q117,hp,H,Nat.add_mod,Nat.mul_mod]
  have hw (k : ℕ) : E k*q100 k = if p%3=1 then 1+2*q117 k-q117 (2*k) else 1-q117 k+2*q117 (2*k) := by
    have h := Nat.mod_lt k (by decide : 0 < (3 : ℕ))
    rcases q112 p hp h3 with hp | hp <;> interval_cases H : k%3 <;>
      norm_num [E,q120,q117,hp,H,Nat.add_mod,Nat.mul_mod]
  rcases q112 p hp h3 with H | H
  · have hs : (∑ k ∈ Finset.Ico 1 p, ((E k : R)*(q247 k : R))*(k : R)⁻¹) =
        2*(∑ k ∈ Finset.Ico 1 p, (q117 k : R)*(k : R)⁻¹*(-1)^k) -
        4*(∑ k ∈ Finset.Ico 1 p, (q117 (2*k) : R)*(k : R)⁻¹*(-1)^k) +
        (∑ k ∈ Finset.Ico 1 p, (k : R)⁻¹) +
        2*(∑ k ∈ Finset.Ico 1 p, (q117 k : R)*(k : R)⁻¹) -
        (∑ k ∈ Finset.Ico 1 p, (q117 (2*k) : R)*(k : R)⁻¹) := by
      dsimp only [R]
      simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have h := congrArg (Int.castRingHom R) (hw k)
      simp only [if_pos H,map_mul,map_add,map_sub,map_ofNat,map_one,Int.coe_castRingHom] at h
      have hE := congrArg (Int.castRingHom (ZMod p)) ((he k).trans (if_pos H))
      simp only [map_mul,map_sub,map_ofNat,Int.coe_castRingHom] at hE
      simp only [q247,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_neg,Int.cast_one]
      linear_combination (k : R)⁻¹*h + 2*(k : R)⁻¹*(-1)^k*hE
    rw [hs,hm1,hm2,hone,hP1,hP2]
    norm_num [q117,H,Nat.mul_mod]
    ring
  · have hn : p%3≠1 := by omega
    have hs : (∑ k ∈ Finset.Ico 1 p, ((E k : R)*(q247 k : R))*(k : R)⁻¹) =
        -4*(∑ k ∈ Finset.Ico 1 p, (q117 k : R)*(k : R)⁻¹*(-1)^k) +
        2*(∑ k ∈ Finset.Ico 1 p, (q117 (2*k) : R)*(k : R)⁻¹*(-1)^k) +
        (∑ k ∈ Finset.Ico 1 p, (k : R)⁻¹) -
        (∑ k ∈ Finset.Ico 1 p, (q117 k : R)*(k : R)⁻¹) +
        2*(∑ k ∈ Finset.Ico 1 p, (q117 (2*k) : R)*(k : R)⁻¹) := by
      dsimp only [R]
      simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have h := congrArg (Int.castRingHom R) (hw k)
      simp only [if_neg hn,map_mul,map_add,map_sub,map_ofNat,map_one,Int.coe_castRingHom] at h
      have hE := congrArg (Int.castRingHom (ZMod p)) ((he k).trans (if_neg hn))
      simp only [map_mul,map_add,map_neg,map_ofNat,Int.coe_castRingHom] at hE
      simp only [q247,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_neg,Int.cast_one]
      linear_combination (k : R)⁻¹*h + 2*(k : R)⁻¹*(-1)^k*hE
    rw [hs,hm1,hm2,hone,hP1,hP2]
    norm_num [q117,H,Nat.mul_mod]
    ring

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

def q253 {R : Type*} [CommRing R] (p k : ℕ) : R :=
  let W : q162 R := (1+PowerSeries.X)^(2*p)*q229
  PowerSeries.coeff (p-k) W - PowerSeries.coeff (p+k) W

lemma q254 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p k : ℕ) : f (q253 p k) = q253 p k := by
  simp only [q253,map_sub,← PowerSeries.coeff_map,map_mul,map_add,map_pow,map_one,PowerSeries.map_X,q239]

def q255 {R : Type*} [CommRing R] (p : ℕ) (D : ℤ[X]) (T : ℤ) : R :=
  q253 p p + (p : R)*∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : R)*q253 p k -
    (T : R)*PowerSeries.coeff p ((1+(PowerSeries.X : q162 R))^(2*p)*q228)

lemma q256 (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X]) (T : ℤ)
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D)
    (hT : (T : ZMod (p^2)) = (q116 p : ZMod (p^2))*3^(p-1)) :
    q255 (R := ZMod (p^2)) p D T = 2-2*(q116 p : ZMod (p^2))*3^(p-1) := by
  let R := ZMod (p^2)
  let r := q217 p
  let c : R := (q116 p : R)
  let a := q144 p D 1
  let q : ℤ := ((3 : ℤ)^(p-1)-1)/(p : ℤ)
  have hp := Fact.out (p := p.Prime)
  have hm := q112 p hp h3
  have hpW : q253 (R := R) p p = -1 := by
    dsimp only [q253]
    rw [show p+p=2*p by omega,q242 p hp.pos hm,Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,← PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := (q229 : q162 R)),
      q237,mul_zero,zero_sub]
  have q183 := (q146 p h3 D hD).1
  simp only [Int.cast_mul,Int.cast_natCast] at q183
  change (p : R)*(a : R)=(p : R)*(c*(q:R)) at q183
  have hs : r (∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : R)*q253 p k) = r (-3*c*(a : R)) := by
    simp only [map_sum,map_mul,q254,map_intCast,map_ofNat,map_neg,c]
    have he : (∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : ZMod p)*q253 p k) =
        (-3 : ZMod p)*(q116 p : ZMod p)*(a : ZMod p) -
          2*∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : ZMod p)*(q247 k : ZMod p) := by
      dsimp only [a,q144]
      simp only [one_pow,one_mul,Int.cast_sum,Int.cast_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have h := q250 p k h3 (by omega) hk'.2
      change q253 (R := ZMod p) p k = _ at h
      rw [h]
      ring
    rw [he,q252 p h3 D hD,mul_zero,sub_zero]
  have hLift := q218 p _ _ hs
  simp only [q255,hpW,hLift,q246 p h3,hT]
  change -1 + (p : R)*(-3*c*(a : R)) - c*(3 : R)^(p-1)*(2-3*c) = 2-2*c*3^(p-1)
  have hq := congrArg (Int.castRingHom R) (q88 p h3).2.1
  simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at hq
  change (p : R)*(q : R) = 3^(p-1)-1 at hq
  have hc : c^2=1 := by
    dsimp only [c]
    rcases hm with hm | hm <;> norm_num [q116,hm]
  linear_combination -3*c*q183 - 3*c^2*hq + 3*hc

end
end A181147Lift

namespace A181147Lift

open Polynomial
open OMA.S_oeis_a181147 (T)
open scoped BigOperators

noncomputable section

lemma q257 {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    q171 (n+1) z-(T n : R)=z*∑ j ∈ Finset.range n, (T j : R)*z^(n-1-j) := by
  unfold q171
  simp only [q143, T, Int.cast_natCast, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,add_sub_cancel_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [show n-j=(n-1-j)+1 by omega,pow_succ]
  ring

lemma q258 {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    (a-b)*(q148 R (n:ℤ)).eval (a+b)=a^(n+1)-b^(n+1) := by
  have h (n : ℕ) : (a-b)*(q148 R (n:ℤ)).eval (a+b)=a^(n+1)-b^(n+1) ∧
      (a-b)*(q148 R (↑(n+1):ℤ)).eval (a+b)=a^(n+1+1)-b^(n+1+1) := by
    induction n with
    | zero => simp [Polynomial.Chebyshev.S_zero,Polynomial.Chebyshev.S_one]; ring
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : q148 R (↑(n+1+1):ℤ)=X*q148 R (↑(n+1):ℤ)-q148 R (n:ℤ) := by
        simp only [Nat.cast_succ,show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact Polynomial.Chebyshev.S_add_two R (n:ℤ)
      rw [hn,eval_sub,eval_mul,eval_X,mul_sub,mul_left_comm (a-b),ih.2,ih.1]
      simp only [pow_succ a (n+1+1),pow_succ b (n+1+1),pow_succ a (n+1),pow_succ b (n+1)]
      linear_combination (a^(n+1)-b^(n+1))*hab
  exact (h n).1

lemma q259 (p : ℕ) (hp : 0<p) (D : ℤ[X])
    (hD : q90 (X : ℤ[X])^p-q90 (X^p)=C (p : ℤ)*D) :
    q6 p (q66 (p-1))=q255 (R := ℤ) p D (T (p-1)) := by
  let x := (q177 1 : q176 ℤ)
  let y := (q177 (-1) : q176 ℤ)
  let z := q183 ℤ - 1
  let f := q182 ℤ
  let W := f (q229 : q162 ℤ)
  let H := f (q228 : q162 ℤ)
  let B : q162 ℤ := (1+PowerSeries.X)^(2*p)
  have hxy : x*y=1 := by
    change (q177 1*q177 (-1):q176 ℤ)=1
    rw [← q184]; norm_num
  have hx : f PowerSeries.X = x := HahnSeries.ofPowerSeries_X
  have hz : z-1=x+y := by dsimp [z,q183,x,y]; ring
  have hW : (x-y)*W=H := by
    have he := congrArg f (q234 (R := ℤ))
    simp only [map_mul,map_sub,map_pow,map_one,hx] at he
    change (x^2-1)*W=x*H at he
    linear_combination y*he - (x*W-H)*hxy
  have hH : H*z = q183 ℤ-4 := by
    let U := f (PowerSeries.map (Int.castRingHom ℤ) q132)
    have he := congrArg f (q230 (R := ℤ))
    simp only [q90,map_add,map_pow,map_mul,map_one,hx] at he
    change (1+x+x^2)*U=1 at he
    have hh : H=(1-x)^2*U := by dsimp [H,q228,U]; rw [map_mul,map_pow,map_sub,map_one,hx]
    rw [hh]
    have hz' : z=(1+x+x^2)*y := by dsimp [z,q183]; change x+2+y-1=_; linear_combination -(1+x)*hxy
    rw [hz']
    change (1-x)^2*U*((1+x+x^2)*y)=x+2+y-4
    linear_combination (1-x)^2*y*he+(x-2)*hxy
  have hP : (q66 (p-1)).eval₂ HahnSeries.C (q183 ℤ) = H*(q171 p z-(T (p-1) : q176 ℤ)) := by
    have he := q257 (p-1) z
    rw [show p-1+1=p by omega] at he
    rw [he]
    have hT (j : ℕ) : (C (T j : ℤ)).eval₂ HahnSeries.C (q183 ℤ)=(T j : q176 ℤ) := by
      rw [eval₂_C]
      exact map_natCast (HahnSeries.C : ℤ →+* q176 ℤ) (T j)
    simp only [q66,eval₂_mul,eval₂_sub,eval₂_X,eval₂_ofNat,eval₂_finsetSum,eval₂_one,eval₂_pow,hT]
    change (q183 ℤ-4)*_ = H*(z*_)
    rw [← mul_assoc,hH]
  have hS := q172 p hp z D hD
  rw [hz] at hS
  have hWS : H*(q171 p z) = W*(x^p-y^p) + (p : q176 ℤ)*
      ∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : q176 ℤ)*(W*(x^k-y^k)) := by
    have hB (k : ℕ) (hk : k>0) : H*(q148 (q176 ℤ) (↑(k-1):ℤ)).eval (x+y)=W*(x^k-y^k) := by
      rw [← hW,show (x-y)*W*(q148 (q176 ℤ) (↑(k-1):ℤ)).eval (x+y)=
        W*((x-y)*(q148 (q176 ℤ) (↑(k-1):ℤ)).eval (x+y)) by ring,
        q258 x y hxy,show k-1+1=k by omega]
    rw [hS,mul_add,hB p hp]
    congr 1
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_left_comm,hB k (by have := (Finset.mem_Ico.mp hk).1; omega)]
  rw [q187,hP,q188,mul_sub,hWS,mul_sub,mul_add,HahnSeries.coeff_sub,HahnSeries.coeff_add]
  have hB : f B=(1+q177 1)^(2*p) := by dsimp [B]; rw [map_pow,map_add,map_one,hx]
  have hd (k : ℕ) (hk : k≤p) :
      ((1+q177 1)^(2*p)*(W*(x^k-y^k))).coeff (p:ℤ) = q253 (R := ℤ) p k := by
    rw [← hB,show x^k=q177 (k:ℤ) by change (q177 1 : q176 ℤ)^k=_; rw [q185,mul_one],
      show y^k=q177 (-(k:ℤ)) by change (q177 (-1) : q176 ℤ)^k=_; rw [q185,mul_neg_one],
      show f B*(W*(q177 (k:ℤ)-q177 (-(k:ℤ)))) =
        q177 (k:ℤ)*f (B*q229)-q177 (-(k:ℤ))*f (B*q229) by rw [map_mul]; change _ = _; dsimp only [W]; ring,
      HahnSeries.coeff_sub,q189 _ _ _ (by omega),q189 _ _ _ (by omega)]
    simp [q253,B,show ((p:ℤ)-(k:ℤ)).toNat=p-k by omega,
      show ((p:ℤ)+(k:ℤ)).toNat=p+k by omega]
  rw [hd p (le_refl p)]
  have h2 : (1+q177 1)^(2*p)*((p:q176 ℤ)*∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : q176 ℤ)*(W*(x^k-y^k))) =
      (p:q176 ℤ)*∑ k ∈ Finset.Ico 1 p, (D.coeff (p+k) : q176 ℤ)*((1+q177 1)^(2*p)*(W*(x^k-y^k))) := by
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h2,← map_natCast (HahnSeries.C : ℤ →+* q176 ℤ)]
  simp only [HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,HahnSeries.coeff_sum]
  have h3' : (∑ k ∈ Finset.Ico 1 p, ((D.coeff (p+k) : q176 ℤ)*((1+q177 1)^(2*p)*(W*(x^k-y^k)))).coeff (p:ℤ)) =
      ∑ k ∈ Finset.Ico 1 p, D.coeff (p+k)*q253 p k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [← map_intCast (HahnSeries.C : ℤ →+* q176 ℤ),HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,
      hd k (Finset.mem_Ico.mp hk).2.le,Int.cast_id]
  have h4 : f B*(H*(T (p-1) : q176 ℤ)) = HahnSeries.C (T (p-1) : ℤ)*f (B*q228) := by
    rw [map_mul,map_natCast]
    dsimp only [H]
    ring
  rw [h3',← hB,h4,HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul]
  rw [LaurentSeries.coeff_coe_powerSeries]
  rfl

end
end A181147Lift

namespace A181147Lift

open Polynomial
open LaurentPolynomial (T)
open scoped BigOperators

noncomputable section

def q260 : ℤ ≃+ ℤ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add

def q261 (R : Type*) [CommRing R] : q4 R ≃+* q4 R := AddMonoidAlgebra.mapDomainRingEquiv R q260

@[simp] lemma reverseLP_T {R : Type*} [CommRing R] (n : ℤ) : q261 R (T n : q4 R) = T (-n) := by
  exact AddMonoidAlgebra.mapDomainRingEquiv_single q260 _ _

lemma q262 {R : Type*} [CommRing R] (F : q4 R) : (q261 R F).coeff 0=F.coeff 0 := by
  rw [q261,AddMonoidAlgebra.coeff_mapDomainRingEquiv,Finsupp.equivMapDomain_apply]
  rfl

def q263 {R : Type*} [CommRing R] (p : ℕ) (x y : R) : R :=
  y^p*(1+x)^(2*p-1)*(x*(1-3*x)*q173 (p-1) (-1-3*x))

lemma q264 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (a : R) :
    f (q173 n a) = q173 n (f a) := by
  simp only [q173,map_sum,map_mul,map_natCast,map_pow]

lemma q265 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (x y : R) :
    f (q263 p x y) = q263 p (f x) (f y) := by
  simp only [q263,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_neg,q264]

lemma q266 {R : Type*} [CommRing R] [IsDomain R] (p : ℕ) (hp : 0<p) (x y : R) (hxy : x*y=1)
    (hx : 1+x≠0) :
    (x+y+2)^p * (q67 (p-1)).eval₂ (Int.castRingHom R) (x+y+2) = 6*(q263 p x y+q263 p y x) := by
  let A := x+y+2
  have ha : A=y*(1+x)^2 := by dsimp [A]; linear_combination -(2+x)*hxy
  have hb : A=x*(1+y)^2 := by dsimp [A]; linear_combination -(2+y)*hxy
  have hxy' : 1+x=x*(1+y) := by linear_combination -hxy
  have hpow (z : R) : (1+z)^(2*p) = (1+z)^(2*p-1)*(1+z) := by
    rw [← pow_succ,show 2*p-1+1=2*p by omega]
  have h1 : (1+x)*q263 p x y=A^p*(x*(1-3*x)*q173 (p-1) (-1-3*x)) := by
    rw [q263,ha,mul_pow,← pow_mul,hpow]
    ring
  have h2 : (1+x)*q263 p y x=A^p*((1-3*y)*q173 (p-1) (-1-3*y)) := by
    rw [q263,hb,mul_pow,← pow_mul,hpow,hxy']
    linear_combination x^p*(1+y)^(2*p-1)*(1+y)*(1-3*y)*q173 (p-1) (-1-3*y)*hxy
  apply mul_left_cancel₀ hx
  change (1+x)*(A^p*(q67 (p-1)).eval₂ (Int.castRingHom R) A) = _
  rw [mul_left_comm (1+x),q175 x y hxy,show (1+x)*(6*(q263 p x y+q263 p y x))=
      6*((1+x)*q263 p x y+(1+x)*q263 p y x) by ring,h1,h2]
  ring

def q267 (p : ℕ) : ℤ :=
  let F : ℤ[X] := q171 p (-1-3*X)-C (OMA.S_oeis_a181147.T (p-1) : ℤ)
  PowerSeries.coeff p ((1+(PowerSeries.X : q162 ℤ))^(2*p)*(q202*(F : q162 ℤ)))

lemma q268 (p : ℕ) (hp : 0<p) :
    q267 p = (q263 p (T 1 : q4 ℤ) (T (-1))).coeff 0 := by
  let x := (PowerSeries.X : q162 ℤ)
  let S : q162 ℤ := q173 (p-1) (-1-3*x)
  let f := q182 ℤ
  let z := (q177 1 : q176 ℤ)
  have hf : Polynomial.coeToPowerSeries.ringHom (R := ℤ)
      (q171 p (-1-3*(X : ℤ[X]))-C (OMA.S_oeis_a181147.T (p-1) : ℤ)) = (-1-3*x)*S := by
    have H := q257 (p-1) (-1-3*x)
    rw [show p-1+1=p by omega] at H
    change q171 p (-1-3*x)-(OMA.S_oeis_a181147.T (p-1) : q162 ℤ) = _ at H
    simp only [q171,map_sum,map_mul,map_pow,map_sub,map_neg,map_intCast,map_ofNat,map_one,
      Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X] at H ⊢
    have hC : (↑(C (OMA.S_oeis_a181147.T (p-1) : ℤ)) : q162 ℤ) = (OMA.S_oeis_a181147.T (p-1) : q162 ℤ) := by
      rw [Polynomial.coe_C]
      exact map_natCast (PowerSeries.C : ℤ →+* q162 ℤ) _
    rw [hC]
    exact H
  have hB := q208 (R := ℤ)
  dsimp only at hB
  change (1+x)*(1+3*x)*q202=x*(3*x-1) at hB
  have he : (1+x)^(2*p)*(q202*((-1-3*x)*S)) =
      (1+x)^(2*p-1)*(x*(1-3*x)*S) := by
    conv_lhs => rw [show 2*p=(2*p-1)+1 by omega,pow_succ]
    linear_combination -(1+x)^(2*p-1)*S*hB
  unfold q267
  dsimp only
  rw [← Polynomial.coeToPowerSeries.ringHom_apply,hf]
  change PowerSeries.coeff p ((1+x)^(2*p)*(q202*((-1-3*x)*S))) = _
  rw [he,← q181,q265,laurentToHahn_T,laurentToHahn_T]
  have h : q263 p z (q177 (-1)) = q177 (-(p:ℤ))*f ((1+x)^(2*p-1)*(x*(1-3*x)*S)) := by
    have hx : f x=z := HahnSeries.ofPowerSeries_X
    have hS : f S=q173 (p-1) (-1-3*z) := by
      simp only [S,q264,map_sub,map_mul,map_neg,map_one,map_ofNat,hx]
    simp only [q263,q185,mul_neg_one,map_mul,map_pow,map_add,map_sub,map_one,map_ofNat,hx,hS,mul_assoc]
  change _ = (q263 p z (q177 (-1))).coeff 0
  rw [h,show (0:ℤ)=(0:ℕ) by rfl,q189 _ _ _ (by omega)]
  simp

lemma q269 (p : ℕ) (hp : 0<p) : q6 p (q67 (p-1))=12*q267 p := by
  let x := (T 1 : q4 ℤ)
  let y := (T (-1) : q4 ℤ)
  have hxy : x*y=1 := by
    change (T 1*T (-1) : q4 ℤ)=1
    rw [← LaurentPolynomial.T_add]; norm_num
  have hx : 1+x≠0 := by
    intro h
    have H := congrArg (fun F : q4 ℤ => F.coeff 0) h
    change ((1+AddMonoidAlgebra.single (1:ℤ) 1 : q4 ℤ)).coeff 0=0 at H
    simp [AddMonoidAlgebra.coeff_add] at H
  have he := q266 p hp x y hxy hx
  have hA' : x+y+2=q5 ℤ := by simp [q5,x,y]; ring
  have hh : Int.castRingHom (q4 ℤ)=LaurentPolynomial.C := Subsingleton.elim _ _
  rw [hA',hh] at he
  have hr : q261 ℤ (q263 p x y)=q263 p y x := by
    have H := q265 (q261 ℤ).toRingHom p x y
    simpa [x,y,reverseLP_T] using H
  have hc : (q263 p y x).coeff 0=(q263 p x y).coeff 0 := by rw [← hr,q262]
  unfold q6
  rw [he,← map_ofNat (LaurentPolynomial.C : ℤ →+* q4 ℤ),show LaurentPolynomial.C (6:ℤ)=AddMonoidAlgebra.single 0 6 by rfl,
    AddMonoidAlgebra.coeff_single_mul_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  have hOne := q268 p hp
  change q267 p = (q263 p x y).coeff 0 at hOne
  simp only [neg_zero,zero_add,hc,← hOne]
  ring

end
end A181147Lift

namespace A181147Lift

lemma q270 (p : ℕ) [Fact p.Prime] (h3 : 3 < p)
    (z P Q : ℤ) (T : ℕ)
    (hExact : 2*z = 11*(Nat.centralBinom p : ℤ)*T + 5*P + 12*Q)
    (hT : (T : ZMod (p^2)) = (q116 p : ZMod (p^2))*3^(p-1))
    (hP : (P : ZMod (p^2)) = 2 - 2*(q116 p : ZMod (p^2))*3^(p-1))
    (hQ : (Q : ZMod (p^2)) = -2*(q116 p : ZMod (p^2))*(3^(p-1)-1)) :
    (p : ℤ)^2 ∣ z - (5+6*jacobiSym (p : ℤ) 3*(2-3^(p-1))) := by
  have hp := Fact.out (p := p.Prime)
  have h2u : IsUnit (2 : ZMod (p^2)) := by
    change IsUnit ((2 : ℕ) : ZMod (p^2))
    apply (ZMod.isUnit_iff_coprime 2 (p^2)).mpr
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h
      rcases (hp.eq_two_or_odd) with h' | h'
      · omega
      · omega)).pow_right _
  have h := congrArg (Int.castRingHom (ZMod (p^2))) hExact
  simp only [map_add, map_mul, map_ofNat, Int.coe_castRingHom, Int.cast_natCast] at h
  have hC : (Nat.centralBinom p : ZMod (p^2))=2 := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact q84 p hp
  rw [hC,hT,hP,hQ] at h
  have hEq : (z : ZMod (p^2)) = 5+6*(q116 p : ZMod (p^2))*(2-3^(p-1)) := by
    apply h2u.mul_left_cancel
    linear_combination h
  rw [← q119 p hp h3] 
  have hz : (z : ZMod (p^2)) = ((5+6*q116 p*(2-3^(p-1)) : ℤ) : ZMod (p^2)) := by
    push_cast
    exact hEq
  have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp hz
  exact Int.modEq_iff_dvd.mp hm.symm

end A181147Lift

namespace A181147Lift

open Polynomial
open OMA.S_oeis_a181147 (T a)
open scoped BigOperators

noncomputable section

lemma q271 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (z : R) :
    f (q171 p z) = q171 p (f z) := by
  simp only [q171,map_sum,map_mul,map_intCast,map_pow]

lemma q272 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (D : ℤ[X]) (t : ℤ) :
    f (q255 (R := R) p D t)=q255 (R := S) p D t := by
  simp only [q255,map_add,map_sub,map_mul,map_sum,map_natCast,map_intCast,q254,
    ← PowerSeries.coeff_map,map_pow,map_one,PowerSeries.map_X,q240]

lemma q273 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    (q6 p (q66 (p-1)) : ZMod (p^2)) = 2-2*(q116 p : ZMod (p^2))*3^(p-1) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨D,hD⟩ := q94 p
  rw [q259 p hp.pos D hD]
  change (Int.castRingHom (ZMod (p^2))) (q255 p D (T (p-1) : ℤ)) = _
  rw [q272]
  apply q256 p h3 D _ hD
  rw [← show (q90 (X : ℤ[X])^(p-1)).coeff (p-1) = (T (p-1) : ℤ) from q143 (p-1),q119 p hp h3]
  exact q142 p h3

lemma q274 (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    (q267 p : ZMod (p^2)) = -2*(q116 p : ZMod (p^2))*(3^(p-1)-1) := by
  let R := ZMod (p^2)
  let r := Int.castRingHom R
  let F : ℤ[X] := q171 p (-1-3*X)-C (T (p-1) : ℤ)
  change r (PowerSeries.coeff p ((1+(PowerSeries.X : q162 ℤ))^(2*p)*(q202*(F : q162 ℤ)))) = _
  rw [← PowerSeries.coeff_map]
  simp only [map_mul,map_pow,map_add,map_one,PowerSeries.map_X,q224]
  have hf : PowerSeries.map r (F : q162 ℤ) = ((F.map r : R[X]) : q162 R) := by
    ext n
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,coeff_map]
  rw [hf]
  have hF : F.map r = q171 p (-1-3*X)-C ((q90 (X : ℤ[X])^(p-1)).coeff (p-1) : R) := by
    have hQ := q271 (Polynomial.mapRingHom r) p (-1-3*(X : ℤ[X]))
    change (q171 p (-1-3*(X : ℤ[X]))).map r = q171 p ((-1-3*(X : ℤ[X])).map r) at hQ
    simp only [Polynomial.map_sub,Polynomial.map_neg,Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_one,map_X] at hQ
    have hTri : (q90 (X : ℤ[X])^(p-1)).coeff (p-1) = (T (p-1) : ℤ) := q143 _
    dsimp only [F]
    rw [Polynomial.map_sub,hQ,hTri,Polynomial.map_C]
    rfl
  rw [hF]
  exact q227 p h3

lemma q275 (p : ℕ) (hp : p.Prime) (h3 : 3<p) :
    ∃ z : ℤ, a p = z ∧ ((p : ℤ)^2 ∣ z-(5+6*jacobiSym (p : ℤ) 3*(2-3^(p-1)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : p-1+1=p := by omega
  obtain ⟨m,hm,ha⟩ := OMA.R_oeis_a181147_R1.positive_integer (p-1)
  rw [hN] at ha
  refine ⟨m, by exact_mod_cast ha, ?_⟩
  apply q270 p h3 (m:ℤ) (q6 p (q66 (p-1))) (q267 p) (T (p-1))
  · have H := q71 (p-1)
    rw [hN,ha,q269 p hp.pos] at H
    exact_mod_cast H.symm
  · have H := q142 p h3
    rw [q143,Int.cast_natCast,← q119 p hp h3] at H
    exact H
  · exact q273 p h3
  · exact q274 p h3

theorem q276 :
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ a n = m) ∧
      ∀ p : ℕ, p.Prime → 3 < p → ∃ z : ℤ, a p = z ∧
        ((p : ℤ) ^ 2 ∣ z - (5 + 6 * jacobiSym p 3 * (2 - 3 ^ (p - 1)))) := by
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    exact OMA.R_oeis_a181147_R1.positive_integer k
  · exact q275

end
end A181147Lift

theorem OMA.solution : OMA.R_oeis_a181147_R1.H1 :=
  fun p hp h3 _ => A181147Lift.q275 p hp h3
