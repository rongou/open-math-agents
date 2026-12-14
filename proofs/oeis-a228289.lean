import OMAStatements.S_oeis_a228289

section
noncomputable section
namespace A006077Integral
open MvPolynomial
private abbrev P := MvPolynomial (Fin 3) ℤ
private abbrev a : P := X 0
private abbrev b : P := X 1
private abbrev h : P := X 2
private abbrev z : P := a^3-b^3
private def D : Derivation ℤ P P :=
  mkDerivation ℤ ![a*h, b*h+z, h^2+b*z]
private def R : Derivation ℤ P P :=
  mkDerivation ℤ ![a^2-b, 4*(a*b-h), 6*(a*h-b^2)]
@[simp] private theorem v0 {T : Type*} (x y z : T) : ![x,y,z] (0:Fin 3) = x := rfl
@[simp] private theorem v1 {T : Type*} (x y z : T) : ![x,y,z] (1:Fin 3) = y := rfl
@[simp] private theorem v2 {T : Type*} (x y z : T) : ![x,y,z] (2:Fin 3) = z := rfl
end A006077Integral
end
end

section
noncomputable section
namespace A006077Ordinary
open MvPolynomial A006077Integral
private def ramWeight : Fin 3 → ℤ := ![2,4,6]
private theorem zzbi (i : Fin 3) :
    IsWeightedHomogeneous ramWeight (R (X i)) (ramWeight i + 2) := by
  have x : IsWeightedHomogeneous ramWeight a 2 := isWeightedHomogeneous_X ℤ ramWeight 0
  have y : IsWeightedHomogeneous ramWeight b 4 := isWeightedHomogeneous_X ℤ ramWeight 1
  have h' : IsWeightedHomogeneous ramWeight h 6 := isWeightedHomogeneous_X ℤ ramWeight 2
  have c (n : ℤ) : IsWeightedHomogeneous ramWeight (C n : P) 0 := isWeightedHomogeneous_C _ _
  fin_cases i
  · change IsWeightedHomogeneous ramWeight (R (X 0)) 4
    rw [A006077Integral.R,mkDerivation_X]
    exact (x.pow 2).sub y
  · change IsWeightedHomogeneous ramWeight (R (X 1)) 6
    rw [A006077Integral.R,mkDerivation_X]
    exact (c 4).mul ((x.mul y).sub h')
  · change IsWeightedHomogeneous ramWeight (R (X 2)) 8
    rw [A006077Integral.R,mkDerivation_X]
    exact (c 6).mul ((x.mul h').sub (y.pow 2))
private theorem ram_partial (P : A006077Integral.P) :
    R P = ∑ i : Fin 3, R (X i)*pderiv i P := by
  let D : Derivation ℤ A006077Integral.P A006077Integral.P :=
    ∑ i : Fin 3, R (X i) • pderiv i
  have eq : A006077Integral.R=D := by
    apply derivation_ext
    intro i
    fin_cases i <;> simp [D,Fin.sum_univ_three,Derivation.add_apply,Derivation.smul_apply,
      smul_eq_mul]
  calc
    _ = D P := congrArg (fun U : Derivation ℤ A006077Integral.P A006077Integral.P => U P) eq
    _ = _ := by
      change (∑ i : Fin 3, R (X i) • pderiv i) P = _
      simp [Fin.sum_univ_three,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
theorem zz9g {P : A006077Integral.P} {w : ℤ}
    (hp : IsWeightedHomogeneous ramWeight P w) :
    IsWeightedHomogeneous ramWeight (R P) (w+2) := by
  rw [ram_partial]
  apply IsWeightedHomogeneous.sum
  intro i _
  have e := (zzbi i).mul (hp.pderiv (i:=i) (n':=w-ramWeight i) (by omega))
  convert e using 1
  omega
theorem zz7f (n : ℕ) :
    IsWeightedHomogeneous ramWeight (R^[n] a) (2*((n:ℤ)+1)) := by
  induction n with
  | zero => exact isWeightedHomogeneous_X ℤ ramWeight 0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    convert zz9g ih using 1
    push_cast
    ring
end A006077Ordinary
end
end

section
noncomputable section
namespace A006077Ordinary
open Finset MvPolynomial
variable {K T : Type*} [CommRing K] [CommRing T]
private abbrev ModPoly (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K
private def levelWeight : Fin 2 → ℤ := ![4,6]
private def clearedPoly (k : ℕ) (P : A006077Integral.P) (A D : ModPoly K) : ModPoly K :=
  ∑ e ∈ P.support, C ((coeff e P : ℤ) : K) *
    A^(k-e 0)*D^(e 0)*(X 0)^(e 1)*(X 1)^(e 2)
theorem zz8y {k : ℕ} {P : A006077Integral.P} (h : IsWeightedHomogeneous ramWeight P (2*(k:ℤ)))
    {e} (he : e ∈ P.support) : 2*e 0+4*e 1+6*e 2=2*k := by
  have eq := h (mem_support_iff.mp he)
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_three] at eq
  simp only [ramWeight,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,nsmul_eq_mul] at eq
  change (e 0:ℤ)*2+(e 1:ℤ)*4+(e 2:ℤ)*6=2*(k:ℤ) at eq
  omega
private theorem zzcd (x y z : T) (e : Fin 3 →₀ ℕ) :
    ∏ i ∈ e.support, (![x,y,z] i)^(e i) = x^(e 0)*y^(e 1)*z^(e 2) := by
  have h : ∏ i ∈ e.support, (![x,y,z] i)^(e i) = ∏ i : Fin 3, (![x,y,z] i)^(e i) := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  simpa [Fin.prod_univ_three,mul_assoc] using h
theorem zzae (k : ℕ) (P : A006077Integral.P) (hP : IsWeightedHomogeneous ramWeight P (2*(k:ℤ)))
    (A D : ModPoly K) (f : K →+* T) (x y z : T)
    (hz : eval₂ f ![x,y] D = eval₂ f ![x,y] A * z) :
    eval₂ f ![x,y] (clearedPoly k P A D) =
      (eval₂ f ![x,y] A)^k * eval₂ (Int.castRingHom T) ![z,x,y] P := by
  let E := eval₂Hom f ![x,y]
  change E (clearedPoly k P A D) = (E A)^k * _
  rw [clearedPoly, map_sum, eval₂_eq, mul_sum]
  apply sum_congr rfl
  intro e he
  have ex := zz8y hP he
  change E D=E A*z at hz
  have ex0 : E (X 0)=x := by simp [E]
  have ex1 : E (X 1)=y := by simp [E]
  have ec (c : ℤ) : E (C (c:K)) = (c:T) := by simp [E]
  simp only [map_mul,map_pow,ex0,ex1,ec,zzcd,Int.coe_castRingHom]
  change _ * (E A)^(k-e 0)*(E D)^(e 0)*_ * _=_
  rw [hz,mul_pow]
  have power : (E A)^(k-e 0)*(E A)^(e 0)=(E A)^k := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  linear_combination ((coeff e P:ℤ):T)*z^(e 0)*x^(e 1)*y^(e 2)*power
theorem zzci (k : ℕ) (P : A006077Integral.P) (hP : IsWeightedHomogeneous ramWeight P (2*(k:ℤ)))
    (A D : ModPoly K) (ha : IsWeightedHomogeneous levelWeight A (k:ℤ))
    (hd : IsWeightedHomogeneous levelWeight D ((k:ℤ)+2)) :
    IsWeightedHomogeneous levelWeight (clearedPoly k P A D) ((k:ℤ)*((k:ℤ)+2)) := by
  apply IsWeightedHomogeneous.sum
  intro e he
  have ex := zz8y hP he
  have h0 := isWeightedHomogeneous_C levelWeight ((coeff e P:ℤ):K)
  have h1 := isWeightedHomogeneous_X K levelWeight (0:Fin 2)
  have h2 := isWeightedHomogeneous_X K levelWeight (1:Fin 2)
  have H := (((h0.mul (ha.pow (k-e 0))).mul (hd.pow (e 0))).mul (h1.pow (e 1))).mul (h2.pow (e 2))
  convert H using 1
  simp only [levelWeight,Matrix.cons_val_zero,Matrix.cons_val_one,nsmul_eq_mul,Nat.cast_sub (show e 0 ≤ k by omega)]
  have t : 2*(e 0:ℤ)+4*(e 1:ℤ)+6*(e 2:ℤ)=2*(k:ℤ) := by exact_mod_cast ex
  linarith
end A006077Ordinary
end
end

section
namespace A006077Split
open Finset
private def divisorSum (p k n : ℕ) : ZMod p := ∑ d ∈ n.divisors, (d : ZMod p)^k
theorem zz7h {p n : ℕ} [Fact p.Prime] (hp : 2<p) (hn : ¬p∣n) :
    divisorSum p (p-2) n = (n:ZMod p)^(p-2)*divisorSum p 1 n := by
  rw [divisorSum,divisorSum,Finset.mul_sum]
  rw [←Nat.sum_div_divisors n (fun d => (d:ZMod p)^(p-2))]
  apply Finset.sum_congr rfl
  intro d hd
  have dvd := (Nat.mem_divisors.mp hd).1
  have dn : (d:ZMod p)≠0 := fun h => hn (dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp h) dvd)
  have de : (d:ZMod p)^(p-2)*(d:ZMod p)=1 := by
    rw [←pow_succ,show p-2+1=p-1 by omega,ZMod.pow_card_sub_one_eq_one dn]
  have mul : ((n/d:ℕ):ZMod p)*d=n := by rw [←Nat.cast_mul, Nat.div_mul_cancel dvd]
  rw [←mul, mul_pow, pow_one, mul_assoc,de,mul_one]
theorem zz9s {p n : ℕ} [Fact p.Prime] (hp : 2<p) (hn : p∣n) :
    divisorSum p (p-2) n = divisorSum p (p-2) (n/p) := by
  by_cases hn0 : n=0
  · simp [hn0]
  have hp' : p.Prime := Fact.out
  unfold divisorSum
  apply Eq.symm
  apply sum_subset (Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd hn))
  intro i hi hi'
  have ni := (Nat.mem_divisors.mp hi).1
  have ni' : ¬i∣n/p := fun h => hi' (Nat.mem_divisors.mpr ⟨h, (Nat.div_ne_zero_iff_of_dvd hn).mpr ⟨hn0,hp'.ne_zero⟩⟩)
  have px : p∣i := by
    by_contra no
    have cop : i.Coprime p := (hp'.coprime_iff_not_dvd.mpr no).symm
    have h : i ∣ (n/p)*p := (Nat.div_mul_cancel hn).symm ▸ ni
    exact ni' (cop.dvd_of_dvd_mul_right h)
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr px, zero_pow (by omega : p-2≠0)]
theorem zz8g {p : ℕ} [Fact p.Prime] (hp : 2<p) (n : ℕ) :
    (n:ZMod p)^(p-2)*divisorSum p 1 n =
      divisorSum p (p-2) n - (if p∣n then divisorSum p (p-2) (n/p) else 0) := by
  by_cases hn : p∣n
  · rw [if_pos hn,(ZMod.natCast_eq_zero_iff _ _).mpr hn,zero_pow (by omega : p-2≠0),
      zero_mul, zz9s hp hn,sub_self]
  · rw [if_neg hn,sub_zero,zz7h hp hn]
end A006077Split
end

section
namespace A006077Split
theorem zz8a {p : ℕ} [Fact p.Prime] (hp : 3 < p) (n : ℕ) :
    (-24 : ZMod p) * 12 ^ (p-2) * (n : ZMod p)^(p-2) * divisorSum p 1 n =
      -2 * (divisorSum p (p-2) n -
        (if p ∣ n then divisorSum p (p-2) (n/p) else 0)) := by
  have prime : p.Prime := Fact.out
  have unit12 : (12 : ZMod p) ≠ 0 := by
    have unit2 : (2 : ZMod p) ≠ 0 :=
      fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p)
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    have unit3 : (3 : ZMod p) ≠ 0 :=
      fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp
        ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h))
    rw [show (12 : ZMod p) = 2^2 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ unit2) unit3
  have scale : (-24 : ZMod p) * 12 ^ (p-2) = -2 := by
    calc
      _ = -2 * ((12 : ZMod p) ^ (p-2) * 12) := by ring
      _ = -2 := by
        rw [← pow_succ, show p-2+1 = p-1 by omega, ZMod.pow_card_sub_one_eq_one unit12,mul_one]
  rw [scale,mul_assoc, zz8g (by omega : 2 < p) n]
end A006077Split
end

section
noncomputable section
namespace A006077Fourier
open PowerSeries
variable {K : Type*} [CommRing K]
private def divisorCoeff (k n : ℕ) : K := ∑ d ∈ n.divisors, (d : K) ^ k
private def eisenstein (c : ℤ) (k : ℕ) : PowerSeries K :=
  mk fun n => if n = 0 then 1 else (c : K) * divisorCoeff k n
private abbrev E2 : PowerSeries K := eisenstein (-24) 1
private abbrev E4 : PowerSeries K := eisenstein 240 3
private abbrev E6 : PowerSeries K := eisenstein (-504) 5
private def theta (F : PowerSeries K) : PowerSeries K := 12 * X * derivative K F
theorem coeff_theta (n : ℕ) (F : PowerSeries K) :
    coeff n (theta F) = (12 : K) * n * coeff n F := by
  rw [theta, mul_assoc, ← map_ofNat (C : K →+* PowerSeries K) 12, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
theorem zz7y (r n : ℕ) (F : PowerSeries K) :
    coeff n ((theta : PowerSeries K → PowerSeries K)^[r] F) =
      (12 : K) ^ r * (n : K) ^ r * coeff n F := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', coeff_theta, ih, pow_succ, pow_succ]; ring
private def Equations (K : Type*) [CommRing K] : Prop :=
  theta (E2 : PowerSeries K) = E2 ^ 2 - E4 ∧
  theta (E4 : PowerSeries K) = 4 * (E2 * E4 - E6) ∧
  theta (E6 : PowerSeries K) = 6 * (E2 * E6 - E4 ^ 2)
private def evalFourier : A006077Integral.P →ₐ[ℤ] PowerSeries K :=
  MvPolynomial.aeval ![E2, E4, E6]
theorem zz7o (h : Equations K) (P : A006077Integral.P) :
    evalFourier (A006077Integral.R P) = theta (evalFourier P : PowerSeries K) := by
  obtain ⟨h2, h4, h6⟩ := h
  have hx (i : Fin 3) : evalFourier (A006077Integral.R (MvPolynomial.X i)) =
      theta (evalFourier (MvPolynomial.X i) : PowerSeries K) := by
    fin_cases i <;> simpa [evalFourier, A006077Integral.R, A006077Integral.a,
      A006077Integral.b, A006077Integral.h] using! (by first | exact h2.symm | exact h4.symm | exact h6.symm)
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalFourier, theta]
  | add P Q hp hq => simp only [map_add, hp, hq, theta, mul_add]
  | mul_X P i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hx, theta]
    ring
theorem eval_iterate (h : Equations K) (r : ℕ) :
    evalFourier (A006077Integral.R^[r] A006077Integral.a) =
      (theta : PowerSeries K → PowerSeries K)^[r] E2 := by
  induction r with
  | zero => simp [evalFourier, A006077Integral.a]
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', zz7o h, ih]
private def depleted (p : ℕ) : PowerSeries (ZMod p) := mk fun n =>
  -2 * (A006077Split.divisorSum p (p - 2) n -
    (if p ∣ n then A006077Split.divisorSum p (p - 2) (n / p) else 0))
theorem zz1y {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (theta : PowerSeries (ZMod p) → PowerSeries (ZMod p))^[p - 2] E2 = depleted p := by
  ext n
  rw [zz7y, E2, eisenstein, depleted, coeff_mk, coeff_mk]
  by_cases hn : n = 0
  · subst n
    simp [A006077Split.divisorSum, zero_pow (by omega : p - 2 ≠ 0)]
  · rw [if_neg hn]
    push_cast
    change _ * _ * ((-24 : ZMod p) * A006077Split.divisorSum p 1 n) = _
    rw [← A006077Split.zz8a hp n]
    ring
theorem zzaw {p : ℕ} [Fact p.Prime] (hp : 3 < p) (h : Equations (ZMod p)) :
    evalFourier (A006077Integral.R^[p - 2] A006077Integral.a) = depleted p := by
  rw [eval_iterate h, zz1y hp]
end A006077Fourier
end
end

section
namespace A006077Ordinary
open PowerSeries Finset
variable {K : Type*} [CommRing K]
private noncomputable def homogeneousSeries (U V : PowerSeries K) (N : ℕ) (c : ℕ → K) :
    PowerSeries K := ∑ j ∈ range (N+1), C (c j) * (U^j * V^(N-j))
theorem zz5l (U V : PowerSeries K) (N : ℕ) (c : ℕ → K)
    (U0 : constantCoeff U = 0) (U1 : IsUnit (coeff 1 U)) (V0 : constantCoeff V = 1)
    (zero : ∀ n ≤ N, coeff n (homogeneousSeries U V N c) = 0) :
    ∀ i ≤ N, c i = 0 := by
  obtain ⟨T,hT⟩ := X_dvd_iff.mpr U0
  have unit : IsUnit (constantCoeff T) := by
    simpa [hT] using U1
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e := zero i hi
    rw [homogeneousSeries,map_sum] at e
    simp only [coeff_C_mul,hT,mul_pow,mul_assoc,coeff_X_pow_mul'] at e
    rw [sum_eq_single i] at e
    · simpa [V0] using (unit.pow i).mul_left_inj.mp
        (show c i * constantCoeff T ^ i = 0 * constantCoeff T ^ i by simpa [V0] using e)
    · intro j hj neq
      by_cases hji : j ≤ i
      · simp [ih j (by omega) (by omega)]
      · simp [hji]
    · intro z
      exact (z (mem_range.mpr (by omega))).elim
end A006077Ordinary
end

section
noncomputable section
namespace A006077Ordinary
open PowerSeries Finset A006077Fourier
variable {K : Type*} [CommRing K]
private def cusp : PowerSeries K := E4^3 - E6^2
@[simp] theorem E4_zero : constantCoeff (E4 : PowerSeries K) = 1 := by
  simp [E4,eisenstein]
@[simp] theorem E6_zero : constantCoeff (E6 : PowerSeries K) = 1 := by
  simp [E6,eisenstein]
@[simp] theorem E4_one : coeff 1 (E4 : PowerSeries K) = 240 := by
  simp [E4,eisenstein,divisorCoeff]
@[simp] theorem E6_one : coeff 1 (E6 : PowerSeries K) = -504 := by
  simp [E6,eisenstein,divisorCoeff]
@[simp] theorem cusp_zero : constantCoeff (cusp : PowerSeries K) = 0 := by simp [cusp]
@[simp] theorem cusp_one : coeff 1 (cusp : PowerSeries K) = 1728 := by
  simp [cusp,pow_succ,coeff_one_mul]
  ring
theorem unit1728 {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : 0 < r) :
    IsUnit (1728 : ZMod (p^r)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=1728) hp hr).mpr
  have pos2 := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2 < p)
  have pos3 := Nat.not_dvd_of_pos_of_lt (by decide : 0<3) hp3
  rw [show (1728:ℕ)=2^6*3^3 by decide,hp.dvd_mul]
  exact fun h => h.elim (fun j => pos2 (hp.dvd_of_dvd_pow j)) (fun j => pos3 (hp.dvd_of_dvd_pow j))
end A006077Ordinary
end
end

section
noncomputable section
namespace A006077Ordinary
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
private def red : (ZMod (p^2)) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _
private theorem zzb4 {a b : (ZMod (p^2))} (ha : red a=red b) : (p:(ZMod (p^2)))*a=p*b := by
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (a-b)
  have h : red (n:(ZMod (p^2))) = 0 := by rw [hn,map_sub,ha,sub_self]
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k,rfl⟩ := h
  have nil : (p:(ZMod (p^2)))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  rw [←sub_eq_zero,←mul_sub,←hn,Nat.cast_mul,←mul_assoc,←sq,nil,zero_mul]
private theorem zz6n (F : (PowerSeries (ZMod (p^2)))) :
    (p:(PowerSeries (ZMod (p^2)))) * expand p (Fact.out : p.Prime).ne_zero F = (p:(PowerSeries (ZMod (p^2))))*F^p := by
  let ρ := PowerSeries.map (red (p:=p))
  have frob (φ : PowerSeries (ZMod p)) : expand p (Fact.out : p.Prime).ne_zero φ = φ^p := by
    have h := MvPowerSeries.map_frobenius_expand (σ:=Unit) p (Fact.out : p.Prime).ne_zero (f:=φ)
    simpa only [Subsingleton.elim (frobenius (ZMod p) p) (RingHom.id _),MvPowerSeries.map_id,
      RingHom.id_apply,expand] using h
  have e : ρ (expand p (Fact.out : p.Prime).ne_zero F) = ρ (F^p) := by
    rw [map_pow]; exact (map_expand _ _ red F).trans (frob _)
  ext k
  rw [←map_natCast (C : (ZMod (p^2)) →+* (PowerSeries (ZMod (p^2)))) p,coeff_C_mul,coeff_C_mul]
  apply zzb4
  rw [← coeff_map, ← coeff_map]
  exact congrArg (coeff k) e
omit [Fact p.Prime] in
private theorem square_zero : (p:(PowerSeries (ZMod (p^2))))^2=0 := by
  rw [← map_natCast (C : (ZMod (p^2)) →+* (PowerSeries (ZMod (p^2)))) p,←map_pow,←Nat.cast_pow,ZMod.natCast_self,map_zero]
omit [Fact p.Prime] in
private theorem power_linear (u : (PowerSeries (ZMod (p^2)))) (n : ℕ) : (1+(p:(PowerSeries (ZMod (p^2))))*u)^n = 1+(n:(PowerSeries (ZMod (p^2))))*(p:(PowerSeries (ZMod (p^2))))*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+(p:(PowerSeries (ZMod (p^2))))*u) n,ih,Nat.cast_succ]
    linear_combination (n:(PowerSeries (ZMod (p^2))))*u^2*square_zero (p:=p)
theorem zz7m (A L L₂ C J : (PowerSeries (ZMod (p^2)))) (hA : A=L+(p:(PowerSeries (ZMod (p^2))))*C) (hL : L=1+(p:(PowerSeries (ZMod (p^2))))*J)
    (hg : L₂=expand p (Fact.out : p.Prime).ne_zero L) :
    A^p * expand p (Fact.out : p.Prime).ne_zero A = L₂ + (p:(PowerSeries (ZMod (p^2))))*L*C^p := by
  have a : A=1+(p:(PowerSeries (ZMod (p^2))))*(J+C) := by rw [hA,hL]; ring
  have au : A^p=1 := by rw [a,power_linear,←sq,square_zero,zero_mul,add_zero]
  rw [au,one_mul,hA,map_add,map_mul,map_natCast,←hg,zz6n,hL]
  linear_combination -(J*C^p)*square_zero (p:=p)
theorem zzcj (A L L₂ C J G : (PowerSeries (ZMod (p^2)))) (hA : A=L+(p:(PowerSeries (ZMod (p^2))))*C) (hL : L=1+(p:(PowerSeries (ZMod (p^2))))*J)
    (hg : L₂=expand p (Fact.out : p.Prime).ne_zero L)
    (hF : (p:(PowerSeries (ZMod (p^2))))*G=A*(A-expand p (Fact.out : p.Prime).ne_zero A)) :
    (p:(PowerSeries (ZMod (p^2))))*((A^(p-1))*G) = A^(p+1)-L₂-(p:(PowerSeries (ZMod (p^2))))*L*C^p := by
  have ppos := (Fact.out : p.Prime).one_le
  have e := zz7m A L L₂ C J hA hL hg
  calc
    _ = (A^(p-1))*((p:(PowerSeries (ZMod (p^2))))*G) := by ring
    _ = (A^p)*(A-expand p (Fact.out : p.Prime).ne_zero A) := by
      rw [hF,←mul_assoc,←pow_succ,Nat.sub_add_cancel ppos]
    _ = _ := by rw [mul_sub,←pow_succ,e]; ring
end A006077Ordinary
end
end

section
namespace A006077Ordinary
open Finset PowerSeries
variable {K S : Type*} [CommRing K] [CommRing S]
private def binaryValue (f : K →+* S) (c : ℕ → K) (n : ℕ) (x y : S) : S :=
  ∑ j ∈ range (n+1), f (c j) * (x^j*y^(n-j))
private def translate (c : ℕ → K) (n i : ℕ) : K :=
  ∑ j ∈ range (n+1), c j * (j.choose i : K)
theorem zz1f (f : K →+* S) (c : ℕ → K) (n : ℕ) (x y : S) :
    binaryValue f c n (x+y) y = binaryValue f (translate c n) n x y := by
  unfold binaryValue translate
  calc
    _ = ∑ j ∈ range (n+1), ∑ i ∈ range (n+1), (f (c j) * (j.choose i : S)) *
        (x^i*y^(n-i)) := by
      apply sum_congr rfl
      intro j hj
      have jn : j ≤ n := by simpa using hj
      rw [add_pow,sum_mul,mul_sum]
      apply Eq.trans (sum_subset (s₁:=range (j+1)) (s₂:=range (n+1)) (by gcongr) _)
      · apply sum_congr rfl
        intro i hi
        by_cases ij : i ≤ j
        · have ex : j-i+(n-j)=n-i := by omega
          rw [show f (c j) * (x ^ i * y ^ (j-i) * (j.choose i : S) * y ^ (n-j)) =
              (f (c j) * (j.choose i : S)) * (x^i*(y^(j-i)*y^(n-j))) by ring,←pow_add,ex]
        · simp [Nat.choose_eq_zero_of_lt (by omega : j < i)]
      · intro i hi hn
        simp only [mem_range] at hn
        simp [Nat.choose_eq_zero_of_lt (by omega : j < i)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      simp [map_sum,Finset.sum_mul]
theorem zz66 (f : K →+* S) (c d : ℕ → K) (n : ℕ)
    (U V : PowerSeries K) (U0 : constantCoeff U = 0) (U1 : IsUnit (coeff 1 U))
    (V0 : constantCoeff V = 1) (x y : S)
    (h : ∀ k ≤ n, coeff k (binaryValue C c n (U+V) V) =
      coeff k (binaryValue C d n (U+V) V)) :
    binaryValue f c n x y = binaryValue f d n x y := by
  simp only [zz1f] at h
  have diff : homogeneousSeries U V n (fun i => translate c n i-translate d n i) =
      binaryValue C (translate c n) n U V - binaryValue C (translate d n) n U V := by
    simp [homogeneousSeries,binaryValue,sub_mul,sum_sub_distrib]
  have z := zz5l U V n _ U0 U1 V0
      (fun k hk => by rw [diff,map_sub,h k hk,sub_self])
  calc
    _ = binaryValue f (translate c n) n (x-y) y := by
      simpa only [sub_add_cancel] using zz1f f c n (x-y) y
    _ = binaryValue f (translate d n) n (x-y) y := by
      unfold binaryValue
      apply sum_congr rfl
      intro j hj
      rw [sub_eq_zero.mp (z j (by simpa using hj))]
    _ = _ := by simpa only [sub_add_cancel] using (zz1f f d n (x-y) y).symm
end A006077Ordinary
end

section
namespace A006077Ordinary
open Finset PowerSeries
variable {K S : Type*} [CommRing K] [CommRing S]
private noncomputable def blocks (P : (MvPolynomial (Fin 2) K)) (j : ℕ) : K :=
  ∑ d ∈ P.support, if d 0 / 3 = j then MvPolynomial.coeff d P else 0
theorem zz0k (P : (MvPolynomial (Fin 2) K)) (n : ℕ)
    (hP : ∀ d ∈ P.support, 4*d 0 + 6*d 1 = 12*n)
    (f : K →+* S) (x y : S) :
    MvPolynomial.eval₂ f ![x,y] P = binaryValue f (blocks P) n (x^3) (y^2) := by
  rw [MvPolynomial.eval₂_eq,binaryValue]
  simp only [blocks,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨ha,hb,hj⟩ : d 0=3*(d 0/3) ∧ d 1=2*(n-(d 0/3)) ∧ d 0/3≤n := by
    have m := hP d hd
    omega
  rw [sum_eq_single (d 0/3)]
  · have all : ∏ i ∈ d.support, (![x,y] i)^(d i) = ∏ i : Fin 2, (![x,y] i)^(d i) := by
      apply prod_subset (subset_univ _)
      intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
    rw [all,Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,if_true,←pow_mul,←ha,←hb]
  · intro j hj hne
    simp [Ne.symm hne]
  · exact fun z => (z (mem_range.mpr (by omega))).elim
theorem zz4b {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : 0 < r)
    (n : ℕ) (P Q : MvPolynomial (Fin 2) (ZMod (p^r)))
    (hP : ∀ d ∈ P.support, 4*d 0+6*d 1=12*n)
    (hQ : ∀ d ∈ Q.support, 4*d 0+6*d 1=12*n)
    (hq : ∀ k ≤ n,
      coeff k (MvPolynomial.eval₂ C ![A006077Fourier.E4,A006077Fourier.E6] P) =
      coeff k (MvPolynomial.eval₂ C ![A006077Fourier.E4,A006077Fourier.E6] Q))
    (x y : ZMod (p^r)) :
    MvPolynomial.eval₂ (RingHom.id _) ![x,y] P = MvPolynomial.eval₂ (RingHom.id _) ![x,y] Q := by
  rw [zz0k P n hP,zz0k Q n hQ]
  apply zz66 _ _ _ _ cusp (A006077Fourier.E6^2) cusp_zero
    (by simpa using unit1728 hp hp3 hr) (by simp)
  intro k hk
  simpa only [cusp,sub_add_cancel,zz0k P n hP,zz0k Q n hQ] using hq k hk
end A006077Ordinary
end

section
noncomputable section
namespace A006077Ordinary
open MvPolynomial A006077Fourier
theorem zz0h {K : Type*} [CommRing K] (P : ModPoly K) (k : ℕ) :
    IsWeightedHomogeneous levelWeight P (k:ℤ) ↔
      ∀ d ∈ P.support, 4*d 0+6*d 1=k := by
  have eq (d : Fin 2 →₀ ℕ) : Finsupp.weight levelWeight d=(d 0:ℤ)*4+(d 1:ℤ)*6 := by
    rw [Finsupp.weight_eq_sum,Fin.sum_univ_two]
    rfl
  constructor
  · intro h d hd
    have t := h (mem_support_iff.mp hd)
    rw [eq] at t
    omega
  · intro h d hd
    rw [eq]
    have t := h d (mem_support_iff.mpr hd)
    omega
theorem zz2o {K : Type*} [CommRing K] (l : ℕ) (D : ModPoly K)
    (h : ∀ d ∈ D.support, 4*d 0+6*d 1=6*l+2) (y : K) :
    eval₂ (RingHom.id K) ![0,y] D = 0 := by
  rw [eval₂_eq]
  apply Finset.sum_eq_zero
  intro d hd
  have law := h d hd
  have nonzero : d 0 ≠ 0 := by omega
  have hp : ∏ i ∈ d.support, (![0,y] i)^(d i) = 0 := by
    apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr nonzero)
    simp [nonzero]
  simp [hp]
variable {p : ℕ} [Fact p.Prime]
private def qeval : ModPoly (ZMod (p^2)) →+* (PowerSeries (ZMod (p^2))) := eval₂Hom PowerSeries.C ![E4,E6]
theorem zz5d {l : ℕ} (split : p=6*l+1) (A D L M B : ModPoly (ZMod (p^2)))
    (hA : ∀ d ∈ A.support, 4*d 0+6*d 1=p-1) (hD : ∀ d ∈ D.support, 4*d 0+6*d 1=p+1)
    (hL : ∀ d ∈ L.support, 4*d 0+6*d 1=p-1) (hM : ∀ d ∈ M.support, 4*d 0+6*d 1=p^2-1)
    (hB : ∀ d ∈ B.support, 4*d 0+6*d 1=p-1)
    (decomp : A=L+(p:ModPoly (ZMod (p^2)))*B) (z J : (PowerSeries (ZMod (p^2)))) (hz : qeval D=qeval A*z)
    (h1 : qeval L=1+(p:(PowerSeries (ZMod (p^2))))*J)
    (h2 : qeval M=PowerSeries.expand p (Fact.out : p.Prime).ne_zero (qeval L))
    (hf : (p:(PowerSeries (ZMod (p^2))))*eval₂ (Int.castRingHom (PowerSeries (ZMod (p^2)))) ![z,E4,E6] (A006077Integral.R^[p-2] A006077Integral.a) =
      qeval A*(qeval A-PowerSeries.expand p (Fact.out : p.Prime).ne_zero (qeval A)))
    (y : (ZMod (p^2))) :
    let e := eval₂Hom (RingHom.id (ZMod (p^2))) ![0,y]
    let g := eval₂ (Int.castRingHom (ZMod (p^2))) ![0,0,y] (A006077Integral.R^[p-2] A006077Integral.a)
    (p:(ZMod (p^2)))*g*(e A)^(p-1)=(e A)^(p+1)-e M-(p:(ZMod (p^2)))*e L*(e B)^p := by
  let P := A006077Integral.R^[p-2] A006077Integral.a
  let F := clearedPoly (p-1) P A D
  let U := A^(p+1)-M-(p:ModPoly (ZMod (p^2)))*L*B^p
  have hp := (Fact.out : p.Prime).one_lt
  have small : 3<p := by omega
  have weight : IsWeightedHomogeneous ramWeight P (2*((p-1:ℕ):ℤ)) := by
    convert zz7f (p-2) using 1
    omega
  have ka := (zz0h _ _).2 hA
  have kd := (zz0h _ _).2 hD
  have kl := (zz0h _ _).2 hL
  have km := (zz0h _ _).2 hM
  have kb := (zz0h _ _).2 hB
  have dwt : ((p+1:ℕ):ℤ)=((p-1:ℕ):ℤ)+2 := by omega
  rw [dwt] at kd
  let n := l*(3*l+1)
  have pn : p^2-1=12*n := by
    have ar : p^2=12*n+1 := by dsimp [n]; rw [split]; ring
    omega
  have kw : ((p-1:ℕ):ℤ)*(((p-1:ℕ):ℤ)+2)=(12*n:ℕ) := by
    rw [←pn, Nat.cast_sub (by exact pow_pos (by omega : 0 < p) 2 : 1 ≤ p^2), Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    ring
  have wF := zzci (p-1) P weight A D ka kd
  rw [kw] at wF
  have pc : IsWeightedHomogeneous levelWeight (p:ModPoly (ZMod (p^2))) (0:ℤ) := by
    simpa using (isWeightedHomogeneous_C levelWeight (p:(ZMod (p^2))))
  have lhs := pc.mul wF
  have wl : ∀ d ∈ ((p:ModPoly (ZMod (p^2)))*F).support, 4*d 0+6*d 1=12*n :=
    (zz0h _ _).1 (by simpa [F] using lhs)
  have ws : (p+1) • ((p-1:ℕ):ℤ)=(12*n:ℕ) := by
    rw [←kw,nsmul_eq_mul]; push_cast; rw [Nat.cast_sub (by omega : 1≤p)]; ring
  have wt : 0+((p-1:ℕ):ℤ)+p • ((p-1:ℕ):ℤ)=(12*n:ℕ) := by
    rw [←ws]; simp; ring
  have w1 := ka.pow (p+1)
  rw [ws] at w1
  rw [pn] at km
  have w2 := (pc.mul kl).mul (kb.pow p)
  rw [wt] at w2
  have wu := (zz0h U (12*n)).1 ((w1.sub km).sub w2)
  have cq : qeval A=qeval L+(p:(PowerSeries (ZMod (p^2))))*qeval B := by rw [decomp,map_add,map_mul,map_natCast]
  have qF : qeval F=(qeval A)^(p-1)*eval₂ (Int.castRingHom (PowerSeries (ZMod (p^2)))) ![z,E4,E6] P :=
    zzae _ P weight A D _ _ _ _ hz
  have qr : qeval ((p:ModPoly (ZMod (p^2)))*F)=qeval U := by
    simp only [U,map_mul,map_natCast,qF,map_sub,map_pow]
    exact zzcj (qeval A) (qeval L) (qeval M) (qeval B) J _ cq h1 h2 hf
  have tr := zz4b (Fact.out : p.Prime) small (by decide : 0<2) n _ _ wl wu
    (fun j _ => congrArg (PowerSeries.coeff j) qr) 0 y
  have dz := zz2o l D (by simpa [split,Nat.add_assoc] using hD) y
  have cf := zzae (p-1) P weight A D (RingHom.id (ZMod (p^2))) 0 y 0 (by rw [dz,mul_zero])
  dsimp only
  change (p:(ZMod (p^2)))*_*(eval₂ (RingHom.id (ZMod (p^2))) ![0,y] A)^(p-1)=_
  simpa only [U,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_natCast,F,cf,mul_left_comm,mul_comm,mul_assoc,
    coe_eval₂Hom] using tr
end A006077Ordinary
end
end

section
namespace A006077Hyper
private def c (j : ℕ) : ℕ := (2*j).choose j * (3*j).choose j
private def hyperA (p : ℕ) : ℕ → ZMod p
  | 0 => 1
  | j+1 => hyperA p j * ((3*(j:ZMod p)+1)^2) *
      ((3*(j:ZMod p)+3)*(3*(j:ZMod p)+2))⁻¹
private def hyperB (p : ℕ) : ℕ → ZMod p
  | 0 => 1
  | j+1 => hyperB p j * ((3*(j:ZMod p)+2)^2) *
      ((3*(j:ZMod p)+3)*(3*(j:ZMod p)+4))⁻¹
end A006077Hyper
end

section
namespace A006077Hyper
open PowerSeries Finset
private def Aseries (p : ℕ) : PowerSeries (ZMod p) := PowerSeries.mk (hyperA p)
private def Fseries (p : ℕ) : PowerSeries (ZMod p) := PowerSeries.mk (hyperB p)
@[simp] theorem zz4p (p d : ℕ) : coeff d (Aseries p) = hyperA p d := coeff_mk _ _
@[simp] theorem zz97 (p d : ℕ) : coeff d (Fseries p) = hyperB p d := coeff_mk _ _
private theorem coeff_euler {R : Type*} [CommRing R] (u : PowerSeries R) (d : ℕ) :
    coeff d (X * derivative R u) = (d:R)*coeff d u := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
theorem zz17 (p : ℕ) [Fact p.Prime] (m : ℕ) :
    coeff m ((X * derivative (ZMod p) (Aseries p)⁻¹) * Fseries p) =
      ∑ d ∈ range (m+1), (d:ZMod p) * coeff d (Aseries p)⁻¹ * hyperB p (m-d) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_euler,zz97]
end A006077Hyper
end

section
namespace A006077Hyper
theorem c_factorial (j : ℕ) : c j * j.factorial ^ 3 = (3*j).factorial := by
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 3*j by omega)
  rw [show 2*j-j=j by omega] at h2
  rw [show 3*j-j=2*j by omega] at h3
  calc
    _ = ((3*j).choose j * j.factorial)*((2*j).choose j * j.factorial * j.factorial) := by
      unfold c
      ring
    _ = _ := by rw [h2,h3]
theorem c_step (j : ℕ) : (j+1)^2*c (j+1)=3*(3*j+1)*(3*j+2)*c j := by
  have f := c_factorial (j+1)
  rw [Nat.factorial_succ,show 3*(j+1)=3*j+2+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,←c_factorial j] at f
  apply Nat.mul_right_cancel (m:=(j+1)*j.factorial^3) (by positivity)
  calc
    _ = c (j+1)*((j+1)*j.factorial)^3 := by ring
    _ = _ := by rw [f]; ring
end A006077Hyper
end

section
namespace A006077Hyper
theorem small_ne {p s : ℕ} (pos : 0<s) (lt : s<p) : (s:ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff _ _).mp h)
theorem scale_ne {p m : ℕ} (hp : p.Prime) (split : p=3*m+1) : (27:ZMod p) ≠ 0 := by
  have big : 3 < p := by have := hp.one_lt; omega
  rw [show (27:ZMod p) = 3^3 by norm_num]
  let : Fact p.Prime := ⟨hp⟩
  exact pow_ne_zero _ (small_ne (s:=3) (by decide) big)
theorem head_ratio {p m : ℕ} (hp : p.Prime) (split : p=3*m+1) (j : ℕ) (hj : j ≤ m) :
    (c (m-j) : ZMod p) = (c m : ZMod p)*((27:ZMod p)⁻¹)^j*hyperA p j := by
  let : Fact p.Prime := ⟨hp⟩
  induction j with
  | zero => simp [hyperA]
  | succ j ih =>
    let k := m-(j+1)
    have kj : k+1=m-j := by dsimp [k]; omega
    have rel : 3*(k:ZMod p)+3*(j:ZMod p)+4=0 := by
      calc
        _ = ((3*k+3*j+4:ℕ):ZMod p) := by push_cast; rfl
        _ = (p:ZMod p) := congrArg _ (by dsimp [k]; omega)
        _ = 0 := ZMod.natCast_self p
    have u : 3*(k:ZMod p)+1= -(3*(j:ZMod p)+3) := by linear_combination rel
    have v : 3*(k:ZMod p)+2= -(3*(j:ZMod p)+2) := by linear_combination rel
    have w : 3*((k:ZMod p)+1)= -(3*(j:ZMod p)+1) := by linear_combination rel
    have step := congrArg (fun a : ℕ => (a:ZMod p)) (c_step k)
    push_cast at step
    rw [u,v,kj] at step
    have clean : 27*((3*(j:ZMod p)+3)*(3*(j:ZMod p)+2))*(c k:ZMod p) =
        (3*(j:ZMod p)+1)^2*(c (m-j):ZMod p) := by
      calc
        _ = 9*(((k:ZMod p)+1)^2*(c (m-j):ZMod p)) := by linear_combination -9*step
        _ = (3*((k:ZMod p)+1))^2*(c (m-j):ZMod p) := by ring
        _ = _ := by rw [w]; ring
    have h2 : 3*(j:ZMod p)+2≠0 := by
      have h := small_ne (p:=p) (s:=3*j+2) (by omega) (by omega)
      simpa using h
    have h3 : 3*(j:ZMod p)+3≠0 := by
      have h := small_ne (p:=p) (s:=3*j+3) (by omega) (by omega)
      simpa using h
    have den := mul_ne_zero h3 h2
    have nz := scale_ne hp split
    change (c k:ZMod p) = _
    calc
      _ = (27:ZMod p)⁻¹ * ((3*(j:ZMod p)+3)*(3*(j:ZMod p)+2))⁻¹ *
          ((3*(j:ZMod p)+1)^2*(c (m-j):ZMod p)) := by
        rw [←clean]
        calc
          _ = ((27:ZMod p)⁻¹*27)*(((3*(j:ZMod p)+3)*(3*(j:ZMod p)+2))⁻¹*
              ((3*(j:ZMod p)+3)*(3*(j:ZMod p)+2)))*(c k:ZMod p) := by
            rw [inv_mul_cancel₀ nz,inv_mul_cancel₀ den,one_mul,one_mul]
          _ = _ := by ring
      _ = _ := by rw [ih (by omega),hyperA,pow_succ]; ring
end A006077Hyper
end

section
namespace A006077Hyper
private theorem tail_dvd {p m j : ℕ} (hp : p.Prime) (hs : p=3*m+1)
    (hlo : m < j) (hhi : j ≤ 2*m) : p ∣ c j := by
  have small : j < p := by omega
  unfold c
  by_cases mid : p ≤ 2*j
  · exact dvd_mul_of_dvd_left (hp.dvd_choose (a:=j) (b:=2*j) small (by omega) mid) _
  · exact dvd_mul_of_dvd_right (hp.dvd_choose (a:=j) (b:=3*j) small (by omega) (by omega)) _
private theorem divided_step
    {p m j : ℕ} (hp : p.Prime) (hs : p=3*m+1) (hlo : m < j) (hhi : j+1 ≤ 2*m) :
    (j+1)^2*(c (j+1)/p) = 3*(3*j+1)*(3*j+2)*(c j/p) := by
  apply Nat.eq_of_mul_eq_mul_right hp.pos
  rw [Nat.mul_assoc,Nat.mul_assoc, Nat.div_mul_cancel (tail_dvd hp hs (by omega) hhi),
    Nat.div_mul_cancel (tail_dvd hp hs hlo (by omega))]
  exact c_step j
private theorem reverse_step
    {p m i : ℕ} (hp : p.Prime) (hs : p=3*m+1) (hi : i+1 < m) :
    (3*(i:ZMod p)+2)^2*((c (2*m-i)/p : ℕ):ZMod p) =
      27*(3*(i:ZMod p)+3)*(3*(i:ZMod p)+4)*((c (2*m-(i+1))/p : ℕ):ZMod p) := by
  let j := 2*m-(i+1)
  have hw : 2*m-i=j+1 := by dsimp [j]; omega
  have hj : j+1+i=2*m := by dsimp [j]; omega
  have ht : j+1 ≤ 2*m := by omega
  have hc := divided_step hp hs (j:=j) (by omega) ht
  have dc : ((j:ZMod p)+1)^2*((c (j+1)/p : ℕ):ZMod p) =
      3*(3*(j:ZMod p)+1)*(3*(j:ZMod p)+2)*((c j/p : ℕ):ZMod p) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hc
  have ij : (j:ZMod p)+1+i=2*m := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hj
  have pm : (3:ZMod p)*m+1=0 := by
    have hz : ((3*m+1:ℕ):ZMod p)=0 := by rw [← hs]; exact ZMod.natCast_self p
    exact_mod_cast hz
  have e : 3*((j:ZMod p)+1) = -(3*i+2) := by linear_combination 3*ij+2*pm
  have e1 : 3*(j:ZMod p)+1 = -(3*i+4) := by linear_combination e
  have e2 : 3*(j:ZMod p)+2 = -(3*i+3) := by linear_combination e
  rw [hw]
  change _ = 27*(3*(i:ZMod p)+3)*(3*(i:ZMod p)+4)*((c j/p : ℕ):ZMod p)
  calc
    _ = (3*((j:ZMod p)+1))^2*((c (j+1)/p : ℕ):ZMod p) := by rw [e,neg_sq]
    _ = 9*(((j:ZMod p)+1)^2*((c (j+1)/p : ℕ):ZMod p)) := by ring
    _ = _ := by rw [dc,e1,e2]; ring
private theorem nonzero_nat {p r : ℕ} (h₁ : 0 < r) (h₂ : r < p) : (r:ZMod p) ≠ 0 := by
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt h₁ h₂)
theorem tail_ratio
    {p m : ℕ} (hp : p.Prime) (hs : p=3*m+1) (i : ℕ) (hi : i < m) :
    ((c (2*m-i)/p : ℕ):ZMod p) =
    ((c (2*m)/p : ℕ):ZMod p)*((27:ZMod p)⁻¹)^i*hyperB p i := by
  let : Fact p.Prime := ⟨hp⟩
  induction i with
  | zero => simp [hyperB]
  | succ i ih =>
    have ht := reverse_step hp hs hi
    have d1 : 3*(i:ZMod p)+3 ≠ 0 := by
      exact_mod_cast nonzero_nat (p:=p) (r:=3*i+3) (by omega) (by omega)
    have d2 : 3*(i:ZMod p)+4 ≠ 0 := by
      exact_mod_cast nonzero_nat (p:=p) (r:=3*i+4) (by omega) (by omega)
    have h3 : (3:ZMod p) ≠ 0 := by
      exact_mod_cast nonzero_nat (p:=p) (r:=3) (by omega) (by omega)
    have h27 : (27:ZMod p) ≠ 0 := by
      have h := pow_ne_zero 3 h3
      norm_num1 at h
      exact h
    have hprod := mul_ne_zero (mul_ne_zero h27 d1) d2
    calc
      _ = (27*(3*(i:ZMod p)+3)*(3*(i:ZMod p)+4))⁻¹*
          ((3*(i:ZMod p)+2)^2*((c (2*m-i)/p : ℕ):ZMod p)) := by
        rw [ht,← mul_assoc,inv_mul_cancel₀ hprod,one_mul]
      _ = _ := by rw [ih (by omega),hyperB,pow_succ,mul_inv_rev,mul_inv_rev,mul_inv_rev]; ring
end A006077Hyper
end

section
namespace CLFArithmetic
open Finset
variable {p : ℕ} [Fact p.Prime]
theorem pred_choose {k : ℕ} (hk : k < p) :
    (((p-1).choose k : ℕ) : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (ZMod.natCast_eq_zero_iff _ _).2 ((Fact.out : p.Prime).dvd_choose_self (by omega) hk)
    have pp : p-1+1=p := Nat.sub_add_cancel (Fact.out : p.Prime).pos
    have pascal :=  Nat.choose_succ_succ (p-1) k
    simp only [Nat.succ_eq_add_one, pp] at pascal
    rw [pascal,Nat.cast_add,ih (by omega)] at h
    rw [pow_succ]
    linear_combination h
theorem zzck {h : ℕ} (large : p ≤ 2*h) (small : h < p) :
    (p:ℤ)^2 ∣ (4:ℤ)^h * (((2*h).choose h : ℕ) : ℤ)^2 := by
  have congr := (ZMod.natCast_eq_natCast_iff _ _ p).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*h) (k:=h))
  have lo : (2*h) % p < h := by
    rw [Nat.mod_eq_sub_mod large,Nat.mod_eq_of_lt (by omega)]; omega
  rw [Nat.mod_eq_of_lt small,Nat.choose_eq_zero_of_lt lo,zero_mul,Nat.cast_zero] at congr
  have hnat := (ZMod.natCast_eq_zero_iff _ _).1 congr
  have hz : (p:ℤ) ∣ (((2*h).choose h : ℕ):ℤ) := by exact_mod_cast hnat
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz 2) _
theorem pow_lift {m : ℕ} {w : ℤ} (h : (m:ℤ) ∣ w-1) : w^m ≡ 1 [ZMOD (m:ℤ)^2] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.2
  have t := mul_dvd_mul (dvd_geom_sum₂_self (n:=m) (x:=w) (y:=1) h) h
  rw [geom_sum₂_mul] at t
  simpa only [←sq,one_pow] using t
theorem top_power {h : ℕ} (ho : 2 < p) (half : 2*h = p-1) :
    ((4:ℤ)^h * (((2*h).choose h : ℕ):ℤ)^2)^p ≡ 1 [ZMOD (p:ℤ)^2] := by
  have two_nz : (2 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) ho ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  have four : (4:ZMod p)^h=1 := by
    rw [show (4:ZMod p) = (2:ZMod p)^2 by norm_num,←pow_mul,half,
      ZMod.pow_card_sub_one_eq_one two_nz]
  apply pow_lift
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  push_cast
  rw [four,one_mul,half,pred_choose (by omega)]
  rw [← pow_mul, mul_comm h 2, pow_mul]
  norm_num
end CLFArithmetic
end

section
namespace A006077Hyper
private theorem zz5z {p m : ℕ} (hp : p.Prime) (split : p = 3*m+1) :
    ((3*m).choose m : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have even : Even m := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    rw [Nat.even_iff]
    omega
  have h := CLFArithmetic.pred_choose (p:=p) (k:=m) (by omega)
  rwa [show p-1=3*m by omega, even.neg_one_pow] at h
theorem zz4v {p m : ℕ} (hp : p.Prime) (split : p = 3*m+1) :
    (c m : ZMod p) = ((2*m).choose m : ZMod p) := by
  simp only [c, Nat.cast_mul, zz5z hp split, mul_one]
theorem zz1i {p m : ℕ} (hp : p.Prime) (split : p = 3*m+1) :
    ((2*m).choose m : ZMod p) ≠ 0 := by
  intro h
  have div := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hfac : p ∣ (2*m).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show m≤2*m by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _
  have := hp.dvd_factorial.mp hfac
  omega
private theorem zzbb {p : ℕ} (hp : p.Prime) :
    (((2*p-2).factorial / p : ℕ) : ZMod p) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have two := hp.two_le
  have hsplit : (2*p-2).factorial =
      p * ((p-1).factorial * (p+1).ascFactorial (p-2)) := by
    calc
      _ = p.factorial * (p+1).ascFactorial (p-2) := by
        rw [Nat.factorial_mul_ascFactorial, show p+(p-2)=2*p-2 by omega]
      _ = _ := by
        have e := Nat.factorial_succ (p-1)
        rw [show p-1+1=p by omega] at e
        rw [e, mul_assoc]
  have shift (k : ℕ) : ((p+1).ascFactorial k : ZMod p) = (k.factorial : ZMod p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.ascFactorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
      simp [Nat.cast_add, Nat.add_comm]
  have w := ZMod.wilsons_lemma p
  have pred : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have e := Nat.factorial_succ (p-2)
  rw [show p-2+1=p-1 by omega] at e
  have e' := congrArg (fun k : ℕ => (k : ZMod p)) e
  simp only [Nat.cast_mul] at e'
  rw [pred, w, neg_one_mul] at e'
  have two_back : ((p-2).factorial : ZMod p) = 1 := by linear_combination e'
  rw [hsplit, Nat.mul_div_cancel_left _ hp.pos, Nat.cast_mul, shift, w, two_back, mul_one]
theorem zz9w {p m : ℕ} (hp : p.Prime) (split : p = 3*m+1) :
    ((2*m).choose m : ZMod p) * ((c (2*m) / p : ℕ) : ZMod p) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have p2 := hp.two_le
  have f := c_factorial (2*m)
  have d : p ∣ c (2*m) := by
    have dtop : p ∣ (3*(2*m)).factorial := hp.dvd_factorial.mpr (by omega)
    rw [← f] at dtop
    rcases hp.dvd_mul.mp dtop with hc | hf
    · exact hc
    · have := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hf)
      omega
  have ftail : (c (2*m) / p) * (2*m).factorial^3 = (2*p-2).factorial / p := by
    rw [show 2*p-2 = 3*(2*m) by omega, ← f, mul_comm (c (2*m)), Nat.mul_div_assoc _ d, mul_comm]
  have ht := congrArg (fun k : ℕ => (k : ZMod p)) ftail
  simp only [Nat.cast_mul, Nat.cast_pow] at ht
  rw [zzbb hp] at ht
  have b := Nat.choose_mul_factorial_mul_factorial (show m≤2*m by omega)
  rw [show 2*m-m=m by omega] at b
  have hb := congrArg (fun k : ℕ => (k : ZMod p)) b
  simp only [Nat.cast_mul] at hb
  have l := Nat.choose_mul_factorial_mul_factorial (show m≤3*m by omega)
  rw [show 3*m-m=2*m by omega] at l
  have hl := congrArg (fun k : ℕ => (k : ZMod p)) l
  simp only [Nat.cast_mul] at hl
  rw [zz5z hp split, one_mul, ←show p-1=3*m by omega, ZMod.wilsons_lemma] at hl
  calc
    _ = (((2*m).choose m : ZMod p) * ((c (2*m) / p : ℕ) : ZMod p)) *
        ((m.factorial : ZMod p) * ((2*m).factorial : ZMod p))^2 := by rw [hl]; ring
    _ = (((2*m).choose m : ZMod p) * m.factorial * m.factorial) *
        ((c (2*m) / p : ℕ) : ZMod p) * ((2*m).factorial : ZMod p)^2 := by ring
    _ = _ := by rw [hb]; linear_combination ht
end A006077Hyper
end

section
namespace A006077Hyper
open Finset PowerSeries
theorem zzbo {K : Type*} [Field K] (f : PowerSeries K) (m : ℕ)
    (f0 : coeff 0 f = 1) (g : ℕ → K)
    (recip : ∀ k ≤ m, ∑ r ∈ range (k+1), coeff r f * g (k-r) = if k=0 then 1 else 0)
    (k : ℕ) (hk : k ≤ m) : g k = coeff k f⁻¹ := by
  have unit : constantCoeff f ≠ 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,f0]; exact one_ne_zero
  have eqn (i : ℕ) :
      ∑ r ∈ range (i+1), coeff r f * coeff (i-r) f⁻¹ = if i=0 then 1 else 0 := by
    have h := congrArg (coeff (R:=K) i) (PowerSeries.mul_inv_cancel f unit)
    simpa only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_one] using h
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h := (recip k hk).trans (eqn k).symm
    rw [sum_range_succ',sum_range_succ',Nat.sub_zero,f0,one_mul,one_mul] at h
    have tail : ∑ r ∈ range k, coeff (r+1) f * g (k-(r+1)) =
        ∑ r ∈ range k, coeff (r+1) f * coeff (k-(r+1)) f⁻¹ := by
      apply sum_congr rfl
      intro r hr
      have := mem_range.mp hr
      rw [ih _ (by omega) (by omega)]
    rw [tail] at h
    exact add_left_cancel h
end A006077Hyper
end

section
namespace A006077Hyper
open PowerSeries Finset
variable {p m : ℕ} [Fact p.Prime]
theorem zzcs (split : p=3*m+1) : (27:ZMod p)^m=1 := by
  have hp : Nat.Prime p := Fact.out
  have h3 : (3:ZMod p) ≠ 0 := small_ne (s:=3) (by decide) (by have := hp.one_lt; omega)
  rw [show (27:ZMod p)=3^3 by norm_num,← pow_mul,show 3*m = p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one h3
theorem zzc5 (split : p=3*m+1) (b : ℕ → ZMod p)
    (recip : ∀ k ≤ m, ∑ r ∈ range (k+1), (c (m-r) : ZMod p)*b (k-r) = if k=0 then 1 else 0)
    (j : ℕ) (hj : j ≤ m) :
    (c m : ZMod p)*(27:ZMod p)^j*b j = coeff j (Aseries p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have h27 := scale_ne hp split
  apply zzbo (Aseries p) m (by simp [hyperA])
      (fun k => (c m : ZMod p)*(27:ZMod p)^k*b k) _ j hj
  intro k hk
  calc
    _ = (27:ZMod p)^k * ∑ r ∈ range (k+1), (c (m-r) : ZMod p)*b (k-r) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      have lt := mem_range.mp hr
      have he : (c (m-r):ZMod p)*(27:ZMod p)^r = (c m:ZMod p)*hyperA p r := by
        rw [head_ratio hp split r (by omega),inv_pow]
        field_simp
      rw [zz4p,←show r+(k-r)=k by omega,pow_add]
      rw [show r+(k-r)-r = k-r by omega]
      linear_combination -((27:ZMod p)^(k-r)*b (k-r))*he
    _ = _ := by rw [recip k hk]; split_ifs with h <;> simp [*]
theorem zz1e (split : p=3*m+1) (b : ℕ → ZMod p)
    (recip : ∀ k ≤ m, ∑ r ∈ range (k+1), (c (m-r) : ZMod p)*b (k-r) = if k=0 then 1 else 0) :
    (((2*m).choose m : ZMod p)^2) *
      (∑ d ∈ range (m+1), (3:ZMod p)*d*b d*((c (m+d)/p : ℕ):ZMod p)) =
      -3 * coeff m ((X * derivative (ZMod p) (Aseries p)⁻¹) * Fseries p) := by
  have hp : p.Prime := Fact.out
  let B : ZMod p := (2*m).choose m
  let tail : ZMod p := (c (2*m)/p : ℕ)
  have ed : B*tail = -1 := zz9w hp split
  have scale := zzcs split
  rw [zz17,mul_sum,mul_sum]
  apply sum_congr rfl
  intro d hd
  have le : d ≤ m := by exact Nat.le_of_lt_succ (mem_range.mp hd)
  by_cases z : d=0
  · simp [z]
  have invRel : B*(27:ZMod p)^d*b d = coeff d (Aseries p)⁻¹ := by
    simpa [B,zz4v hp split] using zzc5 split b recip d le
  have rt := tail_ratio hp split (m-d) (by omega)
  rw [show 2*m-(m-d) = m+d by omega] at rt
  have tailRel : (((c (m+d)/p : ℕ):ZMod p)*(27:ZMod p)^(m-d)) = tail * hyperB p (m-d) := by
    rw [rt,inv_pow]
    dsimp only [tail]
    field_simp [scale_ne hp split]
  have pw : (27:ZMod p)^d*(27:ZMod p)^(m-d)=1 := by rw [← pow_add, Nat.add_sub_of_le le,scale]
  change B^2 * (3 * (d:ZMod p) * b d * _) = -3 * _
  rw [←invRel]
  calc
    _ = 3*(d:ZMod p)*(B*(27:ZMod p)^d*b d)*(B*(((c (m+d)/p : ℕ):ZMod p)*(27:ZMod p)^(m-d))) := by
      linear_combination -(3*(d:ZMod p)*B^2*b d*(((c (m+d)/p : ℕ):ZMod p)))*pw
    _ = _ := by rw [tailRel,←mul_assoc B,ed]; ring
end A006077Hyper
end

section
namespace A006077Hyper
variable {p : ℕ} [Fact p.Prime]
private theorem zz19 {a d : ℕ}
    (h : a ∣ d) (hd : (d : ZMod p) ≠ 0) : (a : ZMod p) ≠ 0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff] at *
  exact fun ha => hd (ha.trans h)
private theorem zzbg (n d : ℕ) (hd : (d : ZMod p) ≠ 0) :
    ((((n:ℚ) / d).den : ZMod p) ≠ 0) ∧
      (((n:ℚ) / d : ℚ):ZMod p) = (n:ZMod p) / d := by
  rw [Rat.natCast_div_eq_divInt]
  constructor
  · apply zz19 _ hd
    exact_mod_cast Rat.den_dvd (n:ℤ) (d:ℤ)
  · rw [Rat.cast_divInt_of_ne_zero, Int.cast_natCast,Int.cast_natCast]
    exact_mod_cast hd
private theorem zz76 (r : ℕ) (u : ℕ → ℚ) (v : ℕ → ZMod p)
    (u0 : u 0 = 1) (v0 : v 0 = 1)
    (uq : ∀ k, u (k+1) = u k * ((3*(k:ℚ)+r+1)^2 /
      ((3*(k:ℚ)+r+2)*(3*(k:ℚ)+r+3))))
    (vq : ∀ k, v (k+1) = v k * ((3*(k:ZMod p)+r+1)^2 /
      ((3*(k:ZMod p)+r+2)*(3*(k:ZMod p)+r+3))))
    (j : ℕ) (hj : 3*j+r < p) :
    ((u j).den : ZMod p) ≠ 0 ∧ (u j : ZMod p) = v j := by
  induction j with
  | zero => simp [u0,v0]
  | succ j ih =>
    specialize ih (by omega)
    let n := (3*j+r+1)^2
    let d := (3*j+r+2)*(3*j+r+3)
    have nz : (d : ZMod p) ≠ 0 := by
      dsimp only [d]; rw [Nat.cast_mul]
      exact mul_ne_zero (small_ne (s:=3*j+r+2) (by omega) (by omega))
        (small_ne (s:=3*j+r+3) (by omega) (by omega))
    have pair := zzbg n d nz
    have uq' : u (j+1) = u j * ((n:ℚ) / d) := by
      simpa [n,d] using uq j
    have vq' : v (j+1) = v j * ((n:ZMod p) / d) := by
      simpa [n,d] using vq j
    rw [uq',vq']
    refine ⟨zz19 (Rat.mul_den_dvd _ _) ?_, ?_⟩
    · rw [Nat.cast_mul]
      exact mul_ne_zero ih.1 pair.1
    · rw [Rat.cast_mul_of_ne_zero ih.1 pair.1,ih.2,pair.2]
theorem zz8x {m : ℕ} (split : p=3*m+1) (u : ℕ → ℚ) (u0 : u 0 = 1)
    (step : ∀ k, u (k+1) = u k * (3*(k:ℚ)+1)^2 /
      ((3*(k:ℚ)+2)*(3*(k:ℚ)+3))) (j : ℕ) (hj : j ≤ m) :
    ((u j).den : ZMod p) ≠ 0 ∧ (u j : ZMod p) = hyperA p j := by
  apply zz76 0 u (hyperA p) u0 rfl _ _ j (by omega)
  · intro k
    simpa [mul_div_assoc] using step k
  · intro k
    simp [hyperA, div_eq_mul_inv]
    ring
theorem zz8w {m : ℕ} (split : p=3*m+1) (u : ℕ → ℚ) (u0 : u 0 = 1)
    (step : ∀ k, u (k+1) = u k * (3*(k:ℚ)+2)^2 /
      ((3*(k:ℚ)+3)*(3*(k:ℚ)+4))) (j : ℕ) (hj : j < m) :
    ((u j).den : ZMod p) ≠ 0 ∧ (u j : ZMod p) = hyperB p j := by
  apply zz76 1 u (hyperB p) u0 rfl _ _ j (by omega)
  · intro k
    rw [step,mul_div_assoc]
    norm_num [add_assoc]
  · intro k
    simp [hyperB, div_eq_mul_inv, add_assoc]
    ring
end A006077Hyper
end

section
namespace A006077Hyper
private def Matches (p : ℕ) [Fact p.Prime] (q : ℚ) (a : ZMod p) : Prop :=
  (q.den : ZMod p) ≠ 0 ∧ (q : ZMod p) = a
namespace Matches
variable {p : ℕ} [Fact p.Prime] {q r : ℚ} {a b : ZMod p}
private theorem nz_of_dvd {x y : ℕ} (h : x ∣ y) (hy : (y:ZMod p) ≠ 0) :
    (x:ZMod p) ≠ 0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff] at *
  exact fun hx => hy (hx.trans h)
theorem zero (p : ℕ) [Fact p.Prime] : Matches p 0 0 := by simp [Matches]
theorem one (p : ℕ) [Fact p.Prime] : Matches p 1 1 := by simp [Matches]
theorem natCast (p k : ℕ) [Fact p.Prime] : Matches p k k := by simp [Matches]
theorem add (h : Matches p q a) (k : Matches p r b) : Matches p (q+r) (a+b) := by
  refine ⟨nz_of_dvd (Rat.add_den_dvd q r) ?_, ?_⟩
  · rw [Nat.cast_mul]; exact mul_ne_zero h.1 k.1
  · rw [Rat.cast_add_of_ne_zero h.1 k.1,h.2,k.2]
theorem neg (h : Matches p q a) : Matches p (-q) (-a) := by
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · rw [Rat.cast_neg,h.2]
theorem mul (h : Matches p q a) (k : Matches p r b) : Matches p (q*r) (a*b) := by
  refine ⟨nz_of_dvd (Rat.mul_den_dvd q r) ?_, ?_⟩
  · rw [Nat.cast_mul]; exact mul_ne_zero h.1 k.1
  · rw [Rat.cast_mul_of_ne_zero h.1 k.1,h.2,k.2]
theorem sum {ι : Type*} (s : Finset ι) {q : ι → ℚ} {a : ι → ZMod p}
    (h : ∀ i ∈ s, Matches p (q i) (a i)) :
    Matches p (∑ i ∈ s, q i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Matches
end A006077Hyper
end

section
namespace A006077Hyper
open Finset PowerSeries
private theorem zz2x {K : Type*} [Field K] (f : PowerSeries K)
    (f0 : coeff 0 f = 1) (k : ℕ) :
    ∑ r ∈ range (k+1), coeff r f * coeff (k-r) f⁻¹ = if k=0 then 1 else 0 := by
  have unit : constantCoeff f ≠ 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,f0]
    exact one_ne_zero
  have h := congrArg (coeff (R:=K) k) (PowerSeries.mul_inv_cancel f unit)
  simpa only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_one] using h
private theorem zz4a {K : Type*} [Field K] (f : PowerSeries K)
    (f0 : coeff 0 f = 1) (k : ℕ) (hk : k ≠ 0) :
    coeff k f⁻¹ = -∑ r ∈ range k, coeff (r+1) f * coeff (k-(r+1)) f⁻¹ := by
  have h := zz2x f f0 k
  rw [sum_range_succ',Nat.sub_zero,f0,one_mul,if_neg hk] at h
  linear_combination h
private theorem zz3c {K : Type*} [Field K] (f : PowerSeries K)
    (f0 : coeff 0 f = 1) : coeff 0 f⁻¹ = 1 := by
  simpa [f0] using zz2x f f0 0
theorem zz0v {p m : ℕ} [Fact p.Prime] (Q : PowerSeries ℚ)
    (f : PowerSeries (ZMod p)) (Q0 : coeff 0 Q = 1) (f0 : coeff 0 f = 1)
    (match_Q : ∀ k ≤ m, Matches p (coeff k Q) (coeff k f)) (k : ℕ) (hk : k ≤ m) :
    Matches p (coeff k Q⁻¹) (coeff k f⁻¹) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      rw [zz3c Q Q0,zz3c f f0]
      exact Matches.one p
    · rw [zz4a Q Q0 k hz,zz4a f f0 k hz]
      apply Matches.neg
      apply Matches.sum
      intro r hr
      have := mem_range.mp hr
      exact (match_Q _ (by omega)).mul (ih _ (by omega) (by omega))
end A006077Hyper
end

section
namespace A006077Reduction
private def H3 : Prop :=
  let c (j : ℕ) : ℤ := ((2*j).choose j:ℤ)*((3*j).choose j:ℤ)
  ∀ p u : ℕ, p.Prime → p=3*u+1 → ∀ b : ℕ → ZMod p,
    (∀ k ≤ u, ∑ r ∈ Finset.range (k+1), (c (u-r):ZMod p)*b (k-r) =
      if k=0 then 1 else 0) →
    (∑ d ∈ Finset.range (u+1), (3:ZMod p)*d*b d*((c (u+d)/(p:ℤ):ℤ):ZMod p)) =
      (((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p)
end A006077Reduction
end

section
namespace A006077Hyper
open PowerSeries Finset
private def GaussCoefficientIdentity : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], p = 3*m+1 →
    (((2*m).choose m : ZMod p)^2) *
      (((((2*m).choose m : ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p) =
      -3 * coeff m ((X * derivative (ZMod p) (Aseries p)⁻¹) * Fseries p)
private theorem zz9q {p m : ℕ} [Fact p.Prime] (split : p=3*m+1) :
    ∃ b : ℕ → ZMod p, ∀ k ≤ m, ∑ r ∈ range (k+1), (c (m-r):ZMod p)*b (k-r) =
      if k=0 then 1 else 0 := by
  let f : PowerSeries (ZMod p) := PowerSeries.mk (fun r => (c (m-r):ZMod p))
  have hp : p.Prime := Fact.out
  have unit : constantCoeff f ≠ 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply]
    simpa [f,zz4v hp split] using zz1i hp split
  refine ⟨fun d => coeff d f⁻¹, fun k _ => ?_⟩
  have h := congrArg (coeff (R:=ZMod p) k) (PowerSeries.mul_inv_cancel f unit)
  simpa only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_one,
    f,coeff_mk] using h
private def integerC (j : ℕ) : ℤ := ((2*j).choose j:ℤ)*((3*j).choose j:ℤ)
private theorem integerC_eq (j : ℕ) : integerC j = (c j : ℤ) := by
  simp [integerC,c]
theorem zz4f : A006077Reduction.H3 ↔ GaussCoefficientIdentity := by
  constructor
  · intro H p m hp split
    obtain ⟨b, recip⟩ := zz9q split
    have val := H p m hp.out split b (by simpa only [←integerC.eq_def,integerC_eq,Int.cast_natCast] using recip)
    simp only [←integerC.eq_def,integerC_eq,←Int.natCast_ediv,Int.cast_natCast] at val
    rw [←val]
    exact zz1e split b recip
  · intro G p m hp split b recip
    let _ : Fact p.Prime := ⟨hp⟩
    simp only [←integerC.eq_def,integerC_eq,Int.cast_natCast] at recip
    simp only [←integerC.eq_def,integerC_eq,←Int.natCast_ediv,Int.cast_natCast]
    exact mul_left_cancel₀ (pow_ne_zero 2 (zz1i hp split))
      ((zz1e split b recip).trans (G p m split).symm)
end A006077Hyper
end

section
namespace A006077Hyper
open PowerSeries Finset
theorem zz2v {p m : ℕ} [Fact p.Prime] (split : p=3*m+1)
    (u v : ℕ → ℚ) (u0 : u 0 = 1) (v0 : v 0 = 1)
    (us : ∀ k, u (k+1) = u k*(3*(k:ℚ)+1)^2/((3*(k:ℚ)+2)*(3*(k:ℚ)+3)))
    (vs : ∀ k, v (k+1) = v k*(3*(k:ℚ)+2)^2/((3*(k:ℚ)+3)*(3*(k:ℚ)+4))) :
    Matches p (-3*coeff m ((X * derivative ℚ (PowerSeries.mk u)⁻¹) * PowerSeries.mk v))
      (-3*coeff m ((X * derivative (ZMod p) (Aseries p)⁻¹) * Fseries p)) := by
  apply (Matches.natCast p 3).neg.mul
  rw [zz17,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Matches.sum
  intro d hd
  rw [coeff_mk]
  have euler : coeff d (X * derivative ℚ (PowerSeries.mk u)⁻¹) = (d:ℚ)*coeff d (PowerSeries.mk u)⁻¹ := by
    cases d with
    | zero => simp
    | succ d => rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
  rw [euler]
  by_cases hz : d = 0
  · simpa [hz] using Matches.zero p
  have hd' := mem_range.mp hd
  have ai : Matches p (coeff d (PowerSeries.mk u)⁻¹) (coeff d (Aseries p)⁻¹) := by
    apply zz0v (m:=m) _ _ (by simp [u0]) (by simp [hyperA]) _ d (by omega)
    intro k hk
    simpa only [Matches,coeff_mk,zz4p] using zz8x split u u0 us k hk
  apply ((Matches.natCast p d).mul ai).mul
  exact zz8w split v v0 vs (m-d) (by omega)
theorem zz1t
    (u v : ℕ → ℚ) (u0 : u 0 = 1) (v0 : v 0 = 1)
    (us : ∀ k, u (k+1) = u k*(3*(k:ℚ)+1)^2/((3*(k:ℚ)+2)*(3*(k:ℚ)+3)))
    (vs : ∀ k, v (k+1) = v k*(3*(k:ℚ)+2)^2/((3*(k:ℚ)+3)*(3*(k:ℚ)+4))) :
    A006077Reduction.H3 ↔
      ∀ (p m : ℕ) [Fact p.Prime], p=3*m+1 →
        (((2*m).choose m : ZMod p)^2) *
          (((((2*m).choose m : ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p) =
          ((-3*coeff m ((X * derivative ℚ (PowerSeries.mk u)⁻¹) * PowerSeries.mk v) : ℚ):ZMod p) := by
  rw [zz4f]
  constructor
  · intro h p m hp split
    exact (h p m split).trans (zz2v split u v u0 v0 us vs).2.symm
  · intro h p m hp split
    exact (h p m split).trans (zz2v split u v u0 v0 us vs).2
end A006077Hyper
end

section
noncomputable section
namespace A006077Gauss
open PowerSeries
private def gaussCoeff (r : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => gaussCoeff r k * (3*(k:ℚ)+r+1)^2 /
      ((3*(k:ℚ)+r+2)*(3*(k:ℚ)+r+3))
private def A : (PowerSeries ℚ) := mk (gaussCoeff 0)
private def F : (PowerSeries ℚ) := mk (gaussCoeff 1)
private def a : (PowerSeries ℚ) := expand 3 (by decide) A
private def y : (PowerSeries ℚ) := X * expand 3 (by decide) F
private def s : (PowerSeries ℚ) := y*a⁻¹
private def solution (r : ℕ) : (PowerSeries ℚ) := X^r * expand 3 (by decide) (mk (gaussCoeff r))
private theorem zz29 (r n : ℕ) :
    coeff n (solution r) =
      if r ≤ n ∧ 3 ∣ n-r then gaussCoeff r ((n-r)/3) else 0 := by
  simp only [solution, coeff_X_pow_mul', coeff_expand, coeff_mk]
  split_ifs <;> tauto
private theorem step {r : ℕ} (hr : r ≤ 1) (n : ℕ) :
    ((n:ℚ)+2)*((n:ℚ)+3)*coeff (n+3) (solution r) =
      ((n:ℚ)+1)^2*coeff n (solution r) := by
  by_cases h : r ≤ n ∧ 3 ∣ n-r
  · obtain ⟨k,hk⟩ := h.2
    have hn : n = 3*k+r := by omega
    subst n
    rw [zz29,zz29]
    simp only [show 3*k+r+3-r=3*(k+1) by omega, Nat.add_sub_cancel,
      Nat.dvd_mul_right, and_true, show r ≤ 3*k+r+3 by omega, show r ≤ 3*k+r by omega,
      if_true,Nat.mul_div_cancel_left _ (by decide : 0<3),gaussCoeff]
    push_cast
    field_simp
  · have h' : ¬ (r ≤ n+3 ∧ 3 ∣ n+3-r) := by omega
    simp [zz29,h,h']
private theorem zza2 {r : ℕ} (hr : r ≤ 1) :
    (derivative ℚ) ((1-X^3) * (derivative ℚ) (solution r)) = X * solution r := by
  ext n
  rw [sub_mul,one_mul,map_sub, map_sub, coeff_derivative, coeff_derivative, coeff_derivative]
  rw [show X * solution r = X^1 * solution r by simp, coeff_X_pow_mul',coeff_X_pow_mul']
  cases n with
  | zero =>
    have hz : coeff 2 (solution r) = 0 := by
      rw [zz29,if_neg (by omega)]
    norm_num [hz]
  | succ n =>
    cases n with
    | zero =>
      have e := step hr 0
      norm_num at e ⊢
      linarith
    | succ n =>
      simp only [show 3 ≤ n+2+1 by omega, show 1 ≤ n+2 by omega, if_true,
        show n+2+1-3=n by omega, show n+2-1=n+1 by omega, coeff_derivative]
      have e := step hr (n+1)
      push_cast at e ⊢
      linear_combination e
theorem ode_a : (derivative ℚ) ((1-X^3)*(derivative ℚ) a) = X*a := by
  simpa [solution,a,A] using zza2 (r:=0) (by decide)
theorem ode_y : (derivative ℚ) ((1-X^3)*(derivative ℚ) y) = X*y := by
  simpa [solution,y,F] using zza2 (r:=1) (by decide)
@[simp] theorem a_zero : constantCoeff a = 1 := by
  simp [a,A,gaussCoeff]
@[simp] theorem y_zero : constantCoeff y = 0 := by simp [y]
@[simp] theorem da_zero : constantCoeff ((derivative ℚ) a) = 0 := by
  simp [←coeff_zero_eq_constantCoeff, coeff_derivative,a, coeff_expand]
@[simp] theorem dy_zero : constantCoeff ((derivative ℚ) y) = 1 := by
  simp [y,Derivation.leibniz,smul_eq_mul,F,gaussCoeff]
theorem wronskian : (1-X^3)*(a*(derivative ℚ) y-y*(derivative ℚ) a)=1 := by
  rw [show (1-X^3)*(a*(derivative ℚ) y-y*(derivative ℚ) a) = a*((1-X^3)*(derivative ℚ) y) - y*((1-X^3)*(derivative ℚ) a) by ring]
  apply derivative.ext
  · rw [map_sub,Derivation.leibniz _ a _,Derivation.leibniz _ y _,ode_y,ode_a,derivative_one]
    simp only [smul_eq_mul]
    ring
  · simp
theorem zz1b : (derivative ℚ) s * ((1-X^3)*a^2)=1 := by
  have ai : a*a⁻¹=1 := PowerSeries.mul_inv_cancel a (by simp)
  have sq : (a*a⁻¹)^2=1 := by rw [ai,one_pow]
  rw [s,Derivation.leibniz,smul_eq_mul,derivative_inv']
  linear_combination wronskian + ((1-X^3)*a*(derivative ℚ) y)*(ai) - ((1-X^3)*y*(derivative ℚ) a)*sq
end A006077Gauss
end
end

section
namespace A006077Hyper
open PowerSeries A006077Gauss
private theorem head_step (k : ℕ) :
    gaussCoeff 0 (k+1) = gaussCoeff 0 k * (3*(k:ℚ)+1)^2 /
      ((3*(k:ℚ)+2)*(3*(k:ℚ)+3)) := by
  simp [gaussCoeff]
private theorem tail_step (k : ℕ) :
    gaussCoeff 1 (k+1) = gaussCoeff 1 k * (3*(k:ℚ)+2)^2 /
      ((3*(k:ℚ)+3)*(3*(k:ℚ)+4)) := by
  simp only [gaussCoeff,Nat.cast_one]
  ring_nf
theorem zz1z : A006077Reduction.H3 ↔
    ∀ (p m : ℕ) [Fact p.Prime], p=3*m+1 →
      (((2*m).choose m : ZMod p)^2) *
        (((((2*m).choose m : ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p) =
        ((-3*coeff m ((X * derivative ℚ A⁻¹) * F) : ℚ):ZMod p) :=
  zz1t _ _ rfl rfl head_step tail_step
end A006077Hyper
end

section
namespace A006077Gauss
open PowerSeries
private theorem euler_coeff (f : (PowerSeries ℚ)) (n : ℕ) :
    coeff n (X * (derivative ℚ) f) = (n:ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,coeff_derivative]
    push_cast
    ring
private theorem euler_cubic (f : (PowerSeries ℚ)) : X * (derivative ℚ) ((expand 3 (by decide)) f) = C (3:ℚ) * (expand 3 (by decide)) (X * (derivative ℚ) f) := by
  ext n
  rw [euler_coeff,coeff_C_mul]
  by_cases h : 3 ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [coeff_expand_mul,coeff_expand_mul,euler_coeff]
    push_cast
    ring
  · rw [coeff_expand_of_not_dvd _ _ _ h,coeff_expand_of_not_dvd _ _ _ h]
    simp
private theorem zz9p : (expand 3 (by decide)) A⁻¹ = a⁻¹ := by
  have up : A*A⁻¹=1 := PowerSeries.mul_inv_cancel A (by simp [A,gaussCoeff])
  have down : a*a⁻¹=1 := PowerSeries.mul_inv_cancel a (by simp)
  have other : a * (expand 3 (by decide)) A⁻¹ = 1 := by rw [a,←map_mul,up,map_one]
  calc
    _ = (a⁻¹*a) * (expand 3 (by decide)) A⁻¹ := by rw [mul_comm a⁻¹,down,one_mul]
    _ = a⁻¹ := by rw [mul_assoc,other,mul_one]
theorem zz4y (m : ℕ) :
    -3 * coeff m ((X * (derivative ℚ) A⁻¹)*F) = coeff (3*m) (s * (derivative ℚ) a * a⁻¹) := by
  calc
    _ = coeff (3*m) (-(C (3:ℚ) * (expand 3 (by decide)) ((X * (derivative ℚ) A⁻¹)*F))) := by
      rw [map_neg,coeff_C_mul,coeff_expand_mul]
      ring
    _ = _ := by
      congr 1
      rw [map_mul,←mul_assoc,←euler_cubic,zz9p,derivative_inv',s,y]
      ring
end A006077Gauss
end

section
noncomputable section
namespace A006077Gauss
open PowerSeries
private def parameterD : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) := ((1-X^3)*a^2 : (PowerSeries ℚ)) • (derivative ℚ)
private def b : (PowerSeries ℚ) := X*a
private def h : (PowerSeries ℚ) := a*((1-X^3)*(derivative ℚ) a)
theorem parameterD_a : parameterD a = a*h := by
  simp only [parameterD, Derivation.smul_apply, smul_eq_mul, h]
  ring
theorem parameterD_b : parameterD b = b*h + a^3-b^3 := by
  simp only [parameterD, b, h, Derivation.smul_apply, Derivation.leibniz, derivative_X,
    smul_eq_mul, mul_one]
  ring
theorem parameterD_h : parameterD h = h^2+b*(a^3-b^3) := by
  change ((1-X^3)*a^2) * (derivative ℚ) (a*((1-X^3)*(derivative ℚ) a)) = _
  rw [Derivation.leibniz, ode_a]
  simp only [h, b, smul_eq_mul]
  ring
end A006077Gauss
end
end

section
namespace A006077Hyper
open PowerSeries A006077Gauss
theorem zz1q :
    s * derivative ℚ a * a⁻¹ = s * h * derivative ℚ s := by
  have ai : a*a⁻¹ = 1 := PowerSeries.mul_inv_cancel a (by simp)
  calc
    _ = (s * derivative ℚ a * a⁻¹) * (derivative ℚ s * ((1-X^3)*a^2)) := by
      rw [zz1b,mul_one]
    _ = s*(a*((1-X^3)*derivative ℚ a))*derivative ℚ s*(a*a⁻¹) := by ring
    _ = _ := by rw [ai,mul_one]; rfl
theorem zz1c : A006077Reduction.H3 ↔
    ∀ (p m : ℕ) [Fact p.Prime], p=3*m+1 →
      (((2*m).choose m : ZMod p)^2) *
        (((((2*m).choose m : ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p) =
        ((coeff (p-1) (s*h*derivative ℚ s) : ℚ):ZMod p) := by
  rw [zz1z]
  constructor
  · intro g p m hp split
    rw [show p-1=3*m by omega, ←zz1q,←zz4y]
    simpa only [show p-1=3*m by omega] using g p m split
  · intro g p m hp split
    rw [zz4y,zz1q,show 3*m=p-1 by omega]
    exact g p m split
end A006077Hyper
end

section
noncomputable section
namespace A006077Ramanujan
open MvPolynomial
private abbrev P := MvPolynomial (Fin 3) ℚ
private abbrev a : P := X 0
private abbrev b : P := X 1
private abbrev h : P := X 2
private abbrev z : P := a^3-b^3
private def D : Derivation ℚ P P :=
  mkDerivation ℚ ![a*h, b*h+z, h^2+b*z]
private def R : Derivation ℚ P P :=
  mkDerivation ℚ ![a^2-b, 4*(a*b-h), 6*(a*h-b^2)]
private theorem chain (F G : Derivation ℚ P P) (f : Fin 3 → P)
    (hx : ∀ i, F (f i) = aeval f (G (X i))) (u : P) :
    F (aeval f u) = aeval f (G u) := by
  induction u using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | mul_X u i hu =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hu, hx, map_add]
private def x4 (s : ℤ) : P := 4*h + (s:P)*b^2
private def y16 (s : ℤ) : P := (s:P)^2*b^4 - (16+8*(s:P))*b*z
private def z64 (s : ℤ) : P := (s:P)*b^2*y16 s -
  z*(4*(s:P)^2*b^3-(16+8*(s:P))*(a^3-4*b^3))
private def scaled (s : ℤ) : Fin 3 → P := ![x4 s, y16 s, z64 s]
@[simp] private theorem v0 {T : Type*} (x y z : T) : ![x,y,z] (0:Fin 3) = x := rfl
@[simp] private theorem v1 {T : Type*} (x y z : T) : ![x,y,z] (1:Fin 3) = y := rfl
@[simp] private theorem v2 {T : Type*} (x y z : T) : ![x,y,z] (2:Fin 3) = z := rfl
private theorem DX0 : D a = a*h := by simp [a,D]
private theorem DX1 : D b = b*h+z := by simp [b,D]
private theorem DX2 : D h = h^2+b*z := by simp [h,D]
set_option maxHeartbeats 1600000 in
private theorem scaled_diff {s : ℤ} (hs : s = -1 ∨ s = -3) (i : Fin 3) :
    4 * D (scaled s i) = aeval (scaled s) (R (X i)) := by
  have dn2 : D (2:P) = 0 := D.map_natCast 2
  have dn3 : D (3:P) = 0 := D.map_natCast 3
  have dn4 : D (4:P) = 0 := D.map_natCast 4
  have dn8 : D (8:P) = 0 := D.map_natCast 8
  have dn9 : D (9:P) = 0 := D.map_natCast 9
  have dn36 : D (36:P) = 0 := D.map_natCast 36
  have dn16 : D (16:P) = 0 := D.map_natCast 16
  rcases hs with rfl | rfl <;> fin_cases i <;>
    simp only [R, mkDerivation_X, scaled, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, x4,y16,z64,z, map_sub,map_add,map_mul,map_pow,
      a,b,h,aeval_X,map_ofNat]
  all_goals
    norm_num [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      dn2,dn3,dn4,dn8,dn9,dn16,dn36,map_ofNat,
      DX0,DX1,DX2, z,a,b,h]
  all_goals ring
theorem zz86 {s : ℤ} (hs : s = -1 ∨ s = -3) (u : P) :
    4 * D (aeval (scaled s) u) = aeval (scaled s) (R u) := by
  exact chain ((4:P) • D) R (scaled s) (scaled_diff hs) u
private def dilate (c : ℚ) : Fin 3 → P :=
  ![C c*a, (C c)^2*b, (C c)^3*h]
private theorem dilation (c : ℚ) (u : P) :
    C c * R (aeval (dilate c) u) = aeval (dilate c) (R u) := by
  apply chain ((C c:P) • R) R (dilate c) _ u
  have hc : R (C c) = 0 := R.map_algebraMap c
  have rx : R a=a^2-b := by simp [R,a]
  have ry : R b=4*(a*b-h) := by simp [R,b]
  have rz : R h=6*(a*h-b^2) := by simp [R,h]
  have rX (i : Fin 3) : R (X i) = ![a^2-b,4*(a*b-h),6*(a*h-b^2)] i := mkDerivation_X ℚ _ i
  intro i
  fin_cases i <;>
    norm_num [dilate, Derivation.smul_apply, smul_eq_mul, nsmul_eq_mul,
      Derivation.leibniz, Derivation.leibniz_pow, hc,rx,ry,rz,rX,
      a,b,h,map_ofNat]
  all_goals ring
private def embedding (s : ℤ) : P →ₐ[ℚ] P :=
  (aeval (scaled s)).comp (aeval (dilate (1/4)))
theorem intertwines {s : ℤ} (hs : s = -1 ∨ s = -3) (u : P) :
    D (embedding s u) = embedding s (R u) := by
  change D ((aeval (scaled s)) ((aeval (dilate (1/4))) u)) = _
  have co : (C (1/4:ℚ):P) * 4 = 1 := by
    have hq := congrArg (C : ℚ →+* P) (show (1/4:ℚ)*4=1 by norm_num)
    simpa only [map_mul,map_one,map_ofNat] using hq
  calc
    _ = C (1/4:ℚ) * (4*D (aeval (scaled s) (aeval (dilate (1/4)) u))) := by
      rw [← mul_assoc,co,one_mul]
    _ = C (1/4:ℚ) * aeval (scaled s) (R (aeval (dilate (1/4)) u)) := by
      rw [zz86 hs]
    _ = aeval (scaled s) (C (1/4:ℚ) * R (aeval (dilate (1/4)) u)) := by
      rw [map_mul,aeval_C]
      rfl
    _ = _ := by rw [dilation]; rfl
theorem zz2y {s : ℤ} (hs : s = -1 ∨ s = -3) (k : ℕ) (u : P) :
    (D : P → P)^[k] (embedding s u) = embedding s ((R : P → P)^[k] u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,intertwines hs,Function.iterate_succ_apply']
private def signs : Fin 3 → P := ![-a,b,-h]
private def flip : P →ₐ[ℚ] P := aeval signs
private theorem flip_R (u : P) : flip (R u) = -R (flip u) := by
  symm
  apply chain (-R) R signs _ u
  intro i
  fin_cases i <;> norm_num [signs,R,a,b,h,mkDerivation_X,map_ofNat]
  all_goals ring
private theorem flip_RR (u : P) : flip (R (R u)) = R (R (flip u)) := by
  rw [flip_R,flip_R,map_neg,neg_neg]
private theorem flip_odd (k : ℕ) :
    flip ((R : P → P)^[2*k+1] a) = (R : P → P)^[2*k+1] a := by
  induction k with
  | zero =>
    simp only [mul_zero,zero_add,Function.iterate_one]
    rw [flip_R]
    have hflip : flip a = -a := by simp [flip,signs,a]
    rw [hflip,map_neg,neg_neg]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega]
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',flip_RR,ih]
private theorem eval_flip (w : ℚ) (u : P) :
    aeval ![0,0,w] (flip u) = aeval ![0,0,-w] u := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [flip]
  | add u v hu hv => simp only [map_add,hu,hv]
  | mul_X u i hu =>
    simp only [map_mul,aeval_X,hu]
    congr 1
    fin_cases i <;> simp [flip,signs,a,b,h]
theorem opposite_z (k : ℕ) (w : ℚ) :
    aeval ![0,0,-w] ((R : P → P)^[2*k+1] a) =
    aeval ![0,0,w] ((R : P → P)^[2*k+1] a) := by
  rw [← eval_flip,flip_odd]
private theorem zz75 {s : ℤ} (hs : s = -1 ∨ s = -3) (u : P) :
    aeval ![(1:ℚ),0,0] (embedding s u) = aeval ![0,0,(2+(s:ℚ))/8] u := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [embedding]
  | add u v hu hv => simp only [map_add,hu,hv]
  | mul_X u i hu =>
    simp only [map_mul,hu,aeval_X]
    congr 1
    rcases hs with rfl | rfl <;> fin_cases i <;>
      norm_num [embedding, scaled, dilate, x4,y16,z64,z,a,b,h,AlgHom.comp_apply]
private lemma zz9y (s : ℤ) : 4 * embedding s a = x4 s := by
  have co : (4:P) * C (1/4:ℚ) = 1 := by
    have hc := congrArg (C : ℚ →+* P) (show (4:ℚ)*(1/4)=1 by norm_num)
    simpa only [map_mul,map_one,map_ofNat] using hc
  change 4*(aeval (scaled s) (aeval (dilate (1/4)) (X 0))) = _
  simp only [aeval_X,dilate,v0,map_mul,aeval_C,scaled]
  change 4 * (C (1/4:ℚ)*x4 s)=_
  rw [←mul_assoc,co,one_mul]
private theorem local_linear (k : ℕ) :
    2*((D : P → P)^[k] h) =
      3*((D : P → P)^[k] (embedding (-1) a)) - ((D : P → P)^[k] (embedding (-3) a)) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have h₁ := zz9y (-1)
    have h₃ := zz9y (-3)
    norm_num [x4] at h₁ h₃
    apply mul_left_cancel₀ (by norm_num : (4:P) ≠ 0)
    linear_combination h₃ - 3*h₁
  | succ k ih =>
    have h2 : D (2:P) = 0 := D.map_natCast 2
    have h3 : D (3:P) = 0 := D.map_natCast 3
    have hh := congrArg D ih
    simpa only [Function.iterate_succ_apply',map_sub,Derivation.leibniz,
      smul_eq_mul,h2,h3,mul_zero,add_zero] using hh
theorem zz8b (k : ℕ) :
    aeval ![(1:ℚ),0,0] ((D : P → P)^[2*k+1] h) =
      aeval ![0,0,(1/8:ℚ)] ((R : P → P)^[2*k+1] a) := by
  have hh := congrArg (aeval ![(1:ℚ),0,0] : P →ₐ[ℚ] ℚ) (local_linear (2*k+1))
  simp only [map_sub,map_mul,map_ofNat,
    zz2y (s:=-1) (Or.inl rfl),zz2y (s:=-3) (Or.inr rfl),
    zz75 (s:=-1) (Or.inl rfl),zz75 (s:=-3) (Or.inr rfl)] at hh
  norm_num1 at hh
  have sign := opposite_z k (1/8)
  norm_num1 at sign
  rw [sign] at hh
  linarith
end A006077Ramanujan
end
end

section
noncomputable section
namespace A006077Gauss
open MvPolynomial
open scoped Matrix
private def coordinate : Fin 3 → (PowerSeries ℚ) := ![a,b,h]
theorem zz7q (u : (A006077Ramanujan.P)) :
    parameterD (aeval coordinate u) = aeval coordinate (A006077Ramanujan.D u) := by
  have hx (i : Fin 3) : parameterD (coordinate i) =
      aeval coordinate (A006077Ramanujan.D (X i)) := by
    fin_cases i
    · simpa [coordinate,A006077Ramanujan.D, A006077Ramanujan.a,A006077Ramanujan.h]
        using parameterD_a
    · simpa [coordinate,A006077Ramanujan.D,A006077Ramanujan.a,A006077Ramanujan.b,
        A006077Ramanujan.h,A006077Ramanujan.z,sub_eq_add_neg,add_assoc] using parameterD_b
    · simpa [coordinate,A006077Ramanujan.D,A006077Ramanujan.a,A006077Ramanujan.b,
        A006077Ramanujan.h,A006077Ramanujan.z] using parameterD_h
  induction u using MvPolynomial.induction_on with
  | C c => simp [parameterD, Derivation.smul_apply, smul_eq_mul]
  | add u v hu hv => simp only [map_add,hu,hv]
  | mul_X u i hu => simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,hu,hx,map_add]
theorem zzca (n : ℕ) (u : (A006077Ramanujan.P)) :
    (parameterD : (PowerSeries ℚ) → (PowerSeries ℚ))^[n] (aeval coordinate u) =
      aeval coordinate ((A006077Ramanujan.D : (A006077Ramanujan.P) → (A006077Ramanujan.P))^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,zz7q]
theorem zz7v (u : (A006077Ramanujan.P)) :
    PowerSeries.constantCoeff (aeval coordinate u) = aeval ![(1:ℚ),0,0] u := by
  induction u using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | mul_X u i hu =>
    simp only [map_mul,aeval_X,hu]
    congr 1
    fin_cases i <;> simp [coordinate,b,h]
theorem zz41 (k : ℕ) :
    PowerSeries.constantCoeff ((parameterD : (PowerSeries ℚ) → (PowerSeries ℚ))^[2*k+1] h) =
    aeval ![0,0,(1/8:ℚ)] ((A006077Ramanujan.R : (A006077Ramanujan.P) → (A006077Ramanujan.P))^[2*k+1] A006077Ramanujan.a) := by
  have hcoord : aeval coordinate A006077Ramanujan.h = h := by simp [coordinate,A006077Ramanujan.h]
  rw [←hcoord,zzca,zz7v,A006077Ramanujan.zz8b]
end A006077Gauss
end
end

section
noncomputable section
namespace A006077Gauss
open PowerSeries
theorem s_zero : constantCoeff s = 0 := by simp [s]
theorem s_one : coeff 1 s = 1 := by
  have e := congrArg constantCoeff zz1b
  simp only [map_mul,map_sub,map_pow,constantCoeff_one,constantCoeff_X,zero_pow (by decide : 3 ≠ 0),sub_zero,a_zero,one_pow,mul_one] at e
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_derivative] at e
  simpa using e
theorem has_s : HasSubst s := .of_constantCoeff_zero' s_zero
private def inverseParam : (PowerSeries ℚ) := s.substInvOfIsUnit (s_one ▸ isUnit_one)
theorem inverse_left : inverseParam.subst s = X :=
  subst_substInvOfIsUnit_left s s_zero _
private def logSlope : (PowerSeries ℚ) := h.subst inverseParam
theorem zz3u : logSlope.subst s = h := by
  have hi : HasSubst inverseParam := .of_constantCoeff_zero' (constantCoeff_substInvOfIsUnit _ _)
  rw [logSlope,subst_comp_subst_apply hi has_s,inverse_left]
  exact PowerSeries.X_subst h
theorem zz4j (f : (PowerSeries ℚ)) :
    parameterD (f.subst s) = ((derivative ℚ) f).subst s := by
  change ((1-X^3)*a^2) * (derivative ℚ) (f.subst s) = _
  rw [derivative_subst has_s]
  calc
    _ = ((derivative ℚ) f).subst s * ((derivative ℚ) s * ((1-X^3)*a^2)) := by ring
    _ = _ := by rw [zz1b,mul_one]
theorem zz9h (f : (PowerSeries ℚ)) (k : ℕ) :
    (parameterD : (PowerSeries ℚ) → (PowerSeries ℚ))^[k] (f.subst s) = (((derivative ℚ) : (PowerSeries ℚ) → (PowerSeries ℚ))^[k] f).subst s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,zz4j]
theorem zzay (f : (PowerSeries ℚ)) : constantCoeff (f.subst s) = constantCoeff f := by
  have hz : constantCoeff (f-C (constantCoeff f))=0 := by simp
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr hz
  have he : f=C (constantCoeff f)+X*q := by rw [←hq]; ring
  calc
    _ = constantCoeff ((C (constantCoeff f)+X*q).subst s) := congrArg (fun v => constantCoeff (v.subst s)) he
    _ = _ := by rw [subst_add has_s,subst_mul has_s,subst_X has_s,subst_C,map_add,map_mul,s_zero]; change constantCoeff (C (constantCoeff f)) + 0 * _ = _; simp
theorem zz8e (k : ℕ) :
    (k.factorial : ℚ)*coeff k logSlope = constantCoeff ((parameterD : (PowerSeries ℚ) → (PowerSeries ℚ))^[k] h) := by
  rw [←zz3u,zz9h,zzay,←coeff_zero_eq_constantCoeff_apply,
    coeff_iterate_derivative]
  simp
theorem zz57 (k : ℕ) :
    ((2*k+1).factorial:ℚ)*coeff (2*k+1) logSlope =
      MvPolynomial.aeval ![0,0,(1/8:ℚ)] ((A006077Ramanujan.R : A006077Ramanujan.P → _)^[2*k+1] A006077Ramanujan.a) := by
  rw [zz8e,zz41]
end A006077Gauss
end
end

section
namespace A006077Cartier
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
private theorem zz3e (f : PowerSeries (ZMod p)) :
    coeff (p-1) (derivative (ZMod p) f) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [coeff_derivative,← Nat.cast_one (R:=ZMod p),← Nat.cast_add,
    show p-1+1=p by omega,ZMod.natCast_self,mul_zero]
theorem zzc6 (G S : PowerSeries (ZMod p))
    (s0 : constantCoeff S = 0) (s1 : coeff 1 S = 1) :
    coeff (p-1) (G.subst S * derivative (ZMod p) S) = coeff (p-1) G := by
  have hp := (Fact.out : p.Prime).pos
  have hs : HasSubst S := by simp [HasSubst,← PowerSeries.constantCoeff.eq_def,s0]
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr s0
  have u0 : constantCoeff U = 1 := by
    rw [hU] at s1
    have hh := coeff_X_pow_mul U 1 0
    simp only [pow_one,zero_add,coeff_zero_eq_constantCoeff_apply] at hh
    exact hh.symm.trans s1
  let Q : PowerSeries (ZMod p) := mk fun n => coeff (n-1) G / (n : ZMod p)
  let d := derivative (ZMod p)
  let g := coeff (p-1) G
  have jet : X^p ∣ G - d Q - C g * X^(p-1) := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [map_sub,map_sub,coeff_C_mul_X_pow]
    by_cases he : n = p-1
    · subst n
      simp [d,g,zz3e]
    · have nz : ((n+1:ℕ) : ZMod p) ≠ 0 := by
        rw [ne_eq,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simp only [d,coeff_derivative,Q,coeff_mk,Nat.add_sub_cancel,if_neg he,sub_zero,Nat.cast_add_one] at *
      field_simp
      ring
  obtain ⟨V,hV⟩ := jet
  have resV : coeff (p-1) ((X^p * V : PowerSeries (ZMod p)).subst S * d S) = 0 := by
    rw [subst_mul hs,subst_pow hs,subst_X hs,hU,mul_pow]
    rw [mul_assoc,mul_assoc,coeff_X_pow_mul',if_neg (by omega)]
  have resQ : coeff (p-1) ((d Q).subst S * d S) = 0 := by
    rw [← derivative_subst hs]
    exact zz3e _
  have resX : coeff (p-1) ((C g * X^(p-1) : PowerSeries (ZMod p)).subst S * d S) = g := by
    rw [subst_mul hs,subst_C,subst_pow hs,subst_X hs]
    change coeff (p-1) (C g * S^(p-1) * d S) = g
    rw [mul_assoc,coeff_C_mul,hU,mul_pow,mul_assoc,coeff_X_pow_mul']
    simp only [le_refl,if_true,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,u0,one_pow,one_mul]
    have cc : constantCoeff (d (X*U)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
      simpa [hU] using s1
    rw [cc,mul_one]
  have he : G = d Q + C g * X^(p-1) + X^p * V := by rw [← hV]; ring
  rw [he,subst_add hs,subst_add hs,add_mul,add_mul,map_add,map_add,resQ,resX,resV]
  change 0 + g + 0 = _
  rw [zero_add,add_zero]
  exact congrArg (coeff (p-1)) he
theorem zzbj (H S : PowerSeries (ZMod p))
    (s0 : constantCoeff S = 0) (s1 : coeff 1 S = 1) :
    coeff (p-1) (S * H.subst S * derivative (ZMod p) S) = coeff (p-2) H := by
  have hp := (Fact.out : p.Prime).two_le
  have hs : HasSubst S := by simp [HasSubst,← PowerSeries.constantCoeff.eq_def,s0]
  have he := zzc6 (X*H) S s0 s1
  rw [subst_mul hs,subst_X hs] at he
  rw [he]
  calc coeff (p-1) (X*H) = coeff ((p-2)+1) (X^1*H) := by rw [pow_one,show p-2+1=p-1 by omega]
       _ = _ := coeff_X_pow_mul H 1 (p-2)
end A006077Cartier
end

section
namespace A006077Cartier
open PowerSeries A006077Hyper
variable {p : ℕ} [Fact p.Prime]
theorem jet_mul {A B : PowerSeries ℚ} {a b : PowerSeries (ZMod p)} {n : ℕ}
    (ha : ∀ i ≤ n, Matches p (coeff i A) (coeff i a))
    (hb : ∀ i ≤ n, Matches p (coeff i B) (coeff i b)) :
    Matches p (coeff n (A * B)) (coeff n (a * b)) := by
  rw [coeff_mul, coeff_mul]
  apply Matches.sum
  intro ij hij
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  exact (ha ij.1 (by omega)).mul (hb ij.2 (by omega))
theorem jet_pow {S : PowerSeries ℚ} {s : PowerSeries (ZMod p)} {n : ℕ}
    (hs : ∀ i ≤ n, Matches p (coeff i S) (coeff i s)) (k : ℕ) :
    Matches p (coeff n (S ^ k)) (coeff n (s ^ k)) := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simpa [hn] using Matches.one p
    · simpa [coeff_one, hn] using Matches.zero p
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact jet_mul (fun i hi => ih (fun j hj => hs j (hj.trans hi))) hs
theorem subst_sum {K : Type*} [Field K] (S G : PowerSeries K)
    (s0 : constantCoeff S = 0) (n : ℕ) :
    coeff n (G.subst S) = ∑ k ∈ Finset.range (n + 1), coeff k G * coeff n (S ^ k) := by
  have hS : HasSubst S := by simp [HasSubst, ← PowerSeries.constantCoeff.eq_def, s0]
  rw [coeff_subst' hS]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra! ho
  obtain ⟨U, hU⟩ := X_dvd_iff.mpr s0
  rw [Function.mem_support, hU, mul_pow, coeff_X_pow_mul', if_neg (by omega), mul_zero] at hk
  exact hk rfl
theorem jet_subst {S G : PowerSeries ℚ} {s g : PowerSeries (ZMod p)} {n : ℕ}
    (s0 : constantCoeff S = 0) (t0 : constantCoeff s = 0)
    (hs : ∀ i ≤ n, Matches p (coeff i S) (coeff i s))
    (hg : ∀ i ≤ n, Matches p (coeff i G) (coeff i g)) :
    Matches p (coeff n (G.subst S)) (coeff n (g.subst s)) := by
  rw [subst_sum S G s0, subst_sum s g t0]
  apply Matches.sum
  intro k hk
  exact (hg k (by simpa using hk)).mul (jet_pow hs k)
theorem zz36 (S G : PowerSeries ℚ) (s g : PowerSeries (ZMod p))
    (s0 : constantCoeff S = 0) (t0 : constantCoeff s = 0) (t1 : coeff 1 s = 1)
    (hs : ∀ i ≤ p - 1, Matches p (coeff i S) (coeff i s))
    (hg : ∀ i ≤ p - 2, Matches p (coeff i G) (coeff i g)) :
    Matches p (coeff (p - 1) (S * G.subst S * derivative ℚ S)) (coeff (p - 2) g) := by
  rw [← zzbj g s t0 t1, mul_assoc, mul_assoc, coeff_mul, coeff_mul]
  apply Matches.sum
  intro ij hij
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hz : ij.1 = 0
  · simpa [hz, coeff_zero_eq_constantCoeff_apply, s0, t0] using Matches.zero p
  apply (hs ij.1 (by omega)).mul
  apply jet_mul
  · intro k hk
    exact jet_subst s0 t0 (fun i hi => hs i (by omega)) (fun i hi => hg i (by omega))
  · intro k hk
    rw [coeff_derivative, coeff_derivative]
    simpa using (hs (k + 1) (by omega)).mul (Matches.natCast p (k + 1))
theorem zz3z (S G : PowerSeries ℚ)
    (s0 : constantCoeff S = 0) (s1 : coeff 1 S = 1)
    (hs : ∀ i ≤ p - 1, ((coeff i S).den : ZMod p) ≠ 0)
    (hg : ∀ i ≤ p - 2, ((coeff i G).den : ZMod p) ≠ 0) :
    Matches p (coeff (p - 1) (S * G.subst S * derivative ℚ S)) ((coeff (p - 2) G : ℚ) : ZMod p) := by
  let s : PowerSeries (ZMod p) := mk fun i => ((coeff i S : ℚ) : ZMod p)
  let g : PowerSeries (ZMod p) := mk fun i => ((coeff i G : ℚ) : ZMod p)
  have t0 : constantCoeff s = 0 := by simp [s, s0]
  have t1 : coeff 1 s = 1 := by simp [s, s1]
  simpa only [g, coeff_mk] using zz36 S G s g s0 t0 t1
    (fun i hi => ⟨hs i hi, by simp [s]⟩) (fun i hi => ⟨hg i hi, by simp [g]⟩)
end A006077Cartier
end

section
namespace A006077Cartier
open PowerSeries A006077Hyper
variable {p : ℕ} [Fact p.Prime]
private theorem leading_power (S : PowerSeries ℚ) (s0 : constantCoeff S = 0)
    (s1 : coeff 1 S = 1) (k : ℕ) : coeff k (S ^ k) = 1 := by
  obtain ⟨U, hU⟩ := X_dvd_iff.mpr s0
  have hu : constantCoeff U = 1 := by
    rw [hU, ← zero_add 1, coeff_succ_X_mul] at s1
    simpa using s1
  rw [hU, mul_pow, coeff_X_pow_mul']
  simp [hu]
theorem zz8d (S G : PowerSeries ℚ) (s0 : constantCoeff S = 0)
    (s1 : coeff 1 S = 1) (n : ℕ)
    (hs : ∀ i ≤ n, ((coeff i S).den : ZMod p) ≠ 0) :
    (∀ i ≤ n, ((coeff i (G.subst S)).den : ZMod p) ≠ 0) ↔
      ∀ i ≤ n, ((coeff i G).den : ZMod p) ≠ 0 := by
  let s : PowerSeries (ZMod p) := mk fun i => ((coeff i S : ℚ) : ZMod p)
  have hs' (k : ℕ) (hk : k ≤ n) : Matches p (coeff k S) (coeff k s) :=
    ⟨hs k hk, by simp [s]⟩
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have ht := subst_sum S G s0 i
      rw [Finset.sum_range_succ, leading_power S s0 s1, mul_one] at ht
      have eq : coeff i G = coeff i (G.subst S) +
          -(∑ k ∈ Finset.range i, coeff k G * coeff i (S ^ k)) := by rw [ht]; ring
      have correction : Matches p (∑ k ∈ Finset.range i, coeff k G * coeff i (S ^ k))
          (∑ k ∈ Finset.range i, ((coeff k G : ℚ) : ZMod p) * coeff i (s ^ k)) := by
        apply Matches.sum
        intro k hk
        have hl := Finset.mem_range.mp hk
        have hG : Matches p (coeff k G) ((coeff k G : ℚ) : ZMod p) :=
          ⟨ih k hl (hl.le.trans hi), rfl⟩
        exact hG.mul (jet_pow (fun j hj => hs' j (hj.trans hi)) k)
      have pullback : Matches p (coeff i (G.subst S)) ((coeff i (G.subst S) : ℚ) : ZMod p) :=
        ⟨h i hi, rfl⟩
      rw [eq]
      exact (pullback.add correction.neg).1
  · intro h i hi
    let g : PowerSeries (ZMod p) := mk fun k => ((coeff k G : ℚ) : ZMod p)
    have h0 : constantCoeff s = 0 := by simp [s, s0]
    exact (jet_subst s0 h0 (fun k hk => hs' k (hk.trans hi))
      (g := g) (fun k hk => ⟨h k (hk.trans hi), by simp [g]⟩)).1
end A006077Cartier
end

section
namespace A006077Gauss
open PowerSeries A006077Hyper A006077Cartier
private noncomputable def cmDerivative (n : ℕ) : ℚ :=
  MvPolynomial.aeval ![0,0,(1/8:ℚ)] ((A006077Ramanujan.R : A006077Ramanujan.P → _)^[n] A006077Ramanujan.a)
private theorem zzb6 (p : ℕ) [Fact p.Prime] : ((p-2).factorial : ZMod p) = 1 := by
  have two := (Fact.out : p.Prime).two_le
  have w := ZMod.wilsons_lemma p
  have pred : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have e := Nat.factorial_succ (p-2)
  rw [show p-2+1=p-1 by omega] at e
  have eq := congrArg (fun k : ℕ => (k : ZMod p)) e
  simp only [Nat.cast_mul] at eq
  rw [pred,w,neg_one_mul] at eq
  linear_combination eq
theorem zz7s {p m : ℕ} [Fact p.Prime] (split : p = 3*m+1)
    (hs : ∀ i ≤ p-1, ((coeff i s).den : ZMod p) ≠ 0)
    (hh : ∀ i ≤ p-2, ((coeff i h).den : ZMod p) ≠ 0) :
    ((coeff (p-1) (s*h*derivative ℚ s) : ℚ) : ZMod p) = (cmDerivative (p-2) : ZMod p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k,hk⟩ : Odd (p-2) := by
    obtain ⟨l,hl⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨l-1,by have := hp.two_le; omega⟩
  have slope := (zz8d s logSlope s_zero s_one (p-2) (fun i hi => hs i (by omega))).mp
      (by simpa only [zz3u] using hh)
  have jet := (zz3z s logSlope s_zero s_one hs slope).2
  rw [zz3u] at jet
  rw [jet]
  have fac := zz57 k
  change ((2*k+1).factorial : ℚ) * coeff (2*k+1) logSlope = cmDerivative (2*k+1) at fac
  rw [←hk] at fac
  have red := congrArg (fun x : ℚ => (x : ZMod p)) fac
  have matchFac := (Matches.natCast p (p-2).factorial).mul
      (show Matches p (coeff (p-2) logSlope) ((coeff (p-2) logSlope : ℚ):ZMod p) from ⟨slope _ le_rfl,rfl⟩)
  rw [matchFac.2,zzb6,one_mul] at red
  exact red
end A006077Gauss
end

section
namespace SunTeich
private def red (p : ℕ) : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) _
private def teich {p : ℕ} (x : ZMod p) : ZMod (p^2) := (x.val : ZMod (p^2))^p
private theorem zz82 {R : Type*} [CommRing R] (a t : R) (nil : t^2=0) (n : ℕ) :
    (a+t)^(n+1) = a^(n+1)+((n: R)+1)*a^n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+t) (n+1), ih, Nat.cast_succ, pow_succ a (n+1), pow_succ a n]
    linear_combination ((n:R)+1)*a^n*nil
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
private theorem p_sq_zero : (p : ZMod (p^2))^2=0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
@[simp] theorem red_teich (x : ZMod p) : red p (teich x)=x := by
  simp [teich, ZMod.pow_card]
theorem zz11 (n : ℕ) : teich (n : ZMod p) = (n : ZMod (p^2))^p := by
  let a : ZMod (p^2) := (n%p : ℕ)
  let t : ZMod (p^2) := (p : ZMod (p^2))*(n/p : ℕ)
  have lift : (n:ZMod (p^2))=a+t := by
    dsimp [a, t]
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (fun k : ℕ => (k : ZMod (p^2))) (Nat.mod_add_div n p).symm
  have nil : t^2=0 := by simp [t, mul_pow, p_sq_zero]
  have pt : (p:ZMod (p^2))*t=0 := by
    simp [t, ← mul_assoc, ← sq, p_sq_zero]
  have hp : p-1+1=p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have h := zz82 a t nil (p-1)
  rw [← Nat.cast_one (R := ZMod (p^2)), ← Nat.cast_add, hp] at h
  change ((n : ZMod p).val : ZMod (p^2))^p=_
  rw [ZMod.val_natCast, lift, h]
  change a^p = a^p + (p : ZMod (p^2))*a^(p-1)*t
  rw [mul_right_comm, pt, zero_mul, add_zero]
theorem zz2f (y : ZMod (p^2)) : y^p = teich (red p y) := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast, zz11]
@[simp] theorem teich_zero : teich (0 : ZMod p)=0 := by
  simpa [(Fact.out : p.Prime).ne_zero] using zz11 (p := p) 0
@[simp] theorem teich_one : teich (1 : ZMod p)=1 := by
  simpa using zz11 (p := p) 1
@[simp] theorem teich_mul (x y : ZMod p) : teich (x*y)=teich x*teich y := by
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [← Nat.cast_mul, zz11, zz11, zz11, Nat.cast_mul, mul_pow]
@[simp] theorem teich_pow (x : ZMod p) (n : ℕ) : teich (x^n)=teich x^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]
theorem zz6x {x : ZMod p} (hx : x≠0) : teich x^(p-1)=1 := by
  rw [← teich_pow, ZMod.pow_card_sub_one_eq_one hx, teich_one]
theorem teich_isUnit {x : ZMod p} (hx : x≠0) : IsUnit (teich x) := by
  have h := zz6x hx
  apply (isUnit_pow_iff (by have hp := (Fact.out : p.Prime).two_le; omega : p-1≠0)).mp
  rw [h]
  exact isUnit_one
theorem zz0d {y : ZMod (p^2)} (hy : red p y ≠ 0) : IsUnit y := by
  apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
  rw [zz2f]
  exact teich_isUnit hy
end SunTeich
end

section
noncomputable section
namespace A006077Ordinary
open MvPolynomial A006077Hyper
private theorem rationalize (P : A006077Integral.P) :
    map (Int.castRingHom ℚ) (A006077Integral.R P) = A006077Ramanujan.R (map (Int.castRingHom ℚ) P) := by
  induction P using induction_on with
  | C z => simp
  | add x y hx hy => simp [hx,hy]
  | mul_X x i hx =>
    simp only [map_mul,map_X,Derivation.leibniz,smul_eq_mul,map_add,hx]
    congr 2
    fin_cases i <;>
      simp [A006077Integral.R,A006077Ramanujan.R,A006077Integral.a,A006077Integral.b,
        A006077Integral.h,A006077Ramanujan.a,A006077Ramanujan.b,A006077Ramanujan.h]
theorem zz7d (n : ℕ) :
    map (Int.castRingHom ℚ) (A006077Integral.R^[n] A006077Integral.a) =
      A006077Ramanujan.R^[n] A006077Ramanujan.a := by
  induction n with
  | zero => simp [A006077Integral.a,A006077Ramanujan.a]
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',rationalize,ih]
variable {p : ℕ} [Fact p.Prime]
private theorem cm_base (hp : 3 < p) :
    Matches p (1/8:ℚ) (SunTeich.red p ((8:(ZMod (p^2)))⁻¹)) := by
  have two : (2:ZMod p) ≠ 0 := fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0<2)
    (by omega : 2<p) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have eight : (8:ZMod p) ≠ 0 := by rw [show (8:ZMod p)=2^3 by norm_num]; exact pow_ne_zero 3 two
  have hu : IsUnit (8:(ZMod (p^2))) := SunTeich.zz0d (by rw [map_ofNat]; exact eight)
  have he := congrArg (SunTeich.red p) (ZMod.mul_inv_of_unit (8:(ZMod (p^2))) hu)
  rw [map_mul,map_ofNat,map_one] at he
  have hi : SunTeich.red p ((8:(ZMod (p^2)))⁻¹)=(8:ZMod p)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  rw [hi]
  norm_num [Matches,Rat.cast_def,eight]
private theorem cm_polynomial (hp : 3 < p) (P : A006077Integral.P) :
    Matches p (eval₂ (Int.castRingHom ℚ) ![0,0,1/8] P)
      (SunTeich.red p (eval₂ (Int.castRingHom (ZMod (p^2))) ![0,0,(8:(ZMod (p^2)))⁻¹] P)) := by
  induction P using induction_on with
  | C c =>
    rw [eval₂_C,eval₂_C]
    simp [Matches]
  | add P Q h k => simpa [eval₂_add] using h.add k
  | mul_X P i h =>
    simp only [eval₂_mul,eval₂_X,map_mul]
    apply h.mul
    fin_cases i
    · simpa using Matches.zero p
    · simpa using Matches.zero p
    · exact cm_base hp
theorem zz5b (hp : 3 < p) (n : ℕ) :
    SunTeich.red p (eval₂ (Int.castRingHom (ZMod (p^2))) ![0,0,(8:(ZMod (p^2)))⁻¹]
      (A006077Integral.R^[n] A006077Integral.a)) = (A006077Gauss.cmDerivative n : ZMod p) := by
  unfold A006077Gauss.cmDerivative
  rw [←zz7d]
  change _ = (((eval₂ (RingHom.id ℚ) ![0,0,1/8] ((map (Int.castRingHom ℚ)) _)):ℚ):ZMod p)
  rw [eval₂_map]
  exact (cm_polynomial hp _).2.symm
end A006077Ordinary
end
end

section
noncomputable section
namespace A006077Fourier
open PowerSeries Complex UpperHalfPlane EisensteinSeries Function
private theorem sigma_cast (k n : ℕ) : (ArithmeticFunction.sigma k n : ℂ) = divisorCoeff k n := by
  simp [ArithmeticFunction.sigma_apply, divisorCoeff]
theorem zz00 : UpperHalfPlane.qExpansion 1 ModularForm.E₄ = E4 := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, E4, eisenstein, coeff_mk]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel, sigma_cast]
theorem zz03 : UpperHalfPlane.qExpansion 1 ModularForm.E₆ = E6 := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩, E6, eisenstein, coeff_mk]
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel, sigma_cast]
theorem zz12 : Periodic (EisensteinSeries.E2 ∘ ofComplex) 1 := by
  intro w
  by_cases! hw : 0 < im w
  · have hw1 : 0 < im (w + 1) := by simpa using hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw,
      E2_eq_tsum_cexp]
    simp [mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
  · have hw1 : im (w + 1) ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos hw1, ofComplex_apply_of_im_nonpos hw]
theorem zz0f : UpperHalfPlane.qExpansion 1 EisensteinSeries.E2 = E2 := by
  ext n
  symm
  let f : ContinuousMap ℍ ℂ := ⟨EisensteinSeries.E2, E2_mdifferentiable.continuous⟩
  apply UpperHalfPlane.qExpansion_coeff_unique f (h := 1)
      (c := fun m => coeff m (E2 : PowerSeries ℂ)) one_pos _ _ n
  · apply UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (by simpa using zz12) E2_mdifferentiable isBoundedAtImInfty_E2
  intro τ
  simpa [f, E2, eisenstein, sigma_cast, Function.Periodic.qParam] using hasSum_qExpansion_E2 (z := τ)
end A006077Fourier
end
end

section
noncomputable section
open scoped ModularForm
open UpperHalfPlane MvPolynomial ModularForm EisensteinSeries MatrixGroups
namespace A006077Level
private abbrev wt : Fin 2 → ℕ := ![4,6]
private abbrev qeval : MvPolynomial (Fin 2) ℂ →+* PowerSeries ℂ :=
  MvPolynomial.eval₂Hom PowerSeries.C ![A006077Fourier.E4, A006077Fourier.E6]
private lemma delta_qexp :
    qeval (MvPolynomial.C (1/1728) * (X 0^3-X 1^2)) =
      qExpansion 1 discriminant := by
  let F : ModularForm 𝒮ℒ 12 := (E₄.pow 3).mcast (by decide) - (E₆.pow 2).mcast (by decide)
  have hf : (1/1728:ℂ) • ⇑F = discriminant := by
    ext z
    simp [F,discriminant_eq_E₄_cube_sub_E₆_sq, div_eq_mul_inv,mul_comm]
    rfl
  rw [←hf, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ F]
  have qF : qExpansion 1 F = A006077Fourier.E4^3 - A006077Fourier.E6^2 := by
    have eq : ⇑F = ⇑(E₄.pow 3) - ⇑(E₆.pow 2) := by
      simp [F]
    rw [eq, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E₄.pow 3) (E₆.pow 2),
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        A006077Fourier.zz00,A006077Fourier.zz03]
  rw [qF]
  simp [qeval, Algebra.smul_def]
private lemma monomial_form (a b : ℕ) {k : ℤ} (hk : (a:ℤ)*4+b*6 = k) :
    ∃ f : ModularForm 𝒮ℒ k, qExpansion 1 f = qeval (X 0^a * X 1^b) ∧
      (qExpansion 1 f).coeff 0 = 1 := by
  let f := ((E₄.pow a).mul (E₆.pow b)).mcast hk
  have h : qExpansion 1 f = A006077Fourier.E4^a * A006077Fourier.E6^b := by
    rw [show qExpansion 1 f = qExpansion 1 ((E₄.pow a).mul (E₆.pow b)) from
        ModularForm.qExpansion_mcast hk rfl _, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      A006077Fourier.zz00,A006077Fourier.zz03]
  exact ⟨f, by simpa [qeval] using h, by simp [h]⟩
theorem zz6r (k : ℕ) (f : ModularForm 𝒮ℒ k) :
    ∃ P : MvPolynomial (Fin 2) ℂ, IsWeightedHomogeneous wt P k ∧ qeval P = qExpansion 1 f := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases parity : Odd k
    · exact ⟨0, isWeightedHomogeneous_zero _ _ _, by simp [UpperHalfPlane.qExpansion_zero,levelOne_odd_weight_eq_zero parity.natCast f]⟩
    by_cases two : k = 2
    · subst k
      exact ⟨0, isWeightedHomogeneous_zero _ _ _, by simp [UpperHalfPlane.qExpansion_zero,rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f]⟩
    have ev := Nat.even_iff.mp (Nat.not_odd_iff_even.mp parity)
    obtain ⟨a,b,hab⟩ : ∃ a b : ℕ, a*4+b*6=k := ⟨k/4-k%4/2,k%4/2,by omega⟩
    obtain ⟨m,hm,hm1⟩ := monomial_form a b (k:=k) (by exact_mod_cast hab)
    let c := (qExpansion 1 f).coeff 0
    let M : MvPolynomial (Fin 2) ℂ := MvPolynomial.C c * (X 0^a * X 1^b)
    have hmwt : IsWeightedHomogeneous wt M k := by
      apply IsWeightedHomogeneous.C_mul
      simpa [wt,←hab] using
        (((isWeightedHomogeneous_X (R:=ℂ) wt 0).pow a).mul ((isWeightedHomogeneous_X (R:=ℂ) wt 1).pow b))
    let g := f - c • m
    have hg : qExpansion 1 g = qExpansion 1 f - qeval M := by
      change qExpansion 1 (⇑f - ⇑(c • m)) = _
      rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • m)]
      change qExpansion 1 f - qExpansion 1 (c • ⇑m) = _
      rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hm]
      simp [M,qeval, Algebra.smul_def]
    have hzero : (qExpansion 1 g).coeff 0 = 0 := by
      rw [hg]
      simp [M,c,qeval]
    have hfac := qExpansion_eq_qExpansion_discriminant_mul g hzero
    let g' := CuspForm.discriminantEquiv (toCuspForm g hzero)
    change qExpansion 1 g = qExpansion 1 discriminant * qExpansion 1 g' at hfac
    by_cases hsmall : k < 12
    · have hg' : g' = 0 := rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero (by omega)) g'
      rw [hg'] at hfac
      simp [UpperHalfPlane.qExpansion_zero] at hfac
      exact ⟨M,hmwt,(sub_eq_zero.mp (hg.symm.trans hfac)).symm⟩
    · have hw : ((k-12:ℕ):ℤ) = (k:ℤ)-12 := by omega
      obtain ⟨Q,hQ,heval⟩ := ih (k-12) (by omega) (g'.mcast hw.symm)
      simp only [ModularForm.coe_mcast] at heval
      let D : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1/1728) * (X 0^3-X 1^2)
      have hD : IsWeightedHomogeneous wt D 12 := by
        apply IsWeightedHomogeneous.C_mul
        exact ((isWeightedHomogeneous_X (R:=ℂ) wt 0).pow 3).sub ((isWeightedHomogeneous_X (R:=ℂ) wt 1).pow 2)
      refine ⟨D*Q+M, ?_, ?_⟩
      · exact ((show 12+(k-12)=k by omega) ▸ hD.mul hQ).add hmwt
      · rw [map_add,map_mul,show qeval D = _ from delta_qexp, heval,←hfac,hg,sub_add_cancel]
theorem zz4k (k : ℕ) (f : ModularForm 𝒮ℒ k) :
    ∃ P : MvPolynomial (Fin 2) ℂ, (∀ d ∈ P.support, 4*d 0+6*d 1=k) ∧
      MvPolynomial.eval₂ PowerSeries.C ![A006077Fourier.E4, A006077Fourier.E6] P =
      qExpansion 1 f := by
  obtain ⟨P,hom,h⟩ := zz6r k f
  refine ⟨P,?_,h⟩
  intro d hd
  have key := hom (MvPolynomial.mem_support_iff.mp hd)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, wt, Nat.mul_comm] using key
end A006077Level
end
end

section
namespace A006077Bernoulli
open A006077Hyper Finset
variable {p : ℕ} [Fact p.Prime]
theorem zz1j {d : ℕ} (hd : (d:ZMod p) ≠ 0) :
    Matches p ((d:ℚ)⁻¹) ((d:ZMod p)⁻¹) := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun e => hd (by simp [e])
  refine ⟨?_, ?_⟩
  · rwa [Rat.inv_natCast_den_of_pos hdpos]
  · rw [Rat.cast_inv_of_ne_zero, Rat.cast_natCast]
    simpa using hd
theorem zzbp (hp : 7 ≤ p) :
    Matches p (∑ j ∈ range 3, ((p+2).choose j : ℚ) * bernoulli j) (1/6) := by
  have nz₂ : (2:ZMod p) ≠ 0 := small_ne (s:=2) (by decide) (by omega)
  have nz₆ : (6:ZMod p) ≠ 0 := small_ne (s:=6) (by decide) (by omega)
  let _ : NeZero (2:ZMod p) := ⟨nz₂⟩
  have b₁ : Matches p (bernoulli 1) (-(2:ZMod p)⁻¹) := by
    simpa only [bernoulli_one,neg_div,one_div,Nat.cast_ofNat] using
      (zz1j (d:=2) (by simpa using nz₂)).neg
  have b₂ : Matches p (bernoulli 2) ((6:ZMod p)⁻¹) := by
    simpa only [bernoulli_two,Nat.cast_ofNat] using
      (zz1j (d:=6) (by simpa using nz₆))
  have weight₁ : Matches p (((p+2).choose 1 : ℕ):ℚ) (2:ZMod p) := by
    simpa using Matches.natCast p (p+2)
  have weight₂ : Matches p (((p+2).choose 2 : ℕ):ℚ) (1:ZMod p) := by
    have red : (((p+2).choose 2 : ℕ):ZMod p) = 1 := by
      rw [Nat.cast_choose_two]
      push_cast
      simp only [ZMod.natCast_self,zero_add]
      field_simp
      ring
    exact red ▸ Matches.natCast p ((p+2).choose 2)
  have h := ((Matches.one p).add (weight₁.mul b₁)).add (weight₂.mul b₂)
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_zero_right, Nat.cast_one,
    bernoulli_zero,mul_one]
  convert h using 1
  field_simp
  ring
end A006077Bernoulli
end

section
namespace A006077Bernoulli
open A006077Hyper Finset
private theorem inv_nat_den {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (hlt : d < p) :
    ((((d : ℚ)⁻¹).den : ℕ) : ZMod p) ≠ 0 := by
  have h : (d : ZMod p) ≠ 0 := small_ne hd hlt
  simpa [Rat.den_inv, Nat.ne_of_gt hd] using h
theorem zz81 {p j : ℕ} [Fact p.Prime] (hlt : j < p-1) :
    ((bernoulli j).den : ZMod p) ≠ 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · simp [hj]
    let t (i : ℕ) := ((j+1).choose i : ℚ) * bernoulli i
    let r (i : ℕ) := ((j+1).choose i : ZMod p) * (bernoulli i : ZMod p)
    have hs : Matches p (∑ i ∈ range j, t i) (∑ i ∈ range j, r i) := by
      apply Matches.sum
      intro i hi
      have hi' := mem_range.mp hi
      exact (Matches.natCast p _).mul ⟨ih i hi' (by omega),rfl⟩
    have step := sum_bernoulli (j+1)
    rw [sum_range_succ, if_neg (by omega), Nat.choose_succ_self_right] at step
    have eqn : bernoulli j = -(∑ i ∈ range j, t i) * ((j+1:ℕ):ℚ)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq₀ (by positivity)).2
      dsimp [t]
      linarith
    rw [eqn]
    exact (hs.neg.mul (show Matches p ((j+1:ℕ):ℚ)⁻¹ _ from
      ⟨inv_nat_den (by omega) (by omega), rfl⟩)).1
theorem regular_term {p j : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (hj : 3 ≤ j) (hlt : j < p-1) :
    Matches p (((p+2).choose j : ℚ) * bernoulli j) 0 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p+2) (k:=j)
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 2<p), Nat.mod_eq_of_lt (by omega : j<p),
    Nat.choose_eq_zero_of_lt (by omega : 2<j), zero_mul] at h
  have hz : ((p+2).choose j : ZMod p) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.modEq_zero_iff_dvd.mp h)
  have hm : Matches p (bernoulli j) (bernoulli j : ZMod p) := ⟨zz81 hlt,rfl⟩
  simpa only [hz,zero_mul] using (Matches.natCast p ((p+2).choose j)).mul hm
end A006077Bernoulli
end

section
namespace A006077Bernoulli
open Finset A006077Hyper
variable {p : ℕ} [Fact p.Prime]
private theorem one_div_nat (q : ℕ) (nz : (q:ZMod p) ≠ 0) :
    Matches p (1/(q:ℚ)) (1/(q:ZMod p)) := by
  have nq : q ≠ 0 := by rintro rfl; simp at nz
  constructor
  · simpa [one_div, Rat.den_inv, nq] using nz
  · rw [one_div,Rat.cast_inv_of_ne_zero]
    · simp [one_div]
    · simpa using nz
theorem zz1k (h7 : 7 ≤ p) :
    Matches p ((p:ℚ) * bernoulli (p-1)) (-1) := by
  have prime : p.Prime := Fact.out
  obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
  have ei : 2*k = p-1 := by omega
  let T := (range (p-1+2)).filter fun q => q.Prime ∧ q-1 ∣ p-1
  have isin : p ∈ T := by simp [T,prime,show p < p-1+2 by omega]
  have von := Bernoulli.vonStaudt_clausen k
  rw [ei] at von
  obtain ⟨z, ez⟩ := von
  change (z:ℚ) = bernoulli (p-1) + ∑ q ∈ T, (1:ℚ)/q at ez
  have multp : Matches p (p:ℚ) 0 := by simpa using Matches.natCast p p
  have corr : Matches p (∑ q ∈ T, (p:ℚ)*(1/q)) (1:ZMod p) := by
    have delta : ∑ q ∈ T, (if q=p then (1:ZMod p) else 0) = 1 := by simp [isin]
    rw [←delta]
    apply Matches.sum
    intro q hq
    by_cases e : q=p
    · subst q
      have pn : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr prime.ne_zero
      simpa [pn] using Matches.one p
    · have props := mem_filter.mp hq
      have qty := mem_range.mp props.1
      have qlt : q < p := by omega
      have nz : (q:ZMod p) ≠ 0 := by
        rw [ne_eq,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt props.2.1.pos qlt
      simpa [e] using multp.mul (one_div_nat q nz)
  have zmatch : Matches p (z:ℚ) (z:ZMod p) := by simp [Matches]
  have id : (p:ℚ) * bernoulli (p-1) = (p:ℚ)*z + -(∑ q ∈ T, (p:ℚ)*(1/q)) := by
    rw [← mul_sum,ez]
    ring
  rw [id]
  simpa using (multp.mul zmatch).add corr.neg
omit [Fact p.Prime] in
private theorem choose_pred_q (h7 : 7 ≤ p) :
    ((p+2).choose (p-1):ℚ) = ((p:ℚ)+2)*((p:ℚ)+1)*p/6 := by
  rw [show p-1=(p+2)-3 by omega, Nat.choose_symm (show 3 ≤ p+2 by omega)]
  have a : (p+2).choose 3 * 3 = (p+2).choose 2 * p := by
    simpa using Nat.choose_succ_right_eq (p+2) 2
  have b : (p+2).choose 2 * 2 = (p+2) * (p+1) := by
    simpa using Nat.choose_succ_right_eq (p+2) 1
  have aq : ((p+2).choose 3:ℚ)*3 = ((p+2).choose 2:ℚ)*p := by exact_mod_cast a
  have bq : ((p+2).choose 2:ℚ)*2 = ((p:ℚ)+2)*((p:ℚ)+1) := by exact_mod_cast b
  linear_combination aq / 3 + ((p:ℚ)/6)*bq
theorem zzbc (h7 : 7 ≤ p) :
    Matches p (((p+2).choose (p-1):ℚ) * bernoulli (p-1)) (-(1/3)) := by
  have pn : Matches p (p:ℚ) 0 := by simpa using Matches.natCast p p
  have one := pn.add (Matches.one p)
  have two := pn.add (Matches.natCast p 2)
  have six : (6:ZMod p) ≠ 0 := by
    exact_mod_cast (small_ne (p:=p) (s:=6) (by decide) (by omega))
  have three : (3:ZMod p) ≠ 0 := by
    exact_mod_cast (small_ne (p:=p) (s:=3) (by decide) (by omega))
  have invsix := one_div_nat (p:=p) 6 (by simpa using six)
  have term := (((zz1k h7).mul two).mul one).mul invsix
  have identity : (((p+2).choose (p-1):ℚ)*bernoulli (p-1)) =
       (((p:ℚ)*bernoulli (p-1))*((p:ℚ)+2)*((p:ℚ)+1))*(1/6) := by
    rw [choose_pred_q h7]
    ring
  rw [identity]
  convert term using 1
  · norm_num
  · norm_num
    field_simp
    ring
end A006077Bernoulli
end

section
namespace A006077Bernoulli
open A006077Hyper Finset
theorem zz3q {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    Matches p (bernoulli (p+1)) (1/12) := by
  let t (j : ℕ) : ℚ := ((p+2).choose j:ℚ)*bernoulli j
  have mid : Matches p (∑ j ∈ Ico 3 (p-1), t j) 0 := by
    have z := Matches.sum (p:=p) (Ico 3 (p-1)) (q:=t) (a:=fun _ => 0)
      (fun j hj => regular_term hp (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
    simpa using z
  have prime_odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have tp : t p = 0 := by simp [t,bernoulli_eq_zero_of_odd prime_odd (by omega)]
  have sp : (∑ j ∈ range 3, t j) + (∑ j ∈ Ico 3 (p-1), t j) + t (p-1) + t p =
      ∑ j ∈ range (p+1), t j := by
    rw [sum_range_add_sum_Ico t (show 3 ≤ p-1 by omega), ←sum_range_succ,
      show p-1+1=p by omega, ←sum_range_succ]
  have z := (((zzbp hp).add mid).add (zzbc hp)).add (show Matches p (t p) 0 by
    rw [tp]; exact Matches.zero p)
  change Matches p (_ + _ + t (p-1) + t p) _ at z
  rw [sp] at z
  have eqn : bernoulli (p+1) = -(∑ j ∈ range (p+1), t j)*((p+2:ℕ):ℚ)⁻¹ := by
    have hrec := sum_bernoulli (p+1+1)
    rw [sum_range_succ, if_neg (by omega),Nat.choose_succ_self_right] at hrec
    apply (eq_mul_inv_iff_mul_eq₀ (by positivity)).2
    linarith only [hrec]
  have nz₂ : (2:ZMod p) ≠ 0 := small_ne (s:=2) (by decide) (by omega)
  have nz₃ : (3:ZMod p) ≠ 0 := small_ne (s:=3) (by decide) (by omega)
  have sc : ((p+2:ℕ):ZMod p) = 2 := by simp
  have u := zz1j (d:=p+2) (sc ▸ nz₂)
  rw [sc] at u
  rw [eqn]
  convert z.neg.mul u using 1
  have n6 : (6:ZMod p) ≠ 0 := small_ne (s:=6) (by decide) (by omega)
  have n12 : (12:ZMod p) ≠ 0 := by
    rw [show (12:ZMod p) = 2*6 by norm_num]
    exact mul_ne_zero nz₂ n6
  field_simp
  ring
end A006077Bernoulli
end

section
namespace A006077Hyper.Matches
theorem inv {p : ℕ} [Fact p.Prime] {q : ℚ} {a : ZMod p} (h : Matches p q a)
    (ha : a ≠ 0) : Matches p q⁻¹ a⁻¹ := by
  have num : (q.num : ZMod p) ≠ 0 := by
    intro e
    apply ha
    rw [←h.2,Rat.cast_def,e,zero_div]
  have n : q.num ≠ 0 := fun e => num (by simp [e])
  have abs_nz (x : ℤ) (nz : (x:ZMod p) ≠ 0) : (x.natAbs : ZMod p) ≠ 0 := by
    cases x with
    | ofNat n => simpa using nz
    | negSucc n =>
      intro e
      apply nz
      simp at e ⊢
      linear_combination -e
  constructor
  · simpa [Rat.den_inv,n] using abs_nz q.num num
  · rw [Rat.cast_inv_of_ne_zero num,h.2]
end A006077Hyper.Matches
namespace A006077Bernoulli
open A006077Hyper
variable {p : ℕ} [Fact p.Prime]
theorem zz58 (hp : 7 ≤ p) :
    Matches p (-2*((p+1:ℕ):ℚ)/bernoulli (p+1)) (-24) := by
  have m2 : Matches p (-2) (-2) := by simpa using (Matches.natCast p 2).neg
  have w : Matches p ((p+1:ℕ):ℚ) 1 := by simpa using Matches.natCast p (p+1)
  have p2 : (2:ZMod p) ≠ 0 := small_ne (s:=2) (by decide) (by omega)
  have p6 : (6:ZMod p) ≠ 0 := small_ne (s:=6) (by decide) (by omega)
  have p12 : (12:ZMod p) ≠ 0 := by
    rw [show (12:ZMod p)=2*6 by norm_num]
    exact mul_ne_zero p2 p6
  have b := (zz3q hp).inv (one_div_ne_zero p12)
  rw [div_eq_mul_inv]
  convert (m2.mul w).mul b using 1
  norm_num
theorem zz0c (hp : 7 ≤ p) :
    Matches p (-2*((p-1:ℕ):ℚ)/((p:ℚ)*bernoulli (p-1))) (-2) := by
  have m2 : Matches p (-2) (-2) := by simpa using (Matches.natCast p 2).neg
  have w : Matches p ((p-1:ℕ):ℚ) (-1) := by
    have h := Matches.natCast p (p-1)
    rwa [Nat.cast_sub (R:=ZMod p) (by omega : 1 ≤ p),ZMod.natCast_self,
      Nat.cast_one,zero_sub] at h
  have b := (zz1k hp).inv (neg_ne_zero.mpr one_ne_zero)
  rw [div_eq_mul_inv]
  simpa using (m2.mul w).mul b
end A006077Bernoulli
end

section
noncomputable section
namespace A006077Bernoulli
open A006077Hyper A006077Fourier PowerSeries
private def normalizedE (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n =>
  if n=0 then 1 else (-2*(k:ℚ)/bernoulli k) * (divisorCoeff (k-1) n : ℚ)
theorem zz0t (p k n : ℕ) [Fact p.Prime] :
    Matches p (divisorCoeff k n : ℚ) (A006077Split.divisorSum p k n) := by
  apply Matches.sum
  intro d _
  simpa only [Nat.cast_pow] using Matches.natCast p (d^k)
end A006077Bernoulli
end
end

section
namespace A006077Bernoulli
open A006077Hyper A006077Fourier A006077Cartier PowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem zz08 (hp : 7 ≤ p) (n : ℕ) :
    Matches p (coeff n (normalizedE (p-1))) (coeff n (1 : PowerSeries (ZMod p))) := by
  rw [normalizedE,coeff_mk,coeff_one]
  by_cases hn : n=0
  · simpa [hn] using Matches.one p
  rw [if_neg hn,if_neg hn]
  have den := (Matches.natCast p p).mul (zz0c hp)
  have base : (p:ℚ)*(-2*((p-1:ℕ):ℚ)/((p:ℚ)*bernoulli (p-1))) =
      -2*((p-1:ℕ):ℚ)/bernoulli (p-1) := by
    have pp : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    by_cases hb : bernoulli (p-1) = 0
    · simp [hb]
    · field_simp
  rw [base,ZMod.natCast_self,zero_mul] at den
  simpa only [zero_mul] using den.mul (zz0t p (p-1-1) n)
theorem zz0x (hp : 7 ≤ p) (n : ℕ) :
    Matches p (coeff n (normalizedE (p+1))) (coeff n (E2 : PowerSeries (ZMod p))) := by
  rw [normalizedE,E2,eisenstein,coeff_mk,coeff_mk]
  by_cases hn : n=0
  · simpa [hn] using Matches.one p
  rw [if_neg hn,if_neg hn,Nat.add_sub_cancel]
  have sigma : A006077Split.divisorSum p p n = (divisorCoeff 1 n : ZMod p) := by
    simp [A006077Split.divisorSum,divisorCoeff,ZMod.pow_card]
  simpa only [sigma,Int.cast_neg,Int.cast_ofNat] using
    (zz58 hp).mul (zz0t p p n)
theorem zz16 (hp : 7 ≤ p) (n : ℕ) :
    Matches p (coeff n (normalizedE (p+1) * (normalizedE (p-1))⁻¹))
      (coeff n (E2 : PowerSeries (ZMod p))) := by
  have invs (i : ℕ) (_ : i ≤ n) : Matches p (coeff i (normalizedE (p-1))⁻¹)
      (coeff i (1 : PowerSeries (ZMod p))⁻¹) := by
    apply zz0v (m:=i) _ _ (by simp [normalizedE]) (by simp)
      (fun k _ => zz08 hp k) i le_rfl
  have out := jet_mul (n:=n) (fun i _ => zz0x hp i) invs
  simpa using out
end A006077Bernoulli
end

section
noncomputable section
open UpperHalfPlane PowerSeries EisensteinSeries ModularForm
namespace A006077Level
open A006077Hyper A006077Bernoulli A006077Fourier
private def localCoefficients (p : ℕ) [Fact p.Prime] : Subring ℂ where
  carrier := {z | ∃ (q : ℚ) (a : ZMod p), Matches p q a ∧ (q:ℂ) = z}
  zero_mem' := ⟨0,0,Matches.zero p,by norm_num⟩
  one_mem' := ⟨1,1,Matches.one p,by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨q,a,hq,rfl⟩ ⟨r,b,hr,rfl⟩
    exact ⟨q+r,a+b,hq.add hr,by norm_num⟩
  neg_mem' := by
    rintro _ ⟨q,a,hq,rfl⟩
    exact ⟨-q,-a,hq.neg,by norm_num⟩
  mul_mem' := by
    rintro _ _ ⟨q,a,hq,rfl⟩ ⟨r,b,hr,rfl⟩
    exact ⟨q*r,a*b,hq.mul hr,by norm_num⟩
theorem zz8c {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (1728:ℂ)⁻¹ ∈ localCoefficients p := by
  have nz2 : (2:ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have nz3 : (3:ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h : (1728:ZMod p) ≠ 0 := by
    rw [show (1728:ZMod p) = 2^6*3^3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ nz2) (pow_ne_zero _ nz3)
  exact ⟨(1728:ℚ)⁻¹,(1728:ZMod p)⁻¹,(Matches.natCast p 1728).inv (by simpa using h),by norm_num⟩
theorem zz0p {k : ℕ} (hk : 3 ≤ k) (he : Even k) (n : ℕ) :
    (qExpansion 1 (E hk)).coeff n = (coeff n (normalizedE k) : ℚ) := by
  rw [E_qExpansion_coeff hk he,normalizedE,coeff_mk]
  split_ifs with hn
  · norm_num
  · push_cast
    simp [ArithmeticFunction.sigma_apply,divisorCoeff]
    ring
theorem zz5h {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (n : ℕ) :
    (qExpansion 1 (E (show 3 ≤ p-1 by omega))).coeff n ∈ localCoefficients p := by
  obtain ⟨j,hj⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : Even (p-1) := ⟨j,by omega⟩
  exact ⟨_,_,zz08 hp n,(zz0p (by omega) he n).symm⟩
theorem zz5e {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (n : ℕ) :
    (qExpansion 1 (E (show 3 ≤ p+1 by omega))).coeff n ∈ localCoefficients p := by
  obtain ⟨j,hj⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : Even (p+1) := ⟨j+1,by omega⟩
  exact ⟨_,_,zz0x hp n,(zz0p (by omega) he n).symm⟩
end A006077Level
end
end

section
noncomputable section
namespace A006077Fourier
open PowerSeries
variable {K L : Type*} [CommRing K] [CommRing L]
@[simp] theorem zz3t (φ : K →+* L) (c : ℤ) (k : ℕ) :
    PowerSeries.map φ (eisenstein c k) = eisenstein c k := by
  ext n
  simp [eisenstein, divisorCoeff, apply_ite φ]
@[simp] theorem map_theta (φ : K →+* L) (f : PowerSeries K) :
    PowerSeries.map φ (theta f) = theta (PowerSeries.map φ f) := by
  ext n
  simp [coeff_theta, map_ofNat]
theorem zz94 (φ : K →+* L) (h : Equations K) : Equations L := by
  obtain ⟨h2, h4, h6⟩ := h
  exact ⟨by simpa [E2, E4] using congrArg (PowerSeries.map φ) h2,
    by simpa [E2, E4, E6, map_ofNat] using congrArg (PowerSeries.map φ) h4,
    by simpa [E2, E4, E6, map_ofNat] using congrArg (PowerSeries.map φ) h6⟩
theorem zz38 (φ : K →+* L) (hi : Function.Injective φ) :
    Equations K ↔ Equations L := by
  refine ⟨zz94 φ, fun ⟨h2, h4, h6⟩ => ?_⟩
  have inj := PowerSeries.map_injective φ hi
  exact ⟨inj (by simpa [E2, E4] using h2), inj (by simpa [E2, E4, E6, map_ofNat] using h4),
    inj (by simpa [E2, E4, E6, map_ofNat] using h6)⟩
end A006077Fourier
end
end

section
noncomputable section
namespace A006077Level
open Finset PowerSeries A006077Ordinary A006077Fourier
variable {K : Type*} [Field K]
private theorem zz5v (A : Subring K) (s : Finset ℕ) (f : ℕ → K) (i : ℕ) (hi : i ∈ s)
    (sum_mem : ∑ j ∈ s, f j ∈ A) (rest : ∀ j ∈ s, j ≠ i → f j ∈ A) : f i ∈ A := by
  have other : (∑ j ∈ s.erase i, f j) ∈ A :=
    A.sum_mem fun j hj => rest j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  rw [← sum_erase_add _ _ hi] at sum_mem
  simpa using A.sub_mem sum_mem other
private theorem zzc2 (A : Subring K) (r s n j k : ℕ) :
    coeff k ((cusp^j*(E6^2)^(n-j)) * (E4^r*E6^s) : PowerSeries K) ∈ A := by
  let f : PowerSeries A := (cusp^j*(E6^2)^(n-j))*(E4^r*E6^s)
  have h : PowerSeries.map A.subtype f = ((cusp^j*(E6^2)^(n-j))*(E4^r*E6^s) : PowerSeries K) := by
    simp only [f,cusp,map_mul,map_pow,map_sub,E4,E6,zz3t]
  rw [←h,coeff_map]
  exact (coeff k f).property
private theorem zz84 (A : Subring K) (h1728 : (1728:K)⁻¹ ∈ A) (nz1728 : (1728:K) ≠ 0)
    (r s n : ℕ) (c : ℕ → K)
    (hq : ∀ k ≤ n, coeff k (((E4:PowerSeries K)^r*E6^s)*binaryValue C c n (E4^3) (E6^2)) ∈ A)
    (i : ℕ) (hi : i ≤ n) : A006077Ordinary.translate c n i ∈ A := by
  let form (j : ℕ) : PowerSeries K := (cusp^j*(E6^2)^(n-j))*(E4^r*E6^s)
  have block : ((E4:PowerSeries K)^r*E6^s)*binaryValue C c n (E4^3) (E6^2) =
      ∑ j ∈ range (n+1), C (A006077Ordinary.translate c n j)*form j := by
    rw [show (E4:PowerSeries K)^3=cusp+E6^2 by simp [cusp],zz1f,binaryValue,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [form]
    ring
  obtain ⟨T,hT⟩ := X_dvd_iff.mpr (cusp_zero (K:=K))
  have T0 : constantCoeff T = 1728 := by simpa [hT] using (cusp_one (K:=K))
  have shape (j k : ℕ) : coeff k (form j) =
      if j ≤ k then coeff (k-j) (T^j*((E6:PowerSeries K)^2)^(n-j)*(E4^r*E6^s)) else 0 := by
    simp only [form,hT,mul_pow,mul_assoc,coeff_X_pow_mul']
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e := hq i hi
    rw [block,map_sum] at e
    simp only [coeff_C_mul] at e
    have lead := zz5v A (range (n+1))
      (fun j => A006077Ordinary.translate c n j * coeff i (form j)) i (mem_range.mpr (by omega)) e (by
        intro j _ hji
        by_cases less : j < i
        · exact A.mul_mem (ih _ less (by omega)) (zzc2 A r s n j i)
        · rw [shape,if_neg (by omega),mul_zero]
          exact A.zero_mem)
    have diag : coeff i (form i) = (1728:K)^i := by
      simp [shape,T0]
    rw [diag] at lead
    have inv := A.pow_mem h1728 i
    simpa [mul_assoc, nz1728] using A.mul_mem lead inv
theorem block_descent (A : Subring K) (h1728 : (1728:K)⁻¹ ∈ A) (nz1728 : (1728:K) ≠ 0)
    (r s n : ℕ) (c : ℕ → K)
    (hq : ∀ k ≤ n, coeff k (((E4:PowerSeries K)^r*E6^s)*binaryValue C c n (E4^3) (E6^2)) ∈ A)
    (i : ℕ) (hi : i ≤ n) : c i ∈ A := by
  have rev (d : ℕ) (hd : d ≤ n) : c (n-d) ∈ A := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have e := zz84 A h1728 nz1728 r s n c hq (n-d) (by omega)
      have term := zz5v A (range (n+1)) (fun j => c j*(j.choose (n-d) : K))
        (n-d) (mem_range.mpr (by omega)) e (by
          intro j hj hn
          have jn := mem_range.mp hj
          by_cases less : j < n-d
          · simp [Nat.choose_eq_zero_of_lt less]
          · have q := ih (n-j) (by omega) (by omega)
            rw [Nat.sub_sub_self (by omega : j ≤ n)] at q
            exact A.mul_mem q (natCast_mem A _))
      simpa using term
  simpa [Nat.sub_sub_self hi] using rev (n-i) (by omega)
end A006077Level
end
end

section
noncomputable section
namespace A006077Level
open Finset A006077Ordinary A006077Fourier
variable {K : Type*} [Field K]
private theorem zzbt {S : Type*} [CommRing S] (x y : S) (d : Fin 2 →₀ ℕ) :
    ∏ i ∈ d.support, (![x,y] i)^(d i) = x^(d 0)*y^(d 1) := by
  have h : ∏ i ∈ d.support, (![x,y] i)^(d i) = ∏ i : Fin 2, (![x,y] i)^(d i) := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  simpa [Fin.prod_univ_two] using h
private theorem zzb0 {S : Type*} [CommRing S] (P : MvPolynomial (Fin 2) K)
    (w : ℕ) (hom : ∀ d ∈ P.support, 4*d 0+6*d 1=w)
    (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) (f : K →+* S) (x y : S) :
    MvPolynomial.eval₂ f ![x,y] P =
      (x^(d 0%3)*y^(d 1%2)) *
        binaryValue f (blocks P) (d 0/3+d 1/2) (x^3) (y^2) := by
  classical
  have dw := hom d hd
  rw [MvPolynomial.eval₂_eq,binaryValue]
  simp only [blocks,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have ew := hom e he
  have ea : e 0 = (d 0%3)+3*(e 0/3) := by omega
  have eb : e 1 = (d 1%2)+2*((d 0/3+d 1/2)-(e 0/3)) := by omega
  rw [sum_eq_single (e 0/3)]
  · simp only [if_true,zzbt,←pow_mul]
    nth_rw 1 [ea,eb]
    rw [pow_add,pow_add]
    ring
  · intro j hj hne
    simp [Ne.symm hne]
  · intro absent
    exact (absent (mem_range.mpr (by omega))).elim
private theorem zzcl (P : MvPolynomial (Fin 2) K) (w : ℕ)
    (hom : ∀ d ∈ P.support, 4*d 0+6*d 1=w) (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) :
    blocks P (d 0 / 3) = MvPolynomial.coeff d P := by
  classical
  have dw := hom d hd
  unfold blocks
  rw [sum_eq_single d]
  · simp
  · intro e he hne
    have ew := hom e he
    apply if_neg
    intro h
    apply hne
    ext i
    fin_cases i
    · change e 0 = d 0
      omega
    · change e 1 = d 1
      omega
  · exact fun h => (h hd).elim
private theorem zz9j (A : Subring K) (P : MvPolynomial (Fin 2) K)
    (h : ∀ d, MvPolynomial.coeff d P ∈ A) :
    ∃ Q : MvPolynomial (Fin 2) A, Q.map A.subtype = P := by
  classical
  let Q : MvPolynomial (Fin 2) A :=
    ∑ d ∈ P.support, MvPolynomial.monomial d ⟨MvPolynomial.coeff d P,h d⟩
  refine ⟨Q, ?_⟩
  simp [Q,MvPolynomial.map_monomial]
section
open PowerSeries
theorem zz83 (A : Subring K) (h1728 : (1728:K)⁻¹ ∈ A)
    (hnz : (1728:K) ≠ 0) (P : MvPolynomial (Fin 2) K) (w : ℕ)
    (hom : ∀ d ∈ P.support, 4*d 0+6*d 1=w)
    (hq : ∀ k ≤ w/12, coeff k (MvPolynomial.eval₂ C ![E4,E6] P) ∈ A)
    (d : Fin 2 →₀ ℕ) : MvPolynomial.coeff d P ∈ A := by
  classical
  by_cases hd : d ∈ P.support
  · rw [←zzcl P w hom d hd]
    have dw := hom d hd
    apply block_descent A h1728 hnz (d 0%3) (d 1%2) (d 0/3+d 1/2) (blocks P) _ _ (by omega)
    intro k hk
    rw [←zzb0 P w hom d hd]
    exact hq k (by omega)
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    exact A.zero_mem
theorem zz89 (A : Subring K) (h1728 : (1728:K)⁻¹ ∈ A)
    (hnz : (1728:K) ≠ 0) (P : MvPolynomial (Fin 2) K) (w : ℕ)
    (hom : ∀ d ∈ P.support, 4*d 0+6*d 1=w)
    (hq : ∀ k ≤ w/12, coeff k (MvPolynomial.eval₂ C ![E4,E6] P) ∈ A) :
    ∃ Q : MvPolynomial (Fin 2) A, Q.map A.subtype = P ∧
      ∀ d ∈ Q.support, 4*d 0+6*d 1=w := by
  obtain ⟨Q,he⟩ := zz9j A P (zz83 A h1728 hnz P w hom hq)
  refine ⟨Q,he,?_⟩
  intro d hd
  apply hom d
  rw [←he,MvPolynomial.support_map_of_injective Q Subtype.val_injective]
  exact hd
end
end A006077Level
end
end

section
noncomputable section
open UpperHalfPlane MvPolynomial PowerSeries ModularForm MatrixGroups
namespace A006077Level
open A006077Fourier A006077Bernoulli
theorem zz42 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (k : ℕ) (f : ModularForm 𝒮ℒ k)
    (hintegral : ∀ n ≤ k/12, (qExpansion 1 f).coeff n ∈ localCoefficients p) :
    ∃ P : MvPolynomial (Fin 2) (localCoefficients p),
      (∀ d ∈ P.support, 4*d 0+6*d 1=k) ∧
      MvPolynomial.eval₂ (PowerSeries.C.comp (localCoefficients p).subtype) ![E4,E6] P =
      qExpansion 1 f := by
  obtain ⟨P,hom,h⟩ := zz4k k f
  obtain ⟨Q,hm,hQ⟩ := zz89 (localCoefficients p) (zz8c hp)
    (by norm_num) P k hom (by intro n hn; rw [h]; exact hintegral n hn)
  exact ⟨Q,hQ,by rw [←MvPolynomial.eval₂_map,hm,h]⟩
theorem zz2n {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ∀ k ∈ [p-1,p+1], ∃ P : MvPolynomial (Fin 2) (localCoefficients p),
      (∀ d ∈ P.support, 4*d 0+6*d 1=k) ∧
      MvPolynomial.eval₂ (PowerSeries.C.comp (localCoefficients p).subtype) ![E4,E6] P =
      PowerSeries.map (Rat.castHom ℂ) (normalizedE k) := by
  intro k hk
  have hk' : k = p-1 ∨ k = p+1 := by simpa using hk
  have lower : 3 ≤ k := by omega
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ev : Even k := by rcases hk' with rfl|rfl <;> simp [hm, Nat.even_iff]
  obtain ⟨P,hP,heval⟩ := zz42 hp k (E lower)
    (by intro n _; rcases hk' with rfl|rfl
        · exact zz5h hp n
        · exact zz5e hp n)
  refine ⟨P,hP,heval.trans ?_⟩
  ext n
  simpa using zz0p lower ev n
end A006077Level
end
end

section
noncomputable section
namespace A006077Level
open A006077Hyper A006077Fourier A006077Bernoulli PowerSeries
open MvPolynomial
private def localRationals (p : ℕ) [Fact p.Prime] : Subring ℚ :=
  (localCoefficients p).comap (Rat.castHom ℂ)
theorem zz09 {p : ℕ} [Fact p.Prime] (q : ℚ) :
    q ∈ localRationals p ↔ (q.den : ZMod p) ≠ 0 := by
  change (∃ (r : ℚ) (a : ZMod p), Matches p r a ∧ (r : ℂ) = (q : ℂ)) ↔ _
  constructor
  · rintro ⟨r,a,hr,eq⟩
    have : r = q := by exact_mod_cast eq
    exact this ▸ hr.1
  · exact fun h => ⟨q,_,⟨h,rfl⟩,rfl⟩
private def complexEmbed (p : ℕ) [Fact p.Prime] : localRationals p →+* localCoefficients p :=
  ((Rat.castHom ℂ).comp (localRationals p).subtype).codRestrict (localCoefficients p) fun x => x.property
private def localEquiv (p : ℕ) [Fact p.Prime] : localRationals p ≃+* localCoefficients p := by
  apply RingEquiv.ofBijective (complexEmbed p)
  constructor
  · intro a b h
    apply Subtype.ext
    have eq : ((a:ℚ):ℂ) = ((b:ℚ):ℂ) := congrArg Subtype.val h
    exact_mod_cast eq
  · intro z
    obtain ⟨r,a,hr,he⟩ := z.property
    refine ⟨⟨r,(zz09 _).mpr hr.1⟩,Subtype.ext he⟩
theorem zz0g {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ∀ k ∈ [p-1,p+1], ∃ P : MvPolynomial (Fin 2) (localRationals p),
      (∀ d ∈ P.support, 4*d 0+6*d 1=k) ∧
      MvPolynomial.eval₂ (PowerSeries.C.comp (localRationals p).subtype) ![E4,E6] P = normalizedE k := by
  intro k hk
  obtain ⟨Q,hQ,heval⟩ := zz2n hp k hk
  let e := localEquiv p
  refine ⟨Q.map e.symm.toRingHom, ?_, ?_⟩
  · rw [MvPolynomial.support_map_of_injective _ e.symm.injective]
    exact hQ
  · apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.cast_injective)
    rw [←heval, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_right]
    have hc : (PowerSeries.map (Rat.castHom ℂ)).comp
        ((PowerSeries.C.comp (localRationals p).subtype).comp e.symm.toRingHom) =
        PowerSeries.C.comp (localCoefficients p).subtype := by
      ext z : 1
      change PowerSeries.map (Rat.castHom ℂ) (PowerSeries.C ((e.symm z : localRationals p) : ℚ)) =
        PowerSeries.C (z:ℂ)
      rw [PowerSeries.map_C]
      exact congrArg PowerSeries.C (congrArg Subtype.val (e.apply_symm_apply z))
    rw [MvPolynomial.eval₂_map,hc]
    congr 1
    funext i
    fin_cases i <;> simp [E4,E6]
end A006077Level
end
end

section
noncomputable section
namespace A006077Level
private def intoPadicIntegers (p : ℕ) [Fact p.Prime] : localRationals p →+* ℤ_[p] := by
  apply ((Rat.castHom ℚ_[p]).comp (localRationals p).subtype).codRestrict (PadicInt.subring p)
  intro q
  change ‖((q : ℚ) : ℚ_[p])‖ ≤ 1
  have hd := (zz09 (p:=p) (q:ℚ)).mp q.property
  rw [ne_eq,ZMod.natCast_eq_zero_iff] at hd
  rw [Rat.cast_def, norm_div, Padic.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd), div_one]
  exact Padic.norm_int_le_one _
private def reduceLocal (p r : ℕ) [Fact p.Prime] : localRationals p →+* ZMod (p^r) :=
  (PadicInt.toZModPow r).comp (intoPadicIntegers p)
theorem zz7c {p : ℕ} [Fact p.Prime] (r : ℕ) (q : localRationals p) :
    reduceLocal p r q * ((q:ℚ).den:ZMod (p^r)) = ((q:ℚ).num:ZMod (p^r)) := by
  have h : q * ((q:ℚ).den : localRationals p) = ((q:ℚ).num : localRationals p) := by
    apply Subtype.ext
    change (q:ℚ) * (q:ℚ).den = (q:ℚ).num
    exact Rat.mul_den_eq_num _
  simpa using congrArg (reduceLocal p r) h
end A006077Level
end
end

section
open UpperHalfPlane hiding I
open Real Complex
open scoped Manifold MatrixGroups ModularForm Topology
namespace Derivative
noncomputable section
private lemma zz1u {F : ℍ → ℂ} (hF : MDiff F) {z : ℍ} {M : ℝ}
    (hM : ∀ w : ℍ, z.im / 2 ≤ w.im → ‖F w‖ ≤ M) : ‖D F z‖ ≤ M / (π * z.im) := by
  have h2 : 0 < z.im / 2 := half_pos z.im_pos
  have him : ∀ w ∈ Metric.closedBall (z : ℂ) (z.im / 2), z.im / 2 ≤ w.im := fun w hw ↦ by
    have h := (abs_im_le_norm (w - (z : ℂ))).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at h
    linarith [h.1]
  have hbd (w) (hw : w ∈ Metric.sphere (↑z) (z.im / 2)) : ‖(F ∘ ofComplex) w‖ ≤ M := by
    have hwim := him w (Metric.sphere_subset_closedBall hw)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos (h2.trans_le hwim)]
    exact hM _ hwim
  have hd : ‖deriv (F ∘ ofComplex) (z : ℂ)‖ ≤ M / (z.im / 2) :=
    norm_deriv_le_of_forall_mem_sphere_norm_le h2
      ((UpperHalfPlane.mdifferentiable_iff.mp hF).diffContOnCl_ball
        fun w hw ↦ h2.trans_le (him w hw)) hbd
  calc ‖D F z‖ = (2 * π)⁻¹ * ‖deriv (F ∘ ofComplex) (z : ℂ)‖ := by
        simp [normalizedDerivOfComplex, Real.pi_nonneg]
    _ ≤ (2 * π)⁻¹ * (M / (z.im / 2)) := by gcongr
    _ = M / (π * z.im) := by ring
theorem zz0b {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsZeroAtImInfty (D F) := by
  rw [isBoundedAtImInfty_iff] at hb
  obtain ⟨M, A, hMA⟩ := hb
  rw [isZeroAtImInfty_iff]
  intro ε hε
  refine ⟨max (2 * A) (M / (π * ε)), fun z hz ↦ ?_⟩
  obtain ⟨hzA, hzε⟩ := max_le_iff.mp hz
  have hM : 0 ≤ M := (norm_nonneg _).trans (hMA z (by linarith [z.im_pos]))
  refine (zz1u hF fun w hw ↦ hMA w (by linarith)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(div_le_iff₀ (show (0 : ℝ) < π * ε by positivity)).mp hzε]
theorem zz0r {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsBoundedAtImInfty (D F) :=
  (zz0b hF hb).isBoundedAtImInfty
theorem zz0n {F : ℍ → ℂ} (k : ℂ) (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsBoundedAtImInfty (serreDerivative k F) :=
  Asymptotics.IsBigO.sub (zz0r hF hb) <|
    ((Filter.const_boundedAtFilter atImInfty (k * 12⁻¹)).mul
      EisensteinSeries.isBoundedAtImInfty_E2).mul hb
private noncomputable def serreDerivativeMF {Γ : Subgroup (GL (Fin 2) ℝ)} (k : ℤ)
    (f : ModularForm Γ k) (hΓ : Γ ≤ 𝒮ℒ := by rfl) : ModularForm Γ (k + 2) where
  toFun := serreDerivative k f
  slash_action_eq' g hg := by
    obtain ⟨γ, rfl⟩ := hΓ hg
    exact serreDerivative_slash_invariant f.holo' (f.slash_action_eq' _ hg)
  holo' := serreDerivative_mdifferentiable k f.holo'
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)]
    intro γ hγ
    rw [serreDerivative_slash_equivariant (F := (f : ℍ → ℂ)) f.holo']
    exact zz0n k (f.holo'.slash k γ)
      ((OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)).mp (f.bdd_at_cusps' hc) γ hγ)
@[simp]
lemma coe_serreDerivativeMF {Γ : Subgroup (GL (Fin 2) ℝ)} (k : ℤ) (f : ModularForm Γ k)
    (hΓ : Γ ≤ 𝒮ℒ) : serreDerivativeMF k f hΓ = serreDerivative k f := rfl
end
end Derivative
end

section
noncomputable section
open ModularForm Complex Filter Function Matrix.SpecialLinearGroup Metric Set
open UpperHalfPlane hiding I
open scoped Real MatrixGroups CongruenceSubgroup Topology Manifold
variable {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)} {h : ℝ} (f : F)
namespace UpperHalfPlane
private lemma zz04 {f : ℍ → ℂ} (hh : 0 < h) {c : ℕ → ℂ}
    (hf : ∀ (τ : ℍ), HasSum (fun m ↦ c m • (Periodic.qParam) h τ ^ m) (f τ)) {q : ℂ} (hq : ‖q‖ < 1)
    (hq1 : q ≠ 0) : HasSum (fun m ↦ c m • q ^ m) (cuspFunction h f q) := by
  have h1 := Periodic.im_invQParam_pos_of_norm_lt_one hh hq hq1
  let τ : ℍ := ⟨Periodic.invQParam h q, h1⟩
  have h2 := (Periodic.cuspFunction_eq_of_nonzero h (f ∘ ofComplex) hq1)
  have : cuspFunction h f q = f τ := by simpa [UpperHalfPlane.ofComplex_apply_of_im_pos h1]
    using! h2
  grind [hf τ, Periodic.qParam_right_inv]
private lemma zz2m {f : ℍ → ℂ} (hh : 0 < h) {c : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (c m) • (Periodic.qParam) h τ ^ m) (f τ)) :
    HasFPowerSeriesOnBall (update (cuspFunction h f) 0 (c 0)) (.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    · lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [smul_eq_mul, norm_mul, mul_comm, mul_left_comm, mul_assoc] using
        (zz04 hh hf (q := r) (by simpa using hr)
          (mod_cast hr')).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    rcases eq_or_ne y 0 with rfl | hy'
    · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (c 0)
    · simpa [update_of_ne hy', mul_comm]
        using zz04 hh hf hy hy'
theorem zz0e {f : ℍ → ℂ} {c : ℕ → ℂ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • (Periodic.qParam) h τ ^ m) (f τ)) :
    Tendsto f atImInfty (𝓝 (c 0)) := by
  have hfeq : f = fun τ : ℍ ↦ update (cuspFunction h f) 0 (c 0) ((Periodic.qParam) h τ) := by
    funext τ
    rw [update_of_ne (Periodic.qParam_ne_zero _)]
    exact (hf τ).unique (zz04 hh hf
      (Periodic.norm_qParam_lt_one hh τ.im_pos) (exp_ne_zero _))
  rw [hfeq]
  simpa [update_self, Function.comp_def] using
    (zz2m hh hf).hasFPowerSeriesAt.continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)
end UpperHalfPlane
namespace ModularFormClass
open SlashInvariantFormClass
protected theorem zz9c [ModularFormClass F Γ k] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) : Tendsto f atImInfty (𝓝 ((qExpansion h f).coeff 0)) :=
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  zz0e hh
    (hasSum_qExpansion hh (periodic_comp_ofComplex f hΓ) (holo f) (bdd_at_infty f))
end ModularFormClass
theorem EisensteinSeries.zz0l {k : ℕ} (hk : 3 ≤ k := by norm_num)
    (hk2 : Even k := by norm_num) : Tendsto (E hk : ℍ → ℂ) atImInfty (𝓝 1) := by
  simpa [E_qExpansion_coeff_zero hk hk2] using
    ModularFormClass.zz9c (E hk) one_pos one_mem_strictPeriods_SL
namespace EisensteinSeries
theorem tendsto_E2_atImInfty : Tendsto E2 atImInfty (𝓝 1) :=
  zz0e one_pos fun z ↦ by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using hasSum_qExpansion_E2 (z := z)
end EisensteinSeries
end
end

section
open UpperHalfPlane hiding I
open Real Complex Filter EisensteinSeries ModularForm
open scoped Manifold MatrixGroups Topology
namespace Derivative
noncomputable section
private lemma zz0u {k' : ℤ} {k l L : ℂ} {g F : ModularForm 𝒮ℒ k'}
    {f : ℍ → ℂ} (hF : F = serreDerivative k f)
    (hrank : Module.rank ℂ (ModularForm 𝒮ℒ k') = 1) (hf : MDiff f)
    (hl : Tendsto f atImInfty (𝓝 l)) (hg1 : Tendsto g atImInfty (𝓝 1))
    (hL : L = -(k * 12⁻¹ * l)) :
    serreDerivative k f = L • g := by
  have hg : g ≠ 0 := fun h ↦ one_ne_zero (tendsto_nhds_unique (h ▸ hg1) tendsto_const_nhds)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' g hg).mp (Module.rank_eq_one_iff_finrank_eq_one.mp hrank) F
  have hfg : serreDerivative k f = c • g := hF ▸ congrArg DFunLike.coe hc.symm
  have hlim : Tendsto (c • ⇑g) atImInfty (𝓝 (-(k * 12⁻¹ * l))) := hfg ▸ by
    simpa using (zz0b hf (hl.isBigO_one ℝ)).sub
      ((tendsto_E2_atImInfty.const_mul (k * 12⁻¹)).mul hl)
  rw [hfg, hL, ← tendsto_nhds_unique (hg1.const_mul c) hlim, mul_one]
theorem serreDerivative_E₄ : serreDerivative 4 E₄ = (-3⁻¹ : ℂ) • E₆ :=
  zz0u (F := serreDerivativeMF 4 E₄) rfl levelOne_weight_six_rank_one
    E₄.holo' zz0l zz0l (by norm_num)
theorem serreDerivative_E₆ : serreDerivative 6 E₆ = (-2⁻¹ : ℂ) • E₄ ^ 2 :=
  have hlim : Tendsto (fun z ↦ E₄ z ^ 2) atImInfty (𝓝 1) := by
    simpa using (zz0l).pow 2
  coe_pow E₄ 2 ▸ zz0u (F := serreDerivativeMF 6 E₆) (g := E₄.pow 2) rfl
    (by simpa [Nat.ModEq] using dimension_level_one 8 ⟨4, rfl⟩) E₆.holo'
    zz0l hlim (by norm_num)
lemma zz2r (γ : SL(2, ℤ)) :
    D (D2 γ) = fun z : ℍ ↦ -(γ 1 0 : ℂ) ^ 2 / denom γ z ^ 2 := by
  ext z
  have hcomp : (D2 γ ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w ↦ 2 * π * I * (γ 1 0 : ℂ) * denom γ w ^ (-1 : ℤ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [EisensteinSeries.D2, ofComplex_apply_of_im_pos hw, div_eq_mul_inv]
  simp only [normalizedDerivOfComplex, (((hasDerivAt_denom_zpow γ (-1) z).const_mul
    (2 * π * I * (γ 1 0 : ℂ))).congr_of_eventuallyEq hcomp).deriv]
  push_cast [show ((γ : GL (Fin 2) ℝ) 1 0 : ℝ) = (γ 1 0 : ℝ) by norm_cast]
  field_simp
private lemma zz14 (γ : SL(2, ℤ)) :
    serreDerivative 1 E2 ∣[(4 : ℤ)] γ = serreDerivative 1 E2 := by
  have hD2 : MDiff (D2 γ) := mdifferentiable_const.div (mdifferentiable_denom _) (denom_ne_zero _)
  have h₁₂ : serreDerivative 1 E2 = serreDerivative 2 E2 + (12⁻¹ : ℂ) • (E2 * E2) := by
    ext z
    simp; ring
  have hslash : serreDerivative 1 E2 ∣[(4 : ℤ)] γ =
      serreDerivative 2 (E2 ∣[(2 : ℤ)] γ) +
        (12⁻¹ : ℂ) • ((E2 ∣[(2 : ℤ)] γ) * (E2 ∣[(2 : ℤ)] γ)) := by
    have heq : serreDerivative 2 E2 ∣[(4 : ℤ)] γ = serreDerivative 2 (E2 ∣[(2 : ℤ)] γ) := by
      grind [serreDerivative_slash_equivariant (k := 2) E2_mdifferentiable (γ := γ)]
    rw [h₁₂, SlashAction.add_slash, SL_smul_slash, heq, show (4 : ℤ) = 2 + 2 from rfl,
      mul_slash_SL2]
  have hDD2 : D (D2 γ) = (1 / (24 * riemannZeta 2)) • (D2 γ * D2 γ) := by
    rw [zz2r, riemannZeta_two]
    ext z
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, EisensteinSeries.D2]
    field_simp [denom_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    linear_combination -24 * (γ 1 0 : ℂ) ^ 2 * I_sq
  rw [hslash, E2_slash_action, serreDerivative_sub 2 _ _ E2_mdifferentiable (hD2.const_smul _),
    serreDerivative_smul 2 _ _ hD2]
  ext z
  simp [hDD2]
  ring
private def serreDerivativeOneE2 : ModularForm 𝒮ℒ 4 where
  toFun := serreDerivative 1 E2
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ zz14 γ
  holo' := serreDerivative_mdifferentiable 1 E2_mdifferentiable
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦
    (zz14 γ).symm ▸
      zz0n 1 E2_mdifferentiable isBoundedAtImInfty_E2
theorem serreDerivative_E₂ : serreDerivative 1 E2 = (-12⁻¹ : ℂ) • E₄ :=
  zz0u (F := serreDerivativeOneE2) rfl levelOne_weight_four_rank_one
    E2_mdifferentiable tendsto_E2_atImInfty zz0l (by norm_num)
theorem normalizedDerivOfComplex_E₂ : D E2 = (12⁻¹ : ℂ) • (E2 ^ 2 - E₄) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₂
theorem normalizedDerivOfComplex_E₄ : D E₄ = (3⁻¹ : ℂ) • (E2 * E₄ - E₆) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₄
theorem normalizedDerivOfComplex_E₆ : D E₆ = (2⁻¹ : ℂ) • (E2 * E₆ - E₄ ^ 2) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₆
end
end Derivative
end

section
noncomputable section
namespace A006077Fourier
open PowerSeries UpperHalfPlane
open scoped Manifold
private abbrev HolAtCusp (f : ℍ → ℂ) := AnalyticAt ℂ (cuspFunction 1 f) 0
private theorem hol_mul {f g : ℍ → ℂ} (hf : HolAtCusp f) (hg : HolAtCusp g) : HolAtCusp (f * g) := by
  unfold HolAtCusp
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg
private theorem hol_sub {f g : ℍ → ℂ} (hf : HolAtCusp f) (hg : HolAtCusp g) : HolAtCusp (f - g) := by
  unfold HolAtCusp
  rw [cuspFunction_sub hf.continuousAt hg.continuousAt]
  exact hf.sub hg
private theorem hol2 : HolAtCusp EisensteinSeries.E2 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (by simpa using zz12)
    E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
private theorem hol4 : HolAtCusp ModularForm.E₄ :=
  ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos one_mem_strictPeriods_SL
private theorem hol6 : HolAtCusp ModularForm.E₆ :=
  ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos one_mem_strictPeriods_SL
private theorem zz4m (f : PowerSeries ℂ) :
    theta f = (12 : ℂ) • (X * derivative ℂ f) := by simp [theta, Algebra.smul_def, mul_assoc, map_ofNat]
theorem zz1m
    (d2 : qExpansion 1 (Derivative.normalizedDerivOfComplex EisensteinSeries.E2) = X * derivative ℂ E2)
    (d4 : qExpansion 1 (Derivative.normalizedDerivOfComplex ModularForm.E₄) = X * derivative ℂ E4)
    (d6 : qExpansion 1 (Derivative.normalizedDerivOfComplex ModularForm.E₆) = X * derivative ℂ E6) :
    Equations ℂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zz4m, ← d2, Derivative.normalizedDerivOfComplex_E₂, pow_two,
        qExpansion_smul (hol_sub (hol_mul hol2 hol2) hol4), qExpansion_sub (hol_mul hol2 hol2) hol4,
        qExpansion_mul hol2 hol2, zz0f, zz00, smul_smul]
    norm_num [pow_two]
  · rw [zz4m, ← d4, Derivative.normalizedDerivOfComplex_E₄,
        qExpansion_smul (hol_sub (hol_mul hol2 hol4) hol6), qExpansion_sub (hol_mul hol2 hol4) hol6,
        qExpansion_mul hol2 hol4, zz0f, zz00,
        zz03, smul_smul]
    norm_num [Algebra.smul_def, map_ofNat]
  · rw [zz4m, ← d6, Derivative.normalizedDerivOfComplex_E₆, pow_two,
        qExpansion_smul (hol_sub (hol_mul hol2 hol6) (hol_mul hol4 hol4)),
        qExpansion_sub (hol_mul hol2 hol6) (hol_mul hol4 hol4), qExpansion_mul hol2 hol6,
        qExpansion_mul hol4 hol4, zz0f, zz00,
        zz03, smul_smul]
    norm_num [Algebra.smul_def, map_ofNat, pow_two]
end A006077Fourier
end
end

section
noncomputable section
namespace A006077Fourier
open Complex UpperHalfPlane Function Filter PowerSeries Metric
open scoped Topology Manifold Real
private theorem zz2l {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) (1 : ℝ)) (hhol : MDiff f)
    (hb : IsBoundedAtImInfty f) (z : ℍ) :
    Derivative.normalizedDerivOfComplex f z =
      Periodic.qParam 1 z * deriv (UpperHalfPlane.cuspFunction 1 f) (Periodic.qParam 1 z) := by
  have he : UpperHalfPlane.cuspFunction 1 f ∘ Periodic.qParam 1 = f ∘ ofComplex :=
    funext (Function.Periodic.eq_cuspFunction one_ne_zero hper)
  have hF := UpperHalfPlane.differentiableAt_cuspFunction one_pos hper hhol hb
    (Periodic.norm_qParam_lt_one (h := 1) one_pos z.im_pos)
  have hq : HasDerivAt (Periodic.qParam 1) (Periodic.qParam 1 z * (2 * Real.pi * Complex.I)) (z : ℂ) := by
    change HasDerivAt (fun w : ℂ => exp (2 * Real.pi * Complex.I * w / ((1 : ℝ) : ℂ))) _ _
    simpa [Periodic.qParam] using
      ((hasDerivAt_id (z : ℂ)).const_mul (2 * Real.pi * Complex.I : ℂ)).cexp
  rw [Derivative.normalizedDerivOfComplex, ← he, (hF.hasDerivAt.comp _ hq).deriv]
  field_simp [two_pi_I_ne_zero]
theorem zz0o {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) (1 : ℝ)) (hhol : MDiff f)
    (hb : IsBoundedAtImInfty f) :
    UpperHalfPlane.qExpansion 1 (Derivative.normalizedDerivOfComplex f) =
      PowerSeries.X * PowerSeries.derivative ℂ (UpperHalfPlane.qExpansion 1 f) := by
  let F := UpperHalfPlane.cuspFunction 1 f
  let H := UpperHalfPlane.cuspFunction 1 (Derivative.normalizedDerivOfComplex f)
  have ha : AnalyticAt ℂ F 0 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hhol hb
  have off (q : ℂ) (hq : ‖q‖ < 1) (hne : q ≠ 0) : H q = q * deriv F q := by
    have hi := Periodic.im_invQParam_pos_of_norm_lt_one (h := 1) one_pos hq hne
    have h := zz2l hper hhol hb ⟨Periodic.invQParam 1 q, hi⟩
    change (Periodic.cuspFunction 1 ((Derivative.normalizedDerivOfComplex f) ∘ ofComplex)) q = _
    rw [Periodic.cuspFunction_eq_of_nonzero _ _ hne]
    simpa [ofComplex_apply_of_im_pos hi, Periodic.qParam_right_inv one_ne_zero hne, F] using h
  have hnear : H =ᶠ[𝓝[≠] 0] fun q => q * deriv F q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hn hq using off q (mem_ball_zero_iff.mp hq) hn
  have hzero : H 0 = 0 := by
    have hcont : ContinuousAt (fun q => q * deriv F q) 0 := continuousAt_id.mul ha.deriv.continuousAt
    have ht : Tendsto H (𝓝[≠] 0) (𝓝 0) :=
      ((by simpa using hcont.continuousWithinAt.tendsto : Tendsto
        (fun q => q * deriv F q) (𝓝[≠] 0) (𝓝 0))).congr' hnear.symm
    exact (Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _).trans ht.limUnder_eq
  have he : H =ᶠ[𝓝 0] fun q => q * deriv F q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    rcases eq_or_ne q 0 with rfl | hn
    · simpa using hzero
    · exact off q (mem_ball_zero_iff.mp hq) hn
  ext n
  cases n with
  | zero => simpa [UpperHalfPlane.qExpansion_coeff, H] using hzero
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, UpperHalfPlane.qExpansion_coeff,
      UpperHalfPlane.qExpansion_coeff]
    change _ * iteratedDeriv (n+1) H 0 = _ * iteratedDeriv (n+1) F 0 * _
    rw [he.iteratedDeriv_eq (n + 1), iteratedDeriv_fun_mul (f := fun q : ℂ => q)
        (g := deriv F) (by fun_prop) ha.deriv.contDiffAt]
    simp only [iteratedDeriv_fun_id_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single 1]
    · simp [← iteratedDeriv_succ']
      ring
    · intro b _ h
      simp [h]
    · simp
end A006077Fourier
end
end

section
noncomputable section
namespace A006077Fourier
open PowerSeries UpperHalfPlane
theorem zz9u : Equations ℂ := by
  apply zz1m
  · rw [zz0o (by simpa using zz12)
        E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2, zz0f]
  · rw [zz0o (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
        one_mem_strictPeriods_SL) (ModularFormClass.holo ModularForm.E₄)
        (ModularFormClass.bdd_at_infty ModularForm.E₄), zz00]
  · rw [zz0o (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
        one_mem_strictPeriods_SL) (ModularFormClass.holo ModularForm.E₆)
        (ModularFormClass.bdd_at_infty ModularForm.E₆), zz03]
theorem zz7e (K : Type*) [CommRing K] : Equations K := by
  apply zz94 (Int.castRingHom K)
  exact (zz38 (Int.castRingHom ℂ) Int.cast_injective).mpr zz9u
theorem zz5g {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    evalFourier (A006077Integral.R^[p - 2] A006077Integral.a) = depleted p :=
  zzaw hp (zz7e (ZMod p))
end A006077Fourier
end
end

section
namespace A006077Bernoulli
open PowerSeries A006077Hyper A006077Fourier
theorem zz2s {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (n : ℕ) :
    Matches p (coeff n (C ((p:ℚ)⁻¹) * (normalizedE (p-1) -
      expand p (Fact.out : p.Prime).ne_zero (normalizedE (p-1)))))
      (coeff n (depleted p)) := by
  rw [coeff_C_mul,map_sub,coeff_expand,depleted,coeff_mk]
  by_cases hn : n=0
  · subst n
    simpa using Matches.zero p
  have step : p-1-1 = p-2 := by omega
  have hE (i : ℕ) (hi : i ≠ 0) :
      coeff i (normalizedE (p-1)) =
        (-2*((p-1:ℕ):ℚ)/bernoulli (p-1)) * (divisorCoeff (p-2) i : ℚ) := by
    simp [normalizedE,hi,step]
  rw [hE n hn]
  by_cases hpn : p ∣ n
  · have hq : n/p ≠ 0 :=
      (Nat.div_ne_zero_iff_of_dvd hpn).2 ⟨hn,(Fact.out : p.Prime).ne_zero⟩
    rw [if_pos hpn,if_pos hpn,hE (n/p) hq]
    have hdiff := (zz0t p (p-2) n).add (zz0t p (p-2) (n/p)).neg
    have hm := (zz0c hp).mul hdiff
    convert hm using 1
    · simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · ring
  · rw [if_neg hpn,if_neg hpn,sub_zero,sub_zero]
    have hm := (zz0c hp).mul (zz0t p (p-2) n)
    convert hm using 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
end A006077Bernoulli
end

section
namespace A006077Bernoulli
open A006077Hyper A006077Fourier A006077Cartier PowerSeries
theorem zz2c {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (n : ℕ) :
    Matches p (coeff n (normalizedE (p-1) * (C ((p:ℚ)⁻¹) *
      (normalizedE (p-1) - expand p (Fact.out : p.Prime).ne_zero (normalizedE (p-1))))))
      (coeff n ((theta : PowerSeries (ZMod p) → PowerSeries (ZMod p))^[p-2] E2)) := by
  rw [zz1y (by omega)]
  have full := jet_mul (n:=n) (fun i _ => zz08 hp i)
    (fun i _ => zz2s hp i)
  simpa using full
end A006077Bernoulli
end

section
namespace A006077Fourier
open A006077Hyper
variable {p : ℕ} [Fact p.Prime] {q x y : ℚ}
theorem zz8h (h : Matches p q 0) :
    ((q / (p : ℚ)).den : ZMod p) ≠ 0 := by
  have hr := h.2
  rw [Rat.cast_def, div_eq_zero_iff] at hr
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp (hr.resolve_right h.1)
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he : q / p = Rat.divInt b q.den := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff hp]
    have hd := q.num_div_den
    rw [hb, Int.cast_mul, Int.cast_natCast] at hd
    calc
      q = (p : ℚ) * b / q.den := hd.symm
      _ = _ := by ring
  have dvd : (q / p).den ∣ q.den := by
    rw [he]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd b q.den)
  intro hz
  exact h.1 ((ZMod.natCast_eq_zero_iff _ _).mpr (((ZMod.natCast_eq_zero_iff _ _).mp hz).trans dvd))
end A006077Fourier
end

section
noncomputable section
namespace A006077Fourier
open PowerSeries A006077Bernoulli A006077Cartier A006077Hyper
variable {p : ℕ} [Fact p.Prime]
private theorem matches_int (c : ℤ) : Matches p (c : ℚ) (c : ZMod p) := by
  simp [Matches]
theorem zz54 {ι : Type*} (P : MvPolynomial ι ℤ)
    (u : ι → PowerSeries ℚ) (v : ι → PowerSeries (ZMod p)) (n : ℕ)
    (hm : ∀ t i, i ≤ n → Matches p (coeff i (u t)) (coeff i (v t))) :
    Matches p (coeff n (MvPolynomial.aeval u P)) (coeff n (MvPolynomial.aeval v P)) := by
  induction P using MvPolynomial.induction_on generalizing n with
  | C c =>
    simp only [eq_intCast, map_intCast]
    rw [← map_intCast (C : ℚ →+* PowerSeries ℚ) c, ← map_intCast (C : ZMod p →+* PowerSeries (ZMod p)) c,
      coeff_C, coeff_C]
    by_cases hn : n = 0
    · simpa [hn] using matches_int (p := p) c
    · simpa [hn] using Matches.zero p
  | add P Q hP hQ =>
    simp only [map_add]
    exact (hP n hm).add (hQ n hm)
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact jet_mul (fun j hj => hP j (fun t k hk => hm t k (hk.trans hj))) (hm i)
private def ordinaryCoordinates (p : ℕ) : Fin 3 → PowerSeries ℚ :=
  ![normalizedE (p + 1) * (normalizedE (p - 1))⁻¹, normalizedE 4, normalizedE 6]
private theorem zz15 (c : ℤ) (k n : ℕ) :
    Matches p (coeff n (eisenstein c k : PowerSeries ℚ))
      (coeff n (eisenstein c k : PowerSeries (ZMod p))) := by
  simp only [eisenstein, coeff_mk]
  by_cases hn : n = 0
  · simpa [hn] using Matches.one p
  · simpa [hn, divisorCoeff, A006077Split.divisorSum] using (matches_int (p := p) c).mul (zz0t p k n)
private theorem zzcw : normalizedE 4 = (E4 : PowerSeries ℚ) := by
  ext n
  norm_num [E4, eisenstein, normalizedE, show bernoulli 4 = -1/30 by decide +kernel]
private theorem ordinary_six : normalizedE 6 = (E6 : PowerSeries ℚ) := by
  ext n
  norm_num [E6, eisenstein, normalizedE, show bernoulli 6 = 1/42 by decide +kernel]
theorem zz2q (hp : 7 ≤ p) (P : A006077Integral.P) (n : ℕ) :
    Matches p (coeff n (MvPolynomial.aeval (ordinaryCoordinates p) P))
      (coeff n (evalFourier P : PowerSeries (ZMod p))) := by
  apply zz54 P
  intro t j _
  fin_cases t
  · exact zz16 hp j
  · change Matches p (coeff j (normalizedE 4)) (coeff j E4)
    rw [zzcw]
    exact zz15 240 3 j
  · change Matches p (coeff j (normalizedE 6)) (coeff j E6)
    rw [ordinary_six]
    exact zz15 (-504) 5 j
theorem zz20 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (n : ℕ) :
    let A := normalizedE (p - 1)
    let VA := expand p (Fact.out : p.Prime).ne_zero A
    let G := MvPolynomial.aeval (ordinaryCoordinates p) (A006077Integral.R^[p - 2] A006077Integral.a)
    Matches p (coeff n (G - A * (C ((p : ℚ)⁻¹) * (A - VA)))) 0 := by
  dsimp only
  rw [map_sub, sub_eq_add_neg]
  have hg := zz2q hp (A006077Integral.R^[p - 2] A006077Integral.a) n
  have ha := zz2c hp n
  rw [zz5g (by omega)] at hg
  rw [zz1y (by omega)] at ha
  simpa using hg.add ha.neg
theorem zz1l (hp : 7 ≤ p) (n : ℕ) :
    let A := normalizedE (p - 1)
    let VA := expand p (Fact.out : p.Prime).ne_zero A
    let G := MvPolynomial.aeval (ordinaryCoordinates p) (A006077Integral.R^[p - 2] A006077Integral.a)
    (((coeff n (C (p : ℚ) * G - A * (A - VA)) / (p : ℚ) ^ 2).den : ℕ) : ZMod p) ≠ 0 := by
  let A := normalizedE (p - 1)
  let VA := expand p (Fact.out : p.Prime).ne_zero A
  let G := MvPolynomial.aeval (ordinaryCoordinates p) (A006077Integral.R^[p - 2] A006077Integral.a)
  let delta := C (p : ℚ) * G - A * (A - VA)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have scale : C (p : ℚ)⁻¹ * delta = G - A * (C (p : ℚ)⁻¹ * (A - VA)) := by
    dsimp only [delta]
    rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul]
    ring
  have h := zz20 hp n
  change Matches p (coeff n (G - A * (C (p : ℚ)⁻¹ * (A - VA)))) 0 at h
  rw [← scale, coeff_C_mul] at h
  change (((coeff n delta / (p : ℚ) ^ 2).den : ℕ) : ZMod p) ≠ 0
  rw [show coeff n delta / (p : ℚ) ^ 2 = ((p : ℚ)⁻¹ * coeff n delta) / (p : ℚ) by
    simp only [div_eq_mul_inv]; ring]
  exact zz8h h
end A006077Fourier
end
end

section
noncomputable section
namespace A006077Level
open PowerSeries A006077Bernoulli A006077Fourier
variable {p : ℕ} [Fact p.Prime]
private def integralLift (x : PowerSeries ℚ) (hx : ∀ n, ((x.coeff n).den : ZMod p) ≠ 0) :
    PowerSeries (localRationals p) := mk fun n => ⟨x.coeff n, (zz09 _).mpr (hx n)⟩
private theorem cast_lift (x : PowerSeries ℚ) (hx : ∀ n, ((x.coeff n).den : ZMod p) ≠ 0) :
    map (localRationals p).subtype (integralLift x hx) = x := by
  ext n
  simp [integralLift]
private def localA (hp : 7 ≤ p) := integralLift (normalizedE (p-1)) (fun n => (zz08 hp n).1)
private def localD (hp : 7 ≤ p) := integralLift (normalizedE (p+1)) (fun n => (zz0x hp n).1)
private def localQuotient (hp : 7 ≤ p) := integralLift (normalizedE (p+1)*(normalizedE (p-1))⁻¹)
  (fun n => (zz16 hp n).1)
@[simp] theorem cast_localA (hp : 7 ≤ p) :
    map (localRationals p).subtype (localA hp) = normalizedE (p-1) := cast_lift _ _
@[simp] theorem cast_localD (hp : 7 ≤ p) :
    map (localRationals p).subtype (localD hp) = normalizedE (p+1) := cast_lift _ _
@[simp] theorem zz3g (hp : 7 ≤ p) :
    map (localRationals p).subtype (localQuotient hp) = normalizedE (p+1)*(normalizedE (p-1))⁻¹ :=
  cast_lift _ _
theorem zz7g (hp : 7 ≤ p) : localA hp * localQuotient hp = localD hp := by
  apply map_injective (localRationals p).subtype Subtype.val_injective
  rw [map_mul,cast_localA,zz3g,cast_localD,mul_left_comm,PowerSeries.mul_inv_cancel,mul_one]
  simp [normalizedE]
@[simp] theorem zzbw (hp : 7 ≤ p) : constantCoeff (localA hp) = 1 := by
  apply Subtype.ext
  change (normalizedE (p-1)).coeff 0 = 1
  simp [normalizedE]
private def ordinaryG {K : Type*} [CommRing K] (p : ℕ) (e : PowerSeries K) : PowerSeries K :=
  MvPolynomial.aeval ![e, E4, E6] (A006077Integral.R^[p-2] A006077Integral.a)
private theorem map_eval {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (u : Fin 3 → PowerSeries K) (P : MvPolynomial (Fin 3) ℤ) :
    map φ (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun i => map φ (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eq_intCast, map_intCast]
  | add P Q hP hQ => simp [hP,hQ]
  | mul_X P i hP => simp [hP]
omit [Fact p.Prime] in
@[simp] theorem map_ordinaryG {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (e : PowerSeries K) : map φ (ordinaryG p e) = ordinaryG p (map φ e) := by
  unfold ordinaryG
  rw [map_eval]
  congr 1
  ext i
  fin_cases i <;> simp [E4,E6]
private theorem cast_localG (hp : 7 ≤ p) :
    map (localRationals p).subtype (ordinaryG p (localQuotient hp)) =
    MvPolynomial.aeval (ordinaryCoordinates p) (A006077Integral.R^[p-2] A006077Integral.a) := by
  rw [map_ordinaryG,zz3g]
  unfold ordinaryG
  congr 2
  funext i
  fin_cases i
  · rfl
  · change (E4 : PowerSeries ℚ) = normalizedE 4
    ext n
    norm_num [E4,eisenstein,normalizedE,show bernoulli 4 = -1/30 by decide +kernel]
  · change (E6 : PowerSeries ℚ) = normalizedE 6
    ext n
    norm_num [E6,eisenstein,normalizedE,show bernoulli 6 = 1/42 by decide +kernel]
theorem zz7b (q : localRationals p)
    (h : (((q:ℚ)/(p:ℚ)^2).den : ZMod p) ≠ 0) : reduceLocal p 2 q = 0 := by
  let b : localRationals p := ⟨(q:ℚ)/(p:ℚ)^2, (zz09 _).mpr h⟩
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have eq : q = (p : localRationals p)^2 * b := by
    apply Subtype.ext
    change (q:ℚ) = (p:ℚ)^2 * ((q:ℚ)/(p:ℚ)^2)
    field_simp
  rw [eq,map_mul,map_pow,map_natCast,show (p : ZMod (p^2))^2 = 0 by
    rw [←Nat.cast_pow,ZMod.natCast_self],zero_mul]
theorem zz88 (hp : 7 ≤ p) :
    let A := map (reduceLocal p 2) (localA hp)
    let e := map (reduceLocal p 2) (localQuotient hp)
    C (p : ZMod (p^2)) * ordinaryG p e =
      A * (A - expand p (Fact.out : p.Prime).ne_zero A) := by
  dsimp only
  let δ := C (p : localRationals p) * ordinaryG p (localQuotient hp) -
    localA hp * (localA hp - expand p (Fact.out : p.Prime).ne_zero (localA hp))
  have hδ : map (reduceLocal p 2) δ = 0 := by
    ext n
    rw [coeff_map, map_zero]
    apply zz7b
    have hc := congrArg (coeff n) (show map (localRationals p).subtype δ =
        C (p:ℚ) * MvPolynomial.aeval (ordinaryCoordinates p) (A006077Integral.R^[p-2] A006077Integral.a) -
        normalizedE (p-1) * (normalizedE (p-1) - expand p (Fact.out : p.Prime).ne_zero (normalizedE (p-1)))
        by simp only [δ,map_sub,map_mul,map_natCast,cast_localA,cast_localG,map_expand])
    rw [coeff_map] at hc
    change (((((localRationals p).subtype ((coeff n) δ))/(p:ℚ)^2).den : ℕ) : ZMod p) ≠ 0
    rw [hc]
    exact zz1l hp n
  apply sub_eq_zero.mp
  simpa [δ] using hδ
end A006077Level
end
end

section
noncomputable section
namespace A006077Level
open PowerSeries A006077Bernoulli A006077Fourier
open MvPolynomial
private def levelExpansion {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) : PowerSeries K :=
  MvPolynomial.eval₂ PowerSeries.C ![E4,E6] P
theorem zz3b {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (P : MvPolynomial (Fin 2) K) :
    PowerSeries.map φ (levelExpansion P) = levelExpansion (P.map φ) := by
  unfold levelExpansion
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP,hQ]
  | mul_X P i hP =>
    rw [MvPolynomial.eval₂_mul,map_mul,hP,map_mul,MvPolynomial.eval₂_mul]
    congr 1
    fin_cases i <;> simp [E4,E6]
variable {p : ℕ} [Fact p.Prime]
theorem zz1x (hp : 7 ≤ p) :
    ∃ A D : MvPolynomial (Fin 2) (ZMod (p^2)),
      (∀ d ∈ A.support, 4*d 0+6*d 1=p-1) ∧
      (∀ d ∈ D.support, 4*d 0+6*d 1=p+1) ∧
      levelExpansion A = PowerSeries.map (reduceLocal p 2) (localA hp) ∧
      levelExpansion D = PowerSeries.map (reduceLocal p 2) (localD hp) := by
  let red := reduceLocal p 2
  have convertPoly (P : MvPolynomial (Fin 2) (localRationals p))
      (S : PowerSeries (localRationals p)) (h :
      MvPolynomial.eval₂ (PowerSeries.C.comp (localRationals p).subtype) ![E4,E6] P =
      PowerSeries.map (localRationals p).subtype S) :
      levelExpansion (P.map red) = PowerSeries.map red S := by
    rw [←zz3b]
    apply congrArg (PowerSeries.map red)
    apply PowerSeries.map_injective (localRationals p).subtype Subtype.val_injective
    rw [zz3b,levelExpansion,MvPolynomial.eval₂_map,h]
  obtain ⟨A,hA,ea⟩ := zz0g hp (p-1) (by simp)
  obtain ⟨D,hD,ed⟩ := zz0g hp (p+1) (by simp)
  exact ⟨A.map red,D.map red,fun d h => hA d (MvPolynomial.support_map_subset red A h),
    fun d h => hD d (MvPolynomial.support_map_subset red D h),
    convertPoly A (localA hp) (by simpa using ea), convertPoly D (localD hp) (by simpa using ed)⟩
end A006077Level
end
end

section
namespace A006077Ordinary
open Finset PowerSeries MvPolynomial A006077Fourier
theorem zz6a {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : 0 < r)
    (m : ℕ) (P Q : MvPolynomial (Fin 2) (ZMod (p^r)))
    (hP : ∀ d ∈ P.support, 4*d 0+6*d 1=6*m)
    (hQ : ∀ d ∈ Q.support, 4*d 0+6*d 1=6*m)
    (eq : eval₂ PowerSeries.C ![E4,E6] P = eval₂ PowerSeries.C ![E4,E6] Q) : P = Q := by
  classical
  let n := (m+1)/2
  let t := (m%2)
  let Y : MvPolynomial (Fin 2) (ZMod (p^r)) := MvPolynomial.X 1
  have primed (F : MvPolynomial (Fin 2) (ZMod (p^r)))
      (hm : ∀ d ∈ F.support, 4*d 0+6*d 1=6*m) :
      ∀ d ∈ (F*Y^t).support, 4*d 0+6*d 1=12*n := by
    intro d hd
    have hmono : Y^t = monomial (Finsupp.single 1 t) (1:ZMod (p^r)) := by simp [Y,X_pow_eq_monomial]
    have inc := support_mul F (Y^t) hd
    rw [hmono] at inc
    obtain ⟨c,hc,e,he,de⟩ := Finset.mem_add.mp inc
    have hev := support_monomial_subset he
    rw [Finset.mem_singleton] at hev
    subst e
    have w := hm c hc
    subst d
    simp only [Finsupp.add_apply,Finsupp.single_apply]
    dsimp [t,n]
    omega
  let A := P*Y^t
  let B := Q*Y^t
  have q : eval₂ PowerSeries.C ![E4,E6] A = eval₂ PowerSeries.C ![E4,E6] B := by
    simp [A,B,eval₂_mul,eq]
  have raw (F : MvPolynomial (Fin 2) (ZMod (p^r))) : eval₂ MvPolynomial.C
      ![(MvPolynomial.X (0:Fin 2)),MvPolynomial.X 1] F = F := by
    have v : ![(MvPolynomial.X (0:Fin 2) : MvPolynomial (Fin 2) (ZMod (p^r))),MvPolynomial.X 1] = MvPolynomial.X := by
      funext j
      fin_cases j <;> rfl
    rw [v,eval₂_eta]
  have e : A=B := by
    rw [←raw A,←raw B,zz0k A n (primed P hP),zz0k B n (primed Q hQ)]
    apply zz66 _ _ _ _ cusp (E6^2) cusp_zero (by simpa using unit1728 hp hp3 hr) (by simp)
    intro k _
    simpa only [zz0k A n (primed P hP),zz0k B n (primed Q hQ),cusp,sub_add_cancel] using
      congrArg (PowerSeries.coeff k) q
  exact (isRegular_X_pow (R:=ZMod (p^r)) (n:=(1:Fin 2)) t).right e
end A006077Ordinary
end

section
noncomputable section
namespace A006077Canonical
open A006077Ordinary A006077Fourier
private def squareReduction (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
private theorem zz6s (p : ℕ) [Fact p.Prime] (a : (ZMod (p^2))) (h : squareReduction p a=0) :
    a = (p:(ZMod (p^2)))*((a.val/p:ℕ):(ZMod (p^2))) := by
  have same : squareReduction p a = (a.val:ZMod p) := by
    rw [←map_natCast (squareReduction p),ZMod.natCast_zmod_val]
  have hp : p ∣ a.val := (ZMod.natCast_eq_zero_iff _ _).mp (same ▸ h)
  rw [← Nat.cast_mul,Nat.mul_div_cancel' hp,ZMod.natCast_zmod_val]
theorem zz3h {p k : ℕ} [Fact p.Prime] (P Q : (MvPolynomial (Fin 2) ((ZMod (p^2)))))
    (hP : ∀ d ∈ P.support, 4*d 0+6*d 1=k) (hQ : ∀ d ∈ Q.support, 4*d 0+6*d 1=k)
    (e : MvPolynomial.map (squareReduction p) P = MvPolynomial.map (squareReduction p) Q) :
    ∃ B : (MvPolynomial (Fin 2) ((ZMod (p^2)))), (∀ d ∈ B.support, 4*d 0+6*d 1=k) ∧ P=Q+(p:(MvPolynomial (Fin 2) ((ZMod (p^2)))))*B := by
  classical
  let T := P-Q
  let B : (MvPolynomial (Fin 2) ((ZMod (p^2)))) := ∑ i ∈ T.support,
    MvPolynomial.monomial i (((MvPolynomial.coeff i T).val/p:ℕ):(ZMod (p^2)))
  have mapped : MvPolynomial.map (squareReduction p) T = 0 := by
    simp [T,e]
  have cB (d : Fin 2 →₀ ℕ) : MvPolynomial.coeff d B =
      if d ∈ T.support then (((MvPolynomial.coeff d T).val/p:ℕ):(ZMod (p^2))) else 0 := by
    simp [B,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  have hw : ∀ d ∈ B.support, 4*d 0+6*d 1=k := by
    intro d hd
    have td : d ∈ T.support := by
      by_contra no
      exact (MvPolynomial.mem_support_iff.mp hd) (by simp [cB,no])
    by_cases pd : d ∈ P.support
    · exact hP d pd
    by_cases qd : d ∈ Q.support
    · exact hQ d qd
    exact ((MvPolynomial.mem_support_iff.mp td) (by
      simp only [T,MvPolynomial.coeff_sub,
        not_ne_iff.mp (fun h => pd (MvPolynomial.mem_support_iff.mpr h)),
        not_ne_iff.mp (fun h => qd (MvPolynomial.mem_support_iff.mpr h)),sub_zero])).elim
  have lift : T=(p:(MvPolynomial (Fin 2) ((ZMod (p^2)))))*B := by
    ext d
    rw [←map_natCast (MvPolynomial.C (σ:=Fin 2) : ZMod (p^2) →+* ((MvPolynomial (Fin 2) ((ZMod (p^2)))))) p,MvPolynomial.coeff_C_mul,cB]
    by_cases td : d ∈ T.support
    · rw [if_pos td]
      apply zz6s
      simpa only [MvPolynomial.coeff_map,MvPolynomial.coeff_zero] using
        congrArg (MvPolynomial.coeff d) mapped
    · rw [if_neg td,mul_zero]
      exact not_ne_iff.mp fun nz => td (MvPolynomial.mem_support_iff.mpr nz)
  exact ⟨B,hw,by rw [←lift]; dsimp only [T]; ring⟩
private theorem zza6 (p : ℕ) (P : (MvPolynomial (Fin 2) ((ZMod (p^2))))) :
    PowerSeries.map (squareReduction p) (MvPolynomial.eval₂ PowerSeries.C ![E4,E6] P) =
      MvPolynomial.eval₂ PowerSeries.C ![E4,E6] (MvPolynomial.map (squareReduction p) P) := by
  rw [MvPolynomial.hom_eval₂,MvPolynomial.eval₂_map]
  congr 1
  · ext a; simp
  · funext j
    fin_cases j <;> simp [E4,E6]
theorem zz5c {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) (A L : (MvPolynomial (Fin 2) ((ZMod (p^2)))))
    (hA : ∀ d ∈ A.support, 4*d 0+6*d 1=p-1) (hL : ∀ d ∈ L.support, 4*d 0+6*d 1=p-1)
    (qA : PowerSeries.map (squareReduction p) (MvPolynomial.eval₂ PowerSeries.C ![E4,E6] A)=1)
    (qL : PowerSeries.map (squareReduction p) (MvPolynomial.eval₂ PowerSeries.C ![E4,E6] L)=1) :
    ∃ B : (MvPolynomial (Fin 2) ((ZMod (p^2)))), (∀ d ∈ B.support, 4*d 0+6*d 1=p-1) ∧ A=L+(p:(MvPolynomial (Fin 2) ((ZMod (p^2)))))*B := by
  apply zz3h A L hA hL
  have prime : p.Prime := Fact.out
  have one := prime.one_lt
  let DN (q : ℕ) := ∀ (P Q : MvPolynomial (Fin 2) (ZMod q)),
      (∀ d ∈ P.support, 4*d 0+6*d 1=6*l) →
      (∀ d ∈ Q.support, 4*d 0+6*d 1=6*l) →
      MvPolynomial.eval₂ PowerSeries.C ![E4,E6] P = MvPolynomial.eval₂ PowerSeries.C ![E4,E6] Q → P=Q
  have detect : DN p := Eq.mp (congrArg DN (pow_one p))
    (zz6a (p:=p) (r:=1) prime (by omega) (by decide) l)
  apply detect
  · intro d hd
    simpa only [sp,Nat.add_sub_cancel] using hA d (MvPolynomial.support_map_subset _ _ hd)
  · intro d hd
    simpa only [sp,Nat.add_sub_cancel] using hL d (MvPolynomial.support_map_subset _ _ hd)
  · rw [←zza6,←zza6,qA,qL]
end A006077Canonical
end
end

section
noncomputable section
namespace A006077Level
open PowerSeries A006077Canonical A006077Bernoulli
variable {p : ℕ} [Fact p.Prime]
theorem zz2p (q : localRationals p) :
    squareReduction p (reduceLocal p 2 q) = ((q:ℚ):ZMod p) := by
  rw [Rat.cast_def, eq_div_iff ((zz09 _).mp q.property)]
  simpa only [map_mul, map_natCast, map_intCast] using
    congrArg (squareReduction p) (zz7c 2 q)
theorem zz52 (hp : 7 ≤ p) :
    map (squareReduction p) (map (reduceLocal p 2) (localA hp)) = 1 := by
  ext n
  rw [coeff_map, coeff_map, zz2p]
  have h := congrArg (coeff n) (cast_localA hp)
  rw [coeff_map] at h
  change (↑((localRationals p).subtype ((localA hp).coeff n)) : ZMod p) = _
  rw [h]
  exact (zz08 hp n).2
theorem zz0z (hp : 7 ≤ p) :
    ∃ (A D : MvPolynomial (Fin 2) (ZMod (p^2))) (e : PowerSeries (ZMod (p^2))),
      (∀ d ∈ A.support, 4*d 0+6*d 1=p-1) ∧
      (∀ d ∈ D.support, 4*d 0+6*d 1=p+1) ∧
      map (squareReduction p) (levelExpansion A) = 1 ∧
      constantCoeff (levelExpansion A) = 1 ∧
      levelExpansion A * e = levelExpansion D ∧
      C (p : ZMod (p^2)) * ordinaryG p e =
        levelExpansion A * (levelExpansion A - expand p (Fact.out : p.Prime).ne_zero (levelExpansion A)) := by
  obtain ⟨A,D,hA,hD,ea,ed⟩ := zz1x hp
  refine ⟨A,D,map (reduceLocal p 2) (localQuotient hp),hA,hD,ea ▸ zz52 hp,?_,?_,?_⟩
  · rw [ea,←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,zzbw,map_one]
  · rw [ea,ed,←map_mul,zz7g]
  · rw [ea]
    exact zz88 hp
end A006077Level
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries Finset
private def correction {R : Type*} [CommRing R] (u : Rˣ) (N : ℕ) : R :=
  ∑ d ∈ N.divisors, (d:R)*((u:R)^d+((u⁻¹:Rˣ):R)^d-2)
private def onePlusUnit (R : Type*) [CommRing R] : R⟦X⟧ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp : IsUnit (constantCoeff (1 + (X:R⟦X⟧))))).unit
@[simp] theorem zz31 (R : Type*) [CommRing R] :
    ((onePlusUnit R : R⟦X⟧ˣ):R⟦X⟧) = 1+X := IsUnit.unit_spec _
private theorem map_onePlus {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Units.map (map f).toMonoidHom (onePlusUnit R) = onePlusUnit S := by
  apply Units.ext
  simp
private theorem zzc8 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Rˣ) (N : ℕ) :
    f (correction a N) = correction (Units.map f.toMonoidHom a) N := by simp [correction, map_ofNat]
theorem zz7u {R : Type*} [CommRing R] (N : ℕ) :
    map (Int.castRingHom R) (correction (onePlusUnit ℤ) N) = correction (onePlusUnit R) N := by
  rw [zzc8, map_onePlus]
private def regularX {R : Type*} [CommRing R] (s : R) (N : ℕ) : R⟦X⟧ :=
  if N=0 then 1+X+C s*X^2 else X^2*correction (onePlusUnit R) N
theorem zz47 {R : Type*} [CommRing R] (s : R) (N : ℕ) :
    regularX s N = map (Int.castRingHom R) (regularX (0:ℤ) N) + (if N=0 then C s*X^2 else 0) := by
  by_cases h : N=0 <;> simp [regularX,h,zz7u]
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
variable {R : Type*} [CommRing R]
private def tail (v : R) (K : PowerSeries R) : ℕ → R
  | 0 => v * coeff 1 K
  | n + 1 => v * (coeff (n + 2) K - ∑ i : Fin (n + 1),
      tail v K i * tail v K (n - i))
termination_by n => n
decreasing_by all_goals omega
private theorem zzcp (v : R) (hv : 2 * v = 1) (K : PowerSeries R) (n : ℕ) :
    coeff n (C (2 : R) * mk (tail v K) + X * (mk (tail v K) * mk (tail v K))) =
    coeff (n + 1) K := by
  cases n with
  | zero =>
    rw [map_add, coeff_C_mul, coeff_mk, coeff_zero_X_mul, add_zero, tail, ← mul_assoc, hv, one_mul]
  | succ n =>
    rw [map_add, coeff_C_mul, coeff_mk, tail, ← mul_assoc, hv, one_mul, coeff_succ_X_mul,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Fin.sum_univ_eq_sum_range (fun i => tail v K i * tail v K (n - i)) (n + 1)]
    simp [coeff_mk]
theorem zz0w (h2 : IsUnit (2 : R)) (K : PowerSeries R)
    (hK : constantCoeff K = 1) :
    ∃! S : PowerSeries R, constantCoeff S = 1 ∧ S ^ 2 = K := by
  obtain ⟨u, hu⟩ := h2
  let T := mk (tail (↑u⁻¹ : R) K)
  let S := 1 + X * T
  have hS0 : constantCoeff S = 1 := by simp [S]
  have huv : (2 : R) * (↑u⁻¹ : R) = 1 := hu ▸ u.mul_inv
  have hS : S ^ 2 = K := by
    have alg : S ^ 2 = 1 + X * (C (2 : R) * T + X * (T * T)) := by
      simp only [S, map_ofNat]
      ring
    rw [alg]
    ext n
    cases n with
    | zero => simpa using hK.symm
    | succ n =>
      simpa [coeff_succ_X_mul, coeff_one, T] using zzcp (↑u⁻¹ : R) huv K n
  refine ⟨S, ⟨hS0, hS⟩, ?_⟩
  rintro S' ⟨hS'0, hS'⟩
  have hu' : IsUnit (S' + S) := isUnit_iff_constantCoeff.mpr (by
    simpa only [map_add, hS'0, hS0, one_add_one_eq_two] using (show IsUnit (2 : R) from ⟨u, hu⟩))
  apply sub_eq_zero.mp
  apply hu'.mul_right_cancel
  rw [zero_mul, show (S' - S) * (S' + S) = S' ^ 2 - S ^ 2 by ring, hS', hS, sub_self]
theorem zz2h {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : IsUnit (2 : ℤ_[p]) := by
  by_contra h
  obtain ⟨b, hb⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  have hz := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hb
  have z : ((2 : ℕ) : ZMod p) = 0 := by simpa [map_ofNat] using hz
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p) ((ZMod.natCast_eq_zero_iff _ _).mp z)
end A006077Tate
end
end

section
noncomputable section
namespace A006077Ghost
open PowerSeries
variable {R : Type*} [CommRing R]
private def remainder (U : PowerSeries R) : ℕ → PowerSeries R
  | 0 => U
  | n + 1 => let V := remainder U n
             V * (1 - C (coeff (n + 1) V) * X ^ (n + 1))
private def coordinate (U : PowerSeries R) (d : ℕ) : R := coeff d (remainder U (d - 1))
@[simp] theorem coordinate_one (U : PowerSeries R) : coordinate U 1 = coeff 1 U := rfl
theorem zz71 (U : PowerSeries R) (n : ℕ) :
    remainder U (n + 1) = remainder U n * (1 - C (coordinate U (n + 1)) * X ^ (n + 1)) := rfl
theorem zz8u (U : PowerSeries R) (h0 : constantCoeff U = 1) (N j : ℕ) (hj : j ≤ N) :
    coeff j (remainder U N) = coeff j (1 : PowerSeries R) := by
  induction N generalizing j with
  | zero =>
    have hz : j = 0 := by omega
    subst j
    simpa [remainder] using h0
  | succ N ih =>
    rw [zz71, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_X_pow']
    by_cases he : j = N + 1
    · subst j
      simp only [le_refl, if_true, Nat.sub_self, coeff_mul_C, ih 0 (Nat.zero_le _),
        coeff_one, one_mul, coordinate, Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false, sub_self]
    · rw [if_neg (by omega), sub_zero, ih j (by omega)]
private def geom (d : ℕ) (b : R) : PowerSeries R :=
  if h : d = 0 then 1 else expand d h (mk (fun n => b ^ n))
private def factorGhost (d : ℕ) (b : R) : PowerSeries R := C (d : R) * (geom d b - 1)
@[simp] theorem factorGhost_zero (b : R) : factorGhost 0 b = 0 := by simp [factorGhost]
private theorem geom_identity (b : R) :
    ((1 - C b * X) : PowerSeries R) * mk (fun n => b ^ n) = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul, pow_succ, mul_comm]
private theorem geom_factor (d : ℕ) (hd : d ≠ 0) (b : R) :
    (1 - C b * X ^ d) * geom d b = 1 := by
  simpa [geom, hd, expand_C, expand_X] using congrArg (expand d hd) (geom_identity b)
theorem zz9n (d : ℕ) (hd : d ≠ 0) (b : R) :
    (1 - C b * X ^ d) * factorGhost d b = C (d : R) * (C b * X ^ d) := by
  have h := geom_factor d hd b
  unfold factorGhost
  linear_combination (C (d : R)) * h
theorem zz9v (d m : ℕ) (b : R) (hm : 0 < m) :
    coeff m (factorGhost d b) = if d ∣ m then (d : R) * b ^ (m / d) else 0 := by
  by_cases hd : d = 0
  · subst d
    simp [hm.ne']
  · rw [factorGhost, coeff_C_mul, map_sub, coeff_one, if_neg hm.ne', sub_zero, geom,
      dif_neg hd, coeff_expand, coeff_mk]
    split_ifs <;> simp_all
private def euler (F : PowerSeries R) := X * derivative R F
theorem coeff_euler (n : ℕ) (F : PowerSeries R) : coeff n (euler F) = (n : R) * coeff n F := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler, coeff_succ_X_mul, coeff_derivative]; push_cast; ring
private theorem euler_mul (F G : PowerSeries R) : euler (F * G) = euler F * G + F * euler G := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring
private theorem euler_factor (d : ℕ) (b : R) :
    euler (1 - C b * X ^ d) = -(C (d : R) * (C b * X ^ d)) := by
  ext m
  rw [coeff_euler, map_neg, coeff_C_mul, map_sub, coeff_one, coeff_C_mul_X_pow]
  by_cases h : m = d
  · subst m
    by_cases h0 : d = 0 <;> simp [h0]
  · by_cases hm : m = 0
    · subst m
      simp [h]
    · simp [h, hm]
theorem zz6h (U L : PowerSeries R) (hlog : euler U = U * L) (N : ℕ) :
    euler (remainder U N) = remainder U N *
      (L - ∑ d ∈ Finset.range (N + 1), factorGhost d (coordinate U d)) := by
  induction N with
  | zero => simpa [remainder] using hlog
  | succ N ih =>
    rw [zz71, euler_mul, ih, euler_factor, Finset.sum_range_succ _ (N + 1)]
    have h := zz9n (N + 1) (Nat.succ_ne_zero N) (coordinate U (N + 1))
    linear_combination remainder U N * h
private theorem jet_mul_eq (V B : PowerSeries R) (m : ℕ)
    (hv : ∀ j ≤ m, coeff j V = coeff j (1 : PowerSeries R)) :
    coeff m (V * B) = coeff m B := by
  calc
    _ = coeff m ((1 : PowerSeries R) * B) := by
      rw [coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [hv ij.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]
    _ = _ := by rw [one_mul]
theorem ghost_formula (U L : PowerSeries R) (h0 : constantCoeff U = 1)
    (hlog : euler U = U * L) {m : ℕ} (hm : 0 < m) :
    coeff m L = ∑ d ∈ m.divisors, (d : R) * coordinate U d ^ (m / d) := by
  have h := congrArg (coeff m) (zz6h U L hlog m)
  rw [coeff_euler, zz8u U h0 m m le_rfl, coeff_one, if_neg hm.ne', mul_zero,
    jet_mul_eq _ _ _ (zz8u U h0 m), map_sub, eq_comm, sub_eq_zero, map_sum] at h
  rw [h]
  simp_rw [zz9v _ _ _ hm]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, hm.ne'⟩
  · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h.1), h.1⟩
end A006077Ghost
end
end

section
noncomputable section
namespace A006077Ghost
open PowerSeries
variable {R : Type*} [CommRing R]
theorem dlog_ghost (U L : PowerSeries R) (h0 : constantCoeff U = 1)
    (hlog : U * L = derivative R U) {m : ℕ} (hm : 0 < m) :
    coeff (m - 1) L = ∑ d ∈ m.divisors, (d : R) * coordinate U d ^ (m / d) := by
  have h : euler U = U * (X * L) := by rw [euler, ← hlog]; ring
  have hx := coeff_succ_X_mul (m - 1) L
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hx
  exact hx.symm.trans (ghost_formula U (X * L) h0 h hm)
theorem zz64 {p : ℕ} (hp : p.Prime) (U L : PowerSeries R)
    (h0 : constantCoeff U = 1) (hlog : U * L = derivative R U) :
    coeff (p - 1) L = (coeff 1 U) ^ p + (p : R) * coordinate U p ∧
    coeff (p ^ 2 - 1) L = (coeff 1 U) ^ (p ^ 2) + (p : R) * (coordinate U p) ^ p +
      (p : R) ^ 2 * coordinate U (p ^ 2) := by
  constructor
  · rw [dlog_ghost U L h0 hlog hp.pos, hp.divisors]
    simp [Ne.symm hp.ne_one, Nat.div_self hp.pos]
  · rw [dlog_ghost U L h0 hlog (pow_pos hp.pos 2), Nat.sum_divisors_prime_pow hp]
    have hdiv : p ^ 2 / p = p := by simp [sq, hp.ne_zero]
    simp [Finset.sum_range_succ, hdiv, Nat.div_self (pow_pos hp.pos 2)]
theorem zz7p {p : ℕ} (hp : p.Prime) (U L : PowerSeries R)
    (h0 : constantCoeff U = 1) (h1 : coeff 1 U = 1) (hlog : U * L = derivative R U) :
    coeff (p - 1) L = 1 + (p : R) * coordinate U p ∧
    coeff (p ^ 2 - 1) L = 1 + (p : R) * (coordinate U p) ^ p +
      (p : R) ^ 2 * coordinate U (p ^ 2) := by
  simpa [h1] using zz64 hp U L h0 hlog
private theorem pow_lifts {p : ℕ} {x y : R} (h : (p : R) ∣ x - y) :
    (p : R) ^ 2 ∣ x ^ p - y ^ p := by
  rw [sq, ← (Commute.all x y).mul_geom_sum₂ p]
  exact mul_dvd_mul h (dvd_geom_sum₂_self h)
theorem zzce {p : ℕ} (hp : p.Prime) (σ : R →+* R)
    (hσ : ∀ x : R, (p : R) ∣ σ x - x ^ p) (U L : PowerSeries R)
    (h0 : constantCoeff U = 1) (hlog : U * L = derivative R U) :
    (p : R) ^ 2 ∣ coeff (p ^ 2 - 1) L - σ (coeff (p - 1) L) := by
  obtain ⟨h₁, h₂⟩ := zz64 hp U L h0 hlog
  rw [h₁, h₂, map_add, map_mul, map_pow, map_natCast]
  obtain ⟨x, hx⟩ := pow_lifts (hσ (coeff 1 U))
  obtain ⟨y, hy⟩ := hσ (coordinate U p)
  refine ⟨coordinate U (p ^ 2) - x - y, ?_⟩
  rw [show coeff 1 U ^ (p ^ 2) = (coeff 1 U ^ p) ^ p by rw [sq, pow_mul]]
  linear_combination -hx - (p : R) * hy
private def logDerivative (U : PowerSeries R) : PowerSeries R := invOfUnit U 1 * derivative R U
theorem zz48 (U : PowerSeries R) (h0 : constantCoeff U = 1) :
    U * logDerivative U = derivative R U := by
  rw [logDerivative, ← mul_assoc, mul_invOfUnit U 1 (by simpa using h0), one_mul]
end A006077Ghost
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
variable {R : Type*} [CommRing R]
private def ClearedODE (a b : R) (K : PowerSeries R) : Prop :=
  ((1 + X) * (2 * K - X * derivative R K)) ^ 2 =
    4 * (K ^ 3 + C a * X ^ 4 * K + C b * X ^ 6)
private def radicand (a b : R) : PowerSeries R := 1 + C a * X ^ 4 + C b * X ^ 6
@[simp] theorem radicand_zero (a b : R) : constantCoeff (radicand a b) = 1 := by simp [radicand]
private def toShort (S : PowerSeries R) : PowerSeries R := X * invOfUnit S 1
@[simp] theorem zza0 (S : PowerSeries R) : constantCoeff (toShort S) = 0 := by simp [toShort]
@[simp] theorem toShort_one (S : PowerSeries R) : coeff 1 (toShort S) = 1 := by
  change coeff (0 + 1) (X * invOfUnit S 1) = 1
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]
  rfl
theorem toShort_mul (S : PowerSeries R) (s0 : constantCoeff S = 1) : toShort S * S = X := by
  rw [toShort, mul_assoc, invOfUnit_mul _ 1 (by simpa using s0), mul_one]
private def fromShort (S : PowerSeries R) : PowerSeries R :=
  (toShort S).substInvOfIsUnit ((toShort_one S).symm ▸ isUnit_one)
@[simp] theorem zzcb (S : PowerSeries R) : constantCoeff (fromShort S) = 0 := by
  simp [fromShort]
@[simp] theorem fromShort_one (S : PowerSeries R) : coeff 1 (fromShort S) = 1 := by
  have hu : ((toShort_one S).symm ▸ isUnit_one : IsUnit (coeff 1 (toShort S))).unit = 1 := by
    apply Units.ext
    simp
  rw [fromShort, coeff_one_substInvOfIsUnit, hu]
  rfl
@[simp] theorem zz46 (S : PowerSeries R) : (toShort S).subst (fromShort S) = X :=
  subst_substInvOfIsUnit_right (toShort S) (zza0 S) _
@[simp] theorem fromShort_toShort (S : PowerSeries R) : (fromShort S).subst (toShort S) = X :=
  subst_substInvOfIsUnit_left (toShort S) (zza0 S) _
private def multiplicativeParameter (S : PowerSeries R) : PowerSeries R := 1 + fromShort S
@[simp] theorem zz3s (S : PowerSeries R) : constantCoeff (multiplicativeParameter S) = 1 := by
  simp [multiplicativeParameter]
@[simp] theorem zzct (S : PowerSeries R) : coeff 1 (multiplicativeParameter S) = 1 := by
  simp [multiplicativeParameter]
private theorem zzah {K S : PowerSeries R} (s0 : constantCoeff S = 1) (s2 : S ^ 2 = K) :
    2 * K - X * derivative R K = 2 * S ^ 3 * derivative R (toShort S) := by
  let T := toShort S
  have ht : T * S = X := toShort_mul S s0
  have hd := congrArg (derivative R) ht
  simp only [Derivation.leibniz, smul_eq_mul, derivative_X] at hd
  rw [← s2, ← ht, pow_two, Derivation.leibniz, smul_eq_mul]
  change 2 * (S * S) - (T * S) * (S * derivative R S + S * derivative R S) =
    2 * S ^ 3 * derivative R T
  linear_combination -2 * S ^ 2 * hd
private theorem zz6c {a b : R} {K S : PowerSeries R} (h2 : IsUnit (2 : R))
    (s0 : constantCoeff S = 1) (s2 : S ^ 2 = K) (ode : ClearedODE a b K) :
    ((1 + X) * derivative R (toShort S)) ^ 2 =
      1 + C a * toShort S ^ 4 + C b * toShort S ^ 6 := by
  have uS : IsUnit S := PowerSeries.isUnit_iff_constantCoeff.mpr (s0.symm ▸ isUnit_one)
  have u2 : IsUnit (2 : PowerSeries R) := by simpa only [map_ofNat] using h2.map (C : R →+* PowerSeries R)
  apply ((u2.mul (uS.pow 3)).pow 2).mul_left_cancel
  unfold ClearedODE at ode
  rw [zzah s0 s2] at ode
  have remap : K ^ 3 + C a * X ^ 4 * K + C b * X ^ 6 =
      S ^ 6 * (1 + C a * toShort S ^ 4 + C b * toShort S ^ 6) := by
    rw [← s2, ← toShort_mul S s0]; ring
  rw [remap] at ode
  linear_combination ode
theorem zz2b {a b : R} {K S : PowerSeries R} (h2 : IsUnit (2 : R))
    (s0 : constantCoeff S = 1) (s2 : S ^ 2 = K) (ode : ClearedODE a b K) :
    let L := A006077Ghost.logDerivative (multiplicativeParameter S)
    constantCoeff L = 1 ∧ L ^ 2 * radicand a b = 1 := by
  let W := fromShort S
  let T := toShort S
  let U := multiplicativeParameter S
  let L := A006077Ghost.logDerivative U
  have hW : HasSubst W := .of_constantCoeff_zero' (zzcb S)
  have hLW : U * L = derivative R W := by
    have h := A006077Ghost.zz48 U (zz3s S)
    simpa [U, multiplicativeParameter, W, L] using h
  have der1 : constantCoeff (derivative R W) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp [W]
  have h0 := congrArg constantCoeff hLW
  rw [map_mul, zz3s, one_mul, der1] at h0
  refine ⟨h0, ?_⟩
  let D := (derivative R T).subst W
  have chain : D * derivative R W = 1 := by
    have h := congrArg (derivative R) (zz46 S)
    rw [derivative_subst hW, derivative_X] at h
    exact h
  have eq := congrArg (fun v : PowerSeries R => v.subst W) (zz6c h2 s0 s2 ode)
  have sw : (1 : PowerSeries R).subst W = 1 := by
    rw [← coe_substAlgHom hW, map_one]
  have tw : (toShort S).subst W = X := zz46 S
  simp only [subst_pow hW, subst_add hW, subst_mul hW, sw, subst_X hW, subst_C, tw] at eq
  change (U * D) ^ 2 = radicand a b at eq
  have product : L * (U * D) = 1 := by rw [← chain, ← hLW]; ring
  change L ^ 2 * radicand a b = 1
  rw [← eq, ← mul_pow, product, one_pow]
end A006077Tate
end
end

section
noncomputable section
namespace A006077Ghost
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem zz8f (s : PowerSeries (ZMod p)) :
    expand p (Fact.out : p.Prime).ne_zero s = s ^ p := by
  unfold expand
  simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] using
    (MvPowerSeries.map_frobenius_expand (f := s) p (Fact.out : p.Prime).ne_zero)
theorem zz55 (s : PowerSeries ℤ_[p]) :
    (p : PowerSeries ℤ_[p]) ∣ s ↔ map PadicInt.toZMod s = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [map_mul, map_natCast, ← map_natCast (C : ZMod p →+* PowerSeries (ZMod p)) p,
      ZMod.natCast_self, map_zero, zero_mul]
  · intro h
    have hd (n : ℕ) : (p : ℤ_[p]) ∣ coeff n s := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, ← coeff_map, h, map_zero]
    choose u hu using hd
    refine ⟨mk u, ?_⟩
    ext n
    rw [← map_natCast (C : ℤ_[p] →+* PowerSeries ℤ_[p]) p, coeff_C_mul, coeff_mk, hu]
theorem zz40 (s : PowerSeries ℤ_[p]) :
    (p : PowerSeries ℤ_[p]) ∣ expand p (Fact.out : p.Prime).ne_zero s - s ^ p := by
  rw [zz55, map_sub, map_expand, map_pow, zz8f, sub_self]
end A006077Ghost
end
end

section
noncomputable section
namespace A006077Ghost
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem zz5i (U L : PowerSeries (PowerSeries ℤ_[p]))
    (h0 : constantCoeff U = 1) (hlog : U * L = derivative (PowerSeries ℤ_[p]) U) :
    (p : PowerSeries ℤ_[p]) ^ 2 ∣ coeff (p ^ 2 - 1) L -
      expand p (Fact.out : p.Prime).ne_zero (coeff (p - 1) L) :=
  zzce Fact.out (expand p (Fact.out : p.Prime).ne_zero).toRingHom
    zz40 U L h0 hlog
end A006077Ghost
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries A006077Ghost
variable {R : Type*} [CommRing R]
private def regularRoot (h2 : IsUnit (2 : R)) (K : PowerSeries R) (h0 : constantCoeff K = 1) : PowerSeries R :=
  (zz0w h2 K h0).exists.choose
theorem zz1h (h2 : IsUnit (2 : R)) (K : PowerSeries R) (h0 : constantCoeff K = 1) :
    constantCoeff (regularRoot h2 K h0) = 1 ∧ (regularRoot h2 K h0) ^ 2 = K :=
  (zz0w h2 K h0).exists.choose_spec
private def shortDifferential (h2 : IsUnit (2 : R)) (a b : R) : PowerSeries R :=
  regularRoot h2 (invOfUnit (radicand a b) 1) (by rw [constantCoeff_invOfUnit]; rfl)
theorem zz02 (h2 : IsUnit (2 : R)) (a b : R) (L : PowerSeries R) :
    L = shortDifferential h2 a b ↔ constantCoeff L = 1 ∧ L ^ 2 * radicand a b = 1 := by
  have hI : invOfUnit (radicand a b) 1 * radicand a b = 1 :=
    invOfUnit_mul _ _ (by simp)
  have hU : IsUnit (radicand a b) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have h0 : constantCoeff (invOfUnit (radicand a b) 1) = 1 := by rw [constantCoeff_invOfUnit]; rfl
  have hL := zz1h h2 (invOfUnit (radicand a b) 1) h0
  constructor
  · rintro rfl
    exact ⟨hL.1, hL.2 ▸ hI⟩
  · rintro ⟨hc, hs⟩
    apply (zz0w h2 (invOfUnit (radicand a b) 1) h0).unique _ hL
    exact ⟨hc, hU.mul_right_cancel (hs.trans hI.symm)⟩
private def strictParameter (h2 : IsUnit (2 : R)) (K : PowerSeries R) (h0 : constantCoeff K = 1) : PowerSeries R :=
  multiplicativeParameter (regularRoot h2 K h0)
@[simp] theorem zz1a (h2 : IsUnit (2 : R)) (K : PowerSeries R) (h0 : constantCoeff K = 1) :
    constantCoeff (strictParameter h2 K h0) = 1 := zz3s _
@[simp] theorem zz78 (h2 : IsUnit (2 : R)) (K : PowerSeries R) (h0 : constantCoeff K = 1) :
    coeff 1 (strictParameter h2 K h0) = 1 := zzct _
theorem zz6f (h2 : IsUnit (2 : R)) {a b : R} {K : PowerSeries R}
    (h0 : constantCoeff K = 1) (ode : ClearedODE a b K) :
    logDerivative (strictParameter h2 K h0) = shortDifferential h2 a b :=
  (zz02 h2 a b _).mpr (zz2b h2
    (zz1h h2 K h0).1 (zz1h h2 K h0).2 ode)
theorem zz33 (h2 : IsUnit (2 : R)) {a b : R} {K : PowerSeries R}
    (h0 : constantCoeff K = 1) (ode : ClearedODE a b K) :
    strictParameter h2 K h0 * shortDifferential h2 a b = derivative R (strictParameter h2 K h0) := by
  rw [← zz6f h2 h0 ode]
  exact zz48 _ (zz1a _ _ _)
variable {p : ℕ} [Fact p.Prime]
theorem zz07 (hp : 3 ≤ p) : IsUnit (2 : PowerSeries ℤ_[p]) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [map_ofNat] using zz2h hp)
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S]
theorem zz26 (φ : R →+* S) (K : PowerSeries R) :
    PowerSeries.map φ (derivative R K) = derivative S (PowerSeries.map φ K) := by
  ext n
  simp [coeff_derivative]
@[simp] theorem map_radicand (φ : R →+* S) (a b : R) :
    PowerSeries.map φ (radicand a b) = radicand (φ a) (φ b) := by simp [radicand]
theorem zz8k (φ : R →+* S) (hφ : Function.Injective φ) (a b : R) (K : PowerSeries R) :
    ClearedODE (φ a) (φ b) (PowerSeries.map φ K) ↔ ClearedODE a b K := by
  unfold ClearedODE
  rw [← (PowerSeries.map_injective φ hφ).eq_iff]
  simp [zz26, map_ofNat]
theorem zz5j (φ : R →+* S) (hr : IsUnit (2 : R)) (hs : IsUnit (2 : S)) (a b : R) :
    PowerSeries.map φ (shortDifferential hr a b) = shortDifferential hs (φ a) (φ b) := by
  have spec := (zz02 hr a b _).mp rfl
  apply (zz02 hs (φ a) (φ b) _).mpr
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, spec.1, map_one]
  · simpa using congrArg (PowerSeries.map φ) spec.2
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S]
private def regularGerm (s : R) : PowerSeries (PowerSeries R) :=
  mk fun j => mk fun n => coeff j (regularX s n)
@[simp] theorem zz0j (s : R) (j n : ℕ) :
    coeff n (coeff j (regularGerm s)) = coeff j (regularX s n) := by simp [regularGerm]
@[simp] theorem zzaj (s : R) : constantCoeff (regularGerm s) = 1 := by
  ext n
  rw [← coeff_zero_eq_constantCoeff_apply, zz0j, regularX, coeff_one]
  by_cases hn : n = 0 <;> simp [hn]
@[simp] theorem regularGerm_one (s : R) : coeff 1 (regularGerm s) = 1 := by
  ext n
  rw [zz0j, regularX, coeff_one]
  by_cases hn : n = 0 <;> simp [hn, coeff_X_pow_mul']
private theorem map_regularX (f : R →+* S) (s : R) (n : ℕ) :
    PowerSeries.map f (regularX s n) = regularX (f s) n := by
  have ih : PowerSeries.map f (PowerSeries.map (Int.castRingHom R) (regularX (0 : ℤ) n)) =
      PowerSeries.map (Int.castRingHom S) (regularX (0 : ℤ) n) := by
    ext j
    simp
  rw [zz47 s, zz47 (f s), map_add, ih]
  by_cases hn : n = 0 <;> simp [hn]
theorem zz5y (f : R →+* S) (s : R) :
    PowerSeries.map (PowerSeries.map f) (regularGerm s) = regularGerm (f s) := by
  ext j n
  simp only [coeff_map, zz0j, ← map_regularX f, coeff_map]
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries A006077Fourier A006077Ghost
variable {R S : Type*} [CommRing R] [CommRing S]
private def invTwelve (h : IsUnit (12 : R)) : R := ↑h.unit⁻¹
theorem twelve_inv (h : IsUnit (12 : R)) : (12 : R) * invTwelve h = 1 := by
  simpa only [invTwelve, IsUnit.unit_spec] using h.unit.mul_inv
theorem zz4o (f : R →+* S) (hr : IsUnit (12 : R)) (hs : IsUnit (12 : S)) :
    f (invTwelve hr) = invTwelve hs := by
  apply hs.mul_left_cancel
  rw [twelve_inv, ← map_ofNat f 12, ← map_mul, twelve_inv, map_one]
private def modelA (s : R) : PowerSeries R := C (-3 * s ^ 2) * E4
private def modelB (s : R) : PowerSeries R := C (2 * s ^ 3) * E6
private def modelEquation (h : IsUnit (12 : R)) : Prop :=
  ClearedODE (modelA (invTwelve h)) (modelB (invTwelve h)) (regularGerm (invTwelve h))
private theorem ode_map {a b : R} {K : PowerSeries R} (f : R →+* S) (h : ClearedODE a b K) :
    ClearedODE (f a) (f b) (PowerSeries.map f K) := by
  unfold ClearedODE at h ⊢
  simpa only [map_pow, map_mul, map_add, map_sub, map_ofNat, map_one, map_X, map_C, zz26] using
    congrArg (PowerSeries.map f) h
theorem map_modelA (f : R →+* S) (s : R) : PowerSeries.map f (modelA s) = modelA (f s) := by
  simp only [modelA, map_mul, map_C, map_pow, map_neg, map_ofNat, E4, zz3t]
theorem map_modelB (f : R →+* S) (s : R) : PowerSeries.map f (modelB s) = modelB (f s) := by
  simp only [modelB, map_mul, map_C, map_pow, map_ofNat, E6, zz3t]
private theorem model_map (f : R →+* S) (hr : IsUnit (12 : R)) (hs : IsUnit (12 : S))
    (h : modelEquation hr) : modelEquation hs := by
  unfold modelEquation at h ⊢
  have e := ode_map (PowerSeries.map f) h
  rw [map_modelA, map_modelB, zz5y, zz4o f hr hs] at e
  exact e
private theorem model_reflect (f : R →+* S) (hf : Function.Injective f) (hr : IsUnit (12 : R))
    (hs : IsUnit (12 : S)) (h : modelEquation hs) : modelEquation hr := by
  unfold modelEquation at h ⊢
  apply (zz8k (PowerSeries.map f) (PowerSeries.map_injective f hf) _ _ _).mp
  rw [map_modelA, map_modelB, zz5y, zz4o f hr hs]
  exact h
private abbrev TwelveRing := Localization.Away (12 : ℤ)
private theorem twelve_unit : IsUnit (12 : TwelveRing) := by
  have h := IsLocalization.map_units (S := TwelveRing)
    (⟨12, Submonoid.mem_powers _⟩ : Submonoid.powers (12 : ℤ))
  simpa [map_ofNat] using h
private def realize (h : IsUnit (12 : R)) : TwelveRing →+* R :=
  IsLocalization.Away.lift (12 : ℤ) (g := Int.castRingHom R) (by simpa using h)
private theorem zz3m (h : IsUnit (12 : ℂ)) : Function.Injective (realize h) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (12 : ℤ)) (realize h)).mpr
  intro x y
  constructor
  · exact congrArg _
  · intro e
    have he : (x : ℂ) = (y : ℂ) := by simpa [realize] using e
    exact congrArg _ (Int.cast_injective he)
private def complexTateEquation : Prop :=
  ClearedODE (C (-(1 / 48 : ℂ)) * E4) (C (1 / 864 : ℂ) * E6) (regularGerm (1 / 12 : ℂ))
theorem zz6m (h : complexTateEquation) (hr : IsUnit (12 : R)) : modelEquation hr := by
  have hc : IsUnit (12 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hinv : invTwelve hc = (1 / 12 : ℂ) := by linear_combination (1 / 12 : ℂ) * twelve_inv hc
  have hC : modelEquation hc := by
    unfold modelEquation modelA modelB
    rw [hinv, show (-3 : ℂ) * (1/12)^2 = -(1/48) by norm_num,
      show (2 : ℂ) * (1/12)^3 = 1/864 by norm_num]
    exact h
  exact model_map (realize hr) twelve_unit hr
    (model_reflect (realize hc) (zz3m hc) twelve_unit hc hC)
variable {p : ℕ} [Fact p.Prime]
theorem zz06 (hp : 5 ≤ p) : IsUnit (12 : ℤ_[p]) := by
  have h3 : IsUnit (3 : ℤ_[p]) := by
    by_contra h
    obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    have hz := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hy
    have hcast : ((3 : ℕ) : ZMod p) = 0 := by simpa [map_ofNat] using hz
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  convert ((zz2h (p := p) (by omega : 3 ≤ p)).pow 2).mul h3 using 1; norm_num
theorem zz1v (hc : complexTateEquation) (hp : 5 ≤ p) :
    let s := invTwelve (zz06 hp)
    let L := shortDifferential (zz07 (by omega : 3 ≤ p)) (modelA s) (modelB s)
    (p : PowerSeries ℤ_[p]) ∣ coeff (p - 1) L - 1 ∧
    (p : PowerSeries ℤ_[p]) ^ 2 ∣ coeff (p ^ 2 - 1) L - expand p (Fact.out : p.Prime).ne_zero (coeff (p - 1) L) := by
  let s := invTwelve (zz06 hp)
  let K := regularGerm s
  have h0 : constantCoeff K = 1 := zzaj s
  have ho : ClearedODE (modelA s) (modelB s) K := zz6m hc (zz06 hp)
  have h2 := zz07 (by omega : 3 ≤ p)
  let U := strictParameter h2 K h0
  let L := shortDifferential h2 (modelA s) (modelB s)
  have hd : U * L = derivative (PowerSeries ℤ_[p]) U := zz33 h2 h0 ho
  constructor
  · obtain ⟨h₁, _⟩ := zz7p (Fact.out : p.Prime) U L (zz1a _ _ _)
      (zz78 _ _ _) hd
    exact ⟨coordinate U p, by change coeff (p - 1) L - 1 = _; rw [h₁]; ring⟩
  · exact zz5i U L (zz1a _ _ _) hd
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Finset PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S]
private def shortWeights : Fin 2 → ℕ := ![4,6]
private abbrev homogeneous (V : PowerSeries (MvPolynomial (Fin 2) R)) :=
  ∀ n, (coeff n V).IsWeightedHomogeneous shortWeights n
private theorem zz62 : homogeneous (1:PowerSeries (MvPolynomial (Fin 2) R)) := by
  intro n
  by_cases h : n=0
  · subst n; simpa using MvPolynomial.isWeightedHomogeneous_one R shortWeights
  · simpa [coeff_one,h] using MvPolynomial.isWeightedHomogeneous_zero R shortWeights n
private theorem zz4u (i : Fin 2) (d : R) :
    homogeneous (C (MvPolynomial.C d*MvPolynomial.X i) * X^(shortWeights i) : PowerSeries (MvPolynomial (Fin 2) R)) := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs with e
  · subst n
    exact (MvPolynomial.isWeightedHomogeneous_X (R:=R) shortWeights i).C_mul d
  · exact MvPolynomial.isWeightedHomogeneous_zero R shortWeights n
private theorem zzbq (a b : R) :
    homogeneous (radicand (MvPolynomial.C a*MvPolynomial.X 0) (MvPolynomial.C b*MvPolynomial.X 1) :
      PowerSeries (MvPolynomial (Fin 2) R)) := by
  intro n
  rw [radicand,map_add,map_add]
  exact ((zz62 (R:=R) n).add (zz4u 0 a n)).add (zz4u 1 b n)
private theorem zz7j {V : PowerSeries (MvPolynomial (Fin 2) R)} (hv : homogeneous V)
    (v0 : constantCoeff V=1) : homogeneous (invOfUnit V 1) := by
  let W := invOfUnit V 1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff (R:=(MvPolynomial (Fin 2) R)) n) (mul_invOfUnit V 1 v0)
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
      Nat.sub_zero,coeff_zero_eq_constantCoeff_apply,v0,one_mul] at e
    have small : (∑ j ∈ range n, coeff (j+1) V * coeff (n-(j+1)) W).IsWeightedHomogeneous shortWeights n := by
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro j hj
      have le := mem_range.mp hj
      simpa only [show j+1+(n-(j+1))=n by omega] using ((hv (j+1)).mul (ih (n-(j+1)) (by omega)))
    have solve : coeff n W = coeff n 1 - ∑ j ∈ range n, coeff (j+1) V * coeff (n-(j+1)) W := by
      change _ + coeff n W = _ at e
      linear_combination e
    change (coeff n W).IsWeightedHomogeneous shortWeights n
    rw [solve]
    exact (zz62 n).sub small
private theorem zzaq {V F : PowerSeries (MvPolynomial (Fin 2) R)} (h2 : IsUnit (2:R)) (hV : homogeneous V)
    (f0 : constantCoeff F=1) (relation : F^2=V) : homogeneous F := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,f0]
      exact MvPolynomial.isWeightedHomogeneous_one R shortWeights
    | succ n =>
      have e := congrArg (coeff (R:=(MvPolynomial (Fin 2) R)) (n+1)) relation
      rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',sum_range_succ,
        Nat.sub_zero,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,f0,mul_one,one_mul] at e
      have small : (∑ j ∈ range n, coeff (j+1) F * coeff (n+1-(j+1)) F).IsWeightedHomogeneous shortWeights (n+1) := by
        apply MvPolynomial.IsWeightedHomogeneous.sum
        intro j hj
        have lt := mem_range.mp hj
        simpa only [show j+1+(n+1-(j+1))=n+1 by omega] using
          (ih (j+1) (by omega)).mul (ih (n+1-(j+1)) (by omega))
      obtain ⟨u,hu⟩ := h2
      have u2 : (↑u⁻¹:R)*2=1 := hu ▸ u.inv_mul
      have u2' : MvPolynomial.C (↑u⁻¹:R) * (2:(MvPolynomial (Fin 2) R))=1 := by
        simpa only [map_mul,map_ofNat,map_one] using congrArg (MvPolynomial.C (σ:=Fin 2)) u2
      have solve : coeff (n+1) F = MvPolynomial.C (↑u⁻¹:R) *
          (coeff (n+1) V - ∑ j ∈ range n, coeff (j+1) F * coeff (n+1-(j+1)) F) := by
        linear_combination (MvPolynomial.C (↑u⁻¹:R))*e - (coeff (n+1) F)*u2'
      rw [solve]
      exact ((hV _).sub small).C_mul _
private theorem poly_two (h2 : IsUnit (2:R)) : IsUnit (2:(MvPolynomial (Fin 2) R)) := by
  simpa only [map_ofNat] using h2.map (MvPolynomial.C (σ:=Fin 2))
private def shortPoly (h2 : IsUnit (2:R)) (a b : R) (n : ℕ) : (MvPolynomial (Fin 2) R) :=
  coeff n (shortDifferential (poly_two h2) (MvPolynomial.C a*MvPolynomial.X 0)
    (MvPolynomial.C b*MvPolynomial.X 1))
theorem zzai (h2 : IsUnit (2:R)) (a b : R) (n : ℕ) :
    (shortPoly h2 a b n).IsWeightedHomogeneous shortWeights n := by
  let V : PowerSeries (MvPolynomial (Fin 2) R) := radicand (MvPolynomial.C a*MvPolynomial.X 0) (MvPolynomial.C b*MvPolynomial.X 1)
  have v0 : constantCoeff V=1 := by simp [V]
  have i0 : constantCoeff (invOfUnit V 1)=1 := by rw [constantCoeff_invOfUnit]; rfl
  have h := zz1h (poly_two h2) _ i0
  exact zzaq h2 (zz7j (zzbq a b) v0) h.1 h.2 n
theorem zz6y (h2 : IsUnit (2:R)) (g : R →+* S) (x y : S) (a b : R) (n : ℕ) :
    MvPolynomial.eval₂ g ![x,y] (shortPoly h2 a b n) =
      coeff n (shortDifferential (by simpa only [map_ofNat] using h2.map g) (g a*x) (g b*y)) := by
  let ev : (MvPolynomial (Fin 2) R) →+* S := MvPolynomial.eval₂Hom g ![x,y]
  let A : (MvPolynomial (Fin 2) R) := MvPolynomial.C a*MvPolynomial.X 0
  let B : (MvPolynomial (Fin 2) R) := MvPolynomial.C b*MvPolynomial.X 1
  let G := shortDifferential (poly_two h2) A B
  have pair := (zz02 (poly_two h2) A B G).mp rfl
  have ea : ev A = g a*x := by simp [ev,A]
  have eb : ev B = g b*y := by simp [ev,B]
  change ev (coeff n G) = _
  rw [←coeff_map]
  congr 1
  apply (zz02 _ _ _ _).mpr
  refine ⟨?_, ?_⟩
  · rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,pair.1,map_one]
  have mapped := congrArg (PowerSeries.map ev) pair.2
  simpa only [radicand,map_mul,map_add,map_pow,map_one,map_C,map_X,ea,eb] using mapped
private def universalL [Inv R] (h2 : IsUnit (2:R)) (p s : ℕ) : (MvPolynomial (Fin 2) R) :=
  shortPoly h2 (-(48:R)⁻¹) (864:R)⁻¹ (p^s-1)
theorem zz9b [Inv R] (h2 : IsUnit (2:R)) (p s : ℕ) :
    (universalL h2 p s).IsWeightedHomogeneous shortWeights (p^s-1) :=
  zzai ..
theorem zz39 [Inv R] (h2 : IsUnit (2:R)) (p s : ℕ)
    (d : Fin 2 →₀ ℕ) (hd : d ∈ (universalL h2 p s).support) :
    4*d 0 + 6*d 1 = p^s-1 := by
  have hw := zz9b h2 p s (MvPolynomial.mem_support_iff.mp hd)
  simpa [Finsupp.weight_eq_sum,Fin.sum_univ_two,shortWeights,smul_eq_mul,mul_comm] using hw
theorem zzb9 [Inv R] (h2 : IsUnit (2:R)) (g : R →+* S) (x y : S) (p s : ℕ) :
    MvPolynomial.eval₂ g ![x,y] (universalL h2 p s) =
      coeff (p^s-1) (shortDifferential (by simpa only [map_ofNat] using h2.map g)
        (g (-(48:R)⁻¹)*x) (g ((864:R)⁻¹)*y)) :=
  zz6y ..
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries A006077Fourier
variable {p : ℕ} [Fact p.Prime]
theorem zz1s (hp : 5 ≤ p) : IsUnit (2 : (ZMod (p ^ 2))) := by
  simpa only [map_ofNat] using (zz2h (p := p) (by omega : 3 ≤ p)).map (PadicInt.toZModPow 2)
private def reducedGhost (hp : 5 ≤ p) (i : ℕ) : PowerSeries (ZMod (p ^ 2)) :=
  MvPolynomial.eval₂ C ![E4, E6] (universalL (zz1s hp) p i)
omit [Fact p.Prime] in
private theorem zzbf (h : IsUnit (12 : (ZMod (p ^ 2)))) :
    -3 * (invTwelve h) ^ 2 = -(48 : (ZMod (p ^ 2)))⁻¹ ∧ 2 * (invTwelve h) ^ 3 = (864 : (ZMod (p ^ 2)))⁻¹ := by
  let s := invTwelve h
  have hs : 12 * s = 1 := twelve_inv h
  have s48 : 48 * (3 * s ^ 2) = 1 := by
    calc _ = (12 * s) ^ 2 := by ring
         _ = 1 := by rw [hs, one_pow]
  have s864 : 864 * (2 * s ^ 3) = 1 := by
    calc _ = (12 * s) ^ 3 := by ring
         _ = 1 := by rw [hs, one_pow]
  have h48 : IsUnit (48 : (ZMod (p ^ 2))) := isUnit_iff_dvd_one.mpr ⟨3 * s ^ 2, s48.symm⟩
  have h864 : IsUnit (864 : (ZMod (p ^ 2))) := isUnit_iff_dvd_one.mpr ⟨2 * s ^ 3, s864.symm⟩
  obtain e := h48.mul_left_cancel (s48.trans (ZMod.mul_inv_of_unit _ h48).symm)
  exact ⟨by change -3 * s ^ 2 = _; rw [neg_mul, e],
    h864.mul_left_cancel (s864.trans (ZMod.mul_inv_of_unit _ h864).symm)⟩
private theorem zza4 (hp : 5 ≤ p) (j : ℕ) :
    let s := invTwelve (zz06 hp)
    let L := shortDifferential (zz07 (by omega : 3 ≤ p)) (modelA s) (modelB s)
    PowerSeries.map (PadicInt.toZModPow 2) (coeff (p^j - 1) L) = reducedGhost hp j := by
  let f : ℤ_[p] →+* (ZMod (p ^ 2)) := PadicInt.toZModPow 2
  let s := invTwelve (zz06 hp)
  have hw12 : IsUnit (12 : (ZMod (p ^ 2))) := by simpa only [map_ofNat] using (zz06 hp).map f
  have h2 : IsUnit (2 : PowerSeries (ZMod (p ^ 2))) := by simpa only [map_ofNat] using (zz1s hp).map (C : (ZMod (p ^ 2)) →+* _)
  have e := zz5j (PowerSeries.map f) (zz07 (by omega : 3 ≤ p)) h2
    (modelA s) (modelB s)
  rw [map_modelA, map_modelB, show f s = invTwelve hw12 from zz4o f _ _] at e
  have ⟨hA,hB⟩ := zzbf hw12
  simp only [modelA, modelB, hA, hB] at e
  have he := congrArg (coeff (p^j - 1)) e
  rw [coeff_map] at he
  simpa only [f, s, modelA, modelB, reducedGhost, zzb9] using he
theorem zz1n (hc : complexTateEquation) (hp : 5 ≤ p) :
    ∃ J : PowerSeries (ZMod (p ^ 2)), reducedGhost hp 1 = 1 + (p : PowerSeries (ZMod (p ^ 2))) * J ∧
      reducedGhost hp 2 = expand p (Fact.out : p.Prime).ne_zero (reducedGhost hp 1) := by
  let s := invTwelve (zz06 hp)
  let L := shortDifferential (zz07 (by omega : 3 ≤ p)) (modelA s) (modelB s)
  let f : ℤ_[p] →+* (ZMod (p ^ 2)) := PadicInt.toZModPow 2
  have h1 : PowerSeries.map f (coeff (p - 1) L) = reducedGhost hp 1 := by
    simpa only [pow_one] using zza4 hp 1
  have h2 : PowerSeries.map f (coeff (p ^ 2 - 1) L) = reducedGhost hp 2 := zza4 hp 2
  obtain ⟨⟨J, hJ⟩, ⟨Q, hQ⟩⟩ := zz1v hc hp
  change coeff (p - 1) L - 1 = (p : PowerSeries ℤ_[p]) * J at hJ
  change coeff (p^2 - 1) L - expand p (Fact.out : p.Prime).ne_zero (coeff (p - 1) L) =
    (p : PowerSeries ℤ_[p]) ^ 2 * Q at hQ
  have sq0 : (p : PowerSeries (ZMod (p ^ 2))) ^ 2 = 0 := by
    have e : (p : (ZMod (p ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    simpa only [map_pow, map_natCast, map_zero] using congrArg (C : (ZMod (p ^ 2)) →+* PowerSeries (ZMod (p ^ 2))) e
  refine ⟨PowerSeries.map f J, ?_, ?_⟩
  · have e := congrArg (PowerSeries.map f) hJ
    rw [map_sub, map_one, map_mul, map_natCast, h1, sub_eq_iff_eq_add] at e
    simpa [add_comm] using e
  · have e := congrArg (PowerSeries.map f) hQ
    rwa [map_sub, map_expand, h1, h2, map_mul, map_pow, map_natCast, sq0, zero_mul, sub_eq_zero] at e
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex UpperHalfPlane Real
private def periods (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have ha : a=0 := by
      have hi := congrArg Complex.im h
      simpa [Complex.real_smul, Complex.mul_im, τ.im_ne_zero] using hi
    subst a
    simpa [Complex.real_smul] using h
private def latticeEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ (periods τ).lattice :=
  Equiv.ofBijective (fun v => ⟨(v 0 : ℂ)*τ+(v 1 : ℂ), PeriodPair.mem_lattice.mpr
    ⟨v 0, v 1, by simp [periods]⟩⟩) <| by
    constructor
    · intro v w h
      have h' := congrArg Subtype.val h
      change (v 0:ℂ)*τ+v 1=(w 0:ℂ)*τ+w 1 at h'
      have hi := congrArg Complex.im h'
      simp [Complex.mul_im,τ.im_ne_zero] at hi
      have h0 : v 0=w 0 := by exact hi
      rw [h0] at h'
      have h1 : v 1=w 1 := by exact_mod_cast (add_left_cancel h')
      funext i
      fin_cases i <;> assumption
    · intro ⟨t,ht⟩
      obtain ⟨a,b,h⟩ := PeriodPair.mem_lattice.mp ht
      exact ⟨![a,b], Subtype.ext (by simpa [periods] using h)⟩
theorem zz73 (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (periods τ).G k = 2 * riemannZeta k * ModularForm.E hk τ := by
  rw [PeriodPair.G, ← (latticeEquiv τ).tsum_eq]
  have hz := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
  rw [show ModularForm.E hk τ = (1/2:ℂ)*eisensteinSeries (N:=1) 0 k τ by rfl]
  convert hz using 1
  · apply tsum_congr; intro v
    change (((v 0:ℂ)*τ+v 1)^k)⁻¹ = _
    simp [EisensteinSeries.eisSummand]
  · ring
private def scale : ℂ := 2*Real.pi*Complex.I
theorem scale_ne : scale ≠ 0 := by simp [scale,Real.pi_ne_zero]
theorem g2_scaled (τ : ℍ) : (periods τ).g₂ = scale^4*(ModularForm.E₄ τ)/12 := by
  rw [PeriodPair.g₂, zz73 τ (by decide), Nat.cast_ofNat, riemannZeta_four,scale]
  rw [mul_pow, show Complex.I^4=1 by norm_num [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]]
  ring
theorem g3_scaled (τ : ℍ) : (periods τ).g₃ = -(scale^6)*(ModularForm.E₆ τ)/216 := by
  have h6 : riemannZeta 6 = (Real.pi:ℂ)^6 / 945 := by
    have h := riemannZeta_two_mul_nat (k:=3) (by decide)
    norm_num [show bernoulli 6 = 1/42 by decide +kernel, Nat.factorial] at h
    convert h using 1; ring
  rw [PeriodPair.g₃, zz73 τ (by decide), Nat.cast_ofNat, h6, scale, mul_pow,
    show Complex.I^6 = -1 by calc Complex.I^6 = (Complex.I^2)^3 := by ring
                                   _ = -1 := by rw [Complex.I_sq]; norm_num]
  ring
theorem zzao (τ : ℍ) (z : ℂ) (hz : z ∉ (periods τ).lattice) :
    let x := (periods τ).weierstrassP z / scale^2
    ((periods τ).derivWeierstrassP z / scale^3)^2 =
      4*x^3 - ModularForm.E₄ τ*x/12 + ModularForm.E₆ τ/216 := by
  dsimp only
  rw [div_pow, (periods τ).derivWeierstrassP_sq z hz, g2_scaled, g3_scaled]
  field_simp [scale_ne]
  ring
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex UpperHalfPlane Real
private def Q (z : ℂ) : ℂ := exp (scale*z)
private def H (u : ℂ) : ℂ := u/(1-u)^2
private def row (z : ℂ) : ℂ := ∑' n : ℤ, 1/(z+(n:ℂ))^2
private theorem zza3 (z : ℂ) : Summable (fun n : ℤ => 1/(z+(n:ℂ))^2) := by
  simpa [one_div] using EisensteinSeries.linear_right_summable z 1 (k:=2) (by decide)
theorem row_upper (z : ℍ) : row z = scale^2*H (Q z) := by
  have h := EisensteinSeries.qExpansion_identity (k:=1) (by decide) z
  have qnorm : ‖Q z‖ < 1 := by simpa [Q,scale,Function.Periodic.qParam] using z.norm_qParam_lt_one 1
  rw [row]
  simpa [Q,H,scale,tsum_coe_mul_geometric_of_norm_lt_one (by simpa [Q,scale] using qnorm : ‖exp (2*π*Complex.I*z)‖ < 1)] using h
theorem row_even (z : ℂ) : row (-z) = row z := by
  unfold row
  nth_rw 1 [← tsum_comp_neg]
  apply tsum_congr; intro n
  simp only [Int.cast_neg, ← neg_add, neg_sq]
theorem row_zero : row 0 = -(scale^2)/12 := by
  have h := two_mul_riemannZeta_eq_tsum_int_inv_pow_of_even (k:=2) (by decide) (by decide)
  rw [row]
  simp only [zero_add,one_div]
  rw [←h, Nat.cast_ofNat, riemannZeta_two,scale,mul_pow,Complex.I_sq]
  ring
private def coord (τ : ℍ) : (ℤ×ℤ) ≃ (periods τ).lattice := (finTwoArrowEquiv ℤ).symm.trans (latticeEquiv τ)
private def cell (τ : ℍ) (z : ℂ) (i : ℤ×ℤ) : ℂ :=
  1/(z-((i.1:ℂ)*τ+i.2))^2 - 1/((i.1:ℂ)*τ+i.2)^2
private theorem cell_sum (τ : ℍ) (z : ℂ) : HasSum (cell τ z) ((periods τ).weierstrassP z) :=
  (coord τ).hasSum_iff.mpr ((periods τ).hasSum_weierstrassP z)
private theorem cell_row (τ : ℍ) (z : ℂ) (m : ℤ) :
    (∑' n : ℤ, cell τ z (m,n)) = row (z-m*τ) - row (m*τ) := by
  have hs := (zza3 (z-m*τ)).comp_injective (Equiv.neg ℤ).injective
  have negsum : Summable (fun n : ℤ => 1/(z-((m:ℂ)*τ+n))^2) := by
    simpa [Function.comp_def,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hs
  change (∑' n : ℤ, (1/(z-((m:ℂ)*τ+n))^2 - 1/((m:ℂ)*τ+n)^2)) = _
  rw [negsum.tsum_sub (zza3 (m*τ))]
  congr 1
  rw [row, ← tsum_comp_neg (fun n : ℤ => 1 / (z-m*τ+n)^2)]
  apply tsum_congr; intro n
  simp [sub_eq_add_neg,add_assoc,add_comm]
theorem lattice_rows (τ : ℍ) (z : ℂ) :
    (periods τ).weierstrassP z = ∑' m : ℤ, (row (z-m*τ) - row (m*τ)) := by
  rw [← (cell_sum τ z).tsum_eq, (cell_sum τ z).summable.tsum_prod]
  exact tsum_congr (cell_row τ z)
theorem zz5k (τ : ℍ) (z : ℂ) :
    Summable (fun m : ℤ => row (z-m*τ) - row (m*τ)) :=
  (cell_sum τ z).summable.prod.congr (cell_row τ z)
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex UpperHalfPlane Real
private def tateX (q u : ℂ) : ℂ := 1/12 + H u + ∑' n : ℕ+,
  (H (q^(n:ℕ)*u) + H (q^(n:ℕ)/u) - 2*H (q^(n:ℕ)))
theorem Q_add (a b : ℂ) : Q (a+b) = Q a*Q b := by simp [Q,mul_add,Complex.exp_add]
theorem Q_sub (a b : ℂ) : Q (a-b) = Q a/Q b := by simp [Q,mul_sub,Complex.exp_sub]
theorem Q_nmul (a : ℂ) (n : ℕ) : Q ((n:ℂ)*a) = Q a^n := by
  simp [Q, mul_left_comm scale, Complex.exp_nat_mul]
private theorem row_pos {z : ℂ} (h : 0<z.im) : row z = scale^2*H (Q z) := row_upper ⟨z,h⟩
private theorem paired {s z : ℂ} (h₀ : 0 < z.im) (hs : z.im < s.im) :
    (row (z-s)-row s) + (row (z- -s)-row (-s)) =
      scale^2*(H (Q s*Q z)+H (Q s/Q z)-2*H (Q s)) := by
  have hpos := lt_trans h₀ hs
  rw [← row_even (z-s), neg_sub, sub_neg_eq_add, row_even s,
    row_pos (show 0<(s-z).im by simpa using hs),
    row_pos (show 0<(z+s).im by simpa using add_pos h₀ hpos),row_pos hpos,Q_sub,Q_add]
  rw [mul_comm (Q z) (Q s)]
  ring
theorem zz4r (τ : ℍ) {z : ℂ} (h₀ : 0<z.im) (h₁ : z.im<τ.im) :
    tateX (Q τ) (Q z) = (periods τ).weierstrassP z / scale^2 := by
  let w : ℤ → ℂ := fun m => row (z-m*τ)-row (m*τ)
  have hw : Summable w := zz5k τ z
  have pos : Summable (fun n : ℕ+ => w (n:ℤ)) := hw.comp_injective (fun a b h => by exact_mod_cast h)
  have neg : Summable (fun n : ℕ+ => w (-(n:ℤ))) := hw.comp_injective (fun a b h => by exact_mod_cast neg_inj.mp h)
  have hs : (∑' m, w m) = w 0 + ∑' n : ℕ+, (w (n:ℤ)+w (-(n:ℤ))) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hw,pos.tsum_add neg,add_assoc]
  have eval0 : w 0 = scale^2 * (1/12+H (Q z)) := by simp [w,row_zero,row_pos h₀]; ring
  have evalpair (n : ℕ+) : w (n:ℤ)+w (-(n:ℤ)) =
      scale^2*(H (Q τ^(n:ℕ)*Q z)+H (Q τ^(n:ℕ)/Q z)-2*H (Q τ^(n:ℕ))) := by
    have hn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.property
    have hsn : z.im < ((n:ℂ)*(τ:ℂ)).im := by
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact h₁.trans_le ((le_mul_of_one_le_left τ.im_pos.le hn))
    simpa [w,Q_nmul] using paired (s:=(n:ℂ)*τ) h₀ hsn
  apply (eq_div_iff (pow_ne_zero _ scale_ne)).mpr
  rw [lattice_rows, ← show (∑' m, w m) = _ from rfl, hs, eval0]
  simp_rw [evalpair]
  rw [tsum_mul_left,tateX]
  ring
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex UpperHalfPlane Real Filter
open scoped Topology
private theorem not_lattice (τ : ℍ) {z : ℂ} (h₀ : 0<z.im) (h₁ : z.im<τ.im) :
    z ∉ (periods τ).lattice := by
  intro h
  obtain ⟨a,b,e⟩ := PeriodPair.mem_lattice.mp h
  have E := congrArg Complex.im e
  simp [periods, Complex.mul_im] at E
  have hapos : (0:ℝ) < a := pos_of_mul_pos_left (E ▸ h₀) τ.im_pos.le
  have ha : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ)≤a by exact_mod_cast hapos : _)
  nlinarith [(le_mul_of_one_le_left τ.im_pos.le ha)]
theorem zz56 (τ : ℍ) {z : ℂ} (h₀ : 0<z.im) (h₁ : z.im<τ.im) :
    Q z * deriv (tateX (Q τ)) (Q z) = (periods τ).derivWeierstrassP z / scale^3 := by
  let u := Q z
  have hu : u ≠ 0 := exp_ne_zero _
  let v (w : ℂ) := z + (Complex.log (w/u))/scale
  have vu : v u = z := by simp [v,hu]
  have hd : HasDerivAt v (u⁻¹/scale) u := by
    have hu1 : u/u ∈ slitPlane := by simp [hu]
    have hdiv : HasDerivAt (fun w : ℂ => w/u) (1/u) u := (hasDerivAt_id u).div_const u
    have hlog := (Complex.hasDerivAt_log hu1).comp (h:=fun w : ℂ => w/u) u hdiv
    simpa [v, Function.comp_def, hu] using (hlog.div_const scale).const_add z
  have hv : ContinuousAt (fun w => (v w).im) u := continuous_im.continuousAt.comp hd.continuousAt
  have hstrip : ∀ᶠ w in 𝓝 u, 0 < (v w).im ∧ (v w).im < τ.im :=
    (hv.eventually_mem (Ioo_mem_nhds (by simpa [vu] using h₀) (by simpa [vu] using h₁)))
  have eq : tateX (Q τ) =ᶠ[𝓝 u] fun w => (periods τ).weierstrassP (v w) / scale^2 := by
    filter_upwards [hstrip, eventually_ne_nhds hu] with w hw hw'
    have qv : Q (v w) = w := by
      change Q (z + Complex.log (w/u) / scale) = w
      rw [Q_add, show Q (Complex.log (w/u)/scale)=w/u by
        rw [Q, ← mul_div_assoc, mul_div_cancel_left₀ _ scale_ne, Complex.exp_log (div_ne_zero hw' hu)]]
      change u*(w/u)=w
      field_simp
    simpa only [qv] using zz4r τ hw.1 hw.2
  have hdiff := (periods τ).analyticOnNhd_weierstrassP z (not_lattice τ h₀ h₁) |>.differentiableAt.hasDerivAt
  rw [(periods τ).deriv_weierstrassP] at hdiff
  have D : HasDerivAt (tateX (Q τ)) (((periods τ).derivWeierstrassP z * (u⁻¹/scale)) / scale^2) u :=
    (((vu ▸ hdiff : HasDerivAt (periods τ).weierstrassP ((periods τ).derivWeierstrassP z) (v u)).comp u hd).div_const _).congr_of_eventuallyEq eq
  change u * deriv (tateX (Q τ)) u = _
  rw [D.deriv]
  field_simp [scale_ne]
theorem zz9o (τ : ℍ) {z : ℂ} (h₀ : 0<z.im) (h₁ : z.im<τ.im) :
    let u := Q z
    let x := tateX (Q τ) u
    (u * deriv (tateX (Q τ)) u)^2 = 4*x^3 - ModularForm.E₄ τ*x/12 + ModularForm.E₆ τ/216 := by
  dsimp only
  rw [zz56 τ h₀ h₁, zz4r τ h₀ h₁]
  exact zzao τ z (not_lattice τ h₀ h₁)
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex UpperHalfPlane Real
theorem norm_Q (z : ℂ) : ‖Q z‖ = Real.exp (-(2*π)*z.im) := by
  simp [Q,scale,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem zzau (τ : ℍ) (u : ℂ) (lower : ‖Q τ‖ < ‖u‖) (upper : ‖u‖ < 1) :
    let x := tateX (Q τ) u
    (u * deriv (tateX (Q τ)) u)^2 = 4*x^3 - ModularForm.E₄ τ*x/12 + ModularForm.E₆ τ/216 := by
  have hu : u ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt lower)
  let z := Complex.log u / scale
  have hz : Q z = u := by
    change Complex.exp (scale*(Complex.log u/scale)) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ scale_ne,Complex.exp_log hu]
  have z0 : 0 < z.im := by
    have h : Real.exp (-(2*π)*z.im) < Real.exp 0 := by rw [← norm_Q z, hz, Real.exp_zero]; exact upper
    have v : 0 < (2*π)*z.im := by simpa only [neg_mul, neg_lt_zero] using Real.exp_lt_exp.mp h
    exact pos_of_mul_pos_right v (by positivity)
  have z1 : z.im < τ.im := by
    rw [←hz, norm_Q, norm_Q] at lower
    have h := Real.exp_lt_exp.mp lower
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*π by positivity)).mp
    change -(2*π)*τ.im < -(2*π)*z.im at h
    simpa only [neg_mul,neg_lt_neg_iff] using h
  simpa [hz] using zz9o τ z0 z1
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Filter Set PowerSeries
open scoped Topology NNReal ENNReal
private def Represents (F : PowerSeries ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < r →
    HasSum (fun n : ℕ => F.coeff n * q^n) (f q)
namespace Represents
variable {F G : PowerSeries ℂ} {f g : ℂ → ℂ}
theorem constant (c : ℂ) : Represents (C c) (fun _ => c) := by
  refine ⟨1, one_pos, fun q _ _ => ?_⟩
  convert hasSum_ite_eq (0:ℕ) c using 1
  ext n
  rcases eq_or_ne n 0 with rfl|hn <;> simp [coeff_C, *]
theorem add (hf : Represents F f) (hg : Represents G g) :
    Represents (F+G) (f+g) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  refine ⟨min r s, lt_min hr hs, fun q hq hqs => ?_⟩
  simpa [add_mul] using (h q hq (lt_min_iff.mp hqs).1).add (k q hq (lt_min_iff.mp hqs).2)
theorem mul (hf : Represents F f) (hg : Represents G g) :
    Represents (F*G) (f*g) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  refine ⟨min r s, lt_min hr hs, fun q hq hqs => ?_⟩
  let a := fun i : ℕ => F.coeff i * q^i
  let b := fun i : ℕ => G.coeff i * q^i
  have ha : HasSum a (f q) := h q hq (lt_min_iff.mp hqs).1
  have hb : HasSum b (g q) := k q hq (lt_min_iff.mp hqs).2
  have hab : Summable (fun k : ℕ × ℕ => a k.1 * b k.2) :=
    summable_mul_of_summable_norm ha.summable.norm hb.summable.norm
  let c := fun n : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2
  have hc : HasSum c (f q * g q) := by
    rw [←ha.tsum_eq, ←hb.tsum_eq, ha.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb.summable hab]
    exact (summable_sum_mul_antidiagonal_of_summable_mul hab).hasSum
  apply hc.congr_fun
  intro n
  change _ = (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2)
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  dsimp [a, b]
  rw [←Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
  ring
theorem pow (hf : Represents F f) (n : ℕ) : Represents (F^n) (f^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    change Represents 1 (fun _ : ℂ => (1:ℂ))
    simpa only [map_one] using constant 1
  | succ n ih => simpa [pow_succ] using Represents.mul ih hf
private def associated (F : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => F.coeff n)
private theorem realized (hf : Represents F f) :
    HasFPowerSeriesAt (associated F).sum (associated F) 0 ∧
      (associated F).sum =ᶠ[𝓝[≠] 0] f := by
  obtain ⟨r,hr,h⟩ := hf
  let t : ℝ≥0 := ⟨r/2,by positivity⟩
  have ht : 0 < t := by change 0 < r/2; positivity
  have htr : (t:ℝ) < r := by change r/2<r; linarith
  have hb : (↑t : ℝ≥0∞) ≤ (associated F).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    have ht' : ((t:ℝ):ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have ht'' : ‖((t:ℝ):ℂ)‖ < r := by simpa using htr
    simpa [associated, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      (h t ht' ht'').summable.norm
  refine ⟨((associated F).hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast ht) hb)).hasFPowerSeriesAt,?_⟩
  have hh : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖q‖<r :=
    (continuous_norm.continuousAt (x:=(0:ℂ))).eventually (gt_mem_nhds (by simpa using hr)) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [hh, self_mem_nhdsWithin] with q hqr hq
  change (∑' n, associated F n (fun _ => q)) = f q
  simpa only [associated, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using (h q hq hqr).tsum_eq
theorem unique (hf : Represents F f) (hg : Represents G g) (h : f =ᶠ[𝓝[≠] 0] g) : F = G := by
  obtain ⟨hf',ef⟩ := realized hf
  obtain ⟨hg',eg⟩ := realized hg
  have eh := (hf'.analyticAt.frequently_eq_iff_eventually_eq hg'.analyticAt).mp
    ((ef.trans (h.trans eg.symm)).frequently)
  have he := hf'.eq_formalMultilinearSeries_of_eventually hg' eh
  have hc := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ he
  exact PowerSeries.ext fun n => congrFun hc n
open Function UpperHalfPlane
open scoped Manifold
end Represents
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open UpperHalfPlane Complex Real PowerSeries
private def tauQ (q : ℂ) : ℍ := ofComplex (log q / scale)
theorem Q_tauQ {q : ℂ} (hn : q ≠ 0) (hs : ‖q‖ < 1) : Q (tauQ q) = q := by
  let z := Complex.log q / scale
  have ht : Q z = q := by
    rw [Q, show scale * z = Complex.log q by dsimp [z]; field_simp [scale_ne],Complex.exp_log hn]
  have hz : 0 < z.im := by
    have h : Real.exp (-(2*π)*z.im) < Real.exp 0 := by rw [← norm_Q z, ht,Real.exp_zero]; exact hs
    have v : 0 < (2*π)*z.im := by simpa only [neg_mul,neg_lt_zero] using Real.exp_lt_exp.mp h
    exact pos_of_mul_pos_right v (by positivity)
  change Q (ofComplex z : ℂ) = q
  rw [ofComplex_apply_of_im_pos hz]
  exact ht
private theorem qParam_tauQ {q : ℂ} (hn : q ≠ 0) (hs : ‖q‖ < 1) :
    Function.Periodic.qParam 1 (tauQ q) = q := by
  simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Q, scale] using Q_tauQ hn hs
theorem E4_represents : Represents (A006077Fourier.E4 : PowerSeries ℂ) (fun q => ModularForm.E₄ (tauQ q)) := by
  refine ⟨1,one_pos,fun q hq hs => ?_⟩
  have h := ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos one_mem_strictPeriods_SL (tauQ q)
  rw [A006077Fourier.zz00] at h
  simpa only [qParam_tauQ hq hs] using h
theorem E6_represents : Represents (A006077Fourier.E6 : PowerSeries ℂ) (fun q => ModularForm.E₆ (tauQ q)) := by
  refine ⟨1,one_pos,fun q hq hs => ?_⟩
  have h := ModularForm.hasSum_qExpansion ModularForm.E₆ one_pos one_mem_strictPeriods_SL (tauQ q)
  rw [A006077Fourier.zz03] at h
  simpa only [qParam_tauQ hq hs] using h
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex Finset Nat ArithmeticFunction
private def divisorLaurent (a : ℂ) (N : ℕ) : ℂ := ∑ d ∈ N.divisors, (d:ℂ)*a^d
private def lamTerm (q a : ℂ) (v : ℕ+ × ℕ+) : ℂ :=
  (v.2:ℂ)*a^(v.2:ℕ)*q^((v.1:ℕ)*(v.2:ℕ))
private theorem lam_summable {q a : ℂ} (h : ‖q‖*max 1 ‖a‖<1) : Summable (lamTerm q a) := by
  let A := max 1 ‖a‖
  have hA : 1≤A := le_max_left ..
  have hρ : ‖‖q‖*A‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity : 0≤A))]
  have maj := summable_prod_mul_pow 1 hρ
  apply Summable.of_norm_bounded (g := fun v : ℕ+ × ℕ+ => (v.2:ℝ)*(‖q‖*A)^((v.1:ℕ)*(v.2:ℕ))) (by simpa using maj)
  intro v
  simp only [lamTerm, norm_mul, Complex.norm_natCast, mul_pow]
  simp only [norm_pow]
  have hpow : ‖a‖^(v.2:ℕ) ≤ A^((v.1:ℕ)*(v.2:ℕ)) :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans <|
      pow_le_pow_right₀ hA (Nat.le_mul_of_pos_left _ v.1.2)
  calc
    _ ≤ (v.2:ℝ)*A^((v.1:ℕ)*(v.2:ℕ))*‖q‖^((v.1:ℕ)*(v.2:ℕ)) := by gcongr
    _ = _ := by ring
private theorem geom_pnat {s : ℂ} (hs : ‖s‖<1) : H s = ∑' d : ℕ+, (d:ℂ)*s^(d:ℕ) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hs
  have ht := tsum_zero_pnat_eq_tsum_nat h.summable
  simpa [H,←h.tsum_eq] using ht.symm
theorem zz68 {q a : ℂ} (h : ‖q‖*max 1 ‖a‖<1) :
    Summable (fun m : ℕ+ => H (q^(m:ℕ)*a)) ∧
    Summable (fun N : ℕ+ => divisorLaurent a N * q^(N:ℕ)) ∧
    (∑' m : ℕ+, H (q^(m:ℕ)*a)) = ∑' N : ℕ+, divisorLaurent a N * q^(N:ℕ) := by
  have hs := lam_summable h
  have hq : ‖q‖<1 := lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg q) (le_max_left ..)) h
  have inner (m : ℕ+) : H (q^(m:ℕ)*a) = ∑' d : ℕ+, lamTerm q a (m,d) := by
    rw [geom_pnat]
    · apply tsum_congr; intro d; simp [lamTerm,mul_pow,←pow_mul];ring
    · rw [norm_mul,norm_pow]
      apply lt_of_le_of_lt _ h
      gcongr
      exact pow_le_of_le_one (norm_nonneg _) hq.le m.2.ne'
      exact le_max_right _ _
  have sg : Summable (fun i : Σ N : ℕ+, N.val.divisorsAntidiagonal => lamTerm q a (sigmaAntidiagonalEquivProd i)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  have fiber (N : ℕ+) : (∑' v : N.val.divisorsAntidiagonal, lamTerm q a (sigmaAntidiagonalEquivProd ⟨N,v⟩)) =
      divisorLaurent a N * q^(N:ℕ) := by
    let f (x y : ℕ) := (y:ℂ)*a^y*q^(x*y)
    change (∑' v : N.val.divisorsAntidiagonal, f v.val.1 v.val.2) = _
    rw [tsum_fintype]
    change (∑ v ∈ (N:ℕ).divisorsAntidiagonal.attach, f v.val.1 v.val.2) = _
    rw [(N:ℕ).divisorsAntidiagonal.sum_attach (fun x => f x.1 x.2), Nat.sum_divisorsAntidiagonal f]
    rw [divisorLaurent, sum_mul, ← Nat.sum_div_divisors N (fun d => (d:ℂ)*a^d*q^(N:ℕ))]
    apply sum_congr rfl
    intro d hd
    simp only [f, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  refine ⟨hs.prod.congr (fun m => (inner m).symm), sg.sigma.congr fiber, ?_⟩
  simp_rw [inner]
  rw [←hs.tsum_prod, ← sigmaAntidiagonalEquivProd.tsum_eq, sg.tsum_sigma]
  exact tsum_congr fiber
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex Finset
theorem zz8j (u : ℂ) (hu : u ≠ 0) (n : ℕ) :
    correction (Units.mk0 u hu) n = divisorLaurent u n + divisorLaurent u⁻¹ n - 2*divisorLaurent 1 n := by
  simp [correction,divisorLaurent,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro d hd; ring
theorem zzco {q u : ℂ} (hu : u ≠ 0) (pu : ‖q‖*max 1 ‖u‖<1)
    (nu : ‖q‖*max 1 ‖u⁻¹‖<1) :
    tateX q u = 1/12 + H u + ∑' n : ℕ+, correction (Units.mk0 u hu) n * q^(n:ℕ) := by
  have hq : ‖q‖<1 := (le_mul_of_one_le_right (norm_nonneg q) (le_max_left ..)).trans_lt pu
  obtain ⟨la,ra,eqA⟩ := zz68 pu
  obtain ⟨lb,rb,eqB⟩ := zz68 nu
  obtain ⟨lc,rc,eqC⟩ := zz68 (a:=1) (q:=q) (by simpa using hq)
  simp only [mul_one] at lc eqC
  rw [tateX]
  congr 1
  simp_rw [div_eq_mul_inv (q^_)]
  rw [(la.add lb).tsum_sub (lc.mul_left 2), la.tsum_add lb, tsum_mul_left, eqA,eqB,eqC,
    ←tsum_mul_left, ←ra.tsum_add rb, ←(ra.add rb).tsum_sub (rc.mul_left 2)]
  apply tsum_congr; intro n
  rw [zz8j]
  ring
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries Finset
private def xCoef (u : ℂ) (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (d:ℂ)*(u^d+u⁻¹^d-2)
private def yCoef (u : ℂ) (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (d:ℂ)^2*(u^d-u⁻¹^d)
private def xQ (u : ℂ) : PowerSeries ℂ := mk fun n => if n=0 then 1/12+H u else xCoef u n
private def yQ (u : ℂ) : PowerSeries ℂ := mk fun n => if n=0 then u*(1+u)/(1-u)^3 else yCoef u n
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex Finset Nat
private def weightedDivisor (k : ℕ) (a : ℂ) (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (d:ℂ)^k * a^d
private def term (k : ℕ) (q a : ℂ) (v : ℕ+×ℕ+) : ℂ := (v.2:ℂ)^k*a^(v.2:ℕ)*q^((v.1:ℕ)*(v.2:ℕ))
private def weighted (k : ℕ) (q a : ℂ) : ℂ := ∑' v : ℕ+×ℕ+, term k q a v
private theorem major (k : ℕ) {q : ℂ} (hq : 2*‖q‖<1) :
    Summable (fun v : ℕ+×ℕ+ => (v.2:ℝ)^k*(2*‖q‖)^((v.1:ℕ)*(v.2:ℕ))) :=
  summable_prod_mul_pow k (by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*‖q‖)])
private theorem term_bound (k : ℕ) {q a : ℂ} (ha : ‖a‖ ≤ 2) (v : ℕ+×ℕ+) (j : ℕ) (hj : j≤(v.2:ℕ)) :
    ‖(v.2:ℂ)^k*a^j*q^((v.1:ℕ)*(v.2:ℕ))‖ ≤ (v.2:ℝ)^k*(2*‖q‖)^((v.1:ℕ)*(v.2:ℕ)) := by
  simp only [norm_mul,norm_pow, Complex.norm_natCast, mul_pow]
  rw [← mul_assoc]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans <|
    pow_le_pow_right₀ (by norm_num) (hj.trans (Nat.le_mul_of_pos_left _ v.1.2))
private theorem zz8r (k : ℕ) {q a : ℂ} (hq : 2*‖q‖<1) (ha : ‖a‖≤2) : Summable (term k q a) :=
  Summable.of_norm_bounded (major k hq) (fun v => term_bound k ha v _ le_rfl)
theorem zz18 (k : ℕ) {q a : ℂ} (hq : 2*‖q‖<1) (ha : ‖a‖≤2) :
    HasSum (fun n : ℕ+ => weightedDivisor k a n * q^(n:ℕ)) (weighted k q a) := by
  have hs := zz8r k hq ha
  have sg : Summable (fun i : Σ N : ℕ+, N.val.divisorsAntidiagonal => term k q a (sigmaAntidiagonalEquivProd i)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  have fiber (N : ℕ+) : (∑' v : N.val.divisorsAntidiagonal, term k q a (sigmaAntidiagonalEquivProd ⟨N,v⟩)) =
      weightedDivisor k a N * q^(N:ℕ) := by
    let f (x y : ℕ) := (y:ℂ)^k*a^y*q^(x*y)
    change (∑' v : N.val.divisorsAntidiagonal, f v.val.1 v.val.2) = _
    rw [tsum_fintype]
    change (∑ v ∈ (N:ℕ).divisorsAntidiagonal.attach, f v.val.1 v.val.2) = _
    rw [(N:ℕ).divisorsAntidiagonal.sum_attach (fun x => f x.1 x.2), Nat.sum_divisorsAntidiagonal f]
    rw [weightedDivisor, sum_mul, ← Nat.sum_div_divisors N (fun d => (d:ℂ)^k*a^d*q^(N:ℕ))]
    apply sum_congr rfl; intro d hd
    simp only [f, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [weighted, ← sigmaAntidiagonalEquivProd.tsum_eq, sg.tsum_sigma]
  simp_rw [fiber]
  exact (sg.sigma.congr fiber).hasSum
theorem zz6w {q a : ℂ} (hq : 2*‖q‖<1) (ha : ‖a‖<2) (an : a≠0) :
    HasDerivAt (weighted 1 q) (weighted 2 q a / a) a := by
  let g (v : ℕ+×ℕ+) (z : ℂ) := term 1 q z v
  let dg (v : ℕ+×ℕ+) (z : ℂ) := (v.2:ℂ)^2*z^((v.2:ℕ)-1)*q^((v.1:ℕ)*(v.2:ℕ))
  have hd (v : ℕ+×ℕ+) (z : ℂ) : HasDerivAt (g v) (dg v z) z := by
    have eqd : dg v z = (v.2:ℂ)^1 * ((v.2:ℂ)*z^((v.2:ℕ)-1))*q^((v.1:ℕ)*(v.2:ℕ)) := by dsimp [dg]; ring
    rw [eqd]
    exact ((hasDerivAt_pow (v.2:ℕ) z).const_mul ((v.2:ℂ)^1)).mul_const _
  have hsum := hasDerivAt_tsum_of_isPreconnected (t:=Metric.ball (0:ℂ) 2) (g:=g) (g':=dg)
    (major 2 hq) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun v z _ => hd v z) (fun v z h => term_bound 2 ((show ‖z‖<2 by simpa using h).le) v _ (Nat.sub_le _ _))
    (y₀:=a) (by simpa using ha) (zz8r 1 hq ha.le) (y:=a) (by simpa using ha)
  have ht : (∑' v, dg v a) = weighted 2 q a / a := by
    rw [weighted, ←tsum_div_const]
    apply tsum_congr; intro v
    dsimp [dg,term]
    apply (eq_div_iff an).mpr
    rw [show a^(v.2:ℕ)=a^((v.2:ℕ)-1)*a by rw [←pow_succ]; exact congrArg (fun n : ℕ => a^n) (Nat.sub_add_cancel (Nat.succ_le_of_lt v.2.2)).symm]
    ring
  rwa [←ht]
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Complex Filter Finset
open scoped Topology
theorem near_one {u : ℂ} (h : ‖u-1‖ < 1/4) : u ≠ 0 ∧ ‖u‖<2 ∧ ‖u⁻¹‖<2 := by
  have lb : (3:ℝ)/4 < ‖u‖ := by
    have := norm_sub_norm_le (1:ℂ) u
    rw [norm_one, norm_sub_rev] at this
    linarith
  refine ⟨norm_pos_iff.mp (by linarith), ?_, ?_⟩
  · have := norm_sub_norm_le u (1:ℂ)
    simp only [norm_one] at this
    linarith
  · rw [norm_inv,←one_div,div_lt_iff₀ (by linarith : 0<‖u‖)]
    linarith
private theorem coef1 (u : ℂ) (n : ℕ) : xCoef u n = weightedDivisor 1 u n + weightedDivisor 1 u⁻¹ n - 2*weightedDivisor 1 1 n := by
  simp [xCoef,weightedDivisor,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro d hd; ring
private theorem coef2 (u : ℂ) (n : ℕ) : yCoef u n = weightedDivisor 2 u n - weightedDivisor 2 u⁻¹ n := by
  simp [yCoef,weightedDivisor,mul_sub,Finset.sum_sub_distrib]
private theorem zz8n {q u : ℂ} (hq : 2*‖q‖<1) (hu : ‖u-1‖<1/4) :
    HasSum (fun n : ℕ+ => xCoef u n*q^(n:ℕ)) (weighted 1 q u+weighted 1 q u⁻¹-2*weighted 1 q 1) := by
  obtain ⟨_,h,hi⟩ := near_one hu
  simp_rw [coef1,sub_mul,add_mul,mul_assoc]
  exact ((zz18 1 hq h.le).add (zz18 1 hq hi.le)).sub ((zz18 1 (a:=1) hq (by norm_num)).mul_left 2)
private theorem zz9x {q u : ℂ} (hq : 2*‖q‖<1) (hu : ‖u-1‖<1/4) :
    tateX q u = 1/12+H u + (weighted 1 q u + weighted 1 q u⁻¹ - 2*weighted 1 q 1) := by
  obtain ⟨un,h,hi⟩ := near_one hu
  have bound {z : ℂ} (e : ‖z‖<2) : ‖q‖*max 1 ‖z‖ < 1 := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (max_le (by norm_num) e.le) (norm_nonneg _)).trans_lt hq
  rw [zzco un (bound h) (bound hi), ←(zz8n hq hu).tsum_eq]
  rfl
theorem y_components {q u : ℂ} (hq : 2*‖q‖<1) (hu : ‖u-1‖<1/4) (hne : u ≠ 1) :
    u * deriv (tateX q) u = u*(1+u)/(1-u)^3 + (weighted 2 q u - weighted 2 q u⁻¹) := by
  obtain ⟨un, ub, uib⟩ := near_one hu
  have hs : (1-u) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hden : HasDerivAt (fun z : ℂ => (1-z)^2) (-2*(1-u)) u := by
    have h := ((hasDerivAt_id u).const_sub 1).pow 2
    convert h using 1 <;> first | rfl | (dsimp; ring)
  have hr : HasDerivAt H ((1+u)/(1-u)^3) u := by
    have h := (hasDerivAt_id u).div hden (pow_ne_zero _ hs)
    change HasDerivAt (fun t : ℂ => t/(1-t)^2) _ _
    convert h using 1 <;> first | rfl | (dsimp; field_simp [hs]; ring)
  have hR := ((hasDerivAt_const u (1/12:ℂ)).add hr).add
    (((zz6w hq ub un).add ((zz6w hq uib (inv_ne_zero un)).comp u (hasDerivAt_inv un))).sub_const (2*weighted 1 q 1))
  have heq : tateX q =ᶠ[𝓝 u] fun z => 1/12+H z+(weighted 1 q z+weighted 1 q z⁻¹-2*weighted 1 q 1) := by
    have hball : u ∈ Metric.ball (1:ℂ) (1/4) := by simpa [Metric.mem_ball,dist_eq_norm] using hu
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
    exact zz9x hq (by simpa [Metric.mem_ball,dist_eq_norm] using hz)
  rw [(hR.congr_of_eventuallyEq heq).deriv]
  field_simp
  ring
private theorem zero_pnat {f : ℕ → ℂ} {c a : ℂ} (h : HasSum (fun n : ℕ+ => f n) a) (h0 : f 0 = c) : HasSum f (c+a) := by
  have hs : Summable f := summable_pnat_iff_summable_nat.mp h.summable
  have total := tsum_zero_pnat_eq_tsum_nat hs
  rw [h0,h.tsum_eq] at total
  rw [total]
  exact hs.hasSum
theorem q_analytic {q u : ℂ} (hq : 2*‖q‖<1) (hu : ‖u-1‖<1/4) (hne : u≠1) :
    HasSum (fun n : ℕ => (xQ u).coeff n*q^n) (tateX q u) ∧
    HasSum (fun n : ℕ => (yQ u).coeff n*q^n) (u*deriv (tateX q) u) := by
  constructor
  · rw [zz9x hq hu]
    apply zero_pnat _ (by simp [xQ])
    simpa [xQ] using zz8n hq hu
  · rw [y_components hq hu hne]
    obtain ⟨_,h,hi⟩ := near_one hu
    apply zero_pnat _ (by simp [yQ])
    simp only [yQ,PowerSeries.coeff_mk,PNat.ne_zero,if_false,coef2,sub_mul]
    exact (zz18 2 hq h.le).sub (zz18 2 hq hi.le)
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open Filter PowerSeries
open scoped Topology
private theorem zz22 (u : ℂ) (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1)
    (hx : Represents (xQ u) (fun q => tateX q u))
    (hy : Represents (yQ u) (fun q => u * deriv (tateX q) u)) :
    (yQ u)^2 = 4 * ((xQ u)^3 + (C (-1/48 : ℂ) * (A006077Fourier.E4 : PowerSeries ℂ)) * xQ u +
      C (1/864 : ℂ) * (A006077Fourier.E6 : PowerSeries ℂ)) := by
  have hr := (Represents.constant 4).mul (((hx.pow 3).add
      (((Represents.constant (-1/48)).mul E4_represents).mul hx)).add
      ((Represents.constant (1/864)).mul E6_represents))
  simp only [map_ofNat] at hr
  apply (hy.pow 2).unique hr
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hu)] with q hn hq
  have hqu : ‖q‖ < ‖u‖ := by simpa [Metric.mem_ball] using hq
  have hqt : Q (tauQ q) = q := Q_tauQ hn (hqu.trans hu1)
  have he := zzau (tauQ q) u (by rwa [hqt]) hu1
  dsimp only at he
  rw [hqt] at he
  change (u * deriv (tateX q) u)^2 = 4 * ((tateX q u)^3 +
    ((-1/48) * ModularForm.E₄ (tauQ q)) * tateX q u + (1/864) * ModularForm.E₆ (tauQ q))
  rw [he]
  ring
theorem fixed_cubic (u : ℂ) (hu : ‖u-1‖ < 1/4) (hu' : ‖u‖ < 1) :
    (yQ u)^2 = 4 * ((xQ u)^3 + (C (-1/48 : ℂ) * (A006077Fourier.E4 : PowerSeries ℂ)) * xQ u +
      C (1/864 : ℂ) * (A006077Fourier.E6 : PowerSeries ℂ)) := by
  have hn : u ≠ 1 := by intro e; simp [e] at hu'
  apply zz22 u (near_one hu).1 hu'
  · exact ⟨1/2, by norm_num, fun _ _ hq => (q_analytic (by linarith) hu hn).1⟩
  · exact ⟨1/2, by norm_num, fun _ _ hq => (q_analytic (by linarith) hu hn).2⟩
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries Finset
private def eulerCorrection {R : Type*} [CommRing R] (U : Rˣ) (n : ℕ) : R :=
  ∑ d ∈ n.divisors, (d:R)^2*((U:R)^d-((U⁻¹:Rˣ):R)^d)
private def clearedX {R : Type*} [CommRing R] (s : R) (U : Rˣ) : PowerSeries R :=
  mk fun n => if n=0 then (U:R)+s*((U:R)-1)^2 else ((U:R)-1)^2 * correction U n
private def clearedY {R : Type*} [CommRing R] (U : Rˣ) : PowerSeries R :=
  mk fun n => if n=0 then (U:R)*(1+U) else -((U:R)-1)^3 * eulerCorrection U n
private theorem map_clearedX {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) (U : Rˣ) :
    map f (clearedX s U) = clearedX (f s) (Units.map f.toMonoidHom U) := by
  ext n
  by_cases h : n=0 <;> simp [clearedX, h, correction, map_ofNat]
private theorem map_clearedY {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (U : Rˣ) :
    map f (clearedY U) = clearedY (Units.map f.toMonoidHom U) := by
  ext n
  by_cases h : n=0 <;> simp [clearedY, h, eulerCorrection]
private theorem zzb3 (U : ℂˣ) (h : (U:ℂ) ≠ 1) :
    clearedX (1/12 : ℂ) U = C (((U:ℂ)-1)^2) * xQ U := by
  ext n
  rw [clearedX, coeff_mk, coeff_C_mul, xQ, coeff_mk]
  by_cases hn : n=0
  · simp only [hn, if_true, H]
    field_simp [sub_ne_zero.mpr h.symm]
    ring
  · simp [hn, correction, xCoef]
private theorem zzb2 (U : ℂˣ) (h : (U:ℂ) ≠ 1) :
    clearedY U = -C (((U:ℂ)-1)^3) * yQ U := by
  ext n
  simp only [clearedY, coeff_mk, neg_mul, map_neg, coeff_C_mul, yQ]
  by_cases hn : n=0
  · simp only [hn,if_true]
    field_simp [sub_ne_zero.mpr h.symm]
    ring
  · simp [hn,eulerCorrection,yCoef]
private def variableUnit : (LaurentPolynomial ℂ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
   by rw [← LaurentPolynomial.T_add]; norm_num, by rw [← LaurentPolynomial.T_add]; norm_num⟩
private theorem zz92 {R : Type*} [CommRing R] (f : ℂ →+* R) (U : Rˣ) :
    Units.map (LaurentPolynomial.eval₂ f U).toMonoidHom variableUnit = U := by
  apply Units.ext
  change LaurentPolynomial.eval₂ f U (LaurentPolynomial.T 1) = _
  simp [LaurentPolynomial.eval₂_T]
private theorem zzc9 (P : LaurentPolynomial ℂ)
    (h : ∀ U : ℂˣ, ‖(U:ℂ)-1‖ < 1/4 → ‖(U:ℂ)‖ < 1 →
      LaurentPolynomial.eval₂ (RingHom.id ℂ) U P = 0) : P = 0 := by
  obtain ⟨n,F,hF⟩ := LaurentPolynomial.exists_T_pow P
  have hzero : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.Ioo_infinite (by norm_num : (3/4:ℝ) < 1)).image Complex.ofReal_injective.injOn).mono
    rintro z ⟨r, ⟨hr0,hr1⟩,rfl⟩
    let U := Units.mk0 (r:ℂ) (by exact_mod_cast (show r ≠ 0 by linarith))
    have a : ‖(U:ℂ)-1‖ < 1/4 := by
      change ‖(r:ℂ)-1‖ < 1/4
      rw [←Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have b : ‖(U:ℂ)‖ < 1 := by
      change ‖(r:ℂ)‖ < 1
      simpa [Real.norm_eq_abs, abs_of_pos (by linarith : 0<r)] using hr1
    have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) U) hF
    simpa [Polynomial.IsRoot, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      map_mul, h U a b, U] using e
  rw [hzero, map_zero] at hF
  have back := congrArg (· * (LaurentPolynomial.T (-(n:ℤ)) : LaurentPolynomial ℂ)) hF
  simpa [LaurentPolynomial.mul_T_assoc] using back.symm
private def universalResidual (A B : PowerSeries ℂ) : PowerSeries (LaurentPolynomial ℂ) :=
  let lf := LaurentPolynomial.C (R := ℂ)
  let K := clearedX (lf (1/12)) variableUnit
  let T := ((variableUnit : LaurentPolynomial ℂ)-1)
  clearedY variableUnit ^ 2 - 4*(K^3 + map lf A*C (T^4)*K + map lf B*C (T^6))
private theorem zz93 (A B : PowerSeries ℂ) {S : Type*} [CommRing S] (g : ℂ →+* S) (V : Sˣ) :
      map (LaurentPolynomial.eval₂ g V) (universalResidual A B) = clearedY V ^ 2 - 4 * (clearedX (g (1/12)) V ^ 3 +
          map g A * C (((V:S)-1)^4) * clearedX (g (1/12)) V + map g B * C (((V:S)-1)^6)) := by
  have comp (G : PowerSeries ℂ) : map (LaurentPolynomial.eval₂ g V) (map LaurentPolynomial.C G) = map g G := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_map, LaurentPolynomial.eval₂_C]
  have v : LaurentPolynomial.eval₂ g V (variableUnit : LaurentPolynomial ℂ) = (V:S) :=
    congrArg Units.val (zz92 g V)
  simp only [universalResidual, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_C,
    map_clearedX, map_clearedY, zz92, v, LaurentPolynomial.eval₂_C, comp]
theorem zzcc (A B : PowerSeries ℂ)
    (fixed : ∀ u : ℂ, ‖u-1‖ < 1/4 → ‖u‖ < 1 →
      yQ u ^ 2 = 4 * (xQ u ^ 3 + A * xQ u + B))
    {R : Type*} [CommRing R] (f : ℂ →+* R) (U : Rˣ) :
    clearedY U ^ 2 = 4 * (clearedX (f (1/12)) U ^ 3 +
      map f A * C (((U:R)-1)^4) * clearedX (f (1/12)) U + map f B * C (((U:R)-1)^6)) := by
  have whole : universalResidual A B = 0 := by
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    apply zzc9
    intro V hv0 hv1
    have hv : (V:ℂ) ≠ 1 := by intro h; simp [h] at hv1
    have e := zz93 A B (RingHom.id ℂ) V
    simp only [RingHom.id_apply, PowerSeries.map_id,
      id_eq, zzb3 _ hv, zzb2 _ hv, map_pow] at e
    have ee : map (LaurentPolynomial.eval₂ (RingHom.id ℂ) V) (universalResidual A B) = 0 := by
      rw [e]
      linear_combination (C ((V:ℂ)-1))^6 * fixed V hv0 hv1
    simpa using congrArg (coeff n) ee
  exact sub_eq_zero.mp (by simpa [whole] using (zz93 A B f U).symm)
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries Finset
variable {R : Type*} [CommRing R]
theorem zz6q (n : ℕ) :
    (onePlusUnit R : R⟦X⟧) * derivative R (correction (onePlusUnit R) n) =
      ∑ d ∈ n.divisors, (d:R⟦X⟧)^2 *
        (((onePlusUnit R : R⟦X⟧)^d)-(((onePlusUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)^d) := by
  let U := onePlusUnit R
  have du : derivative R (U:R⟦X⟧) = 1 := by simp [U]
  change (U:R⟦X⟧) * derivative R (correction U n) = _
  rw [correction, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change (U:R⟦X⟧) * derivative R ((d:R⟦X⟧)*((U:R⟦X⟧)^d+(↑U⁻¹:R⟦X⟧)^d-2)) =
    (d:R⟦X⟧)^2*((U:R⟦X⟧)^d-(↑U⁻¹:R⟦X⟧)^d)
  cases d with
  | zero => simp
  | succ k =>
    have d2 : derivative R (2:R⟦X⟧) = 0 := (derivative R).map_natCast 2
    simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero,
      map_sub, map_add, derivative_pow, derivative_inv, du, mul_one, Nat.succ_sub_one,
      d2, sub_zero]
    simp only [pow_succ _ k]
    linear_combination -(k.succ:R⟦X⟧)^2 * (↑U⁻¹:R⟦X⟧)^(k+1) * U.mul_inv
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
variable {R : Type*} [CommRing R]
private def swapFun (F : PowerSeries (PowerSeries R)) : PowerSeries (PowerSeries R) :=
  mk fun n => mk fun j => coeff n (coeff j F)
private theorem swap_coeff (F : PowerSeries (PowerSeries R)) (j n : ℕ) :
    coeff n (coeff j (swapFun F)) = coeff j (coeff n F) := by simp [swapFun]
private def swapSeries : PowerSeries (PowerSeries R) ≃+* PowerSeries (PowerSeries R) where
  toFun := swapFun
  invFun := swapFun
  left_inv F := by ext j n; simp only [swap_coeff]
  right_inv F := by ext j n; simp only [swap_coeff]
  map_add' F G := by ext j n; simp only [swap_coeff, map_add]
  map_mul' F G := by
    ext j n
    simp only [swap_coeff, coeff_mul, map_sum]
    rw [Finset.sum_comm]
@[simp] theorem zz05 (F : PowerSeries (PowerSeries R)) (j n : ℕ) :
    coeff n (coeff j (swapSeries F)) = coeff j (coeff n F) := swap_coeff F j n
private def innerDerivative (F : PowerSeries (PowerSeries R)) : PowerSeries (PowerSeries R) :=
  mk fun j => derivative R (coeff j F)
theorem zz6d (F : PowerSeries (PowerSeries R)) :
    swapSeries (innerDerivative F) = derivative (PowerSeries R) (swapSeries F) := by
  ext j n
  have hc : (j : PowerSeries R) + 1 = C ((j : R) + 1) := by simp
  rw [zz05, innerDerivative, coeff_mk, coeff_derivative, coeff_derivative, hc,
    coeff_mul_C, zz05]
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
variable {R : Type*} [CommRing R]
@[simp] theorem swap_regularRows (s : R) :
    swapSeries (mk (regularX s)) = regularGerm s := by ext j n; simp
@[simp] theorem swap_X : swapSeries (X : PowerSeries (PowerSeries R)) = C (X : PowerSeries R) := by
  ext j n
  rw [zz05, coeff_X, coeff_C]
  by_cases hn : n = 1 <;> by_cases hj : j = 0 <;> simp [hn, hj, coeff_one, coeff_X]
@[simp] theorem swap_C (F : PowerSeries R) :
    swapSeries (C F) = PowerSeries.map (C : R →+* PowerSeries R) F := by
  ext j n
  rw [zz05, coeff_C, coeff_map, coeff_C]
  by_cases hn : n = 0 <;> simp [hn]
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
variable {R : Type*} [CommRing R]
private theorem zzaf (s : R) (n : ℕ) :
    coeff n (clearedX (C s) (onePlusUnit R)) = regularX s n := by
  by_cases h : n=0 <;> simp [clearedX,regularX,h]
private theorem zz8q (s : R) :
    swapSeries (clearedX (C s) (onePlusUnit R)) = regularGerm s := by
  ext j n
  rw [zz05, zzaf, zz0j]
private theorem clearedY_row (s : R) (n : ℕ) :
    coeff n (clearedY (onePlusUnit R)) =
      (1 + X) * (2 * regularX s n - X * derivative R (regularX s n)) := by
  by_cases h : n=0
  · simp [h,clearedY, regularX, Derivation.leibniz, smul_eq_mul]
    ring
  · have he := zz6q (R:=R) n
    change (onePlusUnit R : R⟦X⟧) * _ = eulerCorrection _ _ at he
    rw [zz31] at he
    simp only [clearedY, coeff_mk, if_neg h, zz31, add_sub_cancel_left,
      regularX, Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_X]
    linear_combination -X^3 * he.symm
private theorem zz5t :
    swapSeries (C (X:R⟦X⟧)) = X := by
  rw [swap_C, PowerSeries.map_X]
private theorem swap_map_C (F : PowerSeries R) :
    swapSeries (map C F) = C F := by
  ext j n
  simp only [zz05, coeff_map, coeff_C]
  split_ifs <;> simp_all
private theorem zzcq (s : R) :
    swapSeries (clearedY (onePlusUnit R)) =
      (1+X)*(2*regularGerm s-X*derivative (R⟦X⟧) (regularGerm s)) := by
  let F := clearedX (C s) (onePlusUnit R)
  have y : clearedY (onePlusUnit R) =
      (1+C X)*(2*F - C X*innerDerivative F) := by
    apply PowerSeries.ext
    intro n
    rw [clearedY_row s]
    rw [←map_one (C:R⟦X⟧ →+* (R⟦X⟧)⟦X⟧), ←map_add,
      ←map_ofNat (C:R⟦X⟧ →+* (R⟦X⟧)⟦X⟧) 2, coeff_C_mul, map_sub,
      coeff_C_mul, coeff_C_mul, innerDerivative, coeff_mk]
    rw [show coeff n F = regularX s n from zzaf s n]
  rw [y]
  simp only [map_mul,map_add,map_one,map_sub,map_ofNat,zz5t,zz6d,
    F,zz8q]
theorem zzat (A B : PowerSeries ℂ)
    (fixed : ∀ u : ℂ, ‖u-1‖ < 1/4 → ‖u‖ < 1 →
      yQ u ^ 2 = 4 * (xQ u ^ 3 + A * xQ u + B)) :
    ClearedODE A B (regularGerm (1/12 : ℂ)) := by
  have h := congrArg (swapSeries (R:=ℂ)) (zzcc A B fixed C (onePlusUnit ℂ))
  simpa only [zz31,add_sub_cancel_left,map_mul,map_add,map_pow,map_ofNat,
    zzcq (1/12 : ℂ),zz8q,swap_map_C,zz5t,ClearedODE] using h
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
theorem zz6u : complexTateEquation := by
  unfold complexTateEquation
  apply zzat
  intro u hu hn
  simpa only [neg_div] using fixed_cubic u hu hn
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
theorem zz5q {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ J : PowerSeries (ZMod (p ^ 2)), reducedGhost hp 1 = 1 + (p : PowerSeries (ZMod (p ^ 2))) * J ∧
      reducedGhost hp 2 = expand p (Fact.out : p.Prime).ne_zero (reducedGhost hp 1) :=
  zz1n zz6u hp
end A006077Tate
end
end

section
noncomputable section
namespace A006077Tate
open PowerSeries
variable {R : Type*} [CommRing R]
private def catalanParameter : PowerSeries R :=
  X * PowerSeries.map (Nat.castRingHom R) catalanSeries
private theorem zz7z :
    (catalanParameter (R:=R)) = catalanParameter^2 + X := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add,map_pow,map_mul,map_X,map_one] at h
  unfold catalanParameter
  linear_combination -X*h
private def centralSeries : PowerSeries R := derivative R catalanParameter
private theorem zz98 (j : ℕ) : coeff j (centralSeries (R:=R)) = (j.centralBinom:R) := by
  rw [centralSeries,coeff_derivative,catalanParameter,coeff_succ_X_mul,coeff_map,catalanSeries_coeff]
  have e : catalan j * (j+1) = j.centralBinom := by
    rw [catalan_eq_centralBinom_div,Nat.div_mul_cancel (Nat.succ_dvd_centralBinom j)]
  simpa using congrArg (Nat.castRingHom R) e
private theorem zz5o :
    (centralSeries (R:=R))^2*(1-4*X) = 1 := by
  let T : PowerSeries R := catalanParameter
  have h : T=T^2+X := zz7z
  have d := congrArg (derivative R) h
  rw [map_add,derivative_pow,derivative_X] at d
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at d
  have f : centralSeries*(1-2*T)=1 := by
    change derivative R T * _ = 1
    linear_combination d
  have sq : (1-2*T)^2=1-4*X := by linear_combination -4*h
  rw [←sq,←mul_pow,f,one_pow]
private theorem cm_series (h2 : IsUnit (2:R)) (c t : R) (ht : 4*t = -c) :
    expand 6 (by decide) (rescale t centralSeries) = shortDifferential h2 0 c := by
  apply (zz02 _ _ _ _).2
  constructor
  · rw [constantCoeff_expand,←coeff_zero_eq_constantCoeff_apply,coeff_rescale,zz98]
    simp
  · have z := congrArg (fun F : PowerSeries R => expand 6 (by decide) (rescale t F)) zz5o
    simp only [map_pow,map_mul,map_sub,map_one,map_ofNat,rescale_X,expand_X,expand_C] at z
    have ch : (4:PowerSeries R)*C t = -C c := by
      rw [←map_ofNat (C : R →+* PowerSeries R) 4,←map_mul,ht,map_neg]
    simpa only [radicand,map_zero,zero_mul,add_zero,←mul_assoc (4:PowerSeries R),ch,
      neg_mul,sub_neg_eq_add] using z
theorem zz6t (h2 : IsUnit (2:R)) (c t : R) (ht : 4*t = -c) (j : ℕ) :
    coeff (6*j) (shortDifferential h2 0 c) = t^j*(j.centralBinom:R) := by
  rw [←cm_series h2 c t ht,coeff_expand_mul,coeff_rescale,zz98]
theorem zz1p {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (h2 : IsUnit (2 : ZMod (p^2))) (c : ZMod (p^2)) (j : ℕ) :
    coeff (6*j) (shortDifferential h2 0 c) =
      (-c*(4:ZMod (p^2))⁻¹)^j*(j.centralBinom:ZMod (p^2)) := by
  have h4 : IsUnit (4:ZMod (p^2)) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=4) (Fact.out : p.Prime)
      (by decide : 0<2)).2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply zz6t
  rw [mul_left_comm, ZMod.mul_inv_of_unit _ h4, mul_one]
end A006077Tate
end
end

section
namespace A006077Canonical
open Finset
private def harmonic (R : Type*) [CommRing R] [Inv R] (n : ℕ) : R :=
  ∑ i ∈ range n, ((i+1 : ℕ):R)⁻¹
@[simp] theorem harmonic_zero (R : Type*) [CommRing R] [Inv R] : harmonic R 0 = 0 := by
  simp [harmonic]
theorem zz90 (R : Type*) [CommRing R] [Inv R] (n : ℕ) :
    harmonic R (n+1) = harmonic R n + ((n+1:ℕ):R)⁻¹ := by
  rw [harmonic,harmonic,sum_range_succ]
end A006077Canonical
end

section
namespace A006077Canonical
open Finset SunTeich
private def linearUnit (p : ℕ) (x : (ZMod (p^2))) : (ZMod (p^2)) := 1 + p*x
private theorem linear_mul (p : ℕ) (x y : (ZMod (p^2))) :
    linearUnit p x * linearUnit p y = linearUnit p (x+y) := by
  have nil : (p : (ZMod (p^2)))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  unfold linearUnit
  linear_combination x*y*nil
private theorem zza9 (p : ℕ) (x : (ZMod (p^2))) (n : ℕ) :
    (linearUnit p x)^n = linearUnit p ((n:(ZMod (p^2)))*x) := by
  induction n with
  | zero => simp [linearUnit]
  | succ n ih =>
    rw [pow_succ (linearUnit p x) n,ih,linear_mul,Nat.cast_succ,add_mul,one_mul]
private theorem zz9i {p : ℕ} [Fact p.Prime] {x : (ZMod (p^2))} (hx : red p x=0) :
    linearUnit p x = 1 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨a,rfl⟩ := hx
  have nil : (p:(ZMod (p^2)))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  simp [linearUnit, Nat.cast_mul,←mul_assoc,←sq,nil]
private theorem zz8v {p : ℕ} [Fact p.Prime] (n : ℕ) (hpos : 0<n) (hlt : n<p) :
    red p ((n:(ZMod (p^2)))⁻¹) = (n:ZMod p)⁻¹ := by
  have hd := Nat.not_dvd_of_pos_of_lt hpos hlt
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0<2)).mpr hd
  have he := congrArg (red p) (ZMod.mul_inv_of_unit (n:(ZMod (p^2))) hu)
  rw [map_mul,map_natCast,map_one] at he
  apply eq_inv_of_mul_eq_one_left
  rwa [mul_comm]
private theorem zza5 {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : n<p) :
    red p (harmonic ((ZMod (p^2))) n) = harmonic (ZMod p) n := by
  rw [harmonic,harmonic,map_sum]
  apply sum_congr rfl
  intro i hi
  exact zz8v (i+1) (by omega) (by have := mem_range.mp hi; omega)
private theorem zzbs {p : ℕ} [Fact p.Prime] (hp : 2<p) :
    (2:(ZMod (p^2)))^(p-1) = linearUnit p (((2^(p-1)-1)/p : ℕ):(ZMod (p^2))) := by
  have nz : (2:ZMod p) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have one : 1 ≤ 2^(p-1) := Nat.one_le_pow _ _ (by decide)
  have hd : p ∣ 2^(p-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub one, Nat.cast_one, Nat.cast_pow,Nat.cast_ofNat,ZMod.pow_card_sub_one_eq_one nz,sub_self]
  have eq := Nat.mul_div_cancel' hd
  have hs : 2^(p-1) = 1+p*((2^(p-1)-1)/p) := by omega
  simpa only [linearUnit,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    congrArg (Nat.cast : ℕ → (ZMod (p^2))) hs
private theorem zz5m {p : ℕ} [Fact p.Prime] (H B h t u v w : (ZMod (p^2)))
    (hg : H=h^2*linearUnit p u) (hb : B=t*h*linearUnit p w)
    (ht : t^(p-1)=linearUnit p v) (hr : red p (u+v+((p-1:ℕ):(ZMod (p^2)))*w)=0) :
    H*B^(p-1)=h^(p+1) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [hg,hb,mul_pow,mul_pow,ht,zza9]
  calc
    _ = (h^2 * h^(p-1)) * ((linearUnit p u * linearUnit p v) * linearUnit p (((p-1:ℕ):(ZMod (p^2)))*w)) := by ring
    _ = _ := by rw [linear_mul,linear_mul,zz9i hr,mul_one,←pow_add,show 2+(p-1)=p+1 by omega]
theorem zz4l {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1)
    (H B h : (ZMod (p^2)))
    (hg : H=h^2*linearUnit p (((2*l:ℕ):(ZMod (p^2)))*(harmonic ((ZMod (p^2))) (2*l)-harmonic ((ZMod (p^2))) l)))
    (hb : B=(-4:(ZMod (p^2)))^l*h*linearUnit p (-((2:(ZMod (p^2)))⁻¹)*(harmonic ((ZMod (p^2))) (2*l)-harmonic ((ZMod (p^2))) l)))
    (harm : harmonic (ZMod p) (2*l)-harmonic (ZMod p) l =
        2*(((2^(p-1)-1)/p:ℕ):ZMod p)) :
    H*B^(p-1) = h^(p+1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have even : Even (p-1) := ⟨3*l,by omega⟩
  have ex : ((-4:(ZMod (p^2)))^l)^(p-1) = linearUnit p (((2*l:ℕ):(ZMod (p^2)))*(((2^(p-1)-1)/p:ℕ):(ZMod (p^2)))) := by
    rw [←pow_mul, Nat.mul_comm l (p-1),pow_mul,even.neg_pow,show (4:(ZMod (p^2))) = 2^2 by norm_num,←pow_mul,←pow_mul,
      show 2*((p-1)*l)=(p-1)*(2*l) by ring,pow_mul,zzbs (by omega),zza9]
  apply zz5m _ _ _ _ _ _ _ hg hb ex
  have hl : 6*(l:ZMod p) = -1 := by
    have e := congrArg (Nat.cast : ℕ → ZMod p) sp
    push_cast at e
    rw [ZMod.natCast_self] at e
    linear_combination -e
  have nz₂ : (2:ZMod p) ≠ 0 := fun h => Nat.not_dvd_of_pos_of_lt
    (by decide) (show 2<p by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have r2 : red p ((2:(ZMod (p^2)))⁻¹) = (2:ZMod p)⁻¹ := by
    simpa using zz8v (p:=p) 2 (by decide) (by omega)
  simp only [map_add,map_sub,map_neg,map_mul,map_natCast,zza5 _ (show 2*l<p by omega),
    zza5 _ (show l<p by omega),r2,Nat.cast_mul,Nat.cast_ofNat,map_ofNat,map_one,
    Nat.cast_sub (show 1≤p by omega),Nat.cast_one,ZMod.natCast_self,zero_sub,harm]
  field_simp
  linear_combination (((2^(p-1)-1)/p:ℕ):ZMod p)*hl
end A006077Canonical
end

section
namespace Babbage
open Finset
private theorem carry {p : ℕ} (hp : p.Prime) (n j : ℕ) (hj : ¬p ∣ j) :
    p ∣ (n*p).choose j := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n*p) (k:=j)
  have hn : 0 < j%p := Nat.pos_of_ne_zero (fun h => hj (Nat.dvd_of_mod_eq_zero h))
  apply Nat.modEq_zero_iff_dvd.mp
  simpa only [Nat.mul_mod_left, Nat.choose_eq_zero_of_lt hn, zero_mul] using h
theorem choose_mul {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    (n*p).choose (k*p) ≡ n.choose k [MOD p^2] := by
  induction n generalizing k with
  | zero =>
    rcases k with _|k
    · simp [Nat.ModEq]
    · simp [Nat.ModEq,Nat.choose_eq_zero_of_lt (Nat.mul_pos (Nat.succ_pos k) hp.pos)]
  | succ n ih =>
    rcases k with _|k
    · simp [Nat.ModEq]
    let m := (k+1)*p
    have pm : p ≤ m := by dsimp [m]; rw [Nat.succ_mul]; omega
    have mp : p ∣ m := dvd_mul_left p (k+1)
    have subp : m-p=k*p := by dsimp [m]; rw [Nat.succ_mul, Nat.add_sub_cancel]
    have terms (j : ℕ) (hj : j ∈ range (m+1)) :
        p.choose j * (n*p).choose (m-j) ≡
          (if j=0 then (n*p).choose m else 0) +
          (if j=p then (n*p).choose (k*p) else 0) [MOD p^2] := by
      by_cases zero : j=0
      · subst j
        simp [Nat.ModEq,hp.ne_zero.symm]
      by_cases equal : j=p
      · subst j
        simp [Nat.ModEq,hp.ne_zero,subp]
      simp only [if_neg zero, if_neg equal, add_zero]
      by_cases small : j<p
      · have nondiv : ¬p ∣ m-j := by
          intro h
          have jle : j ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hj
          have hjp : p ∣ m - (m-j) := Nat.dvd_sub mp h
          rw [Nat.sub_sub_self jle] at hjp
          exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero zero) small hjp
        apply Nat.modEq_zero_iff_dvd.mpr
        rw [pow_two]
        exact Nat.mul_dvd_mul (hp.dvd_choose_self zero small) (carry hp n (m-j) nondiv)
      · simp [Nat.ModEq,Nat.choose_eq_zero_of_lt (by omega : p<j)]
    change ((n+1)*p).choose m ≡ (n+1).choose (k+1) [MOD p^2]
    rw [Nat.succ_mul, Nat.add_comm (n*p) p, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply (Nat.ModEq.sum terms).trans
    rw [sum_add_distrib]
    simp only [sum_ite_eq', mem_range, Nat.lt_succ_iff, Nat.zero_le, pm, if_true]
    rw [Nat.choose_succ_succ]
    exact (ih (k+1)).add (ih k) |>.trans (by rw [Nat.add_comm])
theorem middle {p : ℕ} (hp : p.Prime) (u : ℕ) :
    (2*u*p).choose (u*p) ≡ (2*u).choose u [MOD p^2] :=
  choose_mul hp (2*u) u
theorem middle_zmod {p : ℕ} (hp : p.Prime) (u : ℕ) :
    ((2*u*p).choose (u*p) : ZMod (p^2)) = ((2*u).choose u : ZMod (p^2)) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).2 (middle hp u)
end Babbage
end

section
namespace A006077Canonical
theorem zz4d {A B a b : ℕ} (hBA : B ≤ A) (hba : b ≤ a) :
    (A+a).choose (B+b) * (B+1).ascFactorial b * ((A-B)+1).ascFactorial (a-b) =
      A.choose B * (A+1).ascFactorial a := by
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos B) (Nat.factorial_pos (A-B)))
  calc
    _ = (A+a).choose (B+b) * (B.factorial * (B+1).ascFactorial b) *
        ((A-B).factorial * ((A-B)+1).ascFactorial (a-b)) := by ac_rfl
    _ = (A+a).factorial := by
      rw [Nat.factorial_mul_ascFactorial, Nat.factorial_mul_ascFactorial,
        show A-B+(a-b) = (A+a)-(B+b) by omega,
        Nat.choose_mul_factorial_mul_factorial (show B+b ≤ A+a by omega)]
    _ = (A.choose B * B.factorial * (A-B).factorial) * (A+1).ascFactorial a := by
      rw [Nat.choose_mul_factorial_mul_factorial hBA, Nat.factorial_mul_ascFactorial]
    _ = _ := by ac_rfl
end A006077Canonical
end

section
namespace A006077Canonical
private theorem p2_zero (p : ℕ) : (p:ZMod (p^2))^2=0 := by
  rw [←Nat.cast_pow,ZMod.natCast_self]
private theorem zz28 (p : ℕ) (s t : ZMod (p^2)) :
    (1+(p:ZMod (p^2))*s)*(1+(p:ZMod (p^2))*t)=1+(p:ZMod (p^2))*(s+t) := by
  linear_combination (s*t)*p2_zero p
theorem zz32 {p k : ℕ} (hp : p.Prime) (d : ℕ) (hk : k<p) :
    (((d*p+1).ascFactorial k : ℕ):ZMod (p^2)) =
    (k.factorial : ZMod (p^2))*(1+(p:ZMod (p^2))*((d:ZMod (p^2))*harmonic (ZMod (p^2)) k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have unit : IsUnit ((k+1:ℕ):ZMod (p^2)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).2 <|
        Nat.not_dvd_of_pos_of_lt (by omega) hk
    have inv := ZMod.mul_inv_of_unit _ unit
    have factor : ((d*p+1+k:ℕ):ZMod (p^2)) =
        ((k+1:ℕ):ZMod (p^2)) * (1+(p:ZMod (p^2))*((d:ZMod (p^2))*((k+1:ℕ):ZMod (p^2))⁻¹)) := by
      calc
        _ = ((k+1:ℕ):ZMod (p^2)) + (p:ZMod (p^2))*d*(((k+1:ℕ):ZMod (p^2))*((k+1:ℕ):ZMod (p^2))⁻¹) := by
          rw [inv,mul_one]
          push_cast
          ring
        _ = _ := by ring
    rw [Nat.ascFactorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,
      factor,ih (by omega),zz90]
    rw [mul_mul_mul_comm,zz28]
    ring
private theorem zz74 {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    IsUnit (n.factorial : ZMod (p^2)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).2
    (fun d => (Nat.not_le.mpr hn) (hp.dvd_factorial.mp d))
theorem zz7k {p a b : ℕ} (hp : p.Prime) (hba : b ≤ a) (ha : a < p) :
    (((a*p+a).choose (b*p+b):ℕ):ZMod (p^2)) = (a.choose b:ZMod (p^2))^2 *
      (1+(p:ZMod (p^2))*((a:ZMod (p^2))*harmonic (ZMod (p^2)) a-
        (b:ZMod (p^2))*harmonic (ZMod (p^2)) b-
        ((a-b:ℕ):ZMod (p^2))*harmonic (ZMod (p^2)) (a-b))) := by
  let X : ZMod (p^2) := (a*p+a).choose (b*p+b)
  let B : ZMod (p^2) := a.choose b
  let u : ZMod (p^2) := (a:ZMod (p^2))*harmonic (ZMod (p^2)) a
  let v : ZMod (p^2) := (b:ZMod (p^2))*harmonic (ZMod (p^2)) b
  let w : ZMod (p^2) := ((a-b:ℕ):ZMod (p^2))*harmonic (ZMod (p^2)) (a-b)
  let P : ZMod (p^2) := p
  let f : ZMod (p^2) := b.factorial
  let g : ZMod (p^2) := (a-b).factorial
  have split := zz4d (Nat.mul_le_mul_right p hba) hba
  rw [←Nat.sub_mul] at split
  have strip := congrArg (fun n : ℕ => (n:ZMod (p^2))) split
  simp only [Nat.cast_mul] at strip
  rw [zz32 hp b (by omega),zz32 hp (a-b) (by omega),
    zz32 hp a ha] at strip
  have bb := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Babbage.choose_mul hp a b)
  change ((a*p).choose (b*p):ZMod (p^2)) = B at bb
  have af : (a.factorial:ZMod (p^2)) = B*f*g := by
    simpa only [Nat.cast_mul,B,f,g] using congrArg (fun n : ℕ => (n:ZMod (p^2)))
      (Nat.choose_mul_factorial_mul_factorial hba).symm
  rw [bb,af] at strip
  change X * (f*(1+P*v)) * (g*(1+P*w)) = B*((B*f*g)*(1+P*u)) at strip
  have reduced : X*(1+P*(v+w))=B^2*(1+P*u) := by
    apply ((zz74 hp (by omega : b<p)).mul (zz74 hp (by omega : a-b<p))).mul_right_cancel
    change X*(1+P*(v+w))*(f*g)=B^2*(1+P*u)*(f*g)
    rw [←zz28 p v w]
    linear_combination strip
  change X = B^2*(1+P*(u-v-w))
  calc
    _ = X*((1+P*(v+w))*(1+P*(-(v+w)))) := by rw [zz28]; ring
    _ = _ := by rw [←mul_assoc,reduced,mul_assoc,zz28]; ring
end A006077Canonical
end

section
namespace A006077Canonical
open Finset
private theorem paired {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    abel
variable {p l : ℕ} [Fact p.Prime]
private theorem two_nonzero (hp : 2 < p) : (2:(ZMod p)) ≠ 0 := by
  change ((2:ℕ):(ZMod p)) ≠ 0
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff _ _).1 h)
private theorem eq_sum (n k : ℕ) : harmonic (ZMod p) (n+k) = harmonic (ZMod p) n +
    ∑ i ∈ range k, ((n+i+1:ℕ):(ZMod p))⁻¹ := by
  simp only [harmonic,sum_range_add]
private theorem even_sum (hp : 2 < p) (r : ℕ) :
    2*(∑ i ∈ range r, ((2*i+2:ℕ):(ZMod p))⁻¹) = harmonic (ZMod p) r := by
  rw [mul_sum,harmonic]
  apply sum_congr rfl
  intro i _
  rw [show 2*i+2=2*(i+1) by omega, Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev]
  field_simp [two_nonzero hp]
private theorem odd_sum (sp : p=6*l+1) (r : ℕ) (hr : r ≤ 3*l) :
    2*(∑ i ∈ range r, ((2*i+1:ℕ):(ZMod p))⁻¹) = harmonic (ZMod p) (3*l-r) - harmonic (ZMod p) (3*l) := by
  have hp := (Fact.out : p.Prime).one_lt
  have H := eq_sum (p:=p) (3*l-r) r
  rw [Nat.sub_add_cancel hr] at H
  rw [H,show ∀ a b : (ZMod p), a - (a+b) = -b by intros; abel,←sum_neg_distrib,mul_sum]
  rw [←sum_range_reflect (fun i => -(((3*l-r+i+1:ℕ):(ZMod p))⁻¹)) r]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he : (2*i+1:ℕ)+ 2*(3*l-r+(r-1-i)+1)=p := by omega
  have c := congrArg (fun z : ℕ => (z:(ZMod p))) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] at c
  have inv : ((2*i+1:ℕ):(ZMod p)) = -((2:(ZMod p))*((3*l-r+(r-1-i)+1:ℕ):(ZMod p))) := by
    push_cast
    linear_combination c
  rw [inv,inv_neg,mul_inv_rev]
  field_simp [two_nonzero (by omega : 2 < p)]
theorem zz3n (sp : p=6*l+1) :
    harmonic (ZMod p) l - harmonic (ZMod p) (2*l) = harmonic (ZMod p) (3*l) := by
  have hp := (Fact.out : p.Prime).one_lt
  have o := odd_sum sp l (by omega)
  rw [show 3*l-l=2*l by omega] at o
  have e := even_sum (p:=p) (by omega) l
  have z : harmonic (ZMod p) (2*l) =
      (∑ i ∈ range l, ((2*i+1:ℕ):(ZMod p))⁻¹) + ∑ i ∈ range l, ((2*i+2:ℕ):(ZMod p))⁻¹ := by
    rw [harmonic,paired,sum_add_distrib]
  linear_combination -o - e - 2*z
private theorem pred_choose (j : ℕ) (hj : j < p) :
    ((p-1).choose j : (ZMod p)) = (-1:(ZMod p))^j := by
  have prime := (Fact.out : p.Prime)
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.choose_succ_succ' (p-1) j
    rw [Nat.sub_add_cancel prime.pos] at h
    have c := congrArg (fun z : ℕ => (z:(ZMod p))) h
    rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).2 (prime.dvd_choose_self (by omega) hj),
      ih (by omega)] at c
    rw [pow_succ]
    linear_combination -c
private theorem zzcf (i : ℕ) (hi : i < p-1) :
    ((p.choose (i+1)/p : ℕ):(ZMod p)) = (-1:(ZMod p))^i * ((i+1:ℕ):(ZMod p))⁻¹ := by
  have prime := (Fact.out : p.Prime)
  have div := Nat.div_mul_cancel (prime.dvd_choose_self (by omega) (by omega : i+1 < p))
  have e := Nat.add_one_mul_choose_eq (p-1) i
  rw [Nat.sub_add_cancel prime.pos] at e
  have h : (p.choose (i+1)/p)*(i+1) = (p-1).choose i := by
    apply Nat.eq_of_mul_eq_mul_left prime.pos
    calc
      _ = (p.choose (i+1)/p*p)*(i+1) := by ring
      _ = _ := by rw [div,←e]
  have nz : ((i+1:ℕ):(ZMod p)) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)
  apply (eq_mul_inv_iff_mul_eq₀ nz).2
  rw [←Nat.cast_mul,h,pred_choose i (by omega)]
private theorem zz7n (hp : 2 < p) :
    2*((2^(p-1)-1)/p) = ∑ i ∈ range (p-1), p.choose (i+1)/p := by
  have prime := (Fact.out : p.Prime)
  have pos : 1 ≤ (2:ℕ)^(p-1) := Nat.pow_pos (by decide : 0 < 2)
  have flt : p ∣ 2^(p-1)-1 := by
    have z := ZMod.pow_card_sub_one_eq_one (two_nonzero hp)
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,z,sub_self]
  have h := Nat.sum_range_choose p
  rw [sum_range_succ,Nat.choose_self,show p = (p-1)+1 by omega] at h
  rw [sum_range_succ',Nat.choose_zero_right,Nat.sub_add_cancel prime.pos] at h
  have poweq : (2:ℕ)^p = 2^(p-1)*2 := by conv_lhs => rw [show p = (p-1)+1 by omega,pow_succ]
  apply Nat.eq_of_mul_eq_mul_left prime.pos
  rw [Finset.mul_sum]
  calc
    p*(2*((2^(p-1)-1)/p)) = 2*((2^(p-1)-1)/p*p) := by ring
    _ = ∑ i ∈ range (p-1), p.choose (i+1) := by
      rw [Nat.div_mul_cancel flt]
      omega
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.mul_comm p,Nat.div_mul_cancel]
      exact prime.dvd_choose_self (by omega) (by have := mem_range.mp hi; omega)
private theorem zzb5 (sp : p=6*l+1) :
    ∑ i ∈ range (p-1), (-1:(ZMod p))^i*((i+1:ℕ):(ZMod p))⁻¹ = -harmonic (ZMod p) (3*l) := by
  have hp := (Fact.out : p.Prime).one_lt
  have e := even_sum (p:=p) (by omega) (3*l)
  have o := odd_sum sp (3*l) (by omega)
  rw [Nat.sub_self,harmonic_zero,zero_sub] at o
  rw [show p-1=2*(3*l) by omega,paired]
  have ev (i : ℕ) : (-1:(ZMod p))^(2*i) = 1 := Even.neg_one_pow ⟨i,by omega⟩
  simp only [pow_succ,ev,one_mul,neg_mul,←sub_eq_add_neg,sum_sub_distrib]
  apply mul_left_cancel₀ (two_nonzero (by omega : 2<p))
  linear_combination o - e
theorem zzbr (sp : p=6*l+1) :
    harmonic (ZMod p) (2*l) - harmonic (ZMod p) l = 2 * (((2^(p-1)-1)/p : ℕ):(ZMod p)) := by
  have prime := (Fact.out : p.Prime)
  have eqn := congrArg (fun z : ℕ => (z:(ZMod p))) (zz7n (by have := prime.one_lt; omega : 2 < p))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at eqn
  have cs : ∑ i ∈ range (p-1), ((p.choose (i+1)/p : ℕ):(ZMod p)) =
      ∑ i ∈ range (p-1), (-1:(ZMod p))^i*((i+1:ℕ):(ZMod p))⁻¹ :=
    sum_congr rfl fun i hi => zzcf i (mem_range.mp hi)
  rw [eqn,cs,zzb5 sp]
  linear_combination -zz3n sp
end A006077Canonical
end

section
namespace A006077Canonical
private theorem smallUnit {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0<n) (hlt : n<p) :
    IsUnit (n : ZMod (p^2)) := by
  apply SunTeich.zz0d
  rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn hlt
private theorem correct_step {R : Type*} [CommRing R] (P t ti w u : R)
    (nil : P^2=0) (inv : t*ti=1) (half : 2*w=1) :
    (2*P-4*t)*(1-P*w*u) = -4*t*(1-P*w*(u+ti)) := by
  linear_combination (-2*w*u)*nil + (-4*P*w)*inv + (-2*P)*half
theorem zz91 {p n : ℕ} [Fact p.Prime] (half : p=2*n+1) (hp : 3≤p)
    (k : ℕ) (hk : k ≤ n) :
    (k.centralBinom : ZMod (p^2)) = (-4:ZMod (p^2))^k * (n.choose k:ZMod (p^2)) *
      (1-(p:ZMod (p^2))*(2:ZMod (p^2))⁻¹*(harmonic (ZMod (p^2)) n-harmonic (ZMod (p^2)) (n-k))) := by
  have nil : (p:(ZMod (p^2)))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have two : IsUnit (2:(ZMod (p^2))) := smallUnit (n:=2) (by decide) (by omega)
  have inv₂ : (2:(ZMod (p^2)))*(2:(ZMod (p^2)))⁻¹=1 := ZMod.mul_inv_of_unit _ two
  induction k with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    have hkn : k≤n := by omega
    have kt : 0<n-k := by omega
    let t := n-k
    let u := harmonic (ZMod (p^2)) n-harmonic (ZMod (p^2)) t
    have tinv : (t:(ZMod (p^2)))*(t:(ZMod (p^2)))⁻¹=1 := ZMod.mul_inv_of_unit _
      (smallUnit (n:=t) kt (by dsimp [t]; omega))
    have kr : (2*(2*(k:(ZMod (p^2)))+1))=2*(p:(ZMod (p^2)))-4*(t:(ZMod (p^2))) := by
      dsimp [t]; rw [Nat.cast_sub hkn]
      have h : (p:(ZMod (p^2)))=2*(n:(ZMod (p^2)))+1 := by
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using congrArg (fun j : ℕ => (j:(ZMod (p^2)))) half
      rw [h]; ring
    have harm : harmonic (ZMod (p^2)) n-harmonic (ZMod (p^2)) (n-(k+1))=u+(t:(ZMod (p^2)))⁻¹ := by
      dsimp [u,t]
      have t' : n-k=n-(k+1)+1 := by omega
      rw [t',zz90]
      ring
    have left := congrArg (fun j : ℕ => (j:(ZMod (p^2)))) (Nat.succ_mul_centralBinom_succ k)
    have right := congrArg (fun j : ℕ => (j:(ZMod (p^2)))) (Nat.choose_succ_right_eq n k)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at left right
    have correction := correct_step (p:(ZMod (p^2))) (t:(ZMod (p^2))) (t:(ZMod (p^2)))⁻¹ (2:(ZMod (p^2)))⁻¹ u nil tinv inv₂
    have k_unit : IsUnit ((k+1:ℕ):(ZMod (p^2))) := smallUnit (by omega) (by omega)
    apply k_unit.mul_left_cancel
    rw [Nat.cast_add_one,left,ih hkn,harm,pow_succ (-4 : ZMod (p^2)) k]
    change (2*(2*(k:(ZMod (p^2)))+1)) * _ = _
    rw [kr]
    calc
      _ = (-4:(ZMod (p^2)))^k*(n.choose k:(ZMod (p^2)))*((2*(p:(ZMod (p^2)))-4*(t:(ZMod (p^2))))*(1-(p:(ZMod (p^2)))*(2:(ZMod (p^2)))⁻¹*u)) := by ring
      _ = _ := by
        rw [correction]
        dsimp only [t]
        linear_combination ((-4:(ZMod (p^2)))^k * 4 *(1-(p:(ZMod (p^2)))*(2:(ZMod (p^2)))⁻¹*(u+((n-k:ℕ):(ZMod (p^2)))⁻¹)))*right
theorem zz5p {p l : ℕ} [Fact p.Prime] (split : p=6*l+1) :
    (((4*l).choose (2*l) : ℕ) : ZMod (p^2)) =
      (4:ZMod (p^2))^(2*l)*((3*l).choose l:ZMod (p^2)) *
        (1-(p:ZMod (p^2))*(2:ZMod (p^2))⁻¹*
          (harmonic (ZMod (p^2)) (3*l)-harmonic (ZMod (p^2)) l)) := by
  have hp := (Fact.out : p.Prime).two_le
  have e := zz91 (p:=p) (n:=3*l) (by omega) (by omega) (2*l) (by omega)
  rw [Nat.centralBinom,show 2*(2*l)=4*l by omega,Nat.choose_symm_of_eq_add (show 3*l=2*l+l by omega),
    show 3*l-2*l=l by omega,show (-4:ZMod (p^2))^(2*l)=4^(2*l) by rw [pow_mul,pow_mul]; norm_num] at e
  exact e
theorem zz8m {p l : ℕ} [Fact p.Prime] (split : p=6*l+1) :
    (((4*l).choose (2*l) : ℕ) : ZMod (p^2)) =
      (-4:ZMod (p^2))^l*((2*l).choose l:ZMod (p^2)) *
        (1-(p:ZMod (p^2))*(2:ZMod (p^2))⁻¹*
          (harmonic (ZMod (p^2)) (2*l)-harmonic (ZMod (p^2)) l)) := by
  have hp := (Fact.out : p.Prime).two_le
  have low := zz91 (p:=p) (n:=3*l) (by omega) (by omega) l (by omega)
  rw [Nat.centralBinom,show 3*l-l=2*l by omega] at low
  rw [zz5p split,low]
  let W := (2:ZMod (p^2))⁻¹
  let H := harmonic (ZMod (p^2))
  have pairs : (1-(p:ZMod (p^2))*W*(H (3*l)-H (2*l)))*(1-(p:ZMod (p^2))*W*(H (2*l)-H l)) =
      1-(p:ZMod (p^2))*W*(H (3*l)-H l) := by
    have nil : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
    linear_combination W^2*(H (3*l)-H (2*l))*(H (2*l)-H l)*nil
  have power : (-4:ZMod (p^2))^l*(-4:ZMod (p^2))^l=4^(2*l) := by
    rw [←pow_add,←two_mul,pow_mul,pow_mul]
    norm_num
  change 4^(2*l)*_* (1-(p:ZMod (p^2))*W*(H (3*l)-H l))=_
  rw [←pairs,←power]
  dsimp only [H,W]
  ring
end A006077Canonical
end

section
namespace A006077Canonical
theorem zz45 {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) :
    (((l*(p+1)).centralBinom : ℕ):(ZMod (p^2))) * (((2*l).centralBinom : ℕ):(ZMod (p^2)))^(p-1) =
      (l.centralBinom : (ZMod (p^2)))^(p+1) := by
  have hp := (Fact.out : p.Prime).one_lt
  apply zz4l sp
  · change _ = _^2*(1+_*_)
    have g := zz7k (p:=p) (a:=2*l) (b:=l) Fact.out (by omega) (by omega)
    rw [Nat.centralBinom,Nat.centralBinom,show 2*(l*(p+1))=(2*l)*p+2*l by ring,
      show l*(p+1)=l*p+l by ring]
    rw [show 2*l-l=l by omega] at g
    rw [g]
    push_cast
    ring
  · change _ = _*_* (1+_*_)
    rw [Nat.centralBinom,Nat.centralBinom,show 2*(2*l)=4*l by omega,zz8m sp]
    ring
  · exact zzbr sp
end A006077Canonical
end

section
namespace A006077Canonical
private def differentialCoeff {p : ℕ} (c : (ZMod (p^2))) (j : ℕ) : (ZMod (p^2)) :=
  (-c * (4:(ZMod (p^2)))⁻¹)^j * (j.centralBinom : (ZMod (p^2)))
theorem zz3i {p l : ℕ} (c : (ZMod (p^2)))
    (central : (((l*(p+1)).centralBinom : ℕ):(ZMod (p^2))) * ((2*l).centralBinom : (ZMod (p^2)))^(p-1) =
       (l.centralBinom : (ZMod (p^2)))^(p+1)) :
    differentialCoeff c (l*(p+1)) * ((2*l).centralBinom : (ZMod (p^2)))^(p-1) =
      (differentialCoeff c l)^(p+1) := by
  unfold differentialCoeff
  rw [mul_assoc,central,pow_mul,←mul_pow]
theorem zz3x {p b : ℕ} (hp : p.Prime) (hb : ¬p∣b) :
    (b : (ZMod (p^2)))^(p-1) *
        (1-(p:(ZMod (p^2)))*(((((b:ℤ)^(p-1)-1)/(p:ℤ)):ℤ):(ZMod (p^2)))) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let q : ℤ := ((b:ℤ)^(p-1)-1)/(p:ℤ)
  have hq : (b:ℤ)^(p-1)-1 = (p:ℤ)*q := by
    apply (Int.mul_ediv_cancel' _).symm
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    have nz : (b:ZMod p) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff b p).1 h)
    simpa using sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one nz)
  have lift : (b:(ZMod (p^2)))^(p-1) = 1+(p:(ZMod (p^2)))*(q:(ZMod (p^2))) := by
    have eq := congrArg (Int.castRingHom ((ZMod (p^2)))) (show (b:ℤ)^(p-1)=1+(p:ℤ)*q by linarith)
    simpa using eq
  have nil : (p:(ZMod (p^2)))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  change (b:(ZMod (p^2)))^(p-1)*(1-(p:(ZMod (p^2)))*(q:(ZMod (p^2))))=1
  rw [lift]
  linear_combination -((q:(ZMod (p^2)))^2)*nil
private def binomialFermatQuotient (p l : ℕ) : ℤ :=
  (((2*l).centralBinom:ℤ)^(p-1)-1)/(p:ℤ)
theorem zz2e {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) (c : (ZMod (p^2)))
    (central : (((l*(p+1)).centralBinom : ℕ):(ZMod (p^2))) * ((2*l).centralBinom : (ZMod (p^2)))^(p-1) =
       (l.centralBinom : (ZMod (p^2)))^(p+1)) :
    differentialCoeff c (l*(p+1)) = (differentialCoeff c l)^(p+1) *
        (1-(p:(ZMod (p^2)))*(binomialFermatQuotient p l : (ZMod (p^2)))) := by
  have hp : p.Prime := Fact.out
  have bz : ¬p∣(2*l).centralBinom := by
    unfold Nat.centralBinom
    exact hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt (by omega) (by omega))
  have recip := zz3x hp bz
  calc
    _ = differentialCoeff c (l*(p+1))*(_ * _) := by rw [recip,mul_one]
    _ = _ := by rw [←mul_assoc,zz3i c central,binomialFermatQuotient]
theorem zz3o {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) (c : (ZMod (p^2))) :
    differentialCoeff c (l*(p+1)) = (differentialCoeff c l)^(p+1) *
        (1-(p:(ZMod (p^2)))*(binomialFermatQuotient p l : (ZMod (p^2)))) :=
  zz2e sp c (zz45 sp)
end A006077Canonical
end

section
noncomputable section
namespace A006077Canonical
open A006077Tate
private theorem split_power {p l : ℕ} (sp : p=6*l+1) (s : ℕ) :
    p^s-1=6*((p^s-1)/6) := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, p^s=6*k+1 := by
    induction s with
    | zero => exact ⟨0,by simp⟩
    | succ s ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t*p+l,?_⟩
      rw [pow_succ,ht]
      linear_combination sp
  omega
private theorem zz9k {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (864:(ZMod (p^2)))⁻¹*(8:(ZMod (p^2)))⁻¹ = (6912:(ZMod (p^2)))⁻¹ := by
  have prime : p.Prime := Fact.out
  have u2 : IsUnit (2:(ZMod (p^2))) := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) prime (by decide : 0<2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have u3 : IsUnit (3:(ZMod (p^2))) := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=3) prime (by decide : 0<2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have u8 : IsUnit (8:(ZMod (p^2))) := by simpa only [show (2:(ZMod (p^2)))^3=8 by norm_num] using u2.pow 3
  have u864 : IsUnit (864:(ZMod (p^2))) := by
    simpa only [show (2:(ZMod (p^2)))^5*3^3=864 by norm_num] using (u2.pow 5).mul (u3.pow 3)
  have prod : (864:(ZMod (p^2)))*8=6912 := by norm_num
  apply (u864.mul u8).mul_left_cancel
  calc
    _ = ((864:(ZMod (p^2)))*864⁻¹)*(8*8⁻¹) := by ring
    _ = 1 := by rw [ZMod.mul_inv_of_unit _ u864,ZMod.mul_inv_of_unit _ u8,one_mul]
    _ = _ := by rw [prod,ZMod.mul_inv_of_unit _ (prod ▸ u864.mul u8)]
theorem zz8p {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) (h2 : IsUnit (2:(ZMod (p^2)))) (s : ℕ) :
    MvPolynomial.eval ![(0:(ZMod (p^2))),(8:(ZMod (p^2)))⁻¹] (universalL h2 p s) =
      differentialCoeff ((6912:(ZMod (p^2)))⁻¹) ((p^s-1)/6) := by
  have one := (Fact.out : p.Prime).one_lt
  have hp : 7 ≤ p := by omega
  change MvPolynomial.eval₂ (RingHom.id _) _ (shortPoly _ _ _ _) = _
  rw [zz6y]
  simp only [RingHom.id_apply,mul_zero,zz9k hp]
  conv_lhs => arg 1; rw [split_power sp s]
  exact zz1p hp h2 _ _
end A006077Canonical
end
end

section
namespace A006077Canonical
open SunTeich
private theorem zz80 {p : ℕ} [Fact p.Prime] {x y : (ZMod (p^2))}
    (e : (p:(ZMod (p^2)))*x=(p:(ZMod (p^2)))*y) : red p x=red p y := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast,map_natCast]
  have d : (p:ℤ)^2 ∣ (p:ℤ)*((a:ℤ)-b) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mp
    simp [Int.cast_mul,Int.cast_sub,mul_sub,e]
  rw [sq,mul_dvd_mul_iff_left (show (p:ℤ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)] at d
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
  simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero] using eq
theorem zz50 {p : ℕ} [Fact p.Prime] (A C G L L₂ q : (ZMod (p^2)))
    (Lunit : red p L ≠ 0) (lift : A=L+(p:(ZMod (p^2)))*C)
    (scalar : L₂=L^(p+1)*(1-(p:(ZMod (p^2)))*q))
    (raw : (p:(ZMod (p^2)))*G*A^(p-1)=A^(p+1)-L₂-(p:(ZMod (p^2)))*L*C^p) :
    red p G=(red p L)^2*red p q := by
  have hrA : red p A=red p L := by rw [lift,map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,add_zero]
  have frob : A^p=L^p := by rw [zz2f,zz2f,hrA]
  have eq : (p:(ZMod (p^2)))*(G*A^(p-1))=(p:(ZMod (p^2)))*(L^p*C+L^(p+1)*q-L*C^p) := by
    rw [←mul_assoc,raw,scalar,pow_succ A p,frob,lift,pow_succ L p]
    ring
  have redEq := zz80 eq
  simp only [map_mul,map_pow,map_sub,map_add,hrA,ZMod.pow_card_sub_one_eq_one Lunit,
    mul_one,pow_succ (red p L) p,ZMod.pow_card] at redEq
  linear_combination redEq
end A006077Canonical
end

section
namespace A006077Split
theorem zz4z {p n : ℕ} [Fact p.Prime] (half : p=2*n+1)
    (k : ℕ) (hk : k≤n) :
    (k.centralBinom : ZMod p) = (-4:ZMod p)^k * (n.choose k : ZMod p) := by
  induction k with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    have hp := (Fact.out : p.Prime).two_le
    have hkn : k≤n := by omega
    have kz : ((k+1:ℕ):ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have nrel : (2:ZMod p)*(n:ZMod p)+1=0 := by
      rw [← Nat.cast_one (R:=ZMod p), ←Nat.cast_ofNat (R:=ZMod p) (n:=2),←Nat.cast_mul,
        ←Nat.cast_add, ←half, ZMod.natCast_self]
    have left := congrArg (fun t : ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have right := congrArg (fun t : ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq n k)
    push_cast [hkn] at left right
    apply mul_left_cancel₀ kz
    rw [Nat.cast_add_one,left,ih hkn,pow_succ]
    calc
      _ = (-4:ZMod p)^k*((-4)*((n.choose k:ZMod p)*((n:ZMod p)-k))) := by
        linear_combination 2*((-4:ZMod p)^k)*(n.choose k:ZMod p)*nrel
      _ = _ := by rw [←right]; ring
theorem zz69 {p l : ℕ} [Fact p.Prime] (split : p=6*l+1) :
    (((3*l).choose l : ZMod p) * ((6912:ZMod p)⁻¹)^l)^2 =
      (((4*l).choose (2*l) : ℕ) : ZMod p)^2 := by
  have hp := (Fact.out : p.Prime).two_le
  have big : 6<p := by omega
  have z2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    exact fun he => Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p) ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have z3 : (3:ZMod p)≠0 := by
    change ((3:ℕ):ZMod p)≠0
    exact fun he => Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p) ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have z48 : (48:ZMod p)≠0 := by
    rw [show (48:ZMod p)=2^4*3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ z2) z3
  have zc : (6912:ZMod p)≠0 := by
    rw [show (6912:ZMod p)=2^8*3^3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ z2) (pow_ne_zero _ z3)
  have hh := zz4z (p:=p) (n:=3*l) (by omega) (2*l) (by omega)
  rw [Nat.centralBinom, show 2*(2*l)=4*l by omega, pow_mul,
    show (-4:ZMod p)^2=16 by norm_num,
    Nat.choose_symm_of_eq_add (show 3*l=2*l+l by omega)] at hh
  rw [hh]
  have scale : ((6912:ZMod p)^l*16^l)^2=1 := by
    rw [←mul_pow, show (6912:ZMod p)*16=48^3 by norm_num,←pow_mul,←pow_mul,
      show 3*(l*2)=p-1 by omega, ZMod.pow_card_sub_one_eq_one z48]
  apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero l zc))
  calc
    _ = ((3*l).choose l:ZMod p)^2 * ((6912:ZMod p)^l*((6912:ZMod p)⁻¹)^l)^2 := by ring
    _ = ((3*l).choose l:ZMod p)^2 := by rw [←mul_pow (6912:ZMod p) 6912⁻¹ l,mul_inv_cancel₀ zc]; simp
    _ = _ := by
      calc
        _ = ((3*l).choose l:ZMod p)^2 * ((6912:ZMod p)^l*16^l)^2 := by rw [scale,mul_one]
        _ = _ := by ring
end A006077Split
end

section
namespace A006077Canonical
open SunTeich A006077Split
private theorem zz5u {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : (n:ZMod p) ≠ 0) :
    red p ((n:(ZMod (p^2)))⁻¹) = (n:ZMod p)⁻¹ := by
  have hu : IsUnit (n:(ZMod (p^2))) := SunTeich.zz0d (by simpa using hn)
  have he := congrArg (red p) (ZMod.mul_inv_of_unit (n:(ZMod (p^2))) hu)
  rw [map_mul,map_natCast,map_one] at he
  apply eq_inv_of_mul_eq_one_left
  rwa [mul_comm]
theorem zz9l {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) :
    red p (differentialCoeff ((6912:(ZMod (p^2)))⁻¹) l) =
      ((3*l).choose l : ZMod p) * ((6912:ZMod p)⁻¹)^l := by
  have hp := (Fact.out : p.Prime).one_lt
  have nz (n : ℕ) (hn : 0<n) (h : n<p) : (n:ZMod p) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt hn h ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have n4 : (4:ZMod p) ≠ 0 := nz 4 (by decide) (by omega)
  have nc : (6912:ZMod p) ≠ 0 := by
    rw [show (6912:ZMod p)=2^8*3^3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 8 (nz 2 (by decide) (by omega)))
      (pow_ne_zero 3 (nz 3 (by decide) (by omega)))
  have r4 : red p ((4:(ZMod (p^2)))⁻¹) = (4:ZMod p)⁻¹ := zz5u 4 n4
  have rc : red p ((6912:(ZMod (p^2)))⁻¹) = (6912:ZMod p)⁻¹ := zz5u 6912 nc
  rw [differentialCoeff,map_mul,map_pow,map_mul,map_neg,r4,rc,map_natCast,
    zz4z (p:=p) (n:=3*l) (by omega) l (by omega),←mul_assoc,←mul_pow]
  have weight : -(6912:ZMod p)⁻¹*4⁻¹*(-4) = (6912:ZMod p)⁻¹ := by field_simp
  rw [weight,mul_comm]
theorem zz3d {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) :
    (red p (differentialCoeff ((6912:(ZMod (p^2)))⁻¹) l))^2 = ((2*l).centralBinom : ZMod p)^2 := by
  rw [zz9l sp,Nat.centralBinom,show 2*(2*l)=4*l by omega]
  exact zz69 sp
theorem zz7l {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) :
    red p (differentialCoeff ((6912:(ZMod (p^2)))⁻¹) l) ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  have h : ¬p∣(2*l).centralBinom :=
    hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt (by omega) (by omega))
  have b : ((2*l).centralBinom:ZMod p) ≠ 0 := fun e => h ((ZMod.natCast_eq_zero_iff _ _).mp e)
  intro z
  have g := zz3d sp
  rw [z,zero_pow (by decide : 2≠0)] at g
  exact pow_ne_zero 2 b g.symm
end A006077Canonical
end

section
noncomputable section
namespace A006077Hyper
open PowerSeries A006077Gauss A006077Cartier
variable {p m : ℕ} [Fact p.Prime]
private def fieldA (p : ℕ) : PowerSeries (ZMod p) := expand 3 (by decide) (Aseries p)
private def fieldY (p : ℕ) : PowerSeries (ZMod p) := X * expand 3 (by decide) (Fseries p)
private theorem a_matches (split : p=3*m+1) (k : ℕ) (hk : k ≤ p-1) :
    Matches p (coeff k a) (coeff k (fieldA p)) := by
  by_cases hk3 : 3 ∣ k
  · obtain ⟨j,rfl⟩ := hk3
    rw [a,fieldA,coeff_expand_mul,coeff_expand_mul,A,coeff_mk,zz4p]
    apply zz8x split (gaussCoeff 0) rfl _ j (by omega)
    intro k
    simp [gaussCoeff]
  · rw [a,fieldA,coeff_expand_of_not_dvd _ _ _ hk3,coeff_expand_of_not_dvd _ _ _ hk3]
    exact Matches.zero p
private theorem y_matches (split : p=3*m+1) (k : ℕ) (hk : k ≤ p-1) :
    Matches p (coeff k y) (coeff k (fieldY p)) := by
  cases k with
  | zero => simpa [y,fieldY] using Matches.zero p
  | succ k =>
    rw [y,fieldY,coeff_succ_X_mul,coeff_succ_X_mul]
    by_cases hk3 : 3 ∣ k
    · obtain ⟨j,rfl⟩ := hk3
      rw [coeff_expand_mul,coeff_expand_mul,F,coeff_mk,zz97]
      apply zz8w split (gaussCoeff 1) rfl _ j (by omega)
      intro k
      simp only [gaussCoeff,Nat.cast_one]
      ring_nf
    · rw [coeff_expand_of_not_dvd _ _ _ hk3,coeff_expand_of_not_dvd _ _ _ hk3]
      exact Matches.zero p
private theorem zz7t (p k : ℕ) [Fact p.Prime] :
    Matches p (coeff k (1 - X^3 : PowerSeries ℚ)) (coeff k (1 - X^3 : PowerSeries (ZMod p))) := by
  simp only [map_sub,coeff_one,coeff_X_pow]
  split_ifs <;> norm_num [Matches]
theorem zz43 (split : p=3*m+1) (k : ℕ) (hk : k ≤ p-1) :
    ((coeff k s).den : ZMod p) ≠ 0 := by
  have am := a_matches split
  have ia (i : ℕ) (hi : i ≤ k) : Matches p (coeff i a⁻¹) (coeff i (fieldA p)⁻¹) := by
    apply zz0v (m:=p-1) _ _ _ _ am i (hi.trans hk)
    · simp [a,A,gaussCoeff]
    · simp [fieldA, Aseries, hyperA]
  exact (jet_mul (n:=k) (fun i hi => y_matches split i (hi.trans hk)) ia).1
theorem zz2d (split : p=3*m+1) (k : ℕ) (hk : k ≤ p-2) :
    ((coeff k h).den : ZMod p) ≠ 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have da (j : ℕ) (hj : j ≤ k) :
      Matches p (coeff j (derivative ℚ a)) (coeff j (derivative (ZMod p) (fieldA p))) := by
    rw [coeff_derivative,coeff_derivative]
    have hm := (a_matches split (j+1) (by omega)).mul (Matches.natCast p (j+1))
    simpa using hm
  have fac (i : ℕ) (hi : i ≤ k) := jet_mul (n:=i) (fun j _ => zz7t p j)
    (fun j hj => da j (hj.trans hi))
  exact (jet_mul (fun i hi => a_matches split i (by omega)) fac).1
end A006077Hyper
end
end

section
namespace A006077Gauss
open PowerSeries A006077Hyper
theorem zz6i : A006077Reduction.H3 ↔
    ∀ (p m : ℕ) [Fact p.Prime], p = 3*m+1 →
      (((2*m).choose m : ZMod p)^2) *
        (((((2*m).choose m : ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p) =
        (cmDerivative (p-2) : ZMod p) := by
  rw [zz1c]
  have evaluate {p m : ℕ} [Fact p.Prime] (split : p=3*m+1) :
      ((coeff (p-1) (s*h*derivative ℚ s):ℚ):ZMod p) = (cmDerivative (p-2):ZMod p) :=
    zz7s split (zz43 split) (zz2d split)
  constructor
  · intro g p m hp split
    exact (g p m split).trans (evaluate split)
  · intro g p m hp split
    exact (g p m split).trans (evaluate split).symm
end A006077Gauss
end

section
namespace A006077Gauss
theorem zz2w {p : ℕ} [Fact p.Prime] (A B G : ℤ)
    (unit : (B : ZMod p) ≠ 0) (hasse : (A:ZMod p)^2=(B:ZMod p)^2) :
    ((p:ℤ)*G*B^(p-1) ≡ A^2*(B^(p-1)-1) [ZMOD (p:ℤ)^2]) ↔
      (G:ZMod p) = (B:ZMod p)^2 * (((B^(p-1)-1)/(p:ℤ):ℤ):ZMod p) := by
  let q : ℤ := (B^(p-1)-1)/(p:ℤ)
  have flt := ZMod.pow_card_sub_one_eq_one unit
  have hd : (p:ℤ) ∣ B^(p-1)-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [flt])
  have hq : (p:ℤ)*q=B^(p-1)-1 := Int.mul_ediv_cancel' hd
  have factor : A^2*(B^(p-1)-1)-(p:ℤ)*G*B^(p-1) =
      (p:ℤ)*(A^2*q-G*B^(p-1)) := by rw [←hq]; ring
  rw [Int.modEq_iff_dvd,factor,sq,mul_dvd_mul_iff_left (show (p:ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero),
    ←ZMod.intCast_zmod_eq_zero_iff_dvd]
  change _ ↔ _ = _ * (q : ZMod p)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,hasse,flt,mul_one,sub_eq_zero,eq_comm]
private def OrdinaryCMCondition : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], p=6*l+1 → ∀ A G : ℤ,
    (A:ZMod p) = ((3*l).choose l:ZMod p)*((6912:ZMod p)⁻¹)^l →
    (G:ZMod p) = (cmDerivative (p-2):ZMod p) →
    let B : ℤ := (4*l).choose (2*l)
    (p:ℤ)*G*B^(p-1) ≡ A^2*(B^(p-1)-1) [ZMOD (p:ℤ)^2]
theorem registered_H3_iff_ordinary_cm : A006077Reduction.H3 ↔ OrdinaryCMCondition := by
  rw [zz6i]
  have e {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) (A G : ℤ)
      (ha : (A:ZMod p) = ((3*l).choose l:ZMod p)*((6912:ZMod p)⁻¹)^l) :
      let B : ℤ := (4*l).choose (2*l)
      ((p:ℤ)*G*B^(p-1) ≡ A^2*(B^(p-1)-1) [ZMOD (p:ℤ)^2]) ↔
        (G:ZMod p) = ((4*l).choose (2*l):ZMod p)^2 * (((B^(p-1)-1)/(p:ℤ):ℤ):ZMod p) := by
    have hs := A006077Split.zz69 sp
    have nz := A006077Hyper.zz1i (Fact.out : p.Prime) (m:=2*l) (by omega)
    have bits : 2*(2*l)=4*l := by omega
    rw [bits] at nz
    simpa using zz2w (p:=p) A ((4*l).choose (2*l)) G (by simpa using nz) (by simpa [ha] using hs)
  constructor
  · intro target p l inst hp A G hA hG
    apply (e hp A G hA).mpr
    rw [hG]
    have v := target p (2*l) (by omega)
    rw [show 2*(2*l)=4*l by omega] at v
    exact v.symm
  · intro condition p m inst split
    obtain ⟨r,hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨l,rfl⟩ : ∃ l, m=2*l := ⟨m/2,by omega⟩
    have sp : p=6*l+1 := by omega
    let a : ZMod p := ((3*l).choose l:ZMod p)*((6912:ZMod p)⁻¹)^l
    let g : ZMod p := cmDerivative (p-2)
    have ha : ((a.val:ℤ):ZMod p)=a := by simp
    have hg : ((g.val:ℤ):ZMod p)=g := by simp
    have out := (e sp a.val g.val ha).mp (condition p l sp a.val g.val ha hg)
    rw [hg] at out
    rw [show 2*(2*l)=4*l by omega]
    exact out.symm
end A006077Gauss
end

section
namespace A006077Canonical
open SunTeich A006077Gauss
private def WeightedGhostCondition : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], p=6*l+1 →
    let L := differentialCoeff ((6912:(ZMod (p^2)))⁻¹) l
    let L₂ := differentialCoeff ((6912:(ZMod (p^2)))⁻¹) (l*(p+1))
    ∃ A C G : (ZMod (p^2)), red p G=(cmDerivative (p-2):ZMod p) ∧ A=L+(p:(ZMod (p^2)))*C ∧
      (p:(ZMod (p^2)))*G*A^(p-1)=A^(p+1)-L₂-(p:(ZMod (p^2)))*L*C^p
theorem zzb1 {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1)
    (A C G : (ZMod (p^2))) (lift : A=differentialCoeff ((6912:(ZMod (p^2)))⁻¹) l+(p:(ZMod (p^2)))*C)
    (raw : (p:(ZMod (p^2)))*G*A^(p-1)=A^(p+1)-differentialCoeff ((6912:(ZMod (p^2)))⁻¹) (l*(p+1))-
      (p:(ZMod (p^2)))*differentialCoeff ((6912:(ZMod (p^2)))⁻¹) l*C^p) :
    red p G = ((2*l).centralBinom : ZMod p)^2*(binomialFermatQuotient p l : ZMod p) := by
  have e := zz50 A C G _ _ _ (zz7l sp) lift
    (zz3o sp _) raw
  rwa [zz3d sp,map_intCast] at e
theorem zz37 (input : WeightedGhostCondition) : OrdinaryCMCondition := by
  intro p l inst sp A G ha hg
  obtain ⟨a,c,g,gr,lift,raw⟩ := input p l sp
  have out := zzb1 sp a c g lift raw
  have hp := (Fact.out : p.Prime)
  let B : ℤ := (4*l).choose (2*l)
  have same : (2*l).centralBinom=(4*l).choose (2*l) := by
    rw [Nat.centralBinom,show 2*(2*l)=4*l by omega]
  have hA : (A:ZMod p)^2=(B:ZMod p)^2 := by simpa [B,ha] using A006077Split.zz69 sp
  have hB : (B:ZMod p) ≠ 0 := by
    have n := A006077Hyper.zz1i hp (m:=2*l) (by omega)
    simpa [B,show 2*(2*l)=4*l by omega] using n
  apply (zz2w (p:=p) A B G hB hA).mpr
  rw [hg,←gr]
  simpa only [binomialFermatQuotient,same,Int.cast_natCast,B] using out
end A006077Canonical
end

section
noncomputable section
namespace A006077Canonical
open A006077Tate A006077Level A006077Ordinary A006077Fourier
private theorem zz4g {p l : ℕ} [Fact p.Prime] (sp : p=6*l+1) :
    let L := differentialCoeff ((6912:(ZMod (p^2)))⁻¹) l
    let M := differentialCoeff ((6912:(ZMod (p^2)))⁻¹) (l*(p+1))
    ∃ A C G : (ZMod (p^2)), SunTeich.red p G=(A006077Gauss.cmDerivative (p-2):ZMod p) ∧
      A=L+(p:(ZMod (p^2)))*C ∧ (p:(ZMod (p^2)))*G*A^(p-1)=A^(p+1)-M-(p:(ZMod (p^2)))*L*C^p := by
  have prime : p.Prime := Fact.out
  have one := prime.one_lt
  have hp : 7 ≤ p := by omega
  have good : 5 ≤ p := by omega
  let htwo := zz1s (p:=p) good
  let L := universalL htwo p 1
  let M := universalL htwo p 2
  obtain ⟨A,D,z,hA,hD,redA,_,qD,fourier⟩ := zz0z hp
  obtain ⟨J,h1,h2⟩ := zz5q (p:=p) good
  change qeval L = 1 + (p:PowerSeries ((ZMod (p^2))))*J at h1
  change qeval M = PowerSeries.expand p prime.ne_zero (qeval L) at h2
  have hL : ∀ d ∈ L.support, 4*d 0+6*d 1=p-1 := by
    simpa only [L,pow_one] using zz39 htwo p 1
  have hM : ∀ d ∈ M.support, 4*d 0+6*d 1=p^2-1 := zz39 htwo p 2
  have redL : PowerSeries.map (squareReduction p) (qeval L) = 1 := by
    rw [h1,map_add,map_one,map_mul,map_natCast]
    rw [←map_natCast (PowerSeries.C (R:=ZMod p)) p,ZMod.natCast_self,map_zero,zero_mul,add_zero]
  obtain ⟨B,hB,rep⟩ := zz5c sp A L hA hL redA redL
  have f : (p:PowerSeries ((ZMod (p^2))))*MvPolynomial.eval₂ (Int.castRingHom _) ![z,E4,E6]
      (A006077Integral.R^[p-2] A006077Integral.a) =
        qeval A * (qeval A - PowerSeries.expand p prime.ne_zero (qeval A)) := by
    rw [map_natCast] at fourier
    change (p:PowerSeries ((ZMod (p^2))))*MvPolynomial.eval₂ (algebraMap ℤ (PowerSeries ((ZMod (p^2))))) ![z,E4,E6] _ = _ at fourier
    rw [Subsingleton.elim (algebraMap ℤ (PowerSeries ((ZMod (p^2))))) (Int.castRingHom _)] at fourier
    exact fourier
  let e := MvPolynomial.eval₂Hom (RingHom.id ((ZMod (p^2)))) ![0,(8:(ZMod (p^2)))⁻¹]
  let g := MvPolynomial.eval₂ (Int.castRingHom ((ZMod (p^2)))) ![0,0,(8:(ZMod (p^2)))⁻¹]
    (A006077Integral.R^[p-2] A006077Integral.a)
  have raw := zz5d sp A D L M B hA hD hL hM hB rep z J qD.symm h1 h2 f ((8:(ZMod (p^2)))⁻¹)
  change (p:(ZMod (p^2)))*g*(e A)^(p-1)=(e A)^(p+1)-e M-(p:(ZMod (p^2)))*e L*(e B)^p at raw
  have ev1 : e L = differentialCoeff ((6912:(ZMod (p^2)))⁻¹) l := by
    have j : (p^1-1)/6=l := by rw [pow_one,sp]; omega
    exact j ▸ zz8p sp htwo 1
  have ev2 : e M = differentialCoeff ((6912:(ZMod (p^2)))⁻¹) (l*(p+1)) := by
    have sq : p^2 = 6*(l*(p+1))+1 := by rw [sp]; ring
    have j : (p^2-1)/6=l*(p+1) := by rw [sq]; omega
    exact j ▸ zz8p sp htwo 2
  have ea := congrArg e rep
  rw [map_add,map_mul,map_natCast,ev1] at ea
  rw [ev1,ev2] at raw
  exact ⟨e A,e B,g,zz5b (by omega) _,ea,raw⟩
theorem zz3j : WeightedGhostCondition := by
  intro p l inst sp
  exact zz4g sp
theorem zz87 : A006077Reduction.H3 :=
  A006077Gauss.registered_H3_iff_ordinary_cm.mpr (zz37 zz3j)
end A006077Canonical
end
end

section
namespace SunTeich
variable {p : ℕ} [Fact p.Prime]
theorem zz6k {r : ZMod p} (hr : r^3=1) (hne : r≠1) :
    teich r^3=1 ∧ teich r^2+teich r+1=0 := by
  have cube : teich r^3=1 := by rw [← teich_pow, hr, teich_one]
  have unit : IsUnit (teich r-1) := zz0d (by simpa [sub_ne_zero] using hne)
  have eq : (teich r-1)*(teich r^2+teich r+1)=(teich r-1)*0 := by
    linear_combination cube
  exact ⟨cube, unit.mul_left_cancel eq⟩
end SunTeich
end

section
open Finset
namespace A006077CM
private theorem convolution {p : ℕ} [Fact p.Prime] (e : ℕ) :
    (∑ x : ZMod p, x^e*(1-x)^e) =
    ∑ j ∈ range (e+1), ((-1:ZMod p)^j * e.choose j) * ∑ x : ZMod p, x^(e+j) := by
  have point (x : ZMod p) : x^e*(1-x)^e = ∑ j ∈ range (e+1),
      ((-1:ZMod p)^j * e.choose j) * x^(e+j) := by
    rw [show 1-x=(-x)+1 by ring, add_pow, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show -x=(-1:ZMod p)*x by ring, mul_pow, pow_add]
    simp only [one_pow, mul_one]
    ring
  simp_rw [point]
  rw [sum_comm]
  simp only [mul_sum]
theorem primary_sum {p u : ℕ} [Fact p.Prime] (hp : p.Prime) (hs : p=3*u+1) :
    (∑ x : ZMod p, x^u*(1-x)^u) = 0 := by
  have pos := hp.two_le
  rw [convolution]
  apply sum_eq_zero
  intro j hj
  have le := mem_range.mp hj
  have h : u+j < Fintype.card (ZMod p)-1 := by rw [ZMod.card]; omega
  rw [FiniteField.sum_pow_lt_card_sub_one _ _ h, mul_zero]
end A006077CM
end

section
open Finset
namespace A006077CM
variable {p : ℕ} [Fact p.Prime]
private def weight (u : ℕ) (x : ZMod p) : ZMod p := (x*(1-x))^u
private def count (p u : ℕ) [Fact p.Prime] (a : ZMod p) : ℕ :=
  (univ.filter (fun x : ZMod p => weight u x=a)).card
theorem weight_cube (u : ℕ) (hs : p=3*u+1) (x : ZMod p) :
    weight u x = 0 ∨ (weight u x)^3 = 1 := by
  have hp : p.Prime := Fact.out
  by_cases hz : x*(1-x)=0
  · left; simp [weight,hz,show u≠0 by have := hp.two_le; omega]
  · right
    rw [weight, ← pow_mul, show u*3=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hz
theorem exists_root (u : ℕ) (hs : p=3*u+1) : ∃ r : ZMod p, r^3=1 ∧ r≠1 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_units,ZMod.card]
    exact ⟨u,by omega⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨r,hr⟩ := exists_prime_orderOf_dvd_card 3 h3
  refine ⟨r, ?_, ?_⟩
  · simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) (hr ▸ pow_orderOf_eq_one r : r^3=1)
  · intro he
    have hu : r=1 := Units.ext (by simpa using he)
    simp [hu] at hr
theorem zz70 {r : ZMod p} (hc : r^3=1) (hne : r≠1) : r^2+r+1 = 0 := by
  have h : (r-1)*(r^2+r+1)=0 := by linear_combination hc
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
theorem zz9z (u : ℕ) (hs : p=3*u+1) (x r : ZMod p) (hc : r^3=1) (hne : r≠1) :
    weight u x=0 ∨ weight u x=1 ∨ weight u x=r ∨ weight u x=r^2 := by
  obtain hz | hz := weight_cube u hs x
  · exact Or.inl hz
  right
  by_cases h : weight u x=1
  · exact Or.inl h
  right
  have hr := zz70 hc hne
  have hx := zz70 hz h
  have prod : (weight u x-r)*(weight u x-r^2)=0 := by
    linear_combination hx - weight u x * hr + hc
  simpa only [mul_eq_zero,sub_eq_zero] using prod
theorem zz2t {r : ZMod p} (hc : r^3=1) (hne : r≠1) :
    r≠0 ∧ r^2≠0 ∧ r^2≠1 ∧ r≠r^2 := by
  have z : r≠0 := by intro h; simp [h] at hc
  have h2 : r^2≠1 := by intro h; rw [pow_succ, h, one_mul] at hc; exact hne hc
  have h3 : r≠r^2 := by
    intro h
    have eq : r*1 = r*r := by simpa [pow_two] using h
    exact hne (mul_left_cancel₀ z eq).symm
  exact ⟨z, pow_ne_zero _ z,h2,h3⟩
theorem zzb7 (u : ℕ) (hs : p=3*u+1) (x : ZMod p) :
    weight u x=0 ↔ x=0 ∨ x=1 := by
  have hu : u≠0 := by have := (Fact.out : p.Prime).two_le; omega
  simp [weight, hu,sub_eq_zero,eq_comm (a:=(1 : ZMod p))]
theorem zzcx (u : ℕ) (hs : p=3*u+1) :
    (univ.filter fun x : ZMod p => weight u x≠0).card=p-2 := by
  have he : (univ.filter fun x : ZMod p => weight u x≠0) = (univ.erase (0 : ZMod p)).erase 1 := by
    ext x
    simp [zzb7 u hs, and_comm]
  rw [he,card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  omega
end A006077CM
end

section
open Finset
namespace A006077CM
theorem zzbv {p : ℕ} [Fact p.Prime] (u : ℕ) (hs : p=3*u+1)
    (r : ZMod p) (hr : r^3=1) (hne : r≠1) :
    count p u 1+count p u r+count p u (r^2)=p-2 := by
  obtain ⟨zr,zs,s1,rs⟩ := zz2t hr hne
  have pt (x : ZMod p) :
      (if weight u x=1 then 1 else 0 : ℕ) +
      (if weight u x=r then 1 else 0) + (if weight u x=r^2 then 1 else 0) =
      (if weight u x≠0 then 1 else 0) := by
    rcases zz9z u hs x r hr hne with h | h | h | h <;>
      simp [h,zr,zr.symm,zs,zs.symm,hne,hne.symm,s1,s1.symm,rs,rs.symm]
  have total := congrArg (fun f : ZMod p → ℕ => ∑ x, f x) (funext pt)
  simpa only [count,sum_add_distrib, sum_boole, Nat.cast_id,zzcx u hs] using total
end A006077CM
end

section
namespace CubicPairs
open Finset
theorem color_squares {p u : ℕ} [Fact p.Prime] (hpu : p=3*u+1)
    {r : ZMod p} (hr : IsPrimitiveRoot r 3) {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ZMod p) :
    (∑ a ∈ ({1,r,r^2} : Finset (ZMod p)),
        ((univ : Finset V).filter (fun x => (f x)^u=a)).card^2) =
    ∑ z ∈ ((univ : Finset (ZMod p)).filter (fun z => z^u=1)),
        ((univ : Finset (V×V)).filter (fun v => f v.1≠0 ∧ f v.2=z*f v.1)).card := by
  classical
  let colors : Finset (ZMod p) := {1,r,r^2}
  let H := (univ : Finset (ZMod p)).filter (fun z => z^u=1)
  let E := (univ : Finset (V×V)).filter (fun v => f v.1≠0 ∧ (f v.2)^u=(f v.1)^u)
  have hu : u≠0 := by have := (Fact.out : p.Prime).two_le; omega
  have is_color (x : ZMod p) (hx : x≠0) : x^u∈colors := by
    have h : (x^u)^3 = 1 := by
      rw [← pow_mul, show u*3=p-1 by omega, ZMod.pow_card_sub_one_eq_one hx]
    obtain ⟨j, hj, hjr⟩ := hr.eq_pow_of_pow_eq_one h
    rw [← hjr]
    interval_cases j <;> simp [colors]
  have nz (a : ZMod p) (ha : a∈colors) : a≠0 := by
    have rz := hr.ne_zero (by decide)
    simp only [colors, mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [rz]
  have maps : (E:Set (V×V)).MapsTo (fun v => (f v.1)^u) colors := by
    intro v hv
    exact is_color _ (mem_filter.mp hv).2.1
  have ratios : (E:Set (V×V)).MapsTo (fun v => f v.2 / f v.1) H := by
    intro v hv
    obtain ⟨h₀,h₁⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [div_pow, h₁, div_self (pow_ne_zero u h₀)]⟩
  trans E.card
  · rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro a ha
    let A := (univ : Finset V).filter (fun x => (f x)^u=a)
    have equal : E.filter (fun v => (f v.1)^u=a) = A×ˢA := by
      ext v
      simp only [E, A, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨⟨_, h⟩, hx⟩
        exact ⟨hx,h.trans hx⟩
      · rintro ⟨hx,hy⟩
        refine ⟨⟨?_,hy.trans hx.symm⟩,hx⟩
        intro hz
        rw [hz, zero_pow hu] at hx
        exact nz a ha hx.symm
    rw [equal, card_product, sq]
  · rw [card_eq_sum_card_fiberwise ratios]
    apply sum_congr rfl
    intro z hz
    have z1 := (mem_filter.mp hz).2
    congr 1
    ext v
    simp only [E, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx,_⟩, h⟩
      exact ⟨hx,(div_eq_iff hx).mp h⟩
    · rintro ⟨hx, eq⟩
      refine ⟨⟨hx,?_⟩,(div_eq_iff hx).mpr eq⟩
      rw [eq, mul_pow, z1, one_mul]
theorem zzaz {p u : ℕ} [Fact p.Prime] (hpu : p=3*u+1)
    {r : ZMod p} (hr : IsPrimitiveRoot r 3) :
    (∑ a ∈ ({1,r,r^2} : Finset (ZMod p)),
        ((univ : Finset (ZMod p)).filter (fun x => (x*(1-x))^u=a)).card^2) =
    ∑ z ∈ ((univ : Finset (ZMod p)).filter (fun z => z^u=1)),
        ((univ : Finset (ZMod p × ZMod p)).filter
          (fun v => v.1*(1-v.1)≠0 ∧ v.2*(1-v.2)=z*(v.1*(1-v.1)))).card :=
  color_squares hpu hr (fun x : ZMod p => x*(1-x))
end CubicPairs
end

section
namespace QuadraticConic
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
private def count (z : F) : ℕ :=
  Fintype.card {v : F × F // v.1^2 - z*v.2^2 = 1-z}
private abbrev rootsOver (g : F → F) := {v : F × F // v.1^2 = g v.2}
private theorem zz77 (hF : ringChar F ≠ 2) (g : F → F) :
    (Fintype.card (rootsOver g) : ℤ) =
      (Fintype.card F : ℤ) + ∑ y : F, quadraticChar F (g y) := by
  classical
  let e : rootsOver g ≃ (Σ y : F, {x : F // x^2 = g y}) :=
    { toFun := fun v => ⟨v.val.2, v.val.1, v.property⟩
      invFun := fun v => ⟨(v.2.val, v.1), v.2.property⟩
      left_inv := by intro v; rfl
      right_inv := by intro v; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  have each (y:F) : (Fintype.card {x : F // x^2 = g y} : ℤ) = quadraticChar F (g y) + 1 := by
    have h := quadraticChar_card_sqrts hF (g y)
    rw [Set.toFinset_card] at h
    convert! h using 1
  simp_rw [each]
  rw [sum_add_distrib]
  simp [add_comm]
omit [Fintype F] [DecidableEq F] in
private theorem two_nonzero (hF : ringChar F ≠ 2) : (2:F) ≠ 0 := by
  intro h
  apply Ring.neg_one_ne_one_of_char_ne_two hF
  linear_combination -h
private theorem unit_count (hF : ringChar F ≠ 2) (a : F) (ha : a ≠ 0) :
    Fintype.card (rootsOver (fun x : F => x^2-a)) = Fintype.card Fˣ := by
  have ht := two_nonzero hF
  have nonzero (v : rootsOver (fun x : F => x^2-a)) : v.val.2-v.val.1 ≠ 0 := by
    intro h
    have h' := v.property
    dsimp at h'
    rw [sub_eq_zero.mp h] at h'
    apply ha
    linear_combination h'
  let e : rootsOver (fun x : F => x^2-a) ≃ Fˣ :=
    { toFun := fun v => Units.mk0 _ (nonzero v)
      invFun := fun u => ⟨((a/(u:F)-(u:F))/2,((u:F)+a/(u:F))/2), by
        change ((a/(u:F)-(u:F))/2)^2 = (((u:F)+a/(u:F))/2)^2 - a
        field_simp
        ring⟩
      left_inv := by
        rintro ⟨⟨y,x⟩,h⟩
        change y^2=x^2-a at h
        have hxy : x-y ≠ 0 := nonzero ⟨(y,x),h⟩
        have hv : a/(x-y) = x+y := (div_eq_iff hxy).2 (by linear_combination h)
        apply Subtype.ext
        change ((a/(x-y)-(x-y))/2,((x-y)+a/(x-y))/2) = (y,x)
        rw [hv]
        apply Prod.ext <;> dsimp <;> field_simp <;> ring
      right_inv := by
        intro u
        apply Units.ext
        change ((u:F)+a/(u:F))/2 - (a/(u:F)-(u:F))/2 = u
        field_simp
        ring }
  exact Fintype.card_congr e
theorem zzc4 (hF : ringChar F ≠ 2) (a : F) (ha : a ≠ 0) :
    ∑ x : F, quadraticChar F (x^2-a) = -1 := by
  have h := zz77 hF (fun x : F => x^2-a)
  rw [unit_count hF a ha, Fintype.card_units] at h
  have hc := Fintype.card_pos_iff.mpr (inferInstance : Nonempty F)
  omega
private theorem zzac (hF : ringChar F ≠ 2) (z : F) :
    (count z : ℤ) = (Fintype.card F : ℤ) + ∑ y : F, quadraticChar F (z*y^2+(1-z)) := by
  let e : {v : F × F // v.1^2-z*v.2^2=1-z} ≃ rootsOver (fun y => z*y^2+(1-z)) :=
    Equiv.subtypeEquivRight fun v => by dsimp; constructor <;> intro h <;> linear_combination h
  unfold count
  rw [Fintype.card_congr e]
  exact zz77 hF _
theorem zzax (hF : ringChar F ≠ 2) (z : F) (hz : z ≠ 0) (h1 : z ≠ 1) :
    (count z : ℤ) = (Fintype.card F : ℤ) - quadraticChar F z := by
  have ha : (z-1)/z ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1) hz
  have rep (y : F) : z*y^2+(1-z) = z*(y^2 - (z-1)/z) := by field_simp; ring
  rw [zzac hF]
  simp_rw [rep, map_mul]
  rw [← mul_sum, zzc4 hF _ ha]
  ring
theorem count_one (hF : ringChar F ≠ 2) :
    (count (1:F) : ℤ) = 2*(Fintype.card F : ℤ)-1 := by
  rw [zzac hF]
  simp only [one_mul, sub_self, add_zero]
  have chars (y : F) : quadraticChar F (y^2) = if y=0 then 0 else 1 := by
    split_ifs with hy
    · simp [hy]
    · exact quadraticChar_sq_one' hy
  simp_rw [chars]
  classical
  rw [sum_ite]
  simp [Finset.filter_ne', Finset.card_erase_of_mem]
  have hc := Fintype.card_pos_iff.mpr (inferInstance : Nonempty F)
  omega
end QuadraticConic
end

section
namespace QuadraticConic
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem zz3p (hF : ringChar F ≠ 2) (z : F) :
    count z = (univ.filter (fun xy : F×F =>
      xy.2*(1-xy.2) = z*(xy.1*(1-xy.1)) ∧ xy.1*(1-xy.1) ≠ 0)).card + 4 := by
  classical
  have ht : (2:F) ≠ 0 := by
    intro h
    apply Ring.neg_one_ne_one_of_char_ne_two hF
    linear_combination -h
  let raw (v : F×F) := v.2*(1-v.2) = z*(v.1*(1-v.1))
  let e : {v : F×F // v.1^2-z*v.2^2=1-z} ≃ {v : F×F // raw v} :=
    { toFun := fun v => ⟨((1-v.val.2)/2,(1-v.val.1)/2), by
        change (1-v.val.1)/2 * (1-(1-v.val.1)/2) =
           z*((1-v.val.2)/2*(1-(1-v.val.2)/2))
        field_simp
        linear_combination -v.property⟩
      invFun := fun v => ⟨(1-2*v.val.2,1-2*v.val.1), by
        have h := v.property
        change v.val.2*(1-v.val.2)=z*(v.val.1*(1-v.val.1)) at h
        change (1-2*v.val.2)^2-z*(1-2*v.val.1)^2=1-z
        linear_combination -4*h⟩
      left_inv := by
        rintro ⟨⟨x,y⟩,h⟩
        apply Subtype.ext
        apply Prod.ext <;> dsimp <;> field_simp <;> ring
      right_inv := by
        rintro ⟨⟨x,y⟩,h⟩
        apply Subtype.ext
        apply Prod.ext <;> dsimp <;> field_simp <;> ring }
  have rawCount : count z = (univ.filter raw).card := by
    unfold count
    rw [Fintype.card_congr e, Fintype.card_subtype]
  let nonzero (v : F×F) := v.1*(1-v.1) ≠ 0
  have split := card_filter_add_card_filter_not (s := univ.filter raw) nonzero
  have four : ((univ.filter raw).filter fun v => ¬nonzero v) =
      ({0,1} : Finset F) ×ˢ ({0,1} : Finset F) := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_insert, mem_singleton,
      raw, nonzero, not_not]
    constructor
    · rintro ⟨h, hx⟩
      rw [hx,mul_zero] at h
      constructor
      · rcases mul_eq_zero.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h).symm
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h).symm
    · rintro ⟨hx,hy⟩
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp
  rw [four, card_product] at split
  have hc : ({0,1} : Finset F).card = 2 := card_pair zero_ne_one
  rw [hc] at split
  rw [rawCount, ← split, filter_filter]
end QuadraticConic
end

section
namespace A006077CM
open Finset
theorem zz8i {p u : ℕ} [Fact p.Prime] (hp : p.Prime) (split : p=3*u+1) :
    ((univ : Finset (ZMod p)).filter (fun z => z^u=1)).card = u := by
  classical
  have hu : u≠0 := by have := hp.two_le; omega
  let H := (univ : Finset (ZMod p)).filter (fun z => z^u=1)
  let K := (powMonoidHom u : (ZMod p)ˣ →* (ZMod p)ˣ).ker
  have nonzero (x : H) : x.val ≠0 := by
    intro hx
    have he := (mem_filter.mp x.property).2
    rw [hx,zero_pow hu] at he
    exact zero_ne_one he
  let e : H ≃ K := {
    toFun := fun x => ⟨Units.mk0 x.val (nonzero x), by
      change (Units.mk0 x.val (nonzero x))^u=1
      apply Units.ext
      simpa using (mem_filter.mp x.property).2⟩
    invFun := fun x => ⟨x.val.val,mem_filter.mpr ⟨mem_univ _,by
      have h := congrArg Units.val (show x.val^u=1 from x.property)
      simpa using h⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Subtype.ext (Units.ext rfl)
  }
  change H.card=u
  calc
    H.card = Nat.card H := by simp
    _ = Nat.card K := Nat.card_congr e
    _ = (Nat.card (ZMod p)ˣ).gcd u := IsCyclic.card_powMonoidHom_ker (ZMod p)ˣ u
    _ = u := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card, Nat.gcd_eq_right]
      exact ⟨3,by omega⟩
theorem zz5a {p u : ℕ} [Fact p.Prime] (_hp : p.Prime) (split : p=3*u+1) :
    ∑ z ∈ (univ : Finset (ZMod p)).filter (fun z => z^u=1), quadraticChar (ZMod p) z = 0 := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨t, ht⟩ := quadraticChar_exists_neg_one' hF
  let a : (ZMod p)ˣ := t^3
  have ha : (a.val)^u=1 := by
    change (((t^3 : (ZMod p)ˣ):ZMod p))^u=1
    rw [Units.val_pow_eq_pow_val,← pow_mul,show 3*u=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one t.ne_zero
  have sign : quadraticChar (ZMod p) a.val = -1 := by
    simp only [a, Units.val_pow_eq_pow_val, map_pow, ht]
    norm_num
  let f (z : ZMod p) : ℤ := if z^u=1 then quadraticChar (ZMod p) z else 0
  have flip (z : ZMod p) : f (a.val*z) = - f z := by
    simp only [f,mul_pow,ha,one_mul,map_mul,sign,neg_one_mul]
    split <;> simp
  have hs := Equiv.sum_comp (Equiv.mulLeft₀ a.val a.ne_zero) f
  change ∑ z, f (a.val*z) = ∑ z, f z at hs
  simp_rw [flip] at hs
  rw [Finset.sum_neg_distrib] at hs
  rw [Finset.sum_filter]
  change ∑ z, f z = 0
  omega
end A006077CM
end

section
namespace A006077CM
open Finset
theorem zz85 {p u : ℕ} [Fact p.Prime] (hp : p.Prime) (split : p=3*u+1) :
    ∑ z ∈ (univ : Finset (ZMod p)).filter (fun z => z^u=1),
      ((QuadraticConic.count z : ℤ)-4) = (u:ℤ)*((p:ℤ)-4)+p := by
  classical
  let H := (univ : Finset (ZMod p)).filter (fun z => z^u=1)
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have oneH : (1:ZMod p)∈H := by simp [H]
  have hu : u≠0 := by have := hp.two_le; omega
  have summand (z : ZMod p) (hz : z∈H) :
      (QuadraticConic.count z:ℤ)-4 =
      ((p:ℤ)-4-quadraticChar (ZMod p) z)+(if z=1 then (p:ℤ) else 0) := by
    by_cases z1 : z=1
    · subst z
      rw [QuadraticConic.count_one hF, ZMod.card, map_one, if_pos rfl]
      ring
    have zn : z≠0 := by
      intro he
      have hy := (mem_filter.mp hz).2
      rw [he,zero_pow hu] at hy
      exact zero_ne_one hy
    rw [QuadraticConic.zzax hF z zn z1,ZMod.card,if_neg z1]
    ring
  change (∑ z ∈ H, _) = _
  rw [sum_congr rfl summand,sum_add_distrib,sum_sub_distrib]
  have hcard : H.card=u := zz8i hp split
  have hχ : ∑ z ∈ H, quadraticChar (ZMod p) z=0 := zz5a hp split
  rw [hχ]
  simp [oneH,hcard]
  ring
end A006077CM
end

section
namespace A006077CM
open Finset Polynomial
theorem zz7x {p u : ℕ} [Fact p.Prime] (hp : p.Prime) (split : p=3*u+1)
    {r : ZMod p} (hr : IsPrimitiveRoot r 3) :
    (∑ a ∈ ({1,r,r^2} : Finset (ZMod p)), (count p u a:ℤ)^2) =
      (u:ℤ)*((p:ℤ)-4)+p := by
  classical
  let H := (univ : Finset (ZMod p)).filter (fun z => z^u=1)
  let M (z : ZMod p) := ((univ : Finset (ZMod p × ZMod p)).filter
    (fun v => v.1*(1-v.1)≠0 ∧ v.2*(1-v.2)=z*(v.1*(1-v.1)))).card
  have pairs : (∑ a ∈ ({1,r,r^2}:Finset (ZMod p)), count p u a ^ 2) =
      ∑ z ∈ H, M z := CubicPairs.zzaz split hr
  have hF : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have cells (z : ZMod p) : (M z : ℤ)=(QuadraticConic.count z : ℤ)-4 := by
    have coord := QuadraticConic.zz3p hF z
    have nat_eq : QuadraticConic.count z=M z+4 := by simpa only [M,and_comm] using coord
    exact_mod_cast (show (M z : ℤ) = (QuadraticConic.count z : ℤ)-4 by omega)
  calc
    _ = ∑ z ∈ H, (M z:ℤ) := by exact_mod_cast pairs
    _ = _ := by simpa only [cells] using zz85 hp split
theorem zzbx {p u : ℕ} [Fact p.Prime] (hp : p.Prime) (split : p=3*u+1)
    (r : ZMod p) (hr : r^3=1) (hne : r≠1) :
    3 * ((count p u 1:ℤ)^2+(count p u r:ℤ)^2+(count p u (r^2):ℤ)^2)
      = ((p:ℤ)-2)^2+2*p := by
  have prim : IsPrimitiveRoot r 3 := isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3)
    ((mem_nthRootsFinset (by decide : 0<3) 1).2 hr) hne
  obtain ⟨_,_,h2,h3⟩ := zz2t hr hne
  have sum := zz7x hp split prim
  simp only [Finset.sum_insert (by simp [hne.symm,h2.symm] :
    (1:ZMod p) ∉ ({r,r^2}:Finset (ZMod p))), Finset.sum_pair h3] at sum
  have eq : (p:ℤ)=3*(u:ℤ)+1 := by exact_mod_cast split
  rw [← add_assoc] at sum
  linear_combination 3*sum + (4-(p:ℤ))*eq
end A006077CM
end

section
namespace SunTeich
open Finset A006077CM
theorem zz5r {p u : ℕ} [Fact p.Prime] {R : Type*} [Semiring R]
    (split : p=3*u+1) (r : ZMod p) (hr : r^3=1) (hne : r≠1)
    (f : ZMod p → R) (hz : f 0=0) :
    ∑ t : ZMod p, f (weight u t) =
      (count p u 1:R)*f 1 + (count p u r:R)*f r + (count p u (r^2):R)*f (r^2) := by
  obtain ⟨rz,sz,s1,rs⟩ := zz2t hr hne
  have pt (t : ZMod p) : f (weight u t) =
      (if weight u t=1 then (1:R) else 0)*f 1 +
      (if weight u t=r then (1:R) else 0)*f r +
      (if weight u t=r^2 then (1:R) else 0)*f (r^2) := by
    rcases zz9z u split t r hr hne with h|h|h|h <;>
      simp [h, hz, rz.symm, sz.symm, s1, s1.symm, rs, rs.symm, hne, hne.symm]
  simp_rw [pt, sum_add_distrib, ← sum_mul]
  simp only [sum_boole, count]
theorem zzch {R : Type*} [CommRing R] (z A B C : R) (hq : z^2+z+1=0) :
    (A+B*z+C*z^2)+(A+B*z^2+C*z)=2*A-B-C ∧
    (A+B*z+C*z^2)*(A+B*z^2+C*z)=A^2+B^2+C^2-A*B-A*C-B*C := by
  constructor
  · linear_combination (B+C)*hq
  · linear_combination (A*B+A*C-B^2+B*C*z^2+B*C-C^2+z*(B^2-B*C+C^2))*hq
theorem zz3a {p : ℕ} [NeZero p] {a : ZMod (p^2)} (h : red p a=0) : a^2=0 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd h _
end SunTeich
end

section
namespace SunTeich
open Finset
variable {p : ℕ} [Fact p.Prime]
theorem zzba (e : ℕ) (he : 0 < e) :
    (∑ x : ZMod p, (teich x)^e) =
      if p-1∣e then ((p-1:ℕ) : ZMod (p^2)) else 0 := by
  classical
  by_cases hd : p-1∣e
  · rw [if_pos hd]
    obtain ⟨k,hk⟩ := hd
    have one (x : ZMod p) : teich x^e = if x≠0 then 1 else 0 := by
      split_ifs with nz
      · rw [hk,pow_mul,zz6x nz,one_pow]
      · simp [not_ne_iff.mp nz, zero_pow he.ne']
    simp_rw [one]
    rw [sum_boole]
    have seteq : (univ.filter (fun x : ZMod p => x≠0)) = univ.erase 0 := by ext x; simp
    rw [seteq, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  · rw [if_neg hd]
    have neg : ¬∀ g : (ZMod p)ˣ, g^e=1 := by
      intro h
      exact hd (by simpa only [ZMod.card] using
        (FiniteField.forall_pow_eq_one_iff (ZMod p) e).mp h)
    obtain ⟨g,hg⟩ := not_forall.mp neg
    have ne : (g:ZMod p)^e≠1 := by
      intro eq
      exact hg (Units.ext (by simpa using eq))
    have unit : IsUnit (teich (g:ZMod p)^e-1) := by
      apply zz0d
      simpa only [map_sub, map_pow, red_teich, map_one,sub_ne_zero] using ne
    have sm := Equiv.sum_comp (Equiv.mulLeft₀ (g:ZMod p) g.ne_zero)
      (fun x : ZMod p => teich x^e)
    change (∑ x : ZMod p, teich ((g:ZMod p)*x)^e) = _ at sm
    simp_rw [teich_mul, mul_pow, ← mul_sum] at sm
    apply unit.mul_left_cancel
    rw [mul_zero, sub_mul, sm, one_mul, sub_self]
end SunTeich
end

section
namespace SunTeich
open Finset
theorem zz6e {A : Type*} [AddCommMonoid A] {p u : ℕ}
    (hu : 0<u) (hs : p=3*u+1) (f : ℕ → A) :
    (∑ j ∈ (range (2*u*p+1)).filter (fun j => p-1∣2*u+j), f j) =
      ∑ l ∈ range (2*u+1), f (u+l*(p-1)) := by
  have p1 : 0<p-1 := by omega
  have endpoint : 2*u*p=2*u*(p-1)+2*u := by
    calc
      _ = 2*u*((p-1)+1) := by congr 1; omega
      _ = _ := by ring
  symm
  apply sum_bij (fun l _ => u+l*(p-1))
  · intro l hl
    have bound := mem_range.mp hl
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ⟨l+1,?_⟩⟩
    · have hh := Nat.mul_le_mul_right (p-1) (show l≤2*u by omega)
      omega
    · rw [Nat.mul_succ, Nat.mul_comm (p-1) l]
      omega
  · intro l _ m _ eq
    exact Nat.eq_of_mul_eq_mul_right p1 (Nat.add_left_cancel eq)
  · intro j hj
    obtain ⟨top,⟨k,hk⟩⟩ := mem_filter.mp hj
    have bound := mem_range.mp top
    cases k with
    | zero => simp at hk; omega
    | succ l =>
      rw [Nat.mul_succ,Nat.mul_comm (p-1) l] at hk
      have eq : u+l*(p-1)=j := by omega
      refine ⟨l,mem_range.mpr ?_,eq⟩
      by_contra! nl
      have le := Nat.mul_le_mul_right (p-1) nl
      rw [Nat.add_mul, one_mul] at le
      omega
  · intro _ _; rfl
end SunTeich
end

section
namespace SunTeich
open Finset
variable {p : ℕ} [Fact p.Prime]
theorem lacunary_sum {u : ℕ} (hs : p=3*u+1) :
    (∑ x : ZMod p, teich (x*(1-x))^(2*u)) =
      ((p-1:ℕ) : ZMod (p^2)) *
        ∑ l ∈ range (2*u+1), ((2*u*p).choose (u+l*(p-1)) : ZMod (p^2)) := by
  classical
  have hp : p.Prime := Fact.out
  have h₂ := hp.two_le
  have hu : 0<u := by omega
  have odd := hp.odd_of_ne_two (by omega)
  have eu : Even u := by obtain ⟨v,hv⟩ := odd; exact ⟨u/2,by omega⟩
  let M := 2*u*p
  let C (j : ℕ) : ZMod (p^2) := ((M.choose j:ℕ) : ZMod (p^2))
  have term (x : ZMod p) : teich (x*(1-x))^(2*u) =
      ∑ j ∈ range (M+1), ((-1:ZMod (p^2))^j*C j)*teich x^(2*u+j) := by
    have one : (1-teich x)^p = teich (1-x) := by simp [zz2f]
    rw [teich_mul, mul_pow, ← one, ← pow_mul, Nat.mul_comm p (2*u)]
    change teich x^(2*u) * (1-teich x)^M=_
    rw [show 1-teich x=(-teich x)+1 by ring, add_pow, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show -teich x=(-1:ZMod (p^2))*teich x by simp, mul_pow, pow_add]
    simp only [one_pow, mul_one, C]
    ring
  have signs (l : ℕ) : Even (u+l*(p-1)) :=
    eu.add ((show Even (p-1) by obtain ⟨v,hv⟩ := odd; exact ⟨v,by omega⟩).mul_left l)
  calc
    _ = ∑ j ∈ range (M+1), ((-1:ZMod (p^2))^j*C j) * ∑ x : ZMod p, teich x^(2*u+j) := by
      simp_rw [term]
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = ∑ j ∈ (range (M+1)).filter (fun j => p-1∣2*u+j),
        ((-1:ZMod (p^2))^j*C j) * ((p-1:ℕ):ZMod (p^2)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      rw [zzba _ (by omega)]
      split_ifs <;> simp
    _ = _ := by
      rw [zz6e hu hs, mul_sum]
      apply sum_congr rfl
      intro l _
      rw [(signs l).neg_one_pow, one_mul,mul_comm]
end SunTeich
end

section
namespace A006077BinLift
open Finset
theorem off_center {p : ℕ} (hp : p.Prime) (a l j : ℕ) (ha : 0<a) (hj : 0<j) (hjlt : j<p) :
    ((a*p).choose (l*p+j) : ZMod (p^2)) =
      (a:ZMod (p^2))*((a-1).choose l:ZMod (p^2))*(p.choose j:ZMod (p^2)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hpp : p-1 < p := by have := hp.pos; omega
  have hjp : j<p := by omega
  let N := a*p+(p-1)
  let K := l*p+j
  have digit : N.choose K ≡ (p-1).choose j * a.choose l [MOD p] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=N) (k:=K) (p:=p)
    have div (a b : ℕ) (hb : b<p) : (a*p+b)/p=a := by
      rw [Nat.add_comm,Nat.mul_comm a p,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt hb,zero_add]
    simpa [N,K,Nat.mul_add_mod,Nat.mod_eq_of_lt hjp,Nat.mod_eq_of_lt hpp,div a (p-1) hpp,div l j hjp] using h
  have lift : (p:ZMod (p^2))*(N.choose K:ZMod (p^2)) = (p:ZMod (p^2))*((p-1).choose j:ZMod (p^2))*(a.choose l:ZMod (p^2)) := by
    have h := digit.mul_left' p
    rw [← pow_two] at h
    have r := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at r
    exact r.trans (mul_assoc _ _ _).symm
  have first : (N.choose K:ZMod (p^2))*((a+1:ℕ):ZMod (p^2))*(p:ZMod (p^2)) =
      (((a+1)*p).choose (l*p+(j+1)):ZMod (p^2))*((l*p+(j+1):ℕ):ZMod (p^2)) := by
    have h := Nat.add_one_mul_choose_eq N K
    rw [show N+1=(a+1)*p by dsimp [N]; rw [Nat.succ_mul]; have := hp.pos; omega,
      show K+1=l*p+(j+1) by dsimp [K]; omega] at h
    have hh : N.choose K*(a+1)*p = ((a+1)*p).choose (l*p+(j+1))*(l*p+(j+1)) := by
      rw [←h]; ring
    simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x:ZMod (p^2))) hh
  have small : (p:ZMod (p^2))*((p-1).choose j:ZMod (p^2))=(p.choose (j+1):ZMod (p^2))*((j+1:ℕ):ZMod (p^2)) := by
    have h := Nat.add_one_mul_choose_eq (p-1) j
    rw [Nat.sub_add_cancel hp.one_le] at h
    simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x:ZMod (p^2))) h
  have dz : (p:ZMod (p^2))*(p.choose (j+1):ZMod (p^2))=0 := by
    have d := hp.dvd_choose_self (Nat.succ_ne_zero j) hjlt
    change (p:ZMod (p^2))*(p.choose (j+1):ZMod (p^2))=0
    rw [←Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left p d
  have unit : IsUnit ((l*p+(j+1):ℕ):ZMod (p^2)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).2
    intro h
    have dv := (Nat.dvd_add_right (dvd_mul_left p l)).mp h
    exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hjlt) dv
  rw [Nat.succ_sub_one]
  apply unit.mul_left_cancel
  push_cast at first small ⊢
  linear_combination first.symm + (↑a+1)*lift + (↑a+1)*(a.choose l:ZMod (p^2))*small -
    (l:ZMod (p^2))*(↑a+1)*(a.choose l:ZMod (p^2))*dz
end A006077BinLift
end

section
namespace A006077BinLift
open Finset
private theorem zzbm {R : Type*} [CommRing R] (f : ℕ → R) (u : ℕ)
    (pair : ∀ i≤2*u, f (2*u-i)=f i) :
    ∑ i ∈ range (2*u+1), f i = f u+2*(∑ i ∈ range u,f i) := by
  rw [show 2*u+1=(u+1)+u by omega, sum_range_add,sum_range_succ]
  have last : (∑ i ∈ range u,f (u+1+i)) = ∑ i ∈ range u,f i := by
    rw [←sum_range_reflect f u]
    apply sum_congr rfl
    intro i hi
    have low := mem_range.mp hi
    rw [←pair (u+1+i) (by omega)]
    congr 1
    omega
  rw [last]
  ring
theorem zzcv {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
    ∑ l ∈ range (2*u+1), ((2*u*p).choose (u+l*(p-1)) : ZMod (p^2)) =
    ((2*u).choose u : ZMod (p^2))+
      4*u*(((p+2*u-1).choose u:ZMod (p^2))-((2*u-1).choose u:ZMod (p^2))) := by
  have hu : 0<u := by have := hp.two_le; omega
  have per : (p-1)+1=p := by have := hp.pos; omega
  let f (l : ℕ) := ((2*u*p).choose (u+l*(p-1)):ZMod (p^2))
  have pair (i : ℕ) (hi : i≤2*u) : f (2*u-i)=f i := by
    unfold f
    congr 1
    apply Nat.choose_symm_of_eq_add
    have he : (2*u-i)*(p-1)+i*(p-1)=2*u*(p-1) := by rw [← Nat.add_mul,Nat.sub_add_cancel hi]
    nlinarith only [he,congrArg (2*u*·) per]
  change (∑ l ∈ range (2*u+1), f l)=_
  rw [zzbm f u pair]
  have cen : f u=((2*u).choose u:ZMod (p^2)) := by
    dsimp only [f]
    rw [show u+u*(p-1)=u*p by nlinarith only [congrArg (u*·) per]]
    exact Babbage.middle_zmod hp u
  rw [cen]
  let term (l : ℕ) := (((2*u-1).choose l:ℕ):ZMod (p^2))*(p.choose (u-l):ℕ)
  have half : (∑ l ∈ range u, f l)=(2*u)*(∑ l ∈ range u,term l) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    have low := mem_range.mp hl
    dsimp only [f]
    rw [show u+l*(p-1)=l*p+(u-l) by
      have hed : u-l+l=u := by omega
      nlinarith only [hed,congrArg (l*·) per],off_center hp (2*u) l (u-l) (by omega) (by omega) (by omega)]
    simp [term,Nat.cast_mul,mul_assoc]
  have van := Nat.add_choose_eq (2*u-1) p u
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,show 2*u-1+p=p+2*u-1 by omega] at van
  have hv : (∑ l ∈ range (u+1),term l)=((p+2*u-1).choose u:ZMod (p^2)) := by
    simpa only [term,Nat.cast_sum,Nat.cast_mul] using congrArg (fun x : ℕ => (x:ZMod (p^2))) van.symm
  rw [sum_range_succ] at hv
  simp only [term, Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one] at hv
  rw [half]
  change _ + 2 * ((2*↑u)*(∑ l ∈ range u, term l)) = _
  linear_combination 4*(u:ZMod (p^2))*hv
end A006077BinLift
end

section
open Polynomial Finset
namespace A006077BinLift
private theorem eval_reflect {R : Type*} [CommRing R] (f : R[X]) (q : R) (hq : q^2=0) :
    f.eval q + f.eval (-q) = 2*f.eval 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
      simp only [eval_add]
      linear_combination hf + hg
  | monomial n a =>
      simp only [eval_monomial]
      rcases n with _|_ | n
      · simp; ring
      · simp
      · have zz (b : R) (hb : b^2=0) : b^(n+1+1)=0 := by
          change b^(n+2)=0
          rw [pow_add,hb,mul_zero]
        simp [zz q hq,zz (-q) (by simpa using hq)]
private theorem zzcr (a u : ℕ) :
    ∏ j ∈ range u, (a+1+j) = u.factorial*(a+u).choose u := by
  rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
theorem zzal {p u : ℕ} (hp : p.Prime) (hs : p=3*u+1) :
    ((p+2*u).choose u : ZMod (p^2)) = ((2*u).choose u : ZMod (p^2)) := by
  let R := ZMod (p^2)
  let F : R[X] := ∏ j ∈ range u, (X+C ((u+1+j:ℕ):R))
  have hp0 : (p:R)^2=0 := by change (p:ZMod (p^2))^2=0; rw [← Nat.cast_pow, ZMod.natCast_self]
  have ev (q : R) : F.eval q = ∏ j ∈ range u, (q + ((u+1+j:ℕ):R)) := by
    change (Polynomial.evalRingHom q) _ = _
    simp only [F,map_prod]
    apply prod_congr rfl
    intro j _
    change Polynomial.eval q (X+C _) = _
    rw [eval_add,eval_X,eval_C]
  have even : Even u := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨u/2,by omega⟩
  have href : F.eval (-(p:R)) = F.eval 0 := by
    rw [ev,ev]
    calc
      _ = ∏ j ∈ range u, ((-1:R) * ((u+1+(u-1-j):ℕ):R)) := by
        apply prod_congr rfl
        intro j hj
        have lim := mem_range.mp hj
        have e : u+1+j+(u+1+(u-1-j))=p := by omega
        have ec := congrArg (fun k : ℕ => (k:R)) e
        push_cast at ec ⊢
        linear_combination ec
      _ = _ := by rw [prod_mul_distrib,prod_const,card_range,even.neg_one_pow,one_mul]; simpa only [zero_add] using prod_range_reflect (fun j => ((u+1+j:ℕ):R)) u
  have eq := eval_reflect F (p:R) hp0
  rw [href] at eq
  have same : F.eval (p:R)=F.eval 0 := by linear_combination eq
  rw [ev,ev] at same
  have lprod (q : ℕ) : (∏ j ∈ range u, ((q:R) + ((u+1+j:ℕ):R))) =
      (u.factorial:R)*((q+u+u).choose u:R) := by
    have h := congrArg (fun t : ℕ => (t:R)) (zzcr (q+u) u)
    dsimp only [R] at h ⊢
    simp only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_assoc] at h ⊢
    exact h
  have h0 := lprod 0
  simp only [Nat.cast_zero,zero_add] at h0 same
  rw [lprod p,h0] at same
  have fac : IsUnit (u.factorial : ZMod (p^2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (by rw [hp.dvd_factorial]; omega)
  exact fac.mul_left_cancel (by simpa only [two_mul,add_assoc] using same)
private theorem pred_choose (n k : ℕ) (hk : k<n) :
    n*(n-1).choose k=(n-k)*n.choose k := by
  have h := Nat.add_one_mul_choose_eq (n-1) (n-1-k)
  rw [show n-1+1=n by omega, Nat.choose_symm (by omega : k ≤ n-1),
    show n-1-k+1=n-k by omega, Nat.choose_symm (by omega : k≤n), Nat.mul_comm _ (n-k)] at h
  exact h
theorem zz51 {p u : ℕ} (hp : p.Prime) (hs : p=3*u+1) :
    (4*u:ZMod (p^2)) * (((p+2*u-1).choose u : ZMod (p^2)) - ((2*u-1).choose u : ZMod (p^2))) =
      (p:ZMod (p^2))*((2*u).choose u:ZMod (p^2)) := by
  have hp2 := hp.two_le
  have u0 : 0<u := by omega
  have h1 := congrArg (fun x : ℕ => (x:ZMod (p^2))) (pred_choose (p+2*u) u (by omega))
  have h2 := congrArg (fun x : ℕ => (x:ZMod (p^2))) (pred_choose (2*u) u (by omega))
  rw [show p+2*u-u=p+u by omega] at h1
  rw [show 2*u-u=u by omega] at h2
  push_cast at h1 h2
  rw [zzal hp hs] at h1
  have unit : IsUnit ((p+2*u:ℕ) : ZMod (p^2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (by
      rw [Nat.dvd_add_right dvd_rfl]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply unit.mul_left_cancel
  push_cast
  have z : (p:ZMod (p^2))^2=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  linear_combination 4*(u:ZMod (p^2))*h1 - 2*((p:ZMod (p^2))+2*u)*h2 - (((2*u).choose u:ZMod (p^2)))*z
end A006077BinLift
end

section
namespace A006077BinLift
open Finset
theorem zz9m {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
    ((p:ZMod (p^2))-1) *
        (∑ l ∈ range (2*u+1), ((2*u*p).choose (u+l*(p-1)) : ZMod (p^2))) =
      -((2*u).choose u : ZMod (p^2)) := by
  rw [zzcv hp split, zz51 hp split]
  have nil : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  linear_combination ((2*u).choose u : ZMod (p^2))*nil
end A006077BinLift
end

section
namespace DombCM
open Finset SunTeich A006077CM
variable {p u : ℕ} [Fact p.Prime]
theorem color_even (a : ZMod p) (ha : (4:ZMod p)^u*a≠1) : Even (count p u a) := by
  classical
  let S := ↥(univ.filter fun x : ZMod p => weight u x=a)
  have eqn (x : S) : weight u x.val = a := (mem_filter.mp x.property).2
  let F : Function.End S := fun x => ⟨1-x.val, mem_filter.mpr ⟨mem_univ _,by
    rw [weight,sub_sub_cancel, mul_comm, ← weight, eqn]⟩⟩
  have iter : F^2=1 := by
    funext x
    exact Subtype.ext (sub_sub_cancel 1 x.val)
  have empty : IsEmpty (Function.fixedPoints F) := by
    refine ⟨fun x => ?_⟩
    have fixed : 1-x.val.val=x.val.val := congrArg Subtype.val x.property
    have one : 4*(x.val.val*(1-x.val.val))=1 := by
      have h : 2*x.val.val=1 := by linear_combination -fixed
      linear_combination (-2*x.val.val+1)*h
    apply ha
    rw [←eqn x.val,weight,←mul_pow,one,one_pow]
  have card := Equiv.Perm.card_fixedPoints_modEq (p:=2) (n:=1)
      (f:=F) (by simpa only [pow_one] using iter)
  have z : Fintype.card (Function.fixedPoints F)=0 := @Fintype.card_eq_zero _ _ empty
  rw [z, Fintype.card_coe] at card
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp card)
theorem color_norm (hp : p.Prime) (hs : p=3*u+1) (r : ZMod p) (hr : r^3=1) (hne : r≠1) :
    let A : ℤ := count p u 1
    let B : ℤ := count p u r
    let C : ℤ := count p u (r^2)
    A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ) := by
  intro A B C
  have collision := zzbx hp hs r hr hne
  have hp2 := hp.two_le
  have part : A+B+C=(p:ℤ)-2 := by
    have h : (↑(count p u 1+count p u r+count p u (r^2)):ℤ) = ↑(p-2) := by
      exact_mod_cast zzbv u hs r hr hne
    push_cast [hp2] at h
    exact h
  change 3*(A^2+B^2+C^2)=_ at collision
  have sqpart := congrArg (fun k : ℤ => k^2) part
  nlinarith only [collision, sqpart]
theorem zzc1 (hp : p.Prime) (hs : p=3*u+1) :
    (∑ t : ZMod p, teich (t*(1-t))^(2*u))= -((2*u).choose u:ZMod (p^2)) := by
  have h := lacunary_sum hs
  rwa [Nat.cast_sub hp.one_le,Nat.cast_one,A006077BinLift.zz9m hp hs] at h
end DombCM
end

section
namespace DombCM
private theorem wedge_zero {p a b x y : ℤ} (hp : 0 < p)
    (ha : a^2 + 3*b^2 = p) (hx : x^2 + 3*y^2 = p)
    (hd : p ∣ a*y-x*b) : a*y-x*b = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd hd
  by_contra! h
  have bound := mul_self_le_mul_self hp.le h
  rw [←sq, ←sq, sq_abs] at bound
  have norm : 3*(a*y-x*b)^2 + (a*x+3*b*y)^2 = p^2 := by
    calc
      _ = (a^2+3*b^2)*(x^2+3*y^2) := by ring
      _ = _ := by rw [ha,hx]; ring
  nlinarith only [norm, bound, sq_nonneg (a*x+3*b*y), sq_pos_of_pos hp]
theorem zz44 {p : ℕ} (hp : p.Prime) {a b x y : ℤ}
    (ha : a^2 + 3*b^2 = (p:ℤ)) (hx : x^2 + 3*y^2 = (p:ℤ)) : a^2 = x^2 := by
  have pos : (0:ℤ) < p := by exact_mod_cast hp.pos
  have prod : (p:ℤ) ∣ (a*y-x*b)*(a*y+x*b) := by
    refine ⟨y^2-b^2, ?_⟩
    linear_combination y^2*ha - b^2*hx
  have eq : (a*y)^2 = (x*b)^2 := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd prod with minus | plus
    · rw [sub_eq_zero.mp (wedge_zero pos ha hx minus)]
    · have hneg : a^2 + 3*(-b)^2 = (p:ℤ) := by simpa using ha
      have hd : (p:ℤ) ∣ a*y-x*(-b) := by simpa using plus
      rw [sub_eq_zero.mp (wedge_zero pos hneg hx hd)]
      ring
  apply mul_left_cancel₀ pos.ne'
  linear_combination 3*eq + x^2*ha - a^2*hx
theorem zz6g {p : ℕ} (hp : p.Prime) {A B C x y : ℤ}
    (hn : A^2+B^2+C^2-A*B-B*C-C*A = (p:ℤ)) (he : Even (B-C))
    (hx : x^2+3*y^2 = (p:ℤ)) : (2*A-B-C)^2 = 4*x^2 := by
  obtain ⟨b, hb⟩ := he
  have hB : B = C+2*b := by omega
  subst B
  have ha : (A-C-b)^2 + 3*b^2 = (p:ℤ) := by linear_combination hn
  have hs := zz44 hp ha hx
  linear_combination 4*hs
end DombCM
end

section
namespace DombCM
open SunTeich A006077CM Finset
variable {p u : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
private theorem zzad {A B C x y : ℤ} (hp : p.Prime) (hn : A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ))
    (he : Even (B-C)) (rep : x^2+3*y^2=(p:ℤ)) (z : (ZMod (p^2))) (hz : z^2+z+1=0)
    (nil : ((A:(ZMod (p^2)))+(B:(ZMod (p^2)))*z+(C:(ZMod (p^2)))*z^2)^2=0) :
    ((A:(ZMod (p^2)))+(B:(ZMod (p^2)))*z^2+(C:(ZMod (p^2)))*z)^2 = 4*(x:(ZMod (p^2)))^2-2*(p:(ZMod (p^2))) := by
  obtain ⟨sum,prod⟩ := zzch z (A:(ZMod (p^2))) (B:(ZMod (p^2))) (C:(ZMod (p^2))) hz
  have tr := congrArg (Int.castRingHom (ZMod (p^2))) (zz6g hp hn he rep)
  have norm := congrArg (Int.castRingHom (ZMod (p^2))) hn
  simp only [map_pow,map_mul,map_sub,map_add,map_ofNat,map_natCast] at tr norm
  change (2*(A:(ZMod (p^2)))-B-C)^2=4*(x:(ZMod (p^2)))^2 at tr
  change (A:(ZMod (p^2)))^2+B^2+C^2-A*B-B*C-C*A=(p:(ZMod (p^2))) at norm
  rw [←sum] at tr
  linear_combination tr - nil - 2*prod - 2*norm
private theorem with_root (hp : p.Prime) (hs : p=3*u+1) (x y : ℤ) (rep : x^2+3*y^2=(p:ℤ))
    (r : ZMod p) (hr : r^3=1) (hne : r≠1) (ht : (4:ZMod p)^u=1 ∨ (4:ZMod p)^u=r) :
    teich ((4:ZMod p)^u) * ((2*u).choose u : (ZMod (p^2)))^2 = 4*(x:(ZMod (p^2)))^2-2*(p:(ZMod (p^2))) := by
  let A : ℤ := count p u 1
  let B : ℤ := count p u r
  let C : ℤ := count p u (r^2)
  let z := teich r
  obtain ⟨hc,hq⟩ := zz6k hr hne
  have hc' : z^3=1 := hc
  have four : z^4=z := by rw [pow_succ z 3,hc',one_mul]
  have nil : ((A:(ZMod (p^2)))+B*z+C*z^2)^2=0 := by
    apply zz3a
    have pv := zz5r hs r hr hne id rfl
    have ss := primary_sum hp hs
    simp only [id_eq,weight,mul_pow,mul_one] at pv
    rw [ss] at pv
    simpa [A,B,C,z,teich_pow] using pv.symm
  have jac : (A:(ZMod (p^2)))+B*z^2+C*z = -((2*u).choose u:(ZMod (p^2))) := by
    have v := zz5r hs r hr hne (fun w => teich w^2) (by simp)
    have e : ∀ t : ZMod p, teich (weight u t)^2 = teich (t*(1-t))^(2*u) := by
      intro t
      simp only [weight,teich_pow,←pow_mul,Nat.mul_comm]
    simp_rw [e] at v
    rw [zzc1 hp hs] at v
    simpa only [A,B,C,z,Int.cast_natCast,teich_one,one_pow,mul_one,teich_pow,←pow_mul,
      (show 2*2=4 by decide),four] using v.symm
  have norm := color_norm hp hs r hr hne
  change A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ) at norm
  obtain ⟨_,_,s1,_⟩ := zz2t hr hne
  rcases ht with t|t
  · have be : Even B := by exact (Int.even_coe_nat _).mpr <| color_even (u:=u) r (by simpa only [t,one_mul] using hne)
    have ce : Even C := by exact (Int.even_coe_nat _).mpr <| color_even (p:=p) (u:=u) (r^2) (by simpa only [t,one_mul] using s1)
    have a := zzad hp norm (be.sub ce) rep z hq nil
    rw [t,teich_one,one_mul,←neg_sq ((2*u).choose u:(ZMod (p^2))),←jac]
    exact a
  · have ae : Even A := by exact (Int.even_coe_nat _).mpr <| color_even (u:=u) (1:ZMod p) (by simpa only [t,mul_one] using hne)
    have be : Even B := by
      exact (Int.even_coe_nat _).mpr <| color_even (u:=u) r (by simpa only [t,←pow_two] using s1)
    have hnorm : C^2+A^2+B^2-C*A-A*B-B*C=(p:ℤ) := by linear_combination norm
    have rotate : z*((A:(ZMod (p^2)))+B*z+C*z^2)=(C:(ZMod (p^2)))+A*z+B*z^2 := by linear_combination (C:(ZMod (p^2)))*hc'
    have rotate' : z^2*((A:(ZMod (p^2)))+B*z^2+C*z)=(C:(ZMod (p^2)))+A*z^2+B*z := by
      linear_combination (C:(ZMod (p^2)))*hc' + (B:(ZMod (p^2)))*four
    have ni : ((C:(ZMod (p^2)))+A*z+B*z^2)^2=0 := by rw [←rotate,mul_pow,nil,mul_zero]
    have a := zzad hp hnorm (ae.sub be) rep z hq ni
    rw [←rotate',jac,mul_pow,←pow_mul,(show 2*2=4 by decide),four,neg_sq] at a
    rwa [t]
theorem cm_scalar_sq (hp : p.Prime) (hs : p=3*u+1) (x y : ℤ) (rep : x^2+3*y^2=(p:ℤ)) :
    teich ((4:ZMod p)^u) * ((2*u).choose u : (ZMod (p^2)))^2 = 4*(x:(ZMod (p^2)))^2-2*(p:(ZMod (p^2))) := by
  by_cases t : (4:ZMod p)^u=1
  · obtain ⟨r,hr,hne⟩ := exists_root u hs
    exact with_root hp hs x y rep r hr hne (Or.inl t)
  · have pos := hp.one_lt
    have fourNe : (4:ZMod p)≠0 := by
      intro eq
      have dvd := (ZMod.natCast_eq_zero_iff 4 p).mp eq
      have div : p ∣ 2 := hp.dvd_of_dvd_pow (n:=2) (by simpa using dvd)
      have le := Nat.le_of_dvd (by decide : 0<2) div
      omega
    have cube : ((4:ZMod p)^u)^3=1 := by rw [←pow_mul,show u*3=p-1 by omega,ZMod.pow_card_sub_one_eq_one fourNe]
    exact with_root hp hs x y rep _ cube t (Or.inr rfl)
end DombCM
end

section
namespace SplitDomb
open Finset
private theorem zz7a (r k j : ℕ) :
    (fwdDiff 1)^[k] (fun t : ℕ => (t.choose r:ℤ)) j =
    if k≤r then (j.choose (r-k):ℤ) else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (fwdDiff 1)^[k] (fun t : ℕ => (t.choose r:ℤ)) (j+1) -
      (fwdDiff 1)^[k] (fun t : ℕ => (t.choose r:ℤ)) j = _
    rw [ih,ih]
    rcases lt_trichotomy k r with hk | rfl | hk
    · simp only [if_pos hk.le, if_pos (by omega : k+1 ≤ r)]
      rw [show r-k = (r-(k+1))+1 by omega, Nat.choose_succ_succ']
      push_cast
      ring
    · simp
    · simp [show ¬k ≤ r by omega, show ¬k+1 ≤ r by omega]
theorem shift_choose (r k j : ℕ) :
    ∑ t ∈ range (k+1), (k.choose t:ℤ)*(-1)^(k-t)*((j+t).choose r:ℤ) =
      if k≤r then (j.choose (r-k):ℤ) else 0 := by
  have eq := zz7a r k j
  rw [fwdDiff_iter_eq_sum_shift] at eq
  simpa [smul_eq_mul,mul_comm] using eq
theorem zzbe {R : Type*} [CommRing R] (w : ℕ → R) (s : Finset ℕ) (k : ℕ) :
    ∑ t ∈ range (k+1), (k.choose t:R)*(-1)^(k-t)*(∑ j ∈ s, w j*((j+t).choose (3*j):R)) =
      ∑ j ∈ s, w j*(if k≤3*j then (j.choose (3*j-k):R) else 0) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have he := congrArg (Int.castRingHom R) (shift_choose (3*j) k j)
  by_cases hc : k ≤ 3*j <;> simp only [hc, if_true, if_false, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, map_zero] at he ⊢ <;> rw [←he,mul_sum] <;> apply sum_congr rfl <;> intro t _ <;> ring
end SplitDomb
end

section
namespace DombWZ
private def lBack (N k : ℚ) : ℚ := (N-k)^3 / (2*N^2*(2*(N-k)-1))
private def lStep (N k : ℚ) : ℚ := (2*k+1)*(N-k)^3 / ((k+1)^3*(2*(N-k)-1))
private def lCert (N k : ℚ) : ℚ :=
  k^3*(4*k^3-18*k^2*N+6*k^2+26*k*N^2-15*k*N-12*N^3+10*N^2) /
  (N^2*(2*(N-k)-1))
private def rBack (N k : ℚ) : ℚ := (N-2*k)/(4*(N+k))
private def rStep (N k : ℚ) : ℚ := (2*k+1)*(N+k+1)*(N-2*k)*(N-2*k-1)/(8*(k+1)^4)
private def rCert (N k : ℚ) : ℚ := -12*k^4*(3*N-2)/((k+N)*(k+N-1))
private theorem odd_ne (a b : ℕ) : 2 * ((a : ℚ) - b) - 1 ≠ 0 := by
  exact_mod_cast (show 2 * ((a : ℤ) - b) - 1 ≠ 0 by omega)
theorem l_identity (n k : ℕ) :
    let N : ℚ := n + 2
    let K : ℚ := k
    N^3 - 2*(2*N-1)*(5*N*(N-1)+2)*lBack N K +
      64*(N-1)^3*lBack (N-1) K*lBack N K =
      lCert N (K+1)*lStep N K - lCert N K := by
  dsimp only
  have a : (2:ℚ)*((n+2:ℕ)- (k:ℚ))-1 ≠ 0 := odd_ne (n+2) k
  have b : (2:ℚ)*((n+1:ℕ)- (k:ℚ))-1 ≠ 0 := odd_ne (n+1) k
  push_cast at a b
  have c : (2:ℚ)*((n+2)-(k+1))-1 ≠ 0 := by convert b using 1; ring
  have e : (2:ℚ)*((n+2)-1-k)-1 ≠ 0 := by convert b using 1; ring
  have n0 : (n:ℚ)+2 ≠ 0 := by positivity
  have n1 : (n:ℚ)+2-1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) n]
  have k1 : (k:ℚ)+1 ≠ 0 := by positivity
  unfold lBack lStep lCert
  field_simp [a, b, c, e, n0, n1, k1]
  ring
theorem r_identity (n k : ℕ) :
    let N : ℚ := n + 2
    let K : ℚ := k
    N^3 - 2*(2*N-1)*(5*N*(N-1)+2)*rBack N K +
      64*(N-1)^3*rBack (N-1) K*rBack N K =
      rCert N (K+1)*rStep N K - rCert N K := by
  dsimp only
  have n0 : (n:ℚ)+2+k ≠ 0 := by positivity
  have n1 : (n:ℚ)+2-1+k ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) k]
  have k0 : (k:ℚ)+(n+2) ≠ 0 := by positivity
  have k1 : (k:ℚ)+(n+2)-1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) k]
  have k2 : (k:ℚ)+1+(n+2) ≠ 0 := by positivity
  have k3 : (k:ℚ)+1+(n+2)-1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) k]
  have k4 : (k:ℚ)+1 ≠ 0 := by positivity
  unfold rBack rStep rCert
  field_simp [n0,n1,k0,k1,k2,k3,k4]
  ring
end DombWZ
end

section
namespace DombWZ
private def dombTerm (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((2*n-2*k).choose (n-k) : ℚ) * ((2*k).choose k : ℚ)
theorem domb_zero {n k : ℕ} (h : n < k) : dombTerm n k = 0 := by
  simp [dombTerm, Nat.choose_eq_zero_of_lt h]
private def fac (k : ℕ) : ℚ := (k.factorial : ℚ)
private def core (k : ℕ) : ℚ := (k.centralBinom : ℚ) / fac k ^ 2
private theorem fac_ne (k : ℕ) : fac k ≠ 0 := by
  unfold fac
  exact_mod_cast Nat.factorial_ne_zero k
private theorem fac_succ (k : ℕ) : fac (k+1) = ((k:ℚ)+1) * fac k := by
  simp [fac, Nat.factorial_succ]
private theorem core_succ (k : ℕ) :
    core (k+1) = (2*(2*(k:ℚ)+1)/((k:ℚ)+1)^3) * core k := by
  have eq : ((k:ℚ)+1)*((k+1).centralBinom:ℚ) =
      2*(2*(k:ℚ)+1)*(k.centralBinom:ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have cent : ((k+1).centralBinom:ℚ) =
      2*(2*(k:ℚ)+1)*(k.centralBinom:ℚ)/((k:ℚ)+1) :=
    (eq_div_iff (by positivity)).2 (by rw [mul_comm]; exact eq)
  rw [core, core, fac_succ, cent]
  field_simp [fac_ne, show (k:ℚ)+1≠0 by positivity]
private theorem domb_at (k t : ℕ) :
    dombTerm (k+t) k = fac (k+t)^2 * core k * core t := by
  have eq := Nat.choose_mul_factorial_mul_factorial (show k ≤ k+t by omega)
  rw [show k+t-k=t by omega] at eq
  have choose : ((k+t).choose k:ℚ) = fac (k+t)/(fac k * fac t) := by
    apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
    simpa [fac, mul_assoc] using congrArg (fun x : ℕ => (x:ℚ)) eq
  unfold dombTerm core
  rw [choose, show 2*(k+t)-2*k=2*t by omega, show k+t-k=t by omega]
  change _ = _ * ((2*k).choose k / fac k^2) * ((2*t).choose t / fac t^2)
  ring
theorem domb_back (n k : ℕ) :
    dombTerm n k = lBack ((n:ℚ)+1) k * dombTerm (n+1) k := by
  by_cases h : k ≤ n
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [domb_at, show k+t+1=k+(t+1) by omega, domb_at, core_succ, ← Nat.add_assoc, fac_succ]
    unfold lBack
    push_cast
    rw [show (k:ℚ)+t+1-k=t+1 by ring]
    rw [show (2:ℚ)*(t+1)-1=2*t+1 by ring]
    have den : (2:ℚ)*t+1 ≠ 0 := by positivity
    field_simp [den, show (k:ℚ)+t+1≠0 by positivity, show (t:ℚ)+1≠0 by positivity]
  · rw [domb_zero (by omega)]
    by_cases b : n+1<k
    · rw [domb_zero b, mul_zero]
    · obtain rfl : k=n+1 := by omega
      simp [lBack]
theorem domb_step (n k : ℕ) :
    dombTerm n (k+1) = lStep n k * dombTerm n k := by
  by_cases h : k+1 ≤ n
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [domb_at, show k+1+t=k+(t+1) by omega, domb_at, core_succ k, core_succ t]
    unfold lStep
    push_cast
    rw [show (k:ℚ)+(t+1)-k=t+1 by ring]
    rw [show (2:ℚ)*(t+1)-1=2*t+1 by ring]
    have den : (2:ℚ)*t+1 ≠ 0 := by positivity
    field_simp [den, show (k:ℚ)+1≠0 by positivity, show (t:ℚ)+1≠0 by positivity]
  · rw [domb_zero (by omega)]
    by_cases b : n<k
    · rw [domb_zero b, mul_zero]
    · obtain rfl : k=n := by omega
      simp [lStep]
end DombWZ
end

section
namespace HankelInert
private abbrev transformWeight (j : ℕ) : ℕ := (2 * j).choose j ^ 2 * (3 * j).choose j
theorem zz0m {p j : ℕ} (hp : p.Prime) (hj : j < p) (h : p ≤ 2 * j) :
    p ^ 2 ∣ transformWeight j := by
  have dvd : p ∣ (2 * j).choose j := hp.dvd_choose hj (by omega) h
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dvd 2) _
theorem zz10 {p j : ℕ} (hp : p.Prime) (lo : 2 * j < p) (hi : p ≤ 3 * j) :
    p ∣ transformWeight j := by
  have dvd : p ∣ (3 * j).choose j := hp.dvd_choose (by omega) (by omega) hi
  exact dvd_mul_of_dvd_right dvd _
end HankelInert
end

section
namespace DombWZ
open HankelInert
private def sunTerm (N k : ℕ) : ℚ :=
  (4 : ℚ) ^ (N - 2*k) * (transformWeight k : ℚ) * ((N+k).choose (3*k) : ℚ)
theorem sun_zero {N k : ℕ} (h : N < 2*k) : sunTerm N k = 0 := by
  simp [sunTerm, Nat.choose_eq_zero_of_lt (show N+k < 3*k by omega)]
private def F (k : ℕ) : ℚ := (k.factorial : ℚ)
private theorem F_ne (k : ℕ) : F k ≠ 0 := by
  unfold F
  exact_mod_cast Nat.factorial_ne_zero k
private theorem F_succ (k : ℕ) : F (k+1) = (k+1 : ℚ) * F k := by
  simp [F, Nat.factorial_succ]
private theorem chooseF (k t : ℕ) : ((k+t).choose k : ℚ) = F (k+t) / (F k * F t) := by
  have eq := Nat.choose_mul_factorial_mul_factorial (show k ≤ k+t by omega)
  rw [show k+t-k=t by omega] at eq
  apply (eq_div_iff (mul_ne_zero (F_ne _) (F_ne _))).2
  simpa [F, mul_assoc] using congrArg (fun m : ℕ => (m : ℚ)) eq
private theorem sun_at (k t : ℕ) : sunTerm (2*k+t) k =
    (4 : ℚ)^t * F (2*k) * F (3*k+t) / (F k ^ 5 * F t) := by
  unfold sunTerm transformWeight
  rw [show 2*k+t-2*k=t by omega, show 2*k+t+k=3*k+t by omega]
  push_cast
  rw [show (2*k).choose k = (k+k).choose k by congr 1; omega,
      show (3*k).choose k = (k+2*k).choose k by congr 1; omega,
      chooseF k k, chooseF k (2*k), chooseF (3*k) t,
      show k+k=2*k by omega, show k+2*k=3*k by omega]
  field_simp [F_ne]
theorem sun_back (N k : ℕ) : sunTerm N k =
    ((N : ℚ)+1-2*k) / (4*((N : ℚ)+1+k)) * sunTerm (N+1) k := by
  by_cases active : 2*k ≤ N
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le active
    rw [show 2*k+t+1=2*k+(t+1) by omega, sun_at k t, sun_at k (t+1),
      show 3*k+(t+1)=(3*k+t)+1 by omega, F_succ (3*k+t), F_succ t, pow_succ]
    push_cast
    have nz : 4 * (2*(k : ℚ)+t+1+k) ≠ 0 := by positivity
    field_simp [nz, F_ne]
    ring
  · rw [sun_zero (by omega)]
    by_cases before : N+1<2*k
    · rw [sun_zero before, mul_zero]
    · have edge : (N : ℚ)+1=2*k := by exact_mod_cast (show N+1=2*k by omega)
      rw [edge, sub_self, zero_div, zero_mul]
theorem sun_step (N k : ℕ) : sunTerm N (k+1) =
    (2*(k : ℚ)+1)*((N : ℚ)+k+1)*((N : ℚ)-2*k)*((N : ℚ)-2*k-1) /
      (8*((k : ℚ)+1)^4) * sunTerm N k := by
  by_cases active : 2*(k+1) ≤ N
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le active
    rw [sun_at (k+1) t, show 2*(k+1)+t=2*k+(t+2) by omega, sun_at k (t+2),
      show 2*(k+1)=2*k+1+1 by omega, show 3*(k+1)+t=(3*k+(t+2))+1 by omega,
      F_succ (2*k+1), F_succ (2*k), F_succ (3*k+(t+2)), F_succ k, F_succ (t+1), F_succ t,
      pow_add (4 : ℚ) t 2]
    push_cast
    field_simp [F_ne, show (k : ℚ)+1≠0 by positivity, show (t : ℚ)+1≠0 by positivity,
      show (t : ℚ)+1+1≠0 by positivity]
    ring
  · rw [sun_zero (by omega)]
    by_cases before : N<2*k
    · rw [sun_zero before, mul_zero]
    · have edge : (N : ℚ) = 2*k ∨ (N : ℚ) = 2*k+1 := by
        rcases (show N=2*k ∨ N=2*k+1 by omega) with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      rcases edge with edge | edge <;> rw [edge] <;> ring
end DombWZ
end

section
namespace DombWZ
open Finset
private def row (T : ℕ → ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ range (n+1), T n k
private theorem row_pad (T : ℕ → ℕ → ℚ) (support : ∀ {n k}, n<k → T n k=0)
    (n m : ℕ) (hm : n < m) : row T n = ∑ k ∈ range m, T n k := by
  unfold row
  apply sum_subset (range_subset_range.mpr hm)
  intro k _ hout
  apply support
  simpa using hout
theorem zz6z (T : ℕ → ℕ → ℚ) (B S R : ℚ → ℚ → ℚ)
    (back : ∀ n k : ℕ, T n k = B ((n:ℚ)+1) k * T (n+1) k)
    (step : ∀ n k : ℕ, T n (k+1) = S n k * T n k)
    (support : ∀ {n k : ℕ}, n<k → T n k=0)
    (initial : ∀ n : ℕ, R ((n:ℚ)+2) 0=0)
    (cert : ∀ n k : ℕ, let N : ℚ := n+2; let K : ℚ := k
      N^3 - 2*(2*N-1)*(5*N*(N-1)+2)*B N K + 64*(N-1)^3*B (N-1) K*B N K =
        R N (K+1)*S N K - R N K) (n : ℕ) :
    ((n:ℚ)+2)^3 * row T (n+2) - 2*(2*((n:ℚ)+2)-1)*(5*((n:ℚ)+2)*((n:ℚ)+2-1)+2) * row T (n+1) +
      64*((n:ℚ)+2-1)^3 * row T n = 0 := by
  let N : ℚ := n+2
  let G (k : ℕ) := R N k * T (n+2) k
  have single (k : ℕ) : N^3*T (n+2) k - 2*(2*N-1)*(5*N*(N-1)+2)*T (n+1) k +
      64*(N-1)^3*T n k = G (k+1)-G k := by
    have b1 : T (n+1) k = B N k * T (n+2) k := by
      have eq : (((n+1 : ℕ) : ℚ)+1) = N := by simp [N]; ring
      rw [back (n+1) k, eq]
    have b0 : T n k = B (N-1) k * T (n+1) k := by
      rw [show N-1=(n:ℚ)+1 by dsimp [N]; ring, ← back]
    have st : T (n+2) (k+1)=S N k*T (n+2) k := by simpa [N] using step (n+2) k
    unfold G
    rw [b0,b1,st]
    push_cast
    have h := cert n k
    change N^3 - 2*(2*N-1)*(5*N*(N-1)+2)*B N k + 64*(N-1)^3*B (N-1) k*B N k =
      R N ((k:ℚ)+1)*S N k - R N k at h
    linear_combination T (n+2) k * h
  change N^3 * row T (n+2) - 2*(2*N-1)*(5*N*(N-1)+2)*row T (n+1) + 64*(N-1)^3*row T n=0
  rw [row_pad T support (n+2) (n+3) (by omega), row_pad T support (n+1) (n+3) (by omega),
    row_pad T support n (n+3) (by omega), mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  simp_rw [single]
  rw [sum_range_sub]
  simp [G, N, initial, support (show n+2<n+3 by omega)]
end DombWZ
end

section
namespace DombInert
open Finset OMA.S_oeis_a228289 HankelInert
private def SunIdentity : Prop := ∀ k : ℕ, domb k = ∑ j ∈ range (k / 2 + 1),
  (4 : ℤ) ^ (k - 2 * j) * (transformWeight j : ℤ) * ((k + j).choose (3 * j) : ℤ)
theorem zz8t (sun : SunIdentity) {p k : ℕ} (hp : 0 < p) (hk : k ≤ 2 * (p - 1)) :
    (4 : ℤ) ^ (2 * (p - 1) - k) * domb k = ∑ j ∈ range p,
      ((4 : ℤ) ^ (2 * (p - 1) - 2 * j) * (transformWeight j : ℤ)) *
        ((j + k).choose (3 * j) : ℤ) := by
  rw [sun k, mul_sum]
  let f (j : ℕ) : ℤ := (4 : ℤ) ^ (2 * (p - 1) - 2 * j) *
    (transformWeight j : ℤ) * ((j + k).choose (3 * j) : ℤ)
  trans ∑ j ∈ range (k / 2 + 1), f j
  · apply sum_congr rfl
    intro j hj
    have bound := mem_range.mp hj
    have exponents : 2 * (p - 1) - k + (k - 2 * j) = 2 * (p - 1) - 2 * j := by omega
    simp only [f, ← mul_assoc, ← pow_add, exponents, Nat.add_comm k j]
  · apply sum_subset (range_subset_range.mpr (by omega))
    intro j _ hj
    have bound : k / 2 + 1 ≤ j := by simpa using hj
    have vanish : (j + k).choose (3 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [f, vanish]
end DombInert
end

section
namespace DombWZ
open Finset HankelInert
theorem rows_equal : ∀ n, row dombTerm n = row sunTerm n := by
  refine Nat.twoStepInduction ?_ ?_ ?_
  · norm_num [row, Finset.sum_range_succ, dombTerm, sunTerm, transformWeight, Nat.choose]
  · norm_num [row, Finset.sum_range_succ, dombTerm, sunTerm, transformWeight, Nat.choose]
  intro n h₀ h₁
  have left := zz6z dombTerm lBack lStep lCert domb_back domb_step
    (fun h => domb_zero h) (by intro i; simp [lCert]) l_identity n
  have right := zz6z sunTerm rBack rStep rCert sun_back sun_step
    (fun h => sun_zero (by omega)) (by intro i; simp [rCert]) r_identity n
  rw [h₀, h₁] at left
  have nz : ((n:ℚ)+2)^3 ≠ 0 := by positivity
  apply mul_left_cancel₀ nz
  linarith only [left, right]
private theorem row_sun (n : ℕ) :
    row sunTerm n = ∑ k ∈ range (n/2+1), sunTerm n k := by
  unfold row
  symm
  apply sum_subset (range_subset_range.mpr (by omega))
  intro k _ hk
  have bound : n/2+1≤k := by simpa using hk
  exact sun_zero (by omega)
open OMA.S_oeis_a228289
theorem zza1 : DombInert.SunIdentity := by
  intro n
  have eq := rows_equal n
  rw [row_sun] at eq
  unfold domb
  exact_mod_cast (show
      (∑ k ∈ range (n+1), (n.choose k:ℚ)^2 * ((2*n-2*k).choose (n-k):ℚ) *
          ((2*k).choose k:ℚ)) =
       ∑ k ∈ range (n/2+1), (4:ℚ)^(n-2*k) * (transformWeight k:ℚ) *
         ((n+k).choose (3*k):ℚ) from eq)
end DombWZ
end

section
namespace SplitDomb
open Finset HankelInert OMA.S_oeis_a228289
private def v (p k : ℕ) : ℤ :=
  ∑ j ∈ range p, ((4:ℤ)^(2*(p-1)-2*j)*(transformWeight j:ℤ))*
    (if k≤3*j then (j.choose (3*j-k):ℤ) else 0)
theorem zzak {p k : ℕ} (hp : 0<p) (hk : k≤2*(p-1)) :
    ∑ t ∈ range (k+1), (k.choose t:ℤ)*(-1)^(k-t)*((4:ℤ)^(2*(p-1)-t)*domb t) = v p k := by
  unfold v
  rw [←zzbe]
  apply sum_congr rfl
  intro t ht
  rw [DombInert.zz8t DombWZ.zza1 hp (by have := mem_range.mp ht; omega)]
private theorem zza7 {p j : ℕ} (hp : p.Prime) (hj : j<p) (h : p≤3*j) :
    (p:ℤ) ∣ (transformWeight j:ℤ) := by
  by_cases he : p≤2*j
  · exact_mod_cast (dvd_pow_self p (by decide : (2:ℕ)≠0)).trans (zz0m hp hj he)
  exact_mod_cast zz10 hp (by omega) h
theorem tail_dvd {p k : ℕ} (hp : p.Prime) (hk : p≤k) : (p:ℤ) ∣ v p k := by
  apply Finset.dvd_sum
  intro j hj
  by_cases h : k≤3*j
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (zza7 hp (mem_range.mp hj) (by omega)) _) _
  simp [h]
theorem split_head {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
    (v p (p-1):ZMod p) = (4:ZMod p)^(2*(p-1)-2*u)*(transformWeight u:ℕ) := by
  have base : p-1=3*u := by omega
  unfold v
  rw [Int.cast_sum, Finset.sum_eq_single u]
  · simp [base]
  · intro j hj ne
    by_cases h : p-1 ≤ 3*j
    · have dv := zza7 hp (mem_range.mp hj) (by omega)
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (transformWeight j:ℤ) p).2 dv
      push_cast at hz ⊢
      simp [hz]
    · simp [h]
  · intro hu
    exact False.elim (hu (mem_range.mpr (by omega)))
end SplitDomb
end

section
namespace SplitDomb
open HankelInert
private theorem zz2i {p a b : ℕ} (hp : p.Prime) (hb : b ≤ a) (ha : a<p) :
    ¬p ∣ a.choose b := by
  intro dv
  have prod := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv b.factorial) (a-b).factorial
  rw [Nat.choose_mul_factorial_mul_factorial hb] at prod
  exact ha.not_ge (hp.dvd_factorial.mp prod)
private theorem four_prime {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) : ¬p ∣ 4 := by
  intro hd
  have le := Nat.le_of_dvd (by decide : 0<4) hd
  have := hp.two_le
  have p4 : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hp)
  omega
theorem zz3r {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
    (v p (p-1):ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [split_head hp split]
  have p4 : (4 : ZMod p) ≠ 0 := by
    exact_mod_cast fun (z : ((4:ℕ):ZMod p)=0) =>
      four_prime hp split ((ZMod.natCast_eq_zero_iff 4 p).mp z)
  apply mul_ne_zero (pow_ne_zero _ p4)
  apply mt (ZMod.natCast_eq_zero_iff _ p).mp
  intro hd
  rcases hp.dvd_mul.mp hd with a | b
  · exact zz2i (a:=2*u) (b:=u) hp (by omega) (by omega) (hp.dvd_of_dvd_pow a)
  · exact zz2i (a:=3*u) (b:=u) hp (by omega) (by omega) b
theorem head_unit {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
    IsUnit (v p (p-1):ZMod (p^2)) := by
  have nd : ¬ (p:ℤ) ∣ v p (p-1) := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (zz3r hp split)
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr nd).pow_left
theorem four_pow {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
    (4:ZMod (p^2))^(p*(p-1))=1 := by
  have hu := ZMod.isUnit_iff_coprime 4 (p^2) |>.mpr
    ((hp.coprime_iff_not_dvd.mpr (four_prime hp split)).symm.pow_right 2)
  obtain ⟨b, hb⟩ := hu
  have eq := congrArg (fun x : (ZMod (p^2))ˣ => (x:ZMod (p^2))) (ZMod.pow_totient b)
  rw [Units.val_pow_eq_pow_val, hb, Nat.totient_prime_pow hp (by decide)] at eq
  simpa using eq
end SplitDomb
end

section
namespace DombScalar
open HankelInert
private abbrev scaledWeight (p s : ℕ) : ℤ := (4:ℤ)^(2*(p-1)-2*s)*(transformWeight s:ℤ)
private theorem zz8o {p m s : ℕ} (hp : p.Prime) (hm : p=6*m+1) (hs : s<p)
    (lo : 3*m<s) : (p:ℤ)^2 ∣ scaledWeight p s := by
  have h : (p:ℤ)^2 ∣ (transformWeight s:ℤ) := by
    exact_mod_cast zz0m hp hs (by omega)
  exact dvd_mul_of_dvd_right h _
theorem weight_dvd {p m s : ℕ} (hp : p.Prime) (hm : p=6*m+1) (hs : s<p)
    (lo : 2*m<s) : (p:ℤ) ∣ scaledWeight p s := by
  by_cases h : 3*m<s
  · exact (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans (zz8o hp hm hs h)
  have div : (p:ℤ) ∣ (transformWeight s:ℤ) := by
    exact_mod_cast zz10 hp (by omega) (by omega)
  exact dvd_mul_of_dvd_right div _
theorem zz24 {p m s : ℕ} (hp : p.Prime) (hm : p=6*m+1) (hs : s<p)
    (lo : 3*m<s) : ((scaledWeight p s/(p:ℤ):ℤ):ZMod p) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  obtain ⟨k,hk⟩ := zz8o hp hm hs lo
  rw [hk, pow_two,mul_assoc,Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
  exact dvd_mul_right _ _
theorem zz2u {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) :
    (scaledWeight p (2*m):ZMod p)≠0 := by
  have e : p=3*(2*m)+1 := by omega
  have h := SplitDomb.zz3r hp e
  rw [SplitDomb.split_head hp e] at h
  simpa [scaledWeight] using h
end DombScalar
end

section
namespace DombScalar
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K]
private theorem zz1d {N A Q R : K[X]} (hA : A ≠ 0)
    (h : A * Q + R = N) (hr : R.degree < A.degree) : N / A = Q := by
  by_contra ne
  have decomp := EuclideanDomain.div_add_mod N A
  have e : A * (N/A - Q) = R - N % A := by linear_combination decomp - h
  have ge := Polynomial.degree_le_mul_left A (sub_ne_zero.mpr ne)
  rw [e] at ge
  exact (not_lt_of_ge ge) ((Polynomial.degree_sub_le _ _).trans_lt
    (max_lt hr (Polynomial.degree_mod_lt N hA)))
private theorem quotient_sub {A : K[X]} (hA : A ≠ 0) (F G : K[X]) :
    (F-G)/A = F/A-G/A := by
  apply zz1d hA (R := F % A - G % A)
  · linear_combination EuclideanDomain.div_add_mod F A - EuclideanDomain.div_add_mod G A
  · exact (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (Polynomial.degree_mod_lt _ hA) (Polynomial.degree_mod_lt _ hA))
theorem zz0y (A F B W : K[X]) (ha : 0 < A.natDegree)
    (hb : 0 < B.natDegree) (hw : W.natDegree < B.natDegree) :
    (W * F.comp B) / A.comp B = W * (F/A).comp B := by
  have hA := ne_zero_of_natDegree_gt ha
  have hn : 0 < (A.comp B).natDegree := by simpa [Polynomial.natDegree_comp] using Nat.mul_pos ha hb
  have hAB := ne_zero_of_natDegree_gt hn
  apply zz1d hAB (R := W * (F % A).comp B)
  · have e := congrArg (fun n : K[X] => n.comp B) (EuclideanDomain.div_add_mod F A)
    simp [Polynomial.add_comp, Polynomial.mul_comp] at e
    rw [←e]
    ring
  · by_cases hz : W * (F % A).comp B = 0
    · rw [hz, degree_zero, degree_eq_natDegree hAB]
      exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree hz, degree_eq_natDegree hAB, Nat.cast_lt]
    have hrem := Polynomial.natDegree_mod_lt F (Nat.ne_of_gt ha)
    have h1 : ((F % A).natDegree+1)*B.natDegree ≤ A.natDegree*B.natDegree :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (W * (F % A).comp B).natDegree ≤ W.natDegree + ((F % A).comp B).natDegree := Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_comp] at h2 ⊢
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
private noncomputable def cubic {R : Type*} [CommSemiring R] : R[X] := X^3 + X^2
theorem zz2g {R : Type*} [CommSemiring R] [Nontrivial R] : (cubic : R[X]).natDegree = 3 := by
  rw [cubic, natDegree_add_eq_left_of_natDegree_lt (by simp)]
  simp
theorem zz9t (A D : K[X]) (ha : 0 < A.natDegree) :
    (((D.comp cubic + X * (D.comp cubic).derivative) / A.comp cubic).eval 0) =
      (((D + 3 * X * D.derivative) / A).eval 0) := by
  let B : K[X] := cubic
  have hb : B.natDegree = 3 := zz2g
  have hn : 0 < (A.comp B).natDegree := by
    rw [Polynomial.natDegree_comp, hb]; omega
  have hAB := ne_zero_of_natDegree_gt hn
  have formula :
      D.comp B + X * (D.comp B).derivative =
        (D + 3*X*D.derivative).comp B - X^2 * D.derivative.comp B := by
    rw [Polynomial.derivative_comp]
    simp [Polynomial.add_comp, Polynomial.mul_comp, B, cubic]
    rw [show C (2 : K) = (2 : K[X]) by exact map_ofNat C 2]
    ring
  change ((_/ A.comp B).eval 0) = _
  rw [formula, quotient_sub hAB]
  have l := zz0y A (D+3*X*D.derivative) B 1 ha (by omega) (by simp [hb])
  have r := zz0y A D.derivative B (X^2) ha (by omega) (by simp [hb])
  simp only [one_mul] at l
  rw [l,r]
  simp [Polynomial.eval_comp, B, cubic]
end DombScalar
end

section
namespace DombScalar
open Polynomial Finset
open scoped Polynomial
private noncomputable def table {R : Type*} [Semiring R] (n : ℕ) (a : ℕ → R) : R[X] :=
  ∑ s ∈ range n, monomial s (a s)
theorem table_coeff {R : Type*} [Semiring R] (n : ℕ) (a : ℕ → R) (s : ℕ) :
    (table n a).coeff s = if s<n then a s else 0 := by
  classical
  simp [table,coeff_monomial]
theorem zzbu {R : Type*} [CommSemiring R] (s k : ℕ) :
    ((cubic:R[X])^s).coeff k = if k≤3*s then (s.choose (3*s-k):R) else 0 := by
  have eq : (cubic:R[X]) = (X+1)*X^2 := by unfold cubic; ring
  rw [eq,mul_pow,←pow_mul,coeff_mul_X_pow']
  by_cases lo : 2*s ≤ k
  · rw [if_pos lo,coeff_X_add_one_pow]
    by_cases hi : k≤3*s
    · rw [if_pos hi,←Nat.choose_symm (n:=s) (k:=k-2*s) (by omega)]
      congr 2; omega
    · simp [hi,Nat.choose_eq_zero_of_lt (by omega : s<k-2*s)]
  · simp [lo,show k≤3*s by omega,Nat.choose_eq_zero_of_lt (by omega : s<3*s-k)]
private noncomputable def lowPoly (p m : ℕ) : ℤ[X] :=
  table p (fun s => if s≤2*m then scaledWeight p s else 0)
private noncomputable def carryPoly (p m : ℕ) : ℤ[X] :=
  table p (fun s => if 2*m<s then scaledWeight p s/(p:ℤ) else 0)
private theorem coeff_full (p k : ℕ) :
    (((table p (scaledWeight p)).comp cubic).coeff k) = SplitDomb.v p k := by
  unfold table SplitDomb.v
  rw [Polynomial.sum_comp,finsetSum_coeff]
  apply sum_congr rfl
  intro s _
  rw [←C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,
      Polynomial.X_comp, coeff_C_mul,zzbu]
theorem zz23 {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) :
    lowPoly p m + C (p:ℤ) * carryPoly p m = table p (scaledWeight p) := by
  ext s
  simp only [lowPoly,carryPoly,coeff_add,coeff_C_mul,table_coeff]
  by_cases hs : s<p
  · simp only [hs,if_true]
    by_cases lo : s≤2*m
    · simp [lo]
    · simp [lo,lt_of_not_ge lo,Int.mul_ediv_cancel' (weight_dvd hp hm hs (by omega))]
  · simp [hs]
theorem zz5s {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) (k : ℕ) :
    ((lowPoly p m).comp cubic).coeff k + (p:ℤ)*((carryPoly p m).comp cubic).coeff k =
       SplitDomb.v p k := by
  rw [← coeff_full, ← zz23 hp hm, add_comp, mul_comp, C_comp, coeff_add,coeff_C_mul]
theorem low_degree (p m : ℕ) : (lowPoly p m).natDegree ≤ 2*m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro s hs
  simp [lowPoly,table_coeff,not_le.mpr hs]
theorem zzb8 {p m j : ℕ} (hp : p.Prime) (hm : p=6*m+1) (hj : 0<j) :
    (SplitDomb.v p (6*m+j))/(p:ℤ) = ((carryPoly p m).comp cubic).coeff (6*m+j) := by
  rw [←zz5s hp hm,coeff_eq_zero_of_natDegree_lt,zero_add,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
  rw [Polynomial.natDegree_comp,zz2g]
  have := low_degree p m
  omega
end DombScalar
end

section
namespace DombScalar
open Polynomial Finset
open scoped Polynomial
variable {K : Type*} [Field K]
private theorem zz5n {A N : K[X]} (ha : 0 < A.natDegree) {n : ℕ}
    (hn : N.natDegree ≤ A.natDegree+n) : (N/A).natDegree ≤ n := by
  have hA := ne_zero_of_natDegree_gt ha
  by_cases hq : N/A = 0
  · simp [hq]
  have hle := not_lt.mp (mt (Polynomial.div_eq_zero_iff hA).mpr hq)
  have h := Polynomial.degree_add_div hA hle
  have hN : N ≠ 0 := by rintro rfl; simp at hq
  rw [degree_eq_natDegree hA, degree_eq_natDegree hq, degree_eq_natDegree hN, ←Nat.cast_add] at h
  have e : A.natDegree + (N/A).natDegree = N.natDegree := Nat.cast_injective h
  omega
theorem zz0a (A N : K[X]) (ha : 0 < A.natDegree) {n : ℕ}
    (hn : N.natDegree ≤ A.natDegree+n) (G : PowerSeries K)
    (hg : (A.reverse : PowerSeries K) * G = 1) :
    (∑ j ∈ range (n+1), PowerSeries.coeff j G * N.coeff (A.natDegree+j)) =
      (N/A).eval 0 := by
  let d := A.natDegree
  have hq := zz5n ha hn
  have hr := natDegree_mod_lt N (Nat.ne_of_gt ha)
  have reflected := congrArg (reflect (d+n)) (EuclideanDomain.div_add_mod N A)
  rw [reflect_add, reflect_mul A (N/A) (F:=d) (by rfl) hq] at reflected
  have se := congrArg (fun P : K[X] => G*(P:PowerSeries K)) reflected
  have hg' : G * (reflect d A : PowerSeries K) = 1 := by simpa [mul_comm, d, reverse] using hg
  change G * (↑(reflect d A * reflect n (N/A) + reflect (d+n) (N % A)) : PowerSeries K) =
    G * (reflect (d+n) N : PowerSeries K) at se
  rw [Polynomial.coe_add,Polynomial.coe_mul,mul_add,←mul_assoc,hg',one_mul] at se
  have coef := congrArg (PowerSeries.coeff n) se
  simp only [map_add,Polynomial.coeff_coe,coeff_reflect,revAt_le (by rfl : n ≤ n),
    Nat.sub_self,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at coef
  have idx (j : ℕ) (hj : j ∈ range (n+1)) : revAt (d+n) (n-j) = d+j := by
    rw [revAt_le (by omega)]
    have := mem_range.mp hj
    omega
  have rem : (∑ j ∈ range (n+1), PowerSeries.coeff j G *
      (N % A).coeff (revAt (d+n) (n-j))) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [idx j hj, coeff_eq_zero_of_natDegree_lt (by dsimp [d]; omega), mul_zero]
  rw [rem,add_zero] at coef
  rw [←Polynomial.coeff_zero_eq_eval_zero]
  refine (Finset.sum_congr rfl fun j hj => ?_).trans coef.symm
  rw [idx j hj]
end DombScalar
end

section
namespace DombScalar
open Polynomial Finset
open scoped Polynomial
variable {K : Type*} [Field K]
private noncomputable def weight (c : K) (F : K[X]) : K[X] :=
  F + C c * (X * F.derivative)
private theorem zz67 (c : K) (F : K[X]) (k : ℕ) :
    (weight c F).coeff k = (1+c*k)*F.coeff k := by
  cases k with
  | zero => simp [weight]
  | succ k => simp [weight,coeff_X_mul,coeff_derivative]; ring
private theorem zz4q (c : K) (F : K[X]) : (weight c F).natDegree ≤ F.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [zz67, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
theorem zz4c {m : ℕ} (hm : 0 < m) (hchar : 6*(m:K)+1=0)
    (A D : K[X]) (ha : A.natDegree=2*m) (hd : D.natDegree ≤ 3*m)
    (G Q : PowerSeries K)
    (hG : ((A.comp cubic).reverse : PowerSeries K)*G = 1)
    (hQ : (A.reverse : PowerSeries K)*Q=1) :
    (∑ j ∈ range (6*m+1), (j:K) * PowerSeries.coeff j G * (D.comp cubic).coeff (6*m+j)) =
      ∑ r ∈ range (m+1), (3*(r:K)) * PowerSeries.coeff r Q * D.coeff (2*m+r) := by
  have ha' : 0 < A.natDegree := by omega
  have hac : (A.comp cubic).natDegree = 6*m := by
    rw [Polynomial.natDegree_comp, zz2g,ha]; omega
  have hdc : (D.comp cubic).natDegree ≤ 9*m := by
    rw [Polynomial.natDegree_comp,zz2g]; omega
  have h1 := zz0a (A.comp cubic) (weight 1 (D.comp cubic))
    (by omega) (n:=6*m) (by have := zz4q (1:K) (D.comp cubic); omega) G hG
  have h2 := zz0a A (weight 3 D) ha' (n:=m)
    (by have := zz4q (3:K) D; omega) Q hQ
  rw [hac] at h1
  rw [ha] at h2
  have he : ((weight 1 (D.comp cubic) / A.comp cubic).eval 0) = ((weight 3 D / A).eval 0) := by
    simpa [weight,mul_assoc,show C (3:K) = (3:K[X]) by exact map_ofNat C 3] using zz9t A D ha'
  rw [← h1, ← h2] at he
  calc
    _ = _ := ?_
    _ = _ := he
    _ = _ := ?_
  · apply sum_congr rfl
    intro j _
    rw [zz67]
    push_cast
    linear_combination -(PowerSeries.coeff j G * (D.comp cubic).coeff (6*m+j))*hchar
  · apply sum_congr rfl
    intro r _
    rw [zz67]
    push_cast
    linear_combination (PowerSeries.coeff r Q * D.coeff (2*m+r))*hchar
end DombScalar
end

section
namespace DombScalar
open Polynomial Finset
open scoped Polynomial
private theorem reversed_eq {K : Type*} [Field K] (F : K[X]) (d : ℕ) (hd : F.natDegree = d) :
    (F.reverse : PowerSeries K) = PowerSeries.mk
     (fun j => if j≤d then F.coeff (d-j) else 0) := by
  ext j
  rw [Polynomial.coeff_coe,coeff_reverse,PowerSeries.coeff_mk,hd]
  split_ifs with h
  · rw [revAt_le h]
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
private theorem zz60 {K : Type*} [Field K] (F : K[X]) (hF : F≠0) :
    ∃ G : PowerSeries K, (F.reverse : PowerSeries K) * G = 1 := by
  have hu : IsUnit (F.reverse : PowerSeries K) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe, coeff_zero_reverse,
      isUnit_iff_ne_zero, Ne, leadingCoeff_eq_zero]
    exact hF
  obtain ⟨u,e⟩ := hu
  exact ⟨↑u⁻¹, by rw [←e]; exact u.mul_inv⟩
theorem zz2k {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) :
    ∃ G Q : PowerSeries (ZMod p),
    PowerSeries.mk (fun j => if j≤6*m then (SplitDomb.v p (6*m-j):ZMod p) else 0) * G = 1 ∧
    PowerSeries.mk (fun j => if j≤2*m then (scaledWeight p (2*m-j):ZMod p) else 0) * Q = 1 ∧
    (∑ j ∈ range (6*m+1), (j:ZMod p)*PowerSeries.coeff j G *
      ((SplitDomb.v p (6*m+j)/(p:ℤ):ℤ):ZMod p)) =
    ∑ r ∈ range (m+1), (3*(r:ZMod p)) * PowerSeries.coeff r Q *
      ((scaledWeight p (2*m+r)/(p:ℤ):ℤ):ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let A := (lowPoly p m).map f
  let D := (carryPoly p m).map f
  have pos : 0 < m := by have := hp.two_le; omega
  have coeffA (s : ℕ) (hs : s ≤ 2*m) : A.coeff s = (scaledWeight p s:ZMod p) := by
    simp [A,lowPoly,table_coeff,hs,show s<p by omega,f]
  have ha : A.natDegree = 2*m := by
    apply Nat.le_antisymm (Polynomial.natDegree_map_le.trans (low_degree p m))
    apply le_natDegree_of_ne_zero
    rw [coeffA _ le_rfl]
    exact zz2u hp hm
  have hd : D.natDegree ≤ 3*m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro s hs
    by_cases sp : s<p
    · simpa [D,carryPoly,table_coeff,sp,show 2*m<s by omega,f]
        using zz24 hp hm sp hs
    · simp [D,carryPoly,table_coeff,sp,f]
  have hac : (A.comp cubic).natDegree = 6*m := by rw [Polynomial.natDegree_comp,zz2g,ha]; omega
  have mapped (T : ℤ[X]) (s : ℕ) : ((T.map f).comp cubic).coeff s =
      (((T.comp cubic).coeff s:ℤ):ZMod p) := by
    rw [←show ((cubic:ℤ[X]).map f) = cubic by simp [cubic],
        ←Polynomial.map_comp,Polynomial.coeff_map]
    rfl
  have coeffAc (s : ℕ) : (A.comp cubic).coeff s = (SplitDomb.v p s:ZMod p) := by
    rw [mapped (lowPoly p m),← zz5s hp hm]
    simp
  obtain ⟨Q,hQ⟩ := zz60 A (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree))
  obtain ⟨G,hG⟩ := zz60 (A.comp cubic) (ne_zero_of_natDegree_gt (by omega : 0 < (A.comp cubic).natDegree))
  refine ⟨G,Q,?_,?_,?_⟩
  · simpa [reversed_eq (A.comp cubic) _ hac,coeffAc] using hG
  · rw [reversed_eq A _ ha] at hQ
    simpa [coeffA _ (Nat.sub_le _ _)] using hQ
  · have hc : 6*(m:ZMod p)+1=0 := by
      exact_mod_cast (show ((6*m+1:ℕ):ZMod p)=0 by rw [←hm]; exact ZMod.natCast_self _)
    have eq := zz4c pos hc A D ha hd G Q hG hQ
    calc
      _ = _ := ?_
      _ = _ := eq
      _ = _ := ?_
    · apply sum_congr rfl
      intro j _
      by_cases h : j=0
      · simp [h]
      · rw [zzb8 hp hm (Nat.pos_of_ne_zero h),mapped (carryPoly p m)]
    · apply sum_congr rfl
      intro r hr
      have h := mem_range.mp hr
      by_cases hz : r=0
      · simp [hz]
      · simp [D,carryPoly,table_coeff,show 2*m+r<p by omega,show 2*m<2*m+r by omega,f]
end DombScalar
end

section
noncomputable section
namespace DombNorm
open Polynomial
variable {K : Type*} [Field K]
private def centered (d : ℕ) (k : K[X]) : K[X] := X*k.derivative - (d:K[X])*k
private def traceQuot (h k : K[X]) (d : ℕ) : K := ((centered d k / h).eval 0)
theorem zz13 (d : ℕ) (k : K[X]) (n : ℕ) :
    (centered d k).coeff n = ((n:K)-d)*k.coeff n := by
  rw [centered, coeff_sub, ← C_eq_natCast, coeff_C_mul]
  cases n with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
private theorem zzby (f : K[X]) (hf : f ≠ 0) :
    (centered f.natDegree f).degree < f.degree := by
  rw [degree_eq_natDegree hf,degree_lt_iff_coeff_zero]
  intro n hn
  by_cases eq : n=f.natDegree
  · simp [zz13,eq]
  · rw [zz13, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree<n),mul_zero]
private theorem zz30 {f g q r : K[X]} (hg : g ≠ 0) (eq : f=g*q+r)
    (lt : r.degree<g.degree) : f/g=q := by
  have e := EuclideanDomain.div_add_mod f g
  by_contra ne
  have diff : g * (f/g-q) = r - f%g := by linear_combination e + eq
  have bound := degree_le_mul_left g (sub_ne_zero.mpr ne)
  rw [diff] at bound
  have bad := (degree_sub_le r (f%g)).trans_lt (max_lt_iff.mpr ⟨lt, degree_mod_lt _ hg⟩)
  exact (not_lt_of_ge bound) bad
private theorem comp_ne {h φ : K[X]} (hh : h≠0) (hc : φ.natDegree≠0) : h.comp φ≠0 := by
  rw [Ne,comp_eq_zero_iff]
  rintro (q|⟨_,q⟩)
  · exact hh q
  · exact hc (by rw [q,natDegree_C])
private theorem zz25 (h φ r a : K[X]) (hc : φ.natDegree≠0) (hr : r.degree<h.degree)
    (ha : a.degree<φ.degree) :
    (a*r.comp φ).degree<(h.comp φ).degree := by
  have hh : h ≠ 0 := by intro eq; simp [eq] at hr
  by_cases ra : r=0 ∨ a=0
  · have nz := comp_ne hh hc
    rcases ra with e|e <;> simp [e, degree_eq_natDegree nz]
  · push Not at ra
    apply degree_lt_degree
    rw [natDegree_comp]
    calc
      _ ≤ a.natDegree + (r.comp φ).natDegree := natDegree_mul_le
      _ ≤ (φ.natDegree-1)+(h.natDegree-1)*φ.natDegree := by
        rw [natDegree_comp]
        exact Nat.add_le_add (by have := natDegree_lt_natDegree ra.2 ha; omega)
          (Nat.mul_le_mul_right _ (by have := natDegree_lt_natDegree ra.1 hr; omega))
      _ < _ := by
        have hd := natDegree_lt_natDegree ra.1 hr
        have id : (h.natDegree-1+1)*φ.natDegree = h.natDegree*φ.natDegree := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.add_mul,one_mul] at id
        omega
theorem zz27 (h k φ : K[X]) (d : ℕ) (hh : h≠0) (hφ : φ.natDegree≠0) (h0 : φ.eval 0=0) :
    traceQuot (h.comp φ) (k.comp φ) (d*φ.natDegree) =
      (φ.natDegree:K)*traceQuot h k d := by
  let r := φ.natDegree
  let n := centered d k
  let δ := centered r φ
  have hδ := zzby φ (by intro e; simp [e] at hφ)
  have hp := zz25 h φ (k.derivative%h) δ hφ (degree_mod_lt _ hh) hδ
  have hC : ((r:K[X])).degree<φ.degree := by
    exact (degree_natCast_le r).trans_lt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hφ))
  have hq := zz25 h φ (n%h) (r:K[X]) hφ (degree_mod_lt _ hh) hC
  have e1 := congrArg (fun f:K[X] => f.comp φ) (EuclideanDomain.div_add_mod n h)
  have e2 := congrArg (fun f:K[X] => f.comp φ) (EuclideanDomain.div_add_mod k.derivative h)
  simp only [mul_comp,add_comp] at e1 e2
  have ee : centered (d*r) (k.comp φ) = (r:K[X])*n.comp φ + δ*k.derivative.comp φ := by
    simp only [centered,n,δ,derivative_comp,sub_comp,mul_comp,X_comp,natCast_comp,Nat.cast_mul]
    ring
  rw [traceQuot,zz30 (comp_ne hh hφ) (q:=(r:K[X])*(n/h).comp φ+δ*(k.derivative/h).comp φ)
    (r:=(r:K[X])*(n%h).comp φ+δ*(k.derivative%h).comp φ) (by
        rw [ee,← e1,← e2]
        ring) ((degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨hq,hp⟩))]
  simp [δ,centered,traceQuot,n,r,eval_comp,h0]
private theorem zz3f (d : ℕ) (k : K[X]) : (centered d k).degree ≤ k.degree := by
  by_cases hk : k=0
  · simp [hk,centered]
  rw [degree_eq_natDegree hk, degree_le_iff_coeff_zero]
  intro j hj
  rw [zz13, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj), mul_zero]
private theorem mul_proper {h a b : K[X]} (hh : h≠0) (ha : a.degree≤h.degree)
    (hb : b.degree<h.degree) : (a*b).degree<(h^2).degree := by
  by_cases z : a=0 ∨ b=0
  · rcases z with eq|eq <;> simp only [eq,zero_mul,mul_zero,degree_zero] <;>
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (pow_ne_zero 2 hh))
  · push Not at z
    apply degree_lt_degree
    rw [natDegree_pow]
    have u := natDegree_le_natDegree ha
    have v := natDegree_lt_natDegree z.2 hb
    exact natDegree_mul_le.trans_lt (by omega)
theorem zzag (h k : K[X]) (d : ℕ) (hh : h≠0) :
    traceQuot (h^2) (2*h*k) (2*d) = 4*traceQuot h k d := by
  let q := k/h
  let rem := k%h
  let n := centered d k
  have ek : h*q+rem=k := EuclideanDomain.div_add_mod k h
  have en : h*(n/h)+n%h=n := EuclideanDomain.div_add_mod n h
  have er : rem.degree<h.degree := degree_mod_lt _ hh
  let e := centered d h*rem - h*centered d rem
  have hsmall : e.degree<(h^2).degree := (degree_sub_le _ _).trans_lt (max_lt_iff.mpr
    ⟨mul_proper hh (zz3f d h) er,
      mul_proper hh le_rfl ((zz3f d rem).trans_lt er)⟩)
  let tail := 4*(h*(n%h))+2*e
  have ht : tail.degree<(h^2).degree := by
    apply (degree_add_le _ _).trans_lt
    apply max_lt_iff.mpr
    constructor
    · rw [show (4:K[X]) = C (4:K) from (map_ofNat C 4).symm, ←smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt (mul_proper hh le_rfl (degree_mod_lt n hh))
    · rw [show (2:K[X]) = C (2:K) from (map_ofNat C 2).symm, ←smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt hsmall
  have ed := congrArg derivative ek
  simp only [map_add,derivative_mul] at ed
  have eg : centered (2*d) (2*h*k)=(h^2)*(4*(n/h)-2*X*q.derivative)+tail := by
    dsimp only [tail,e,n]
    dsimp only [n] at en
    dsimp only [centered] at *
    simp only [derivative_mul,derivative_ofNat,zero_mul,zero_add,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination -4*h*en + 2*X*h*ed - 2*X*h.derivative*ek
  rw [traceQuot,zz30 (pow_ne_zero 2 hh) eg ht]
  simp [traceQuot,n]
theorem zz6b (h k₁ k₂ : K[X]) (d : ℕ) (hh : h≠0) (hd : h.natDegree=d)
    (hi : ∀ i : ℕ, d < i → k₁.coeff i = k₂.coeff i) : traceQuot h k₁ d=traceQuot h k₂ d := by
  let n := centered d k₂
  have proper : (centered d k₁ - n).degree < h.degree := by
    rw [degree_eq_natDegree hh,hd,degree_lt_iff_coeff_zero]
    intro i hj
    simp only [coeff_sub,n,zz13]
    by_cases eq : d=i
    · simp [eq]
    · rw [hi i (by omega),sub_self]
  have small := (degree_add_le (centered d k₁-n) (n%h)).trans_lt
    (max_lt_iff.mpr ⟨proper,degree_mod_lt n hh⟩)
  have eq : centered d k₁=h*(n/h)+(centered d k₁-n + n%h) := by
    linear_combination -(EuclideanDomain.div_add_mod n h)
  rw [traceQuot,zz30 hh eq small]
  rfl
end DombNorm
end
end

section
noncomputable section
namespace DombNorm
open Polynomial Finset
variable {K : Type*} [Field K]
theorem zz63 (h k : K[X]) (d n : ℕ) (hd : h.natDegree=d)
    (pos : 0<d) (bound : k.natDegree≤d+n) (g : PowerSeries K)
    (inverse : (h.reverse : PowerSeries K)*g=1) :
    (∑ j ∈ range (n+1), (j:K)*PowerSeries.coeff j g*k.coeff (d+j))=traceQuot h k d := by
  have hc : (centered d k).natDegree≤k.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [zz13,coeff_eq_zero_of_natDegree_lt hi,mul_zero]
  have e := DombScalar.zz0a h (centered d k) (by omega) (n:=n)
    (by omega) g inverse
  rw [hd] at e
  rw [traceQuot,← e]
  apply sum_congr rfl
  intro j _
  rw [zz13]
  push_cast
  ring
end DombNorm
end
end

section
noncomputable section
namespace DombScalar
open Polynomial Finset
open scoped Polynomial
private abbrev modHead (p m : ℕ) : (ZMod p)[X] := (lowPoly p m).map (Int.castRingHom (ZMod p))
private abbrev modCarry (p m : ℕ) : (ZMod p)[X] := (carryPoly p m).map (Int.castRingHom (ZMod p))
theorem zz8z {p m : ℕ} (hm : p=6*m+1) {s : ℕ} (hs : s ≤ 2*m) :
    (modHead p m).coeff s = (scaledWeight p s:ZMod p) := by
  simp [modHead,lowPoly,table_coeff,hs,show s<p by omega]
theorem zz72 {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) :
    (modHead p m).natDegree = 2*m := by
  apply Nat.le_antisymm (Polynomial.natDegree_map_le.trans (low_degree p m))
  apply le_natDegree_of_ne_zero
  rw [zz8z hm le_rfl]
  exact zz2u hp hm
theorem zzbl {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) :
    (modCarry p m).natDegree ≤ 3*m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro s hs
  by_cases sp : s<p
  · simpa [modCarry,carryPoly,table_coeff,sp,show 2*m<s by omega]
      using zz24 hp hm sp hs
  · simp [modCarry,carryPoly,table_coeff,sp]
theorem zz3w {p m : ℕ} [Fact p.Prime] (hm : p=6*m+1) :
    ∃ G : PowerSeries (ZMod p),
    PowerSeries.mk (fun j => if j≤6*m then (SplitDomb.v p (6*m-j):ZMod p) else 0) * G = 1 ∧
    (∑ j ∈ range (6*m+1), (j:ZMod p)*PowerSeries.coeff j G *
      ((SplitDomb.v p (6*m+j)/(p:ℤ):ℤ):ZMod p)) =
    3 * DombNorm.traceQuot (modHead p m) (modCarry p m) (2*m) := by
  have hp := (Fact.out : p.Prime)
  have pos := hp.two_le
  obtain ⟨G,Q,hG,hQ,he⟩ := zz2k hp hm
  refine ⟨G,hG,he.trans ?_⟩
  have ha := zz72 hp hm
  have inv : ((modHead p m).reverse : PowerSeries (ZMod p))*Q=1 := by
    have e : ((modHead p m).reverse : PowerSeries (ZMod p)) =
        PowerSeries.mk (fun j => if j≤2*m then (scaledWeight p (2*m-j):ZMod p) else 0) := by
      ext j
      rw [Polynomial.coeff_coe,coeff_reverse,PowerSeries.coeff_mk,ha]
      split_ifs with hj
      · rw [revAt_le hj,zz8z hm (Nat.sub_le _ _)]
      · rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
    rwa [e]
  have eq := DombNorm.zz63 (modHead p m) (modCarry p m) (2*m) m ha (by omega)
    (by have := zzbl hp hm; omega) Q inv
  rw [←eq,mul_sum]
  apply sum_congr rfl
  intro r hr
  have h := mem_range.mp hr
  by_cases hz : r=0
  · simp [hz]
  · simp [modCarry,carryPoly,table_coeff,show 2*m+r<p by omega,show 2*m<2*m+r by omega]
    ring
end DombScalar
end
end

section
noncomputable section
namespace DombGauss
open PowerSeries
private abbrev S := PowerSeries ℚ
private def theta (f : S) : S := X*derivative ℚ f
theorem theta_coeff (f : S) (n : ℕ) : coeff n (theta f) = (n:ℚ)*coeff n f := by
  cases n with
  | zero => simp [theta]
  | succ n =>
    simp only [theta,coeff_succ_X_mul,coeff_derivative]
    push_cast
    ring
theorem theta_mul (f g : S) : theta (f*g)=theta f*g+f*theta g := by
  rw [theta,Derivation.leibniz]
  dsimp [theta]
  ring
private def shift (a : ℚ) (f : S) : S := theta f+C a*f
theorem coeff_shift (a : ℚ) (f : S) (n : ℕ) :
    coeff n (shift a f)=((n:ℚ)+a)*coeff n f := by
  rw [shift,map_add,theta_coeff,coeff_C_mul];ring
private def gaussCoeff (a b : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => ((n:ℚ)+a)*((n:ℚ)+b)/(n+1:ℚ)^2*gaussCoeff a b n
private def gauss (a b : ℚ) : S := mk (gaussCoeff a b)
private def gauss3Coeff (a b c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => ((n:ℚ)+a)*((n:ℚ)+b)*((n:ℚ)+c)/(n+1:ℚ)^3*gauss3Coeff a b c n
private def gauss3 (a b c : ℚ) : S := mk (gauss3Coeff a b c)
private def Eq2 (a b : ℚ) (f : S) : Prop := derivative ℚ (theta f)=shift a (shift b f)
private def Eq3 (a b c : ℚ) (f : S) : Prop := derivative ℚ (theta (theta f))=shift a (shift b (shift c f))
theorem gauss_eq2 (a b : ℚ) : Eq2 a b (gauss a b) := by
  ext n
  rw [coeff_derivative,theta_coeff,coeff_shift,coeff_shift]
  simp [gauss,gaussCoeff]
  field_simp
theorem eq2_unique {a b : ℚ} {f : S} (h : Eq2 a b f) (h0 : coeff 0 f=1) : f=gauss a b := by
  ext n
  induction n with
  | zero => simpa [gauss,gaussCoeff] using h0
  | succ n ih =>
    have eq := congrArg (coeff n) h
    simp only [coeff_derivative,theta_coeff,coeff_shift] at eq
    simp only [gauss,coeff_mk,gaussCoeff] at ih ⊢
    rw [←ih]
    field_simp
    push_cast at eq
    linear_combination eq
theorem eq3_unique {a b c : ℚ} {f : S} (h : Eq3 a b c f) (h0 : coeff 0 f=1) : f=gauss3 a b c := by
  ext n
  induction n with
  | zero => simpa [gauss3,gauss3Coeff] using h0
  | succ n ih =>
    have eq := congrArg (coeff n) h
    simp only [coeff_derivative,theta_coeff,coeff_shift] at eq
    simp only [gauss3,coeff_mk,gauss3Coeff] at ih ⊢
    rw [←ih]
    field_simp
    push_cast at eq
    linear_combination eq
end DombGauss
end
end

section
namespace PascalHankel
open Finset Polynomial Matrix
variable {R : Type*} [CommRing R]
private def transform (s : R) (f : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n+1), (n.choose k:R)*s^(n-k)*f k
private def pascal (s : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (i.val.choose j.val:R)*s^(i.val-j.val)
theorem det_pascal (s : R) (n : ℕ) : (pascal s n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [pascal]
  · intro i j hij
    simp [pascal,Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]
private noncomputable def moment (f : ℕ → R) : R[X] →ₗ[R] R :=
  Polynomial.lsum (fun k => (LinearMap.id : R →ₗ[R] R).smulRight (f k))
private theorem zzbk (f : ℕ → R) (i : ℕ) (a : R) :
    moment f (monomial i a) = a*f i := by
  change (monomial i a).sum (fun k x => x*f k) = _
  exact sum_monomial_index _ _ (zero_mul _)
private theorem deg_shift [Nontrivial R] (s : R) (n : ℕ) :
    ((X+C s)^n).natDegree ≤ n := by
  simp
private theorem moment_shift [Nontrivial R] (s : R) (f : ℕ → R) (n : ℕ) :
    moment f ((X+C s)^n) = transform s f n := by
  change ((X+C s)^n).sum (fun k x => x*f k) = _
  rw [sum_over_range' _ (f:=fun k x => x*f k) (fun _ => zero_mul _) (n+1) ((deg_shift s n).trans_lt (by omega))]
  simp [transform,coeff_X_add_C_pow,mul_comm]
private theorem expand [Nontrivial R] (s : R) {n : ℕ} (i : Fin n) :
    (X+C s)^i.val = ∑ a : Fin n, monomial a.val (pascal s n i a) := by
  rw [as_sum_range' _ n ((deg_shift s i.val).trans_lt i.isLt)]
  simp only [pascal,Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun a => monomial a ((i.val.choose a:R)*s^(i.val-a))) n]
  simp [coeff_X_add_C_pow,mul_comm]
theorem zzan (s : R) (f : ℕ → R) (n : ℕ) :
    Matrix.of (fun i j : Fin n => transform s f (i.val+j.val)) =
      pascal s n * (Matrix.of (fun i j : Fin n => f (i.val+j.val)) * (pascal s n)ᵀ) := by
  nontriviality R
  ext i j
  rw [Matrix.of_apply, ← moment_shift, pow_add, expand s i, expand s j]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum, map_sum, monomial_mul_monomial, zzbk]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring
theorem zz96 (s : R) (f : ℕ → R) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => transform s f (i.val+j.val))).det =
      (Matrix.of (fun i j : Fin n => f (i.val+j.val))).det := by
  rw [zzan, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_pascal]
  simp
end PascalHankel
end

section
namespace DombGauss
open Nat Finset PowerSeries
private theorem cubic_step (n : ℕ) :
    (A006077Hyper.c (n+1) : ℚ) = 3 * (3*(n:ℚ)+1) * (3*(n:ℚ)+2) *
      A006077Hyper.c n / ((n:ℚ)+1)^2 := by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  exact_mod_cast A006077Hyper.c_step n
private theorem central_step (n : ℕ) :
    ((n+1).centralBinom : ℚ) =
      2 * (2*(n:ℚ)+1) * n.centralBinom / ((n:ℚ)+1) := by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  exact_mod_cast Nat.succ_mul_centralBinom_succ n
theorem zz4w (n : ℕ) :
    gaussCoeff (1/3) (2/3) n = (A006077Hyper.c n : ℚ) / 27^n := by
  induction n with
  | zero => norm_num [gaussCoeff, A006077Hyper.c]
  | succ n ih =>
    rw [gaussCoeff, ih, cubic_step, pow_succ]
    field_simp
    ring
theorem zzar (a b : ℚ) (n : ℕ) :
    gauss3Coeff a (1/2) b n = gaussCoeff a b n * n.centralBinom / 4^n := by
  induction n with
  | zero => norm_num [gaussCoeff, gauss3Coeff]
  | succ n ih =>
    rw [gauss3Coeff, gaussCoeff, ih, central_step, pow_succ]
    field_simp
    ring
theorem zzas (n : ℕ) :
    gauss3Coeff (1/3) (1/2) (2/3) n = (HankelInert.transformWeight n : ℚ) / 108^n := by
  rw [zzar, zz4w, show (108:ℚ)=27*4 by norm_num, mul_pow]
  simp only [A006077Hyper.c, HankelInert.transformWeight, Nat.centralBinom,
    Nat.cast_mul, Nat.cast_pow]
  ring
end DombGauss
end

section
noncomputable section
namespace DombGaussTruncation
open Finset DombGauss
private def progression (d a n : ℕ) : ℕ := ∏ j ∈ range n, (d*j+a)
private def denominator (d e n : ℕ) : ℕ := (d*e)^n * n.factorial^2
theorem gauss_product (d a e b n : ℕ) (hd : 0 < d) (he : 0 < e) :
    gaussCoeff ((a:ℚ)/d) ((b:ℚ)/e) n =
      ((progression d a n * progression e b n : ℕ) : ℚ) / denominator d e n := by
  induction n with
  | zero => simp [gaussCoeff, progression, denominator]
  | succ n ih =>
    have hd' : (d:ℚ) ≠ 0 := by positivity
    have he' : (e:ℚ) ≠ 0 := by positivity
    simp only [gaussCoeff, ih, progression, denominator, prod_range_succ,
      Nat.factorial_succ, pow_succ (d*e), Nat.cast_mul, Nat.cast_add, Nat.cast_succ, Nat.cast_pow]
    field_simp
private def residue (k : ℕ) (q : ℚ) : ZMod k := (q.num : ZMod k) * (q.den : ZMod k)⁻¹
theorem fraction (k a d : ℕ) (q : ℚ) (hd : d ≠ 0)
    (hc : d.Coprime k) (he : q = (a:ℚ)/d) :
    IsUnit (q.den : ZMod k) ∧ residue k q = (a : ZMod k) * (d : ZMod k)⁻¹ := by
  have dvd : q.den ∣ d := by
    rw [he]
    apply Int.natCast_dvd_natCast.mp
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd (a:ℤ) (d:ℤ)
  have hq := hc.coprime_dvd_left dvd
  refine ⟨(ZMod.isUnit_iff_coprime _ _).mpr hq, ?_⟩
  have ed := ZMod.coe_mul_inv_eq_one d hc
  have eq := ZMod.coe_mul_inv_eq_one q.den hq
  have cr : q.num * (d:ℤ) = (a:ℤ) * q.den := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q.den_nz) (by exact_mod_cast hd)).mp
        (q.num_div_den.trans he)
  have cr' : (q.num : ZMod k) * (d:ZMod k) = (a:ZMod k) * q.den := by
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun x : ℤ => (x : ZMod k)) cr
  calc
    residue k q = residue k q * ((d:ZMod k) * (d:ZMod k)⁻¹) := by rw [ed, mul_one]
    _ = ((q.num : ZMod k) * (d:ZMod k)) * ((q.den : ZMod k)⁻¹ * (d:ZMod k)⁻¹) := by
      unfold residue
      ring
    _ = (a : ZMod k) * ((q.den : ZMod k) * (q.den : ZMod k)⁻¹) * (d:ZMod k)⁻¹ := by
      rw [cr']
      ring
    _ = _ := by rw [eq, mul_one]
theorem zz1w {p : ℕ} [Fact p.Prime] (d a e b n t : ℕ)
    (hd : 0 < d) (he : 0 < e) (hden : (d*e).Coprime p) (hn : n < p) :
    IsUnit ((gaussCoeff ((a:ℚ)/d) ((b:ℚ)/e) n).den : ZMod (p^t)) ∧
    residue (p^t) (gaussCoeff ((a:ℚ)/d) ((b:ℚ)/e) n) =
      ((progression d a n * progression e b n : ℕ) : ZMod (p^t)) *
      (denominator d e n : ZMod (p^t))⁻¹ := by
  have hf := (Fact.out : p.Prime).coprime_factorial_of_lt hn
  have hco : (denominator d e n).Coprime p := by
    exact (hden.pow_left n).mul_left (hf.symm.pow_left 2)
  apply fraction _ _ _ _ _ (hco.pow_right t) (gauss_product d a e b n hd he)
  unfold denominator
  positivity
private abbrev gD := gaussCoeff (1/6) (1/3)
private abbrev gA := gaussCoeff (1/3) (2/3)
private theorem small_units {p m : ℕ} [Fact p.Prime] (h : p=6*m+1) :
    (6*3).Coprime p ∧ (3*3).Coprime p := by
  have pp := (Fact.out : p.Prime)
  have hp := pp.two_le
  have h2 : (2:ℕ).Coprime p :=
    (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have h3 : (3:ℕ).Coprime p :=
    (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  exact ⟨(h2.mul_left h3).mul_left h3, h3.mul_left h3⟩
theorem zz0q {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) {n : ℕ} (hn : n<p) (t : ℕ) :
    IsUnit ((gD n).den : ZMod (p^t)) ∧ IsUnit ((gA n).den : ZMod (p^t)) := by
  obtain ⟨hD, hA⟩ := small_units split
  exact ⟨(zz1w 6 1 3 1 n t (by decide) (by decide) hD hn).1,
    (zz1w 3 1 3 2 n t (by decide) (by decide) hA hn).1⟩
private theorem zz0s {p d a j n : ℕ} (h : p ∣ d*j+a) (hj : j<n) :
    p ∣ progression d a n := h.trans (dvd_prod_of_mem (fun i => d*i+a) (mem_range.mpr hj))
private theorem vanish {p : ℕ} [Fact p.Prime] (d a e b n t : ℕ) (hd : 0 < d) (he : 0 < e)
    (hden : (d*e).Coprime p) (hn : n < p) (hdiv : p^t ∣ progression d a n * progression e b n) :
    residue (p^t) (gaussCoeff ((a:ℚ)/d) ((b:ℚ)/e) n) = 0 := by
  rw [(zz1w d a e b n t hd he hden hn).2, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv, zero_mul]
theorem zzaa {p m n : ℕ} [Fact p.Prime] (split : p = 6*m+1)
    (hlo : m<n) (hn : n<p) : residue p (gD n) = 0 := by
  have f : p ∣ progression 6 1 n := zz0s (j := m) (split ▸ dvd_rfl) hlo
  apply Eq.mp (congrArg (fun k : ℕ => residue k (gD n) = 0) (pow_one p))
  exact vanish 6 1 3 1 n 1 (by decide) (by decide) (small_units split).1 hn
    (by simpa using dvd_mul_of_dvd_left f (progression 3 1 n))
theorem gD_mod_square {p m n : ℕ} [Fact p.Prime] (split : p = 6*m+1)
    (hlo : 2*m<n) (hn : n<p) : residue (p^2) (gD n) = 0 := by
  have f : p ∣ progression 6 1 n := zz0s (j := m) (split ▸ dvd_rfl) (by omega)
  have g : p ∣ progression 3 1 n := zz0s (j := 2*m) (by rw [show 3*(2*m)+1=p by omega]) hlo
  apply vanish 6 1 3 1 n 2 (by decide) (by decide) (small_units split).1 hn
  simpa [pow_two] using Nat.mul_dvd_mul f g
theorem zzab {p m n : ℕ} [Fact p.Prime] (split : p = 6*m+1)
    (hlo : 2*m<n) (hn : n<p) : residue p (gA n) = 0 := by
  have f : p ∣ progression 3 1 n := zz0s (j := 2*m) (by rw [show 3*(2*m)+1=p by omega]) hlo
  apply Eq.mp (congrArg (fun k : ℕ => residue k (gA n) = 0) (pow_one p))
  exact vanish 3 1 3 2 n 1 (by decide) (by decide) (small_units split).2 hn
    (by simpa using dvd_mul_of_dvd_left f (progression 3 2 n))
theorem gA_mod_square {p m n : ℕ} [Fact p.Prime] (split : p = 6*m+1)
    (hlo : 4*m<n) (hn : n<p) : residue (p^2) (gA n) = 0 := by
  have f : p ∣ progression 3 1 n := zz0s (j := 2*m) (by rw [show 3*(2*m)+1=p by omega]) (by omega)
  have g : p ∣ progression 3 2 n := zz0s (j := 4*m) (by rw [show 3*(4*m)+2=p*2 by omega]; exact dvd_mul_right _ _) hlo
  apply vanish 3 1 3 2 n 2 (by decide) (by decide) (small_units split).2 hn
  simpa [pow_two] using Nat.mul_dvd_mul f g
private def reducePoly (k : ℕ) (q : ℕ → ℚ) (N : ℕ) : Polynomial (ZMod k) :=
  ∑ i ∈ range N, Polynomial.monomial i (residue k (q i))
private theorem shorten {k d N : ℕ} {q : ℕ → ℚ} (hd : d < N)
    (hv : ∀ i, d < i → i < N → residue k (q i)=0) :
    reducePoly k q N = reducePoly k q (d+1) := by
  symm
  apply sum_subset (range_mono (by omega : d+1 ≤ N))
  intro i hi hnot
  have hin := mem_range.mp hi
  have hout := mt mem_range.mpr hnot
  rw [hv i (by omega) hin, map_zero]
theorem zz4x {p m : ℕ} [Fact p.Prime] (split : p = 6*m+1) :
    reducePoly p gD p = reducePoly p gD (m+1) ∧
    reducePoly (p^2) gD p = reducePoly (p^2) gD (2*m+1) ∧
    reducePoly p gA p = reducePoly p gA (2*m+1) ∧
    reducePoly (p^2) gA p = reducePoly (p^2) gA (4*m+1) :=
  ⟨shorten (by omega) (fun _ => zzaa split),
   shorten (by omega) (fun _ => gD_mod_square split),
   shorten (by omega) (fun _ => zzab split),
   shorten (by omega) (fun _ => gA_mod_square split)⟩
end DombGaussTruncation
end
end

section
noncomputable section
namespace DombScalar
open Polynomial Finset DombGaussTruncation
open scoped Polynomial
private abbrev gauss3Domb := DombGauss.gauss3Coeff (1/3) (1/2) (2/3)
private abbrev gauss3Poly (p : ℕ) := reducePoly (p^2) gauss3Domb p
private abbrev fullWeights (p : ℕ) := (table p (scaledWeight p)).map (Int.castRingHom (ZMod (p^2)))
theorem zz8s {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) : (108:ℕ).Coprime p := by
  have pos := hp.two_le
  have two : (2:ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have three : (3:ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  exact (two.pow_left 2).mul_left (three.pow_left 3)
theorem zz9f {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) (s : ℕ) :
    DombGaussTruncation.residue (p^2) (gauss3Domb s) * (108:ZMod (p^2))^s =
      (HankelInert.transformWeight s:ZMod (p^2)) := by
  have hc := ((zz8s hp hm).pow_left s).pow_right 2
  have eq := (fraction (p^2) (HankelInert.transformWeight s) (108^s) (gauss3Domb s) (by positivity) hc
    (by simpa [gauss3Domb] using DombGauss.zzas s)).2
  rw [eq]
  have iu := ZMod.coe_mul_inv_eq_one (108^s) hc
  rw [mul_assoc, mul_comm _ ((108:ZMod (p^2))^s)]
  rw [show (108:ZMod (p^2))^s=((108^s:ℕ):ZMod (p^2)) by norm_cast,iu,mul_one]
theorem cleared_scale {p m : ℕ} (hp : p.Prime) (hm : p=6*m+1) :
    C ((4:ZMod (p^2))^(2*(p-1))) * (gauss3Poly p).comp (C 108*X) =
    (fullWeights p).comp (C 16*X) := by
  let f := Int.castRingHom (ZMod (p^2))
  change C _ * (∑ s ∈ range p, monomial s _).comp _ =
    ((∑ s ∈ range p, monomial s (scaledWeight p s)).map f).comp _
  rw [Polynomial.sum_comp,Finset.mul_sum,Polynomial.map_sum,Polynomial.sum_comp]
  apply sum_congr rfl
  intro s hs
  have ap := mem_range.mp hs
  have common : (scaledWeight p s:ZMod (p^2))*(16:ZMod (p^2))^s =
      (4:ZMod (p^2))^(2*(p-1))*(HankelInert.transformWeight s:ZMod (p^2)) := by
    simp only [scaledWeight,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
    rw [show (16:ZMod (p^2))=4^2 by norm_num, ←pow_mul,mul_right_comm,←pow_add,
       show 2*(p-1)-2*s+2*s=2*(p-1) by omega]
  simp only [←C_mul_X_pow_eq_monomial, Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←C_pow]
  rw [←mul_assoc,←C_mul,←mul_assoc,←C_mul,←mul_assoc,←C_mul]
  congr 2
  change (4:ZMod (p^2))^(2*(p-1))*residue (p^2) (gauss3Domb s)*108^s =
    (scaledWeight p s:ZMod (p^2))*16^s
  rw [mul_assoc,zz9f hp hm s,common]
end DombScalar
end
end

section
noncomputable section
namespace DombNorm
open Polynomial
variable {W K : Type*} [CommRing W] [Field K]
private def Jet (red : W →+* K) (π : W) (F : W[X]) (d : ℕ) (h k : K[X]) : Prop :=
  ∃ B T : W[X], B.natDegree≤d ∧ F=B+C π*T ∧ B.map red=h ∧ T.map red=k
namespace Jet
variable {red : W →+* K} {π : W} {F : W[X]} {d : ℕ} {h k : K[X]}
theorem head_eq (j : Jet red π F d h k) (hπ : red π=0) : F.map red=h := by
  obtain ⟨B,T,_,rfl,rfl,rfl⟩ := j
  simp [hπ]
theorem comp (j : Jet red π F d h k) (φ : W[X]) :
    Jet red π (F.comp φ) (d*φ.natDegree) (h.comp (φ.map red)) (k.comp (φ.map red)) := by
  obtain ⟨B,T,hB,rfl,rfl,rfl⟩ := j
  refine ⟨B.comp φ,T.comp φ,(natDegree_comp_le).trans (Nat.mul_le_mul_right _ hB),?_,?_,?_⟩
  · simp
  · rw [Polynomial.map_comp]
  · rw [Polynomial.map_comp]
theorem square (j : Jet red π F d h k) (hπ : red π=0) :
    Jet red π (F^2) (2*d) (h^2) (2*h*k) := by
  obtain ⟨B,T,hB,rfl,rfl,rfl⟩ := j
  refine ⟨B^2,2*B*T+C π*T^2, (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hB)),?_,?_,?_⟩
  · ring
  · simp
  · simp [hπ]
theorem high_coeff (j : Jet red π F d h k) {i : ℕ} (hi : d < i) :
    ∃ t : W, F.coeff i=π*t ∧ red t=k.coeff i := by
  obtain ⟨B,T,hB,rfl,rfl,rfl⟩ := j
  refine ⟨T.coeff i,?_,?_⟩
  · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hB.trans_lt hi),zero_add,coeff_C_mul]
  · rw [coeff_map]
theorem zzav (F : W[X]) (d : ℕ) (hπ : red π=0)
    (ker : ∀ a : W, red a=0 → π ∣ a) (deg : (F.map red).natDegree≤d) :
    ∃ k : K[X], Jet red π F d (F.map red) k := by
  let B := PowerSeries.trunc (d+1) (F:PowerSeries W)
  have hb : B.natDegree≤d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [B,PowerSeries.coeff_trunc,show ¬i < d+1 by omega]
  have dv : C π ∣ F-B := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rw [coeff_sub]
    by_cases hi : i < d+1
    · simp [B,PowerSeries.coeff_trunc,hi]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < i),sub_zero]
      apply ker
      rw [←coeff_map]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨T,e⟩ := dv
  have form : F=B+C π*T := by linear_combination e
  refine ⟨T.map red,B,T,hb,form,?_,rfl⟩
  rw [form]
  simp [hπ]
theorem trace_eq {h' k' : K[X]} (j : Jet red π F d h k) (j' : Jet red π F d h' k')
    (hπ : red π=0) (cancel : ∀ a b : W, π*a=π*b → red a=red b)
    (hh : h≠0) (dh : h.natDegree=d) :
    traceQuot h k d=traceQuot h' k' d := by
  have heads := (j.head_eq hπ).symm.trans (j'.head_eq hπ)
  subst h'
  apply zz6b h k k' d hh dh
  intro i hi
  obtain ⟨a,ha,ra⟩ := j.high_coeff hi
  obtain ⟨b,hb,rb⟩ := j'.high_coeff hi
  exact ra.symm.trans ((cancel a b (ha.symm.trans hb)).trans rb)
theorem trace_comp {h' k' : K[X]} (j : Jet red π F d h k) (φ : W[X])
    (j' : Jet red π (F.comp φ) (d*φ.natDegree) h' k') (hπ : red π=0)
    (cancel : ∀ a b : W, π*a=π*b → red a=red b) (hh : h≠0) (hd : h.natDegree=d)
    (degree : (φ.map red).natDegree=φ.natDegree) (pos : φ.natDegree≠0)
    (zero : (φ.map red).eval 0=0) :
    traceQuot h' k' (d*φ.natDegree)=(φ.natDegree:K)*traceQuot h k d := by
  have pos' : (φ.map red).natDegree≠0 := by rwa [degree]
  have nzc : h.comp (φ.map red)≠0 := by
    rw [Ne,comp_eq_zero_iff]
    rintro (e|⟨_,e⟩)
    · exact hh e
    · exact pos' (by rw [e,natDegree_C])
  have e := (j.comp φ).trace_eq j' hπ cancel nzc (by rw [natDegree_comp,degree,hd])
  rw [←e,←degree]
  exact zz27 h k _ d hh pos' zero
end Jet
end DombNorm
end
end

section
noncomputable section
namespace DombScalar
open DombNorm Polynomial
open scoped Polynomial
theorem jet_scale {W K : Type*} [CommRing W] [Field K] {red : W →+* K} {π : W}
    {F : W[X]} {d : ℕ} {h k : K[X]} (c : W) (j : Jet red π F d h k) :
    Jet red π (C c * F) d (C (red c)*h) (C (red c)*k) := by
  obtain ⟨B,T,hB,rfl,rfl,rfl⟩ := j
  refine ⟨C c*B,C c*T,(natDegree_C_mul_le _ _).trans hB,?_,?_,?_⟩
  · ring
  · simp
  · simp
theorem trace_scale {K : Type*} [Field K] {c : K} (hc : c≠0)
    (h k : K[X]) (d : ℕ) (hh : 0 < h.natDegree) :
    traceQuot (C c*h) (C c*k) d = traceQuot h k d := by
  have centered_scale : centered d (C c*k) = C c*centered d k := by
    simp only [centered,derivative_mul,derivative_C,zero_mul,zero_add]; ring
  have divscale := zz0y h (centered d k) X (C c) hh (by simp) (by simp)
  simp only [comp_X] at divscale
  rw [traceQuot,centered_scale,div_C_mul,divscale,←mul_assoc,←C_mul,inv_mul_cancel₀ hc,C_1,one_mul]
  rfl
private abbrev squareRed (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _
theorem zz1g {p : ℕ} [Fact p.Prime] {x y : ZMod (p^2)}
    (e : (p:ZMod (p^2))*x=(p:ZMod (p^2))*y) : squareRed p x=squareRed p y := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast,map_natCast]
  have d : (p:ℤ)^2 ∣ (p:ℤ)*((a:ℤ)-b) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mp
    simp [Int.cast_mul,Int.cast_sub,mul_sub,e]
  rw [sq,mul_dvd_mul_iff_left (show (p:ℤ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)] at d
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
  simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero] using eq
end DombScalar
end
end

section
noncomputable section
namespace DombScalar
open DombNorm Polynomial
open scoped Polynomial
variable {W K : Type*} [CommRing W] [Field K]
private theorem line_degree {R : Type*} [CommRing R] {c : R} (hc : c≠0) :
    (C c*X : R[X]).natDegree = 1 := by simpa using natDegree_C_mul_X_pow 1 c hc
theorem zz7w {red : W →+* K} {π : W} {F₁ F₂ : W[X]} {d : ℕ}
    {h₁ k₁ h₂ k₂ : K[X]} (j₁ : Jet red π F₁ d h₁ k₁) (j₂ : Jet red π F₂ d h₂ k₂)
    (hπ : red π=0) (cancel : ∀ a b : W, π*a=π*b → red a=red b)
    (hd : 0 < d) (hhead : h₁.natDegree=d)
    (a b c : W) (ha : red a ≠ 0) (hb : red b ≠ 0) (hc : red c ≠ 0)
    (e : C c * F₂.comp (C b*X) = F₁.comp (C a*X)) :
    h₂.natDegree=d ∧ traceQuot h₁ k₁ d = traceQuot h₂ k₂ d := by
  have a0 : a≠0 := fun eq => ha (eq ▸ map_zero red)
  have b0 : b≠0 := fun eq => hb (eq ▸ map_zero red)
  have jl := j₁.comp (C a*X)
  have jr := jet_scale c (j₂.comp (C b*X))
  simp only [line_degree a0,line_degree b0,Nat.mul_one,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X] at jl jr
  rw [e] at jr
  have heads := (jl.head_eq hπ).symm.trans (jr.head_eq hπ)
  have dh : (h₁.comp (C (red a)*X)).natDegree = d := by rw [natDegree_comp,line_degree ha,mul_one,hhead]
  have dh₂ : h₂.natDegree=d := by
    rw [heads, natDegree_C_mul hc,natDegree_comp,line_degree hb,mul_one] at dh
    exact dh
  have tr := jl.trace_eq jr hπ cancel (ne_zero_of_natDegree_gt (dh ▸ hd)) dh
  have lt₁ := zz27 h₁ k₁ (C (red a)*X) d (ne_zero_of_natDegree_gt (hhead ▸ hd))
    (by rw [line_degree ha]; decide) (by simp)
  have lt₂ := zz27 h₂ k₂ (C (red b)*X) d (ne_zero_of_natDegree_gt (dh₂ ▸ hd))
    (by rw [line_degree hb]; decide) (by simp)
  rw [line_degree ha,Nat.mul_one,Nat.cast_one,one_mul] at lt₁
  rw [line_degree hb,Nat.mul_one,Nat.cast_one,one_mul] at lt₂
  rw [trace_scale hc _ _ _ (by rw [natDegree_comp,line_degree hb,mul_one,dh₂]; exact hd),lt₁,lt₂] at tr
  exact ⟨dh₂,tr⟩
end DombScalar
end
end

section
noncomputable section
namespace DombScalar
open DombNorm Polynomial Finset
open scoped Polynomial
theorem zz5f {p m : ℕ} [Fact p.Prime] (hm : p=6*m+1) :
    Jet (squareRed p) (p:ZMod (p^2)) (fullWeights p) (2*m) (modHead p m) (modCarry p m) := by
  let f := Int.castRingHom (ZMod (p^2))
  refine ⟨(lowPoly p m).map f,(carryPoly p m).map f,natDegree_map_le.trans (low_degree p m),?_,?_,?_⟩
  · have e := congrArg (fun q : ℤ[X] => q.map f) (zz23 (Fact.out : p.Prime) hm)
    simpa [fullWeights,f] using e.symm
  · ext n; simp only [modHead,Polynomial.coeff_map,Int.coe_castRingHom, map_intCast,f]
  · ext n; simp only [modCarry,Polynomial.coeff_map,Int.coe_castRingHom, map_intCast,f]
theorem zz6l {p m : ℕ} [Fact p.Prime] (hm : p=6*m+1)
    {h k : (ZMod p)[X]} (j : Jet (squareRed p) (p:ZMod (p^2)) (gauss3Poly p) (2*m) h k) :
    h.natDegree = 2*m ∧
      traceQuot (modHead p m) (modCarry p m) (2*m) = traceQuot h k (2*m) := by
  have hp := (Fact.out : p.Prime)
  have pos := hp.two_le
  have h2 : (2:ZMod p)≠0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h4 : (4:ZMod p)≠0 := by rw [show (4:ZMod p)=2^2 by norm_num]; exact pow_ne_zero _ h2
  have h16 : (16:ZMod p)≠0 := by rw [show (16:ZMod p)=2^4 by norm_num]; exact pow_ne_zero _ h2
  have h108 : (108:ZMod p)≠0 := by
    have nz := hp.coprime_iff_not_dvd.mp (zz8s hp hm).symm
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 108 p).mp nz
  apply zz7w (zz5f hm) j (by simp)
    (fun _ _ e => zz1g e) (by omega) (zz72 hp hm)
    (16:ZMod (p^2)) 108 (4^(2*(p-1)))
    (by rw [map_ofNat]; exact h16) (by rw [map_ofNat]; exact h108) (by rw [map_pow,map_ofNat]; exact pow_ne_zero _ h4)
    (cleared_scale hp hm)
theorem zz35 {p m : ℕ} [Fact p.Prime] (hm : p=6*m+1)
    {h k : (ZMod p)[X]} (j : Jet (squareRed p) (p:ZMod (p^2)) (gauss3Poly p) (2*m) h k) :
    ∃ G : PowerSeries (ZMod p),
    PowerSeries.mk (fun i => if i≤6*m then (SplitDomb.v p (6*m-i):ZMod p) else 0) * G = 1 ∧
    (∑ i ∈ range (6*m+1), (i:ZMod p)*PowerSeries.coeff i G *
      ((SplitDomb.v p (6*m+i)/(p:ℤ):ℤ):ZMod p)) = 3*traceQuot h k (2*m) := by
  obtain ⟨G,hG,he⟩ := zz3w hm
  exact ⟨G,hG,he.trans (congrArg (3*·) (zz6l hm j).2)⟩
end DombScalar
end
end

section
noncomputable section
namespace DombGauss
open PowerSeries
theorem tadd (f g : S) : theta (f+g)=theta f+theta g := by simp [theta,mul_add]
theorem tsub (f g : S) : theta (f-g)=theta f-theta g := by simp [theta,mul_sub]
theorem tc (c : ℚ) (f : S) : theta (C c*f)=C c*theta f := by
  simp [theta,Derivation.leibniz,smul_eq_mul,mul_left_comm]
theorem tx : theta (X:S)=X := by simp [theta]
theorem zza8 (a b : ℚ) (f : S) : Eq2 a b f ↔
    X*(1-X)*(derivative ℚ) ((derivative ℚ) f)+(1-C (1+a+b)*X)*(derivative ℚ) f=C (a*b)*f := by
  simp only [Eq2,shift,derivative_C,theta,map_add,map_one,map_mul,Derivation.leibniz,derivative_X,smul_eq_mul]
  constructor <;> intro h <;> linear_combination h
private theorem theta3_iff (a b c : ℚ) (g : S) : Eq3 a b c g ↔
    (1-X)*theta (theta (theta g)) =
    X*(C (a+b+c)*theta (theta g)+C (a*b+b*c+a*c)*theta g+C (a*b*c)*g) := by
  have nonzero : (X:S)≠0 := X_ne_zero
  rw [Eq3,←mul_right_inj' nonzero]
  change theta (theta (theta g))=X*shift a (shift b (shift c g)) ↔ _
  simp only [shift,tadd,tc,map_add,map_mul]
  constructor <;> intro h <;> linear_combination h
private def small : S := gauss (1/6) (1/3)
private def large : S := gauss (1/3) (2/3)
private def cubic : S := gauss3 (1/3) (1/2) (2/3)
private theorem small_theta : 18*(1-X)*theta (theta small)=X*(9*theta small+small) := by
  have h := congrArg (fun g:S => X*g) (gauss_eq2 (1/6) (1/3))
  change theta (theta small)=X*(shift (1/6) (shift (1/3) small)) at h
  simp only [shift,tadd,tc] at h
  simp only [C_eq_algebraMap] at h
  linear_combination (norm := algebra) 18*h
private theorem third_small : 18*(1-X)*theta (theta (theta small))=
    X*(27*theta (theta small)+10*theta small+small) := by
  have h := congrArg theta small_theta
  simp only [mul_assoc,theta_mul,tsub,tadd,tx] at h
  have one : theta (1:S)=0 := by simp [theta]
  have z18 : theta (18:S)=0 := by rw [theta,show (derivative ℚ) (18:S)=0 from (derivative ℚ).map_natCast 18,mul_zero]
  have z9 : theta (9:S)=0 := by rw [theta,show (derivative ℚ) (9:S)=0 from (derivative ℚ).map_natCast 9,mul_zero]
  rw [one,z18,z9] at h
  linear_combination h
theorem clausen : small^2=cubic := by
  apply eq3_unique
  · apply (theta3_iff _ _ _ _).mpr
    simp only [sq,theta_mul,tadd,C_eq_algebraMap]
    linear_combination (norm := algebra) ((algebraMap ℚ S (1/3))*theta small) * small_theta
      + (algebraMap ℚ S (1/9))*small * third_small
  · simp [sq,small,gauss,gaussCoeff,coeff_zero_eq_constantCoeff]
end DombGauss
end
end

section
noncomputable section
namespace DombGaussTruncation
open Finset
private def MatchesMod (k : ℕ) (q : ℚ) (r : ZMod k) : Prop :=
  ∃ a : ℤ, ∃ d : ℕ, d ≠ 0 ∧ IsUnit (d:ZMod k) ∧ q=(a:ℚ)/d ∧ r*(d:ZMod k)=a
namespace MatchesMod
variable {k : ℕ} {q s : ℚ} {r t : ZMod k}
theorem integral (h : MatchesMod k q r) : IsUnit (q.den : ZMod k) := by
  obtain ⟨a,d,_,hd,he,_⟩ := h
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  apply ((ZMod.isUnit_iff_coprime _ _).mp hd).coprime_dvd_left
  rw [he]
  apply Int.natCast_dvd_natCast.mp
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a (d:ℤ)
theorem of_integral (h : IsUnit (q.den : ZMod k)) : MatchesMod k q (residue k q) := by
  refine ⟨q.num,q.den,q.den_nz,h,q.num_div_den.symm,?_⟩
  rw [residue,mul_assoc,mul_comm _ (q.den:ZMod k),ZMod.coe_mul_inv_eq_one _ ((ZMod.isUnit_iff_coprime _ _).mp h),mul_one]
theorem value (h : MatchesMod k q r) : residue k q = r := by
  have hq := h.integral
  obtain ⟨a,d,hd,hu,he,hr⟩ := h
  have cross : q.num*(d:ℤ) = a*q.den := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q.den_nz) (by exact_mod_cast hd)).mp (q.num_div_den.trans he)
  have cross' : (q.num:ZMod k)*(d:ZMod k) = (a:ZMod k)*q.den := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun x : ℤ => (x:ZMod k)) cross
  apply hu.mul_right_cancel
  rw [← hr] at cross'
  calc
    residue k q * d = ((q.num:ZMod k)*d)*(q.den:ZMod k)⁻¹ := by unfold residue;ring
    _ = (r*d)*((q.den:ZMod k)*(q.den:ZMod k)⁻¹) := by rw [cross'];ring
    _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ ((ZMod.isUnit_iff_coprime _ _).mp hq),mul_one]
theorem intCast (k : ℕ) (a : ℤ) : MatchesMod k (a:ℚ) (a:ZMod k) :=
  ⟨a,1,by decide,by simp,by simp,by simp⟩
theorem add (h : MatchesMod k q r) (j : MatchesMod k s t) : MatchesMod k (q+s) (r+t) := by
  obtain ⟨a,d,hd,hu,hq,hr⟩ := h
  obtain ⟨b,e,he,hv,hs,ht⟩ := j
  refine ⟨a*e+b*d,d*e,mul_ne_zero hd he,by simpa using hu.mul hv,?_,?_⟩
  · rw [hq,hs];push_cast
    have : (d:ℚ) ≠ 0 := by exact_mod_cast hd
    have : (e:ℚ) ≠ 0 := by exact_mod_cast he
    field_simp
  · push_cast
    rw [← hr,← ht];ring
theorem mul (h : MatchesMod k q r) (j : MatchesMod k s t) : MatchesMod k (q*s) (r*t) := by
  obtain ⟨a,d,hd,hu,hq,hr⟩ := h
  obtain ⟨b,e,he,hv,hs,ht⟩ := j
  refine ⟨a*b,d*e,mul_ne_zero hd he,by simpa using hu.mul hv,?_,?_⟩
  · rw [hq,hs];push_cast;exact div_mul_div_comm _ _ _ _
  · push_cast
    rw [← hr,← ht];ring
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} {g : ι → ZMod k}
    (h : ∀ i ∈ s, MatchesMod k (f i) (g i)) :
    MatchesMod k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intCast k 0
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
end MatchesMod
theorem zz01 (k : ℕ) (q : ℕ → ℚ) (N j : ℕ) :
    (reducePoly k q N).coeff j = if j < N then residue k (q j) else 0 := by
  simp [reducePoly, Polynomial.coeff_monomial]
theorem zz0i (k : ℕ) (q : ℕ → ℚ) {N : ℕ} (hN : 0 < N) :
    (reducePoly k q N).natDegree < N := by
  by_cases h : reducePoly k q N = 0
  · simpa [h] using hN
  by_contra! hle
  apply Polynomial.leadingCoeff_ne_zero.mpr h
  rw [← Polynomial.coeff_natDegree, zz01, if_neg (by omega)]
end DombGaussTruncation
end
end

section
noncomputable section
namespace DombGaussTruncation
open DombGauss
private abbrev gC := gauss3Coeff (1/3) (1/2) (2/3)
theorem clausen_jet {p m : ℕ} [Fact p.Prime] (split : p = 6*m+1) {j : ℕ} (hj : j < p) :
    MatchesMod (p^2) (gC j) (((reducePoly (p^2) gD p)^2).coeff j) := by
  have ident : gC j = PowerSeries.coeff j (small ^ 2) := by
    rw [clausen, cubic, gauss3, PowerSeries.coeff_mk]
  rw [ident, pow_two small, pow_two (reducePoly (p^2) gD p), PowerSeries.coeff_mul, Polynomial.coeff_mul]
  apply MatchesMod.sum
  intro ij hm
  have hm' := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
  have hi : ij.1 < p := by omega
  have hj' : ij.2 < p := by omega
  simp only [small, gauss, PowerSeries.coeff_mk, zz01, if_pos hi, if_pos hj']
  exact (MatchesMod.of_integral (zz0q split hi 2).1).mul
    (MatchesMod.of_integral (zz0q split hj' 2).1)
theorem zz8l {p m : ℕ} [Fact p.Prime] (split : p = 6*m+1) :
    (reducePoly (p^2) gD (2*m+1)) ^ 2 = reducePoly (p^2) gC p := by
  have cut := (zz4x split).2.1
  ext j
  by_cases hj : j < p
  · rw [← cut, zz01, if_pos hj]
    exact (clausen_jet split hj).value.symm
  · rw [zz01, if_neg hj]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg := zz0i (p^2) gD (N := 2*m+1) (by omega)
    have hs := Polynomial.natDegree_pow_le (p := reducePoly (p^2) gD (2*m+1)) (n := 2)
    omega
end DombGaussTruncation
end
end

section
noncomputable section
namespace DombGauss
open PowerSeries
private def phi : S := 4*X*(1-X)
theorem phi_zero : constantCoeff phi=0 := by simp [phi]
theorem phi_subst : HasSubst phi := HasSubst.of_constantCoeff_zero phi_zero
private theorem dphi : (derivative ℚ) phi = 4*(1-2*X) := by
  simp [phi,Derivation.leibniz,smul_eq_mul,show (derivative ℚ) (4:S)=0 from (derivative ℚ).map_natCast 4]
  ring
private theorem ddphi : (derivative ℚ) ((derivative ℚ) phi) = -8 := by
  rw [dphi]
  simp [Derivation.leibniz,smul_eq_mul,show (derivative ℚ) (2:S)=0 from (derivative ℚ).map_natCast 2,show (derivative ℚ) (4:S)=0 from (derivative ℚ).map_natCast 4]
  ring
set_option maxHeartbeats 600000 in
theorem quadratic : small.subst phi = large := by
  apply eq2_unique
  · apply (zza8 _ _ _).mpr
    let E : S →ₐ[ℚ] S := substAlgHom phi_subst
    have h := (zza8 _ _ _).mp (gauss_eq2 (1/6) (1/3))
    change X*(1-X)*(derivative ℚ) ((derivative ℚ) small)+(1-C _*X)*(derivative ℚ) small=C _*small at h
    have mapped := congrArg E h
    have eX : E X=phi := substAlgHom_X phi_subst
    have eC (c : ℚ) : E (C c)=C c := E.commutes c
    simp only [map_add,map_mul,map_sub,map_one,eX,eC] at mapped
    rw [derivative_subst phi_subst,Derivation.leibniz,derivative_subst phi_subst,ddphi,dphi]
    simp only [←coe_substAlgHom phi_subst]
    change _ = C _ * E small
    simp only [smul_eq_mul, phi,C_eq_algebraMap] at mapped ⊢
    dsimp only [E] at mapped ⊢
    linear_combination (norm := algebra) 4*mapped
  · rw [coeff_subst' phi_subst, finsum_eq_single _ 0]
    · simp [small,gauss,gaussCoeff]
    · intro n hn
      simp [coeff_zero_eq_constantCoeff,phi_zero,zero_pow hn]
end DombGauss
end
end

section
noncomputable section
namespace DombGaussTruncation
open Finset DombGauss PowerSeries
open scoped Polynomial
private def quadraticParameter (R : Type*) [CommRing R] : R[X] :=
  4 * Polynomial.X * (1 - Polynomial.X)
private theorem zzcu {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (quadraticParameter R).map f = quadraticParameter S := by
  simp [quadraticParameter]
private theorem zz61 (R : Type*) [CommRing R] (i n : ℕ) :
    ((quadraticParameter R ^ i).coeff n) = (((quadraticParameter ℤ ^ i).coeff n : ℤ) : R) := by
  have h := Polynomial.coeff_map (p := quadraticParameter ℤ ^ i) (Int.castRingHom R) n
  simpa only [Polynomial.map_pow, zzcu, Int.coe_castRingHom] using h
private theorem zzbh (i n : ℕ) :
    coeff n (phi ^ i) = (((quadraticParameter ℤ ^ i).coeff n : ℤ) : ℚ) := by
  have h : (quadraticParameter ℚ : PowerSeries ℚ) = phi := by
    have h4 : ((4 : ℚ[X]) : PowerSeries ℚ) = 4 :=
      map_ofNat Polynomial.coeToPowerSeries.ringHom 4
    simp only [quadraticParameter, phi, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_sub,
      Polynomial.coe_one, h4]
  rw [←h, ← Polynomial.coe_pow, Polynomial.coeff_coe, zz61]
theorem zz3y (N n : ℕ) (hn : n < N) :
    gA n = ∑ i ∈ range N, gD i * (((quadraticParameter ℤ ^ i).coeff n : ℤ) : ℚ) := by
  rw [show gA n = coeff n large by simp [gA, large, gauss]]
  rw [← quadratic, coeff_subst' phi_subst]
  simp only [smul_eq_mul]
  have hg (i : ℕ) (hi : ¬ i < N) : coeff n (phi ^ i) = 0 := by
    rw [show phi = PowerSeries.X * (4 * (1-PowerSeries.X)) by unfold phi; ring,
      mul_pow, coeff_X_pow_mul', if_neg (by omega)]
  rw [finsum_eq_sum_of_support_subset _ (s := range N) (by
    intro i hi
    simp only [Finset.mem_coe, mem_range]
    by_contra h
    exact hi (by simp [hg i h]))]
  apply sum_congr rfl
  intro i _
  rw [zzbh]
  simp [small, gauss, gD]
private theorem compose_coeff (k : ℕ) (q : ℕ → ℚ) (N n : ℕ) :
    ((reducePoly k q N).comp (quadraticParameter (ZMod k))).coeff n =
      ∑ i ∈ range N, residue k (q i) * (((quadraticParameter ℤ ^ i).coeff n : ℤ) : ZMod k) := by
  simp only [reducePoly, Polynomial.sum_comp, Polynomial.monomial_comp,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  apply sum_congr rfl
  intro i _
  rw [zz61 (ZMod k)]
theorem zz6j {p m : ℕ} [Fact p.Prime] (split : p = 6*m + 1) :
    (reducePoly (p^2) gD (2*m+1)).comp (quadraticParameter (ZMod (p^2))) =
      reducePoly (p^2) gA (4*m+1) := by
  obtain ⟨_, hD, _, hA⟩ := zz4x split
  ext n
  by_cases hn : n < p
  · rw [← hD, ← hA, compose_coeff, zz01, if_pos hn]
    symm
    have hmatch : MatchesMod (p^2)
        (∑ i ∈ range p, gD i * (((quadraticParameter ℤ ^ i).coeff n : ℤ) : ℚ))
        (∑ i ∈ range p, residue (p^2) (gD i) *
          (((quadraticParameter ℤ ^ i).coeff n : ℤ) : ZMod (p^2))) := by
      apply MatchesMod.sum
      intro i hi
      exact (MatchesMod.of_integral (zz0q split (mem_range.mp hi) 2).1).mul
        (MatchesMod.intCast _ _)
    rw [← zz3y p n hn] at hmatch
    exact hmatch.value
  · have hd : (reducePoly (p^2) gD (2*m+1)).natDegree ≤ 2*m :=
      Nat.le_of_lt_succ (zz0i _ _ (by omega))
    have hpdeg : (quadraticParameter (ZMod (p^2))).natDegree ≤ 2 := by
      unfold quadraticParameter
      compute_degree
    have hc := (Polynomial.natDegree_comp_le
        (p := reducePoly (p^2) gD (2*m+1)) (q := quadraticParameter (ZMod (p^2)))).trans (Nat.mul_le_mul hd hpdeg)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hc (by omega)),
      zz01, if_neg (by omega)]
end DombGaussTruncation
end
end

section
noncomputable section
namespace DombScalar
open DombNorm DombGaussTruncation Polynomial Finset
open scoped Polynomial
private theorem zz4s {R : Type*} [CommRing R] (h4 : (4:R)≠0) :
    (quadraticParameter R).natDegree = 2 := by
  have e : quadraticParameter R = C (-(4:R))*X^2 + C (4:R)*X^1 := by
    rw [quadraticParameter,C_neg,show C (4:R)=(4:R[X]) by exact map_ofNat C 4]
    ring
  rw [e,natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ (neg_ne_zero.mpr h4)]
  rw [natDegree_C_mul_X_pow _ _ h4,natDegree_C_mul_X_pow _ _ (neg_ne_zero.mpr h4)]
  decide
theorem zz1o {p m : ℕ} [Fact p.Prime] (hm : p=6*m+1)
    {hD kD hA kA : (ZMod p)[X]}
    (jD : Jet (squareRed p) (p:ZMod (p^2)) (reducePoly (p^2) gD (2*m+1)) m hD kD)
    (hdeg : hD.natDegree = m)
    (jA : Jet (squareRed p) (p:ZMod (p^2)) (reducePoly (p^2) gA (4*m+1)) (2*m) hA kA) :
    ∃ G : PowerSeries (ZMod p),
    PowerSeries.mk (fun i => if i≤6*m then (SplitDomb.v p (6*m-i):ZMod p) else 0) * G = 1 ∧
    (∑ i ∈ range (6*m+1), (i:ZMod p)*PowerSeries.coeff i G *
      ((SplitDomb.v p (6*m+i)/(p:ℤ):ℤ):ZMod p)) = 6*traceQuot hA kA (2*m) := by
  have hp := (Fact.out : p.Prime)
  have pos := hp.two_le
  have hπ : squareRed p (p:ZMod (p^2))=0 := by rw [map_natCast,ZMod.natCast_self]
  have jC := jD.square hπ
  rw [zz8l hm] at jC
  obtain ⟨G,hG,he⟩ := zz35 hm jC
  have hDnz : hD≠0 := ne_zero_of_natDegree_gt (by omega : 0 < hD.natDegree)
  have h4 : (4:ZMod p)≠0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 4 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hW : (4:ZMod (p^2))≠0 := by
    intro hz
    have := congrArg (squareRed p) hz
    rw [map_ofNat,map_zero] at this
    exact h4 this
  let φ := quadraticParameter (ZMod (p^2))
  have hw := zz4s hW
  have hf : φ.map (squareRed p) = quadraticParameter (ZMod p) := by
    simp only [φ,quadraticParameter,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,
      Polynomial.map_X,Polynomial.map_ofNat]
  have hfdeg : (φ.map (squareRed p)).natDegree=φ.natDegree := by rw [hf,zz4s h4]; exact hw.symm
  have ja' : Jet (squareRed p) (p:ZMod (p^2)) ((reducePoly (p^2) gD (2*m+1)).comp φ)
      (m*φ.natDegree) hA kA := by
    change Jet _ _ ((reducePoly _ _ _).comp (quadraticParameter _)) _ _ _
    rw [zz6j hm,show φ.natDegree=2 from hw,Nat.mul_comm m 2]
    exact jA
  have tr := jD.trace_comp φ ja' hπ (fun _ _ e => zz1g e) hDnz hdeg hfdeg
    (by rw [show φ.natDegree=2 from hw]; decide) (by rw [hf]; simp [quadraticParameter])
  rw [show φ.natDegree=2 from hw,Nat.mul_comm m 2,Nat.cast_ofNat] at tr
  rw [zzag hD kD m hDnz] at he
  exact ⟨G,hG,by rw [he,tr]; ring⟩
end DombScalar
end
end

section
noncomputable section
namespace DombNorm
open Polynomial
private abbrev reduceSquare (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) _
theorem zzap (p : ℕ) [Fact p.Prime] (a : ZMod (p^2)) (ha : reduceSquare p a=0) :
    (p:ZMod (p^2)) ∣ a := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast] at ha
  obtain ⟨b,hb⟩ := (ZMod.natCast_eq_zero_iff n p).mp ha
  exact ⟨b,by rw [hb,Nat.cast_mul]⟩
theorem zz5w {p : ℕ} [Fact p.Prime] (F : (ZMod (p^2))[X]) (d : ℕ)
    (hd : (F.map (reduceSquare p)).natDegree ≤ d) :
    ∃ k : (ZMod p)[X], Jet (reduceSquare p) (p:ZMod (p^2)) F d (F.map (reduceSquare p)) k :=
  Jet.zzav F d (by simp) (zzap p) hd
end DombNorm
end
end

section
noncomputable section
namespace DombGaussTruncation
open DombNorm DombScalar Polynomial Finset
open scoped Polynomial
private theorem map_residue {p : ℕ} (q : ℚ) (hu : IsUnit (q.den : ZMod (p^2))) :
    squareRed p (residue (p^2) q) = residue p q := by
  obtain ⟨a,d,hd,hunit,hq,hr⟩ := MatchesMod.of_integral hu
  have mh : MatchesMod p q (squareRed p (residue (p^2) q)) := by
    refine ⟨a,d,hd,?_,hq,?_⟩
    · simpa using hunit.map (squareRed p)
    · simpa using congrArg (squareRed p) hr
  exact mh.value.symm
private theorem zz49 {p : ℕ} (q : ℕ → ℚ) (d N : ℕ) (hd : d<N)
    (int : ∀ i < N, IsUnit ((q i).den : ZMod (p^2)))
    (vanish : ∀ i, d < i → i < N → residue p (q i)=0) :
    (reducePoly (p^2) q N).map (squareRed p) = reducePoly p q (d+1) := by
  ext i
  rw [coeff_map,zz01,zz01]
  split_ifs with h h'
  · exact map_residue _ (int i h)
  · rw [map_residue _ (int i h),vanish i (by omega) h]
  · omega
  · exact map_zero _
theorem D_head {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) :
    (reducePoly (p^2) gD (2*m+1)).map (squareRed p) = reducePoly p gD (m+1) :=
  zz49 _ _ _ (by omega) (fun i hi => (zz0q split (by omega : i<p) 2).1)
    (fun i hi hj => zzaa split hi (by omega))
theorem A_head {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) :
    (reducePoly (p^2) gA (4*m+1)).map (squareRed p) = reducePoly p gA (2*m+1) :=
  zz49 _ _ _ (by omega) (fun i hi => (zz0q split (by omega : i<p) 2).2)
    (fun i hi hj => zzab split hi (by omega))
private theorem zz4t {p d a n : ℕ} [Fact p.Prime]
    (good : ∀ j<n, 0 < d*j+a ∧ d*j+a<p) : (progression d a n : ZMod p) ≠ 0 := by
  simp only [progression,Nat.cast_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi
  have h := good i (mem_range.mp hi)
  exact fun z => Nat.not_dvd_of_pos_of_lt h.1 h.2 ((ZMod.natCast_eq_zero_iff _ _).mp z)
private theorem boundary {p : ℕ} [Fact p.Prime] (d a e b n : ℕ)
    (hd : 0<d) (he : 0<e) (hc : (d*e).Coprime p) (hn : n<p)
    (left : ∀ j<n, 0<d*j+a ∧ d*j+a<p) (right : ∀ j<n, 0<e*j+b ∧ e*j+b<p) :
    residue p (DombGauss.gaussCoeff ((a:ℚ)/d) ((b:ℚ)/e) n) ≠ 0 := by
  have eq := (zz1w (p:=p) d a e b n 1 hd he hc hn).2
  have tr := (Fact.out : p.Prime).coprime_factorial_of_lt hn
  have hden : (denominator d e n).Coprime p := (hc.pow_left n).mul_left (tr.symm.pow_left 2)
  have den := ((ZMod.isUnit_iff_coprime _ _).mpr hden).ne_zero
  have clean : residue p (DombGauss.gaussCoeff ((a:ℚ)/d) ((b:ℚ)/e) n) =
      ((progression d a n : ZMod p)*(progression e b n : ZMod p)) * (denominator d e n : ZMod p)⁻¹ := by
    apply Eq.mp (congrArg (fun k : ℕ => residue k (DombGauss.gaussCoeff ((a:ℚ)/d) ((b:ℚ)/e) n) =
      ((progression d a n : ZMod k)*(progression e b n : ZMod k)) * (denominator d e n : ZMod k)⁻¹) (pow_one p))
    simpa only [Nat.cast_mul] using eq
  rw [clean]
  exact mul_ne_zero (mul_ne_zero (zz4t left) (zz4t right)) (inv_ne_zero den)
private theorem coprimes {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) :
    (6*3).Coprime p ∧ (3*3).Coprime p := by
  have hp := (Fact.out : p.Prime)
  have hmin := hp.two_le
  have h2 : (2:ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have h3 : (3:ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  exact ⟨(h2.mul_left h3).mul_left h3,h3.mul_left h3⟩
theorem D_degree {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) :
    (reducePoly p gD (m+1)).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (Nat.le_of_lt_succ (zz0i _ _ (by omega)))
  rw [zz01,if_pos (by omega)]
  exact boundary 6 1 3 1 m (by decide) (by decide) (coprimes split).1 (by omega)
    (by intro j hj; omega) (by intro j hj; omega)
theorem A_degree {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) :
    (reducePoly p gA (2*m+1)).natDegree = 2*m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (Nat.le_of_lt_succ (zz0i _ _ (by omega)))
  rw [zz01,if_pos (by omega)]
  exact boundary 3 1 3 2 (2*m) (by decide) (by decide) (coprimes split).2 (by omega)
    (by intro j hj; omega) (by intro j hj; omega)
theorem zz99 {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) {h k : (ZMod p)[X]}
    (jet : Jet (squareRed p) (p:ZMod (p^2)) (reducePoly (p^2) gA (4*m+1)) (2*m) h k) :
    h.natDegree = 2*m := by rw [←jet.head_eq (by simp),A_head split,A_degree split]
theorem zzbz {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) :
    ∃ h k : (ZMod p)[X], Jet (squareRed p) (p:ZMod (p^2)) (reducePoly (p^2) gD (2*m+1)) m h k ∧
      h.natDegree=m := by
  let F := reducePoly (p^2) gD (2*m+1)
  have hd : (F.map (squareRed p)).natDegree = m := (congrArg natDegree (D_head split)).trans (D_degree split)
  obtain ⟨k,hk⟩ := zz5w F m hd.le
  exact ⟨_,k,hk,hd⟩
theorem zzc0 {p m : ℕ} [Fact p.Prime] (split : p=6*m+1) :
    ∃ h k : (ZMod p)[X], Jet (squareRed p) (p:ZMod (p^2)) (reducePoly (p^2) gA (4*m+1)) (2*m) h k ∧
      h.natDegree=2*m := by
  let F := reducePoly (p^2) gA (4*m+1)
  have hd : (F.map (squareRed p)).natDegree = 2*m := (congrArg natDegree (A_head split)).trans (A_degree split)
  obtain ⟨k,hk⟩ := zz5w F (2*m) hd.le
  exact ⟨_,k,hk,hd⟩
end DombGaussTruncation
end
end

section
noncomputable section
namespace DombScalar
open DombNorm DombGaussTruncation Polynomial Finset
open scoped Polynomial
theorem zz3k {p m : ℕ} [Fact p.Prime] (hm : p=6*m+1)
    {h k : (ZMod p)[X]}
    (jA : Jet (squareRed p) (p:ZMod (p^2)) (reducePoly (p^2) gA (4*m+1)) (2*m) h k) :
    ∃ G : PowerSeries (ZMod p),
    PowerSeries.mk (fun i => if i≤6*m then (SplitDomb.v p (6*m-i):ZMod p) else 0) * G = 1 ∧
    (∑ i ∈ range (6*m+1), (i:ZMod p)*PowerSeries.coeff i G *
      ((SplitDomb.v p (6*m+i)/(p:ℤ):ℤ):ZMod p)) = 6*traceQuot h k (2*m) := by
  obtain ⟨_,_,jD,dD⟩ := zzbz hm
  exact zz1o hm jD dD jA
end DombScalar
end
end

section
namespace DombCM
open SunTeich SplitDomb
variable {p u : ℕ} [Fact p.Prime]
private theorem choose_top (hp : p.Prime) {k : ℕ} (hk : k<p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (p.choose (k+1):ZMod p)=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (Nat.succ_ne_zero _) hk)
    have a := Nat.choose_succ_succ (p-1) k
    simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le] at a
    have b := congrArg (fun n : ℕ => (n:ZMod p)) a
    push_cast at b
    rw [e,ih (by omega)] at b
    rw [pow_succ]
    linear_combination -b
private theorem four_ne (hp : p.Prime) (sp : p=3*u+1) : (4:ZMod p)≠0 := by
  intro e
  have dvd := (ZMod.natCast_eq_zero_iff 4 p).mp e
  have div : p ∣ 2 := hp.dvd_of_dvd_pow (n:=2) (by simpa using dvd)
  have le := Nat.le_of_dvd (by decide : 0<2) div
  have pos := hp.one_lt
  omega
theorem actual_head (hp : p.Prime) (sp : p=3*u+1) :
    (v p (p-1):ZMod p) = (4:ZMod p)^u*((2*u).choose u:ZMod p)^2 := by
  have p3 : 3*u=p-1 := by omega
  have even : Even u := by
    have h := hp.odd_of_ne_two (by have := hp.one_lt; omega)
    obtain ⟨k,hk⟩ := h
    exact ⟨u/2,by omega⟩
  have h := choose_top hp (k:=u) (by omega)
  rw [←p3,even.neg_one_pow] at h
  rw [split_head hp sp]
  simp only [HankelInert.transformWeight,Nat.cast_mul,Nat.cast_pow,h,mul_one]
  rw [show 2*(p-1)-2*u=u+(p-1) by omega,pow_add,ZMod.pow_card_sub_one_eq_one (four_ne hp sp),mul_one]
theorem zz59 (hp : p.Prime) (sp : p=3*u+1) (x y : ℤ)
    (rep : x^2+3*y^2=(p:ℤ)) (t T : (ZMod (p^2)))
    (head : red p t=(v p (p-1):ZMod p))
    (trace : (p:(ZMod (p^2)))*T=2*((((2*u).choose u):(ZMod (p^2)))^(p-1)-1)) :
    t^p*(1-(p:(ZMod (p^2)))*T)=4*(x:(ZMod (p^2)))^2-2*(p:(ZMod (p^2))) := by
  let b := (((2*u).choose u):(ZMod (p^2)))
  have nz := zz3r hp sp
  rw [actual_head hp sp] at nz
  have bn : ((2*u).choose u:ZMod p)≠0 := by intro z; simp [z] at nz
  have nil : (b^(p-1)-1)^2=0 := zz3a (by
    simp [b,ZMod.pow_card_sub_one_eq_one bn])
  have lower : b^p=b*b^(p-1) := by
    rw [←pow_succ',Nat.sub_add_cancel hp.one_le]
  have l : (b^(p-1))^2*(1-2*(b^(p-1)-1))=1 := by
    linear_combination -(2*b^(p-1)+1)*nil
  rw [zz2f,head,actual_head hp sp,teich_mul,teich_pow ((2*u).choose u:ZMod p) 2,zz11,trace]
  change teich ((4:ZMod p)^u)*(b^p)^2*(1-2*(b^(p-1)-1))=_
  rw [lower,mul_pow,mul_assoc,show b^2*(b^(p-1))^2*(1-2*(b^(p-1)-1))=b^2 by rw [mul_assoc,l,mul_one]]
  exact cm_scalar_sq hp sp x y rep
end DombCM
end

section
namespace DombCM
open Matrix Finset SplitDomb OMA.S_oeis_a228289
theorem zzbd {p : ℕ} (hp : 0<p) :
    (Matrix.of fun i j : Fin p => v p (i.val+j.val)).det = (4:ℤ)^(p*(p-1)) * a p := by
  classical
  let f (k : ℕ) := (4:ℤ)^(2*(p-1)-k)*domb k
  let D : Matrix (Fin p) (Fin p) ℤ := diagonal (fun i : Fin p => (4:ℤ)^(p-1-i.val))
  let M : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun i j => domb (i.val+j.val)
  have ht : (Matrix.of fun i j : Fin p => v p (i.val+j.val)) =
      Matrix.of (fun i j : Fin p => PascalHankel.transform (-1:ℤ) f (i.val+j.val)) := by
    ext i j
    exact (zzak hp (by have := i.isLt;have := j.isLt;omega)).symm
  have hf : (Matrix.of fun i j : Fin p => f (i.val+j.val))=D*M*D := by
    ext i j
    simp only [Matrix.of_apply,f,D,M,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rw [show 2*(p-1)-(i.val+j.val)=(p-1-i.val)+(p-1-j.val) by have := i.isLt;have := j.isLt;omega,pow_add]
    ring
  have exp : (∑ i : Fin p, (p-1-i.val))*2=p*(p-1) := by
    rw [Fin.sum_univ_eq_sum_range, sum_range_reflect (fun i : ℕ => i),sum_range_id_mul_two]
  rw [ht, PascalHankel.zz96, hf, det_mul, det_mul]
  change D.det*M.det*D.det = _*M.det
  rw [mul_right_comm]
  dsimp only [D]
  rw [det_diagonal,prod_pow_eq_pow_sum, ←pow_two, ←pow_mul,exp]
theorem zz53 {p u : ℕ} (hp : p.Prime) (sp : p=3*u+1) :
    (a p : ZMod (p^2)) = (Matrix.of fun i j : Fin p => (v p (i.val+j.val):ZMod (p^2))).det := by
  have h := congrArg (Int.castRingHom (ZMod (p^2))) (zzbd hp.pos)
  rw [RingHom.map_det,map_mul,map_pow,map_ofNat,four_pow hp sp,one_mul] at h
  exact h.symm
end DombCM
end

section
namespace SplitDomb
open Matrix Finset
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
private theorem zz79 (ε : R) (sq : ε*ε=0) (f : ι → R) (s : Finset ι) :
    ∏ i ∈ s, (1+ε*f i) = 1+ε*∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ih]
    linear_combination (f i * ∑ j ∈ s, f j) * sq
theorem zz4h (ε : R) (sq : ε*ε=0) (M : Matrix ι ι R) :
    (1 + ε • M).det = 1+ε*M.trace := by
  classical
  let A := (1 + ε • M : Matrix ι ι R)
  have off (i j : ι) (hne : i≠j) : A i j = ε*M i j := by simp [A,one_apply,hne]
  have vanish (σ : Equiv.Perm ι) (hn : σ≠1) : (∏ i, A (σ i) i)=0 := by
    obtain ⟨i,hi⟩ : ∃ i, σ i≠i := by
      by_contra! hf
      exact hn (Equiv.ext fun j => hf j)
    have hij : i ≠ σ.symm i := by
      intro he
      exact hi (by simpa using congrArg σ he)
    have divis := Finset.prod_dvd_prod_of_subset {i,σ.symm i} Finset.univ
      (fun k => A (σ k) k) (Finset.subset_univ _)
    have zero : (∏ k ∈ ({i, σ.symm i} : Finset ι), A (σ k) k) = 0 := by
      simp only [Finset.prod_pair hij,Equiv.apply_symm_apply,off _ _ hi,off _ _ hij]
      linear_combination (M (σ i) i * M i (σ.symm i)) * sq
    rw [zero] at divis
    exact zero_dvd_iff.mp divis
  change A.det = _
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simpa [A, Matrix.trace] using zz79 ε sq (fun i => M i i) Finset.univ
  · intro σ _ hn
    simp [vanish σ hn]
  · simp
theorem zz7r (ε : R) (sq : ε*ε=0) (U G L : Matrix ι ι R) (inverse : U*G=1) :
    (U+ε•L).det = U.det * (1+ε*(G*L).trace) := by
  have hmat : U*(1+ε•(G*L)) = U+ε•L := by rw [mul_add,mul_one,Matrix.mul_smul,
    ← Matrix.mul_assoc,inverse, one_mul]
  rw [← hmat, Matrix.det_mul, zz4h ε sq]
end SplitDomb
end

section
namespace SplitDomb
open Matrix Finset
variable {R : Type*} [CommRing R]
private def upper (n : ℕ) (h : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.val ≤ j.val then h (j.val-i.val) else 0
private theorem bounded_sum (n : ℕ) (i j : ℕ) (hj : j ≤ n) (f : ℕ → R) :
    ∑ k ∈ range n, (if i ≤ k ∧ k < j then f k else 0) =
      ∑ k ∈ range (j-i), f (i+k) := by
  rw [← sum_filter]
  have eq : (range n).filter (fun k => i ≤ k ∧ k < j) = Finset.Ico i j := by
    ext k
    simp
    omega
  rw [eq, sum_Ico_eq_sum_range]
theorem zzcm {n : ℕ} (h g : ℕ → R)
    (inv : ∀ k < n, ∑ r ∈ range (k+1), h r*g (k-r) = if k=0 then 1 else 0) :
    upper n h * upper n g = 1 := by
  ext i j
  rw [mul_apply,Matrix.one_apply]
  by_cases hij : i.val ≤ j.val
  · let d := j.val-i.val
    have hd : d<n := by dsimp [d]; omega
    let F (k : ℕ) := h (k-i.val)*g (j.val-k)
    trans ∑ k ∈ range n, if i.val ≤ k ∧ k < j.val+1 then F k else 0
    · rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro k _
      simp only [upper,Matrix.of_apply,F]
      split_ifs <;> first | rfl | (exfalso; omega) | simp
    rw [bounded_sum _ _ _ (by omega)]
    have len : j.val+1-i.val=d+1 := by dsimp [d]; omega
    rw [len]
    have same : (∑ k ∈ range (d+1), F (i.val+k)) = ∑ k ∈ range (d+1), h k*g (d-k) := by
      apply sum_congr rfl
      intro k _
      simp [F,d,Nat.sub_sub]
    rw [same,inv _ hd]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | dsimp [d] at *; omega
  · have ne : i ≠ j := fun he => hij (he ▸ le_refl _)
    rw [if_neg ne]
    apply Finset.sum_eq_zero
    intro k _
    simp only [upper,Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | simp
private theorem row_tail {n : ℕ} (g e : ℕ → R) (i : Fin n) :
    (upper n g * (upper n e)ᵀ) i i = ∑ k ∈ range (n-i.val), g k*e k := by
  rw [mul_apply]
  trans ∑ k ∈ range n, if i.val ≤ k ∧ k < n then g (k-i.val)*e (k-i.val) else 0
  · rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    simp only [upper,Matrix.of_apply,Matrix.transpose_apply]
    by_cases le : i.val ≤ k.val
    · rw [if_pos le,if_pos le,if_pos ⟨le,k.isLt⟩]
    · rw [if_neg le,if_neg le,if_neg (fun h => le h.1),zero_mul]
  rw [bounded_sum _ _ _ le_rfl]
  simp
private theorem staircase (q : ℕ → R) (n : ℕ) :
    ∑ i ∈ range n, ∑ k ∈ range (n-i), q k = ∑ k ∈ range n, (n-k:ℕ)*q k := by
  have pad (i : ℕ) :
      ∑ k ∈ range (n-i), q k = ∑ k ∈ range n, if k < n-i then q k else 0 := by
    rw [←sum_filter]
    congr 1
    ext k
    simp
    omega
  simp_rw [pad]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have cond (i : ℕ) : k < n-i ↔ i < n-k := by omega
  simp_rw [cond]
  rw [←sum_filter]
  have eq : (range n).filter (fun i => i<n-k) = range (n-k) := by ext i; simp; omega
  simp [eq]
theorem zz9a (g e : ℕ → R) (n : ℕ) :
    (upper n g * (upper n e)ᵀ).trace = ∑ k ∈ range n, (n-k:ℕ)*(g k*e k) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, row_tail]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range (n-i), g k*e k) n]
  exact staircase _ _
theorem zzcn {n : ℕ} (ε : R) (square : ε*ε=0) (h g e : ℕ → R)
    (inv : ∀ k < n, ∑ r ∈ range (k+1), h r*g (k-r) = if k=0 then 1 else 0) :
    (upper n h + ε • (upper n e)ᵀ).det =
    (h 0)^n * (1+ε*(∑ k ∈ range n, (n-k:ℕ)*(g k*e k))) := by
  rw [zz7r ε square _ (upper n g) _ (zzcm h g inv),
    zz9a, Matrix.det_of_isUpperTriangular]
  · simp [upper]
  · intro i j hij
    exact if_neg (show ¬i.val ≤ j.val from Nat.not_le.mpr hij)
end SplitDomb
end

section
namespace A228289
open Finset Equiv.Perm
theorem sign_revPerm (n : ℕ) :
    sign (Fin.revPerm (n := n)) = (-1 : ℤˣ)^(n/2) := by
  rw [sign_eq_prod_prod_Iio]
  have row (j : Fin n) :
      (∏ i ∈ Iio j, if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) =
        (-1 : ℤˣ)^j.val := by
    calc
      _ = ∏ _i ∈ Iio j, (-1 : ℤˣ) := by
        apply prod_congr rfl
        intro i hi
        exact if_neg (by simpa only [Fin.revPerm_apply, Fin.rev_lt_rev] using
          (not_lt_of_ge (mem_Iio.mp hi).le))
      _ = _ := by simp
  simp_rw [row]
  clear row
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, ← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [neg_one_pow_eq_pow_mod_two (n/2+n), neg_one_pow_eq_pow_mod_two ((n+1)/2)]
    congr 1
    rw [Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [he, add_zero, Nat.mod_mod, show (n+1)/2=n/2 by omega]
    · rw [ho, show (n+1)/2=n/2+1 by omega, Nat.add_mod (n/2) 1 2]
theorem zz2z {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    (M.submatrix id Fin.rev).det = (-1 : R)^(n/2) * M.det := by
  rw [show M.submatrix id Fin.rev = M.submatrix id (Fin.revPerm (n := n)) from rfl,
    Matrix.det_permute', sign_revPerm]
  simp
end A228289
end

section
namespace SplitDomb
open Matrix Finset
theorem hankel_lift {R : Type*} [CommRing R] {n : ℕ} (ε : R) (square : ε*ε=0)
    (v g e : ℕ → R) (e0 : e 0=0)
    (tail : ∀ k, 0 < k → k < n → v (n-1+k) = ε * e k)
    (inv : ∀ k < n, ∑ r ∈ range (k+1), v (n-1-r)*g (k-r) = if k=0 then 1 else 0) :
    (Matrix.of (fun i j : Fin n => v (i.val+j.val))).det =
      (-1:R)^(n/2) * (v (n-1))^n * (1+ε*(∑ k ∈ range n, (n-k:ℕ)*(g k*e k))) := by
  let h (k : ℕ) := v (n-1-k)
  let T := upper n h + ε • (upper n e)ᵀ
  have he : Matrix.of (fun i j : Fin n => v (i.val+j.val)) = T.submatrix id Fin.rev := by
    ext i j
    simp only [Matrix.of_apply,T,Matrix.submatrix_apply,id_eq,Matrix.add_apply,Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul,upper, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    split_ifs <;> rename_i h1 h2
    · have hz : i.val - (n - (j.val+1))=0 := by omega
      have ne : n-1-(n-(j.val+1)-i.val) = i.val+j.val := by omega
      simp [h,e0,hz,ne]
    · have ne : n-1-(n-(j.val+1)-i.val) = i.val+j.val := by omega
      simp [h,ne]
    · have hk : 0 < i.val-(n-(j.val+1)) := by omega
      have lt : i.val-(n-(j.val+1))<n := by omega
      have he' : n-1+(i.val-(n-(j.val+1)))=i.val+j.val := by omega
      simpa [he'] using tail _ hk lt
    · omega
  rw [he,A228289.zz2z]
  dsimp only [T]
  rw [zzcn ε square h g e inv]
  simp [h,mul_assoc]
end SplitDomb
end

section
namespace DombCM
open PowerSeries Finset SunTeich SplitDomb
variable {p : ℕ} [Fact p.Prime]
theorem zz5x {a b : (ZMod (p^2))} (h : red p a=red p b) : (p:(ZMod (p^2)))*a=(p:(ZMod (p^2)))*b := by
  have kill (z : (ZMod (p^2))) (hz : red p z=0) : (p:(ZMod (p^2)))*z=0 := by
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast,ZMod.natCast_eq_zero_iff] at hz
    obtain ⟨k,rfl⟩ := hz
    rw [Nat.cast_mul,←mul_assoc,←pow_two,←Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have zero := kill (a-b) (by rw [map_sub,h,sub_self])
  linear_combination zero
theorem zzbn {u : ℕ} (hp : p.Prime) (sp : p=3*u+1) (G : PowerSeries (ZMod p))
    (inv : mk (fun j => if j≤p-1 then (v p (p-1-j):ZMod p) else 0)*G=1) :
    ∃ g : ℕ → (ZMod (p^2)), (∀ k,red p (g k)=coeff k G) ∧
       ∀ k<p, ∑ r ∈ range (k+1), (v p (p-1-r):(ZMod (p^2)))*g (k-r) = if k=0 then 1 else 0 := by
  let H : PowerSeries (ZMod (p^2)) := mk fun j => if j≤p-1 then (v p (p-1-j):(ZMod (p^2))) else 0
  have hu : IsUnit H := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [H,←coeff_zero_eq_constantCoeff_apply] using head_unit hp sp
  obtain ⟨a,ha⟩ := hu
  let L : PowerSeries (ZMod (p^2)) := ↑a⁻¹
  have prod : H*L=1 := by rw [←ha];exact a.mul_inv
  have mapH : PowerSeries.map (red p) H=mk (fun j => if j≤p-1 then (v p (p-1-j):ZMod p) else 0) := by
    ext j
    simp [H,apply_ite (red p)]
  have mapL : PowerSeries.map (red p) L=G := by
    have g := congrArg (PowerSeries.map (red p)) prod
    rw [map_mul,map_one] at g
    rw [←mapH] at inv
    calc
      _ = (PowerSeries.map (red p) L) * (PowerSeries.map (red p) H * G) := by rw [inv,mul_one]
      _ = (PowerSeries.map (red p) H * PowerSeries.map (red p) L) * G := by ring
      _ = G := by rw [g,one_mul]
  refine ⟨fun i => coeff i L,fun i => ?_,fun k hk => ?_⟩
  · rw [←mapL,coeff_map]
  · have c := congrArg (coeff k) prod
    rw [coeff_one,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at c
    rw [←c]
    apply sum_congr rfl
    intro r hr
    dsimp only [H]
    rw [coeff_mk,if_pos (by have := mem_range.mp hr;omega)]
theorem zz4e {u : ℕ} (hp : p.Prime) (sp : p=3*u+1) (G : PowerSeries (ZMod p))
    (inv : mk (fun j => if j≤p-1 then (v p (p-1-j):ZMod p) else 0)*G=1) :
    let T := ∑ j ∈ range p,(j:ZMod p)*coeff j G*((v p (p-1+j)/(p:ℤ):ℤ):ZMod p)
    (OMA.S_oeis_a228289.a p:(ZMod (p^2))) = (-1:(ZMod (p^2)))^(p/2)*(v p (p-1):(ZMod (p^2)))^p*(1-(p:(ZMod (p^2)))*teich T) := by
  intro T
  let V (k : ℕ) : (ZMod (p^2)) := (v p k:(ZMod (p^2)))
  let e (k : ℕ) : (ZMod (p^2)) := if k=0 then 0 else ((v p (p-1+k)/(p:ℤ):ℤ):(ZMod (p^2)))
  obtain ⟨g,gred,gcoef⟩ := zzbn hp sp G inv
  have nil : (p:(ZMod (p^2)))*(p:(ZMod (p^2)))=0 := by rw [←pow_two,←Nat.cast_pow,ZMod.natCast_self]
  have tail (k : ℕ) (hk : 0<k) (_ : k<p) : V (p-1+k)=(p:(ZMod (p^2)))*e k := by
    have dvd := tail_dvd hp (k:=p-1+k) (by have := hp.one_le;omega)
    dsimp [V,e]
    rw [if_neg hk.ne',←Int.cast_natCast p,←Int.cast_mul,mul_comm,Int.ediv_mul_cancel dvd]
  have det := hankel_lift (n:=p) (p:(ZMod (p^2))) nil V g e (by simp [e]) tail gcoef
  rw [zz53 hp sp,det]
  let A := ∑ k ∈ range p, ((p-k:ℕ):(ZMod (p^2)))*(g k*e k)
  have r : red p A = -T := by
    dsimp [A,T]
    rw [map_sum,←sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have hle : k≤p := (mem_range.mp hk).le
    by_cases kz : k=0
    · simp [kz,e]
    · simp only [e,if_neg kz,map_mul,map_sub,map_natCast,map_intCast,gred,Nat.cast_sub hle,ZMod.natCast_self,zero_sub]
      ring
  have eq : (p:(ZMod (p^2)))*A = (p:(ZMod (p^2)))*(-teich T) := zz5x (by rw [map_neg,red_teich,r])
  change _*(1+(p:(ZMod (p^2)))*A)=_
  rw [eq,mul_neg,←sub_eq_add_neg]
end DombCM
end

section
namespace DombCM
open Finset SunTeich SplitDomb PowerSeries OMA.S_oeis_a228289
variable {p u : ℕ} [Fact p.Prime]
theorem zz3l (hp : p.Prime) (sp : p=3*u+1) (x y : ℤ)
    (rep : (p:ℤ)=x^2+3*y^2) (G : PowerSeries (ZMod p))
    (inv : mk (fun j => if j≤p-1 then (v p (p-1-j):ZMod p) else 0)*G=1)
    (value : (∑ j ∈ range p,(j:ZMod p)*coeff j G*((v p (p-1+j)/(p:ℤ):ℤ):ZMod p)) =
      2*(((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p)) :
    a p ≡ (-1)^((p-1)/2)*(4*x^2-2*p) [ZMOD (p:ℤ)^2] := by
  let B : ℕ := (2*u).choose u
  let q : ℤ := ((B:ℤ)^(p-1)-1)/(p:ℤ)
  let T := ∑ j ∈ range p,(j:ZMod p)*coeff j G*((v p (p-1+j)/(p:ℤ):ℤ):ZMod p)
  have nz := zz3r hp sp
  rw [actual_head hp sp] at nz
  have bn : (B:ZMod p)≠0 := by intro z;dsimp [B] at z;simp [z] at nz
  have dvd : (p:ℤ) ∣ (B:ℤ)^(p-1)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one bn,sub_self]
  have part : (p:ℤ)*q=(B:ℤ)^(p-1)-1 := by rw [mul_comm];exact Int.ediv_mul_cancel dvd
  have sq : (p:(ZMod (p^2)))*(q:(ZMod (p^2)))=(B:(ZMod (p^2)))^(p-1)-1 := by exact_mod_cast congrArg (fun n : ℤ => (n:(ZMod (p^2)))) part
  have trace : (p:(ZMod (p^2)))*teich T=2*((B:(ZMod (p^2)))^(p-1)-1) := by
    have e : red p (teich T) = red p (2*(q:(ZMod (p^2)))) := by simpa only [red_teich,map_mul,map_ofNat,map_intCast] using value
    rw [zz5x e,←sq]; ring
  have c := zz59 hp sp x y rep.symm (v p (p-1):(ZMod (p^2))) (teich T) (by simp) trace
  have h := zz4e hp sp G inv
  change (a p:(ZMod (p^2)))=(-1:(ZMod (p^2)))^(p/2)*(v p (p-1):(ZMod (p^2)))^p*(1-(p:(ZMod (p^2)))*teich T) at h
  rw [mul_assoc,c] at h
  have eqdiv : p/2=(p-1)/2 := by
    obtain ⟨n,eqn⟩ := hp.odd_of_ne_two (by have := hp.one_lt; omega)
    omega
  rw [eqdiv] at h
  rw [←Nat.cast_pow,←ZMod.intCast_eq_intCast_iff]
  push_cast
  exact h
end DombCM
end

section
namespace DombInert
open Finset Finset.Nat
private theorem hockey (n k : ℕ) : ∑ i ∈ range n, i.choose k = n.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ',Nat.add_comm]
theorem zz4n (p j k : ℕ) :
    ∑ a ∈ range p, (j+a).choose k =
      ∑ i ∈ antidiagonal k, j.choose i.1 * p.choose (i.2+1) := by
  simp_rw [Nat.add_choose_eq j]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => by rw [←mul_sum,hockey])
theorem zz95 (p j k : ℕ) :
    ∑ a ∈ range p, ∑ b ∈ range p, (j+a+b).choose k =
      ∑ i ∈ antidiagonal k, ∑ t ∈ antidiagonal i.1,
        (j.choose t.1 * p.choose (t.2+1)) * p.choose (i.2+1) := by
  simp_rw [zz4n p (j+_) k]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => by rw [←sum_mul,zz4n,sum_mul])
theorem zz9d {p : ℕ} (hp : p.Prime) (j k : ℕ) (low : k+1<p) :
    p ∣ ∑ a ∈ range p, (j+a).choose k := by
  rw [zz4n]
  apply Finset.dvd_sum
  intro i hi
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  exact dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)) _
theorem zz6o {p : ℕ} (hp : p.Prime) (j k : ℕ) (low : k+2≤p) :
    p^2 ∣ ∑ a ∈ range p, ∑ b ∈ range p, (j+a+b).choose k := by
  rw [zz95,pow_two]
  apply Finset.dvd_sum
  intro i hi
  apply Finset.dvd_sum
  intro t ht
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  have g := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  apply Nat.mul_dvd_mul (dvd_mul_of_dvd_right _ _) _
  · exact hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)
  · exact hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)
theorem zz9r {p : ℕ} (hp : p.Prime) (j k : ℕ) (mid : k+2<2*p) :
    p ∣ ∑ a ∈ range p, ∑ b ∈ range p, (j+a+b).choose k := by
  rw [zz95]
  apply Finset.dvd_sum
  intro i hi
  apply Finset.dvd_sum
  intro t ht
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  have g := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  by_cases lo : i.2+1<p
  · exact dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) lo) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)) _) _
end DombInert
end

section
namespace DombInert
open Finset HankelInert
theorem inert_row {p : ℕ} (hp : p.Prime) (inert : p%3=2) (w : ℕ → ℤ) (a : ℕ) :
    (p : ℤ) ∣ ∑ b ∈ range p, ∑ j ∈ range p,
      (w j * (transformWeight j : ℤ)) * ((j+(a+b)).choose (3*j) : ℤ) := by
  rw [sum_comm]
  apply Finset.dvd_sum
  intro j hj
  have jlt := mem_range.mp hj
  simp_rw [←Nat.add_assoc, ←mul_sum]
  by_cases high : p≤2*j
  · have d := dvd_trans (dvd_pow_self p (by decide : 2≠0)) (zz0m hp jlt high)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
  by_cases mid : p≤3*j
  · have d := zz10 hp (by omega) mid
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
  have wdiv := zz9d hp (j+a) (3*j) (by omega)
  apply dvd_mul_of_dvd_right _ _
  exact_mod_cast wdiv
theorem inert_total {p : ℕ} (hp : p.Prime) (inert : p%3=2) (w : ℕ → ℤ) :
    (p : ℤ)^2 ∣ ∑ a ∈ range p, ∑ b ∈ range p, ∑ j ∈ range p,
      (w j * (transformWeight j : ℤ)) * ((j+(a+b)).choose (3*j) : ℤ) := by
  conv_rhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  apply Finset.dvd_sum
  intro j hj
  have jlt := mem_range.mp hj
  simp_rw [←Nat.add_assoc, ←mul_sum]
  by_cases high : p≤2*j
  · have d := zz0m hp jlt high
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
  by_cases mid : p≤3*j
  · have d := zz10 hp (by omega) mid
    have wdiv := zz9r hp j (3*j) (by omega)
    rw [pow_two]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (by exact_mod_cast d) _) (by exact_mod_cast wdiv)
  have wdiv := zz6o hp j (3*j) (by omega)
  exact dvd_mul_of_dvd_right (by exact_mod_cast wdiv) _
end DombInert
end

section
namespace DombInert
open Finset OMA.S_oeis_a228289 HankelInert
private theorem zz6v (sun : SunIdentity) {p a b : ℕ} (ha : a<p) (hb : b<p) :
    4^(p-1-a)*domb (a+b)*4^(p-1-b) =
      ∑ j ∈ range p, ((4:ℤ)^(2*(p-1)-2*j)*(transformWeight j:ℤ))*
        ((j+(a+b)).choose (3*j):ℤ) := by
  rw [←zz8t sun (by omega) (by omega)]
  rw [show 2*(p-1)-(a+b)=(p-1-a)+(p-1-b) by omega,pow_add]
  ring
theorem weighted_row (sun : SunIdentity) {p : ℕ} (hp : p.Prime) (inert : p%3=2)
    (i : ℕ) (hi : i<p) :
    (p:ℤ) ∣ ∑ j ∈ range p, 4^(p-1-i)*domb (i+j)*4^(p-1-j) := by
  convert inert_row hp inert (fun j => (4:ℤ)^(2*(p-1)-2*j)) i using 1
  exact sum_congr rfl fun j hj => zz6v sun hi (mem_range.mp hj)
theorem zzc3 (sun : SunIdentity) {p : ℕ} (hp : p.Prime) (inert : p%3=2) :
    (p:ℤ)^2 ∣ ∑ i ∈ range p, ∑ j ∈ range p, 4^(p-1-i)*domb (i+j)*4^(p-1-j) := by
  convert inert_total hp inert (fun j => (4:ℤ)^(2*(p-1)-2*j)) using 1
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  exact zz6v sun (mem_range.mp hi) (mem_range.mp hj)
end DombInert
end

section
open Finset Matrix
namespace A228289
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem zz3v (B : Matrix ι ι ℤ) (i : ι) (p : ℤ)
    (hr : ∀ j, p ∣ B i j) (hc : ∀ j, p ∣ B j i) (hb : p ^ 2 ∣ B i i) :
    p ^ 2 ∣ B.det := by
  classical
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  by_cases hi : σ i = i
  · have h := Finset.dvd_prod_of_mem (fun j => B (σ j) j) (Finset.mem_univ i)
    rw [hi] at h
    exact hb.trans h
  · have hij : i ≠ σ.symm i := by
      intro he
      exact hi (by simpa using congrArg σ he)
    have h := Finset.prod_dvd_prod_of_subset {i, σ.symm i} Finset.univ
      (fun k => B (σ k) k) (Finset.subset_univ _)
    simp [hij] at h
    rw [pow_two]
    exact (mul_dvd_mul (hc (σ i)) (hr (σ.symm i))).trans h
theorem zz34 (A : Matrix ι ι ℤ) (hA : A.IsSymm)
    (i : ι) (v : ι → ℤ) (hv : v i = 1) (p : ℤ)
    (hker : ∀ j, p ∣ (A *ᵥ v) j) (hquad : p ^ 2 ∣ dotProduct v (A *ᵥ v)) :
    p ^ 2 ∣ A.det := by
  classical
  let T := (1 : Matrix ι ι ℤ).updateCol i v
  let B := Tᵀ * (A * T)
  have ht : T.det = 1 := by
    change ((1 : Matrix ι ι ℤ).updateCol i v).det = 1
    rw [← Matrix.cramer_apply, Matrix.cramer_one]
    exact hv
  have hsym : B.IsSymm := by
    change (Tᵀ * (A * T))ᵀ = Tᵀ * (A * T)
    simp [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
  have hi (k : ι) : (A * T) k i = (A *ᵥ v) k := by
    simp [Matrix.mul_apply, T, Matrix.mulVec, dotProduct]
  have hcol (j : ι) : B j i = ∑ k, T k j * (A *ᵥ v) k := by
    change (Tᵀ * (A * T)) j i = _
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hi]
  have hc (j : ι) : p ∣ B j i := by
    rw [hcol]
    exact Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_right (hker k) _)
  have hr (j : ι) : p ∣ B i j := by rw [hsym.apply j i]; exact hc j
  have hb : p ^ 2 ∣ B i i := by simpa [hcol, T, dotProduct] using hquad
  have h := zz3v B i p hr hc hb
  simpa [B, Matrix.det_mul, Matrix.det_transpose, ht] using h
end A228289
end

section
open Finset Matrix
namespace A228289
theorem zz2j (p : ℕ) (hp : Odd p) (f : ℕ → ℤ)
    (hrow : ∀ i < p, (p : ℤ) ∣ ∑ j ∈ range p,
      4 ^ (p - 1 - i) * f (i + j) * 4 ^ (p - 1 - j))
    (htotal : (p : ℤ) ^ 2 ∣ ∑ i ∈ range p, ∑ j ∈ range p,
      4 ^ (p - 1 - i) * f (i + j) * 4 ^ (p - 1 - j)) :
    (p : ℤ) ^ 2 ∣ (Matrix.of fun i j : Fin p => f (i.val + j.val)).det := by
  classical
  have hpos : 0 < p := by obtain ⟨t, ht⟩ := hp; omega
  let d (i : Fin p) : ℤ := 4 ^ (p - 1 - i.val)
  let D := diagonal d
  let A := Matrix.of fun i j : Fin p => f (i.val + j.val)
  let B := D * A * D
  have hb (i j : Fin p) : B i j = d i * f (i.val + j.val) * d j := by
    simp [B, D, A, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsym : B.IsSymm := by
    ext i j
    simp only [transpose_apply, hb, add_comm (j : ℕ) (i : ℕ)]
    ring
  have hrow' (i : Fin p) : (p : ℤ) ∣ (B *ᵥ fun _ => (1 : ℤ)) i := by
    simpa [mulVec, dotProduct, hb, d, ← Fin.sum_univ_eq_sum_range] using hrow i i.isLt
  have ht' : (p : ℤ) ^ 2 ∣ dotProduct (fun _ => 1) (B *ᵥ fun _ => 1) := by
    simpa [mulVec, dotProduct, hb, d, ← Fin.sum_univ_eq_sum_range] using htotal
  have h := zz34 B hsym ⟨0, hpos⟩ (fun _ => 1) rfl _ hrow' ht'
  have hp2 : IsCoprime (p : ℤ) 2 := by
    obtain ⟨k, hk⟩ := hp
    use 1, -(k : ℤ)
    rw [hk]
    push_cast
    ring
  have hfour : IsCoprime (p : ℤ) 4 := by convert hp2.pow_right (n := 2) using 1; norm_num
  have hD : IsCoprime ((p : ℤ) ^ 2) D.det := by
    rw [show D = diagonal d from rfl, det_diagonal]
    exact IsCoprime.prod_right (fun i _ => hfour.pow)
  rw [show B = D * A * D from rfl, det_mul, det_mul] at h
  exact hD.dvd_of_dvd_mul_left (hD.dvd_of_dvd_mul_right h)
end A228289
end

section
namespace DombInert
open OMA.S_oeis_a228289
theorem zz7i (sun : SunIdentity) (p : ℕ) (hp : p.Prime) (inert : p%3=2) :
    a p ≡ 0 [ZMOD (p:ℤ)^2] := by
  apply Int.modEq_zero_iff_dvd.mpr
  rcases hp.eq_two_or_odd with rfl | odd
  · change (2:ℤ)^2 ∣ (Matrix.of fun i j : Fin 2 => domb (i.val+j.val)).det
    rw [Matrix.det_fin_two]
    decide
  · exact A228289.zz2j p (Nat.odd_iff.mpr odd) domb (weighted_row sun hp inert)
      (zzc3 sun hp inert)
end DombInert
end

section
namespace DombInert
open OMA.S_oeis_a228289
theorem inert_branch (p : ℕ) (hp : p.Prime) (inert : p%3=2) :
    a p ≡ 0 [ZMOD (p:ℤ)^2] :=
  zz7i DombWZ.zza1 p hp inert
end DombInert
end

section
namespace A228289
theorem zz4i {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ)
    (tail : ∀ k, n ≤ k → k ≤ 2*n-2 → f k = 0) :
    (Matrix.of (fun i j : Fin n => f (i.val+j.val))).det =
      (-1 : R)^(n/2) * f (n-1)^n := by
  let M := Matrix.of fun i j : Fin n => f (i.val+j.val)
  let U := M.submatrix id Fin.rev
  have upper : U.IsUpperTriangular := by
    intro i j h
    have hji : j.val < i.val := h
    change f (i.val+(n-(j.val+1))) = 0
    exact tail _ (by omega) (by omega)
  have middle (i : Fin n) : U i i = f (n-1) := by
    change f (i.val+(n-(i.val+1))) = f (n-1)
    congr 1
    omega
  have unreverse : U.submatrix id Fin.rev = M := by
    ext i j
    simp [U, Matrix.submatrix_apply]
  calc
    M.det = (-1:R)^(n/2) * U.det := unreverse ▸ zz2z U
    _ = _ := by rw [Matrix.det_of_isUpperTriangular upper]; simp [middle]
theorem zz21 (f : ℕ → ℤ) (n modulus : ℕ)
    (tail : ∀ k, n ≤ k → k ≤ 2*n-2 → (f k : ZMod modulus) = 0) :
    ((Matrix.of (fun i j : Fin n => f (i.val+j.val))).det : ZMod modulus) =
      (-1 : ZMod modulus)^(n/2) * (f (n-1) : ZMod modulus)^n := by
  let M := Matrix.of (fun i j : Fin n => f (i.val+j.val))
  change (Int.castRingHom (ZMod modulus)) M.det = _
  rw [RingHom.map_det]
  exact zz4i (fun k => (f k : ZMod modulus)) n tail
end A228289
end

section
namespace CLFArithmetic
theorem zz6p (w : ℕ → ℤ)
    (we : ∀ h, w (2*h) = 4^h*(Nat.centralBinom h:ℤ)^2)
    (wo : ∀ h, w (2*h+1) = 0)
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    OMA.S_oeis_a228289.hankelDet w p ≡ (-1)^((p-1)/2) [ZMOD (p:ℤ)^2] := by
  have : Fact p.Prime := ⟨hp⟩
  have odd := hp.odd_of_ne_two ho
  obtain ⟨s,hs⟩ := odd
  have p2 : 2<p := by have := hp.two_le; omega
  have hdiv : p/2=(p-1)/2 := by omega
  have tail (k : ℕ) (lo:p≤k) (hi:k≤2*p-2) : (w k : ZMod (p^2))=0 := by
    rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
    · rw [show k=2*j by omega,we]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      have hz := zzck (p:=p) (h:=j) (by omega) (by omega)
      simpa [Nat.centralBinom] using hz
    · rw [show k=2*j+1 by omega,wo,Int.cast_zero]
  have det := A228289.zz21 w p (p^2) tail
  rw [hdiv] at det
  have top := top_power (p:=p) (h:=s) p2 (by omega)
  have ztop : (w (p-1) : ZMod (p^2))^p=1 := by
    rw [show p-1=2*s by omega,we,←Int.cast_pow,←Int.cast_one]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).2
    simpa [Nat.centralBinom] using top
  rw [ztop,mul_one] at det
  have final := (ZMod.intCast_eq_intCast_iff
    (OMA.S_oeis_a228289.hankelDet w p) ((-1:ℤ)^((p-1)/2)) (p^2)).1 (by
      simpa only [OMA.S_oeis_a228289.hankelDet, Int.cast_pow,Int.cast_neg,Int.cast_one] using det)
  simpa using final
end CLFArithmetic
end

section
namespace CLFTransform
open Finset OMA.S_oeis_a228289
private abbrev L := AddMonoidAlgebra ℤ (ℤ × ℤ)
private noncomputable def mon (x y : ℤ) : L := AddMonoidAlgebra.single (x,y) 1
private theorem mon_mul (x y u v : ℤ) : mon x y * mon u v = mon (x+u) (y+v) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]
private theorem mon_pow (x y : ℤ) (n : ℕ) : mon x y ^ n = mon (n*x) (n*y) := by
  simp [mon, AddMonoidAlgebra.single_pow]
private noncomputable def line (x y : ℤ) : L := mon x y + mon (-x) (-y)
private noncomputable def ct : L →+ ℤ where
  toFun z := z.coeff (0,0)
  map_zero' := rfl
  map_add' _ _ := rfl
private theorem ct_cmul (c : ℤ) (f : L) : ct ((c : L) * f) = c * ct f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul,Int.cast_id]
private theorem ct_mon (x y : ℤ) : ct (mon x y) = if x=0 ∧ y=0 then 1 else 0 := by
  change (AddMonoidAlgebra.single (x,y) (1:ℤ)).coeff (0,0) = _
  simp [Finsupp.single_apply, Prod.ext_iff]
private theorem line_pow (x y : ℤ) (n : ℕ) :
    line x y ^ n = ∑ i ∈ range (n+1), (n.choose i : L) *
      mon ((2 * (i:ℤ) - n) * x) ((2 * (i:ℤ) - n) * y) := by
  rw [line, add_pow]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := by simpa using hi
  rw [mon_pow,mon_pow,mon_mul,mul_comm _ (n.choose i : L),Nat.cast_sub h]
  congr 2 <;> ring
private def center (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n.choose (n/2) : ℤ) else 0
private theorem center_sum (n : ℕ) :
    (∑ i ∈ range (n+1), if 2*(i:ℤ)=n then (n.choose i : ℤ) else 0) = center n := by
  by_cases h : n%2=0
  · simp only [center,if_pos h]
    have eq (i : ℕ) : 2*(i:ℤ)=n ↔ i=n/2 := by omega
    simp_rw [eq]
    rw [sum_ite_eq',if_pos (by simp; omega)]
  · simp only [center,if_neg h]
    apply sum_eq_zero
    intro i _
    rw [if_neg (by omega)]
private theorem center_pair (x y u v : ℤ)
    (indep : ∀ a b : ℤ, (a*x+b*u=0 ∧ a*y+b*v=0) ↔ a=0 ∧ b=0) (n m : ℕ) :
    ct (line x y ^ n * line u v ^ m) = center n * center m := by
  rw [line_pow,line_pow,←center_sum,←center_sum,Finset.sum_mul,Finset.sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [show (n.choose i : L) * _ * ((m.choose j : L) * _) =
    (((n.choose i * m.choose j : ℕ) : ℤ) : L) *
      (mon ((2 * (i:ℤ) - n)*x) ((2 * (i:ℤ) - n)*y) *
       mon ((2 * (j:ℤ) - m)*u) ((2 * (j:ℤ) - m)*v)) by push_cast; ring,
    ct_cmul,mon_mul,ct_mon]
  simp only [indep,sub_eq_zero,Nat.cast_mul]
  by_cases hi : 2*(i:ℤ)=n <;> by_cases hj : 2*(j:ℤ)=m <;> simp [hi,hj]
private noncomputable abbrev A : L := 2 * (line 1 0 ^ 2 + line 0 1 ^ 2)
private theorem ct_A (n : ℕ) : ct (A ^ n) = clf n := by
  have ind (a b : ℤ) : (a*1+b*0=0 ∧ a*0+b*1=0) ↔ a=0 ∧ b=0 := by simp
  change ct ((2 * (line 1 0 ^ 2 + line 0 1 ^ 2)) ^ n) = _
  rw [mul_pow, show (2:L)^n = ((2^n : ℤ) : L) by norm_cast,ct_cmul, add_pow,map_sum,clf]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hd : j ≤ n := by simpa using hj
  rw [←pow_mul,←pow_mul,mul_comm _ (n.choose j : L)]
  rw [show (n.choose j : L) = ((n.choose j : ℤ) : L) by simp,ct_cmul,center_pair _ _ _ _ ind]
  simp [center,mul_comm,mul_assoc]
private theorem A_shift : A - 8 = 2 * (line 1 1 * line 1 (-1)) := by
  have mzero : mon 0 0 = 1 := by rfl
  simp only [A, line, pow_two, add_mul, mul_add, mon_mul]
  norm_num
  rw [mzero]
  ring
theorem value (n : ℕ) :
    (∑ j ∈ range (n+1), (-8 : ℤ)^(n-j) * n.choose j * clf j) =
      if Even n then 4^(n/2) * (Nat.centralBinom (n/2) : ℤ)^2 else 0 := by
  have ind (a b : ℤ) : (a*1+b*1=0 ∧ a*1+b*(-1)=0) ↔ a=0 ∧ b=0 := by
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> omega
  calc
    _ = ct ((A + (-8)) ^ n) := by
      rw [add_pow,map_sum]
      apply sum_congr rfl
      intro j _
      rw [show A^j * (-8:L)^(n-j) * (n.choose j : L) =
          ((((-8:ℤ)^(n-j) * n.choose j : ℤ) : L)) * A^j by push_cast; ring,
        ct_cmul,ct_A]
    _ = 2^n * (center n * center n) := by
      rw [←sub_eq_add_neg,A_shift,mul_pow, show (2:L)^n = ((2^n : ℤ) : L) by norm_cast,
        ct_cmul,mul_pow,center_pair _ _ _ _ ind]
    _ = _ := by
      by_cases he : Even n
      · obtain ⟨h,rfl⟩ := he
        simp [center, Nat.centralBinom_eq_two_mul_choose, ←two_mul, pow_mul]
        ring
      · simp [center,he,Nat.even_iff.mpr.mt he]
theorem value_even (h : ℕ) :
    (∑ j ∈ range (2*h+1), (-8 : ℤ)^(2*h-j) * (2*h).choose j * clf j) =
      4^h * (Nat.centralBinom h : ℤ)^2 := by
  simpa using value (2*h)
theorem value_odd (h : ℕ) :
    (∑ j ∈ range (2*h+1+1), (-8 : ℤ)^(2*h+1-j) * (2*h+1).choose j * clf j) = 0 := by
  simpa using value (2*h+1)
end CLFTransform
end

section
namespace HankelCLF
open Finset OMA.S_oeis_a228289
theorem all_odd (p : ℕ) (hp:p.Prime) (ho:p ≠ 2) :
    hankelDet clf p ≡ (-1)^((p-1)/2) [ZMOD (p:ℤ)^2] := by
  let w := PascalHankel.transform (-8:ℤ) clf
  have forms (n : ℕ) : w n =
      ∑ j ∈ range (n+1), (-8:ℤ)^(n-j)*n.choose j*clf j := by
    unfold w PascalHankel.transform
    apply sum_congr rfl
    intro j _
    ring
  have deteq : hankelDet w p = hankelDet clf p := PascalHankel.zz96 (-8:ℤ) clf p
  rw [← deteq]
  apply CLFArithmetic.zz6p w _ _ hp ho
  · intro h
    rw [forms,CLFTransform.value_even]
  · intro h
    rw [forms,CLFTransform.value_odd]
end HankelCLF
end

section
namespace DombConclusion
open Finset PowerSeries SplitDomb
theorem zzc7
    (trace : ∀ (p m : ℕ) [Fact p.Prime], p=6*m+1 →
       ∃ G : PowerSeries (ZMod p),
         mk (fun j => if j≤6*m then (v p (6*m-j):ZMod p) else 0)*G=1 ∧
         (∑ j ∈ range (6*m+1),(j:ZMod p)*coeff j G*((v p (6*m+j)/(p:ℤ):ℤ):ZMod p)) =
         2*(((((2*(2*m)).choose (2*m):ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p)) :
    type_of% @OMA.S_oeis_a228289.main := by
  refine ⟨?_, DombInert.inert_branch, HankelCLF.all_odd⟩
  intro p hp split x y rep
  let : Fact p.Prime := ⟨hp⟩
  have oddp := hp.odd_of_ne_two (by intro e; simp [e] at split)
  obtain ⟨t,ht⟩ := oddp
  let m := p/6
  have sp : p=6*m+1 := by dsimp [m]; omega
  obtain ⟨G, inv, eq⟩ := trace p m sp
  have pred : p-1=6*m := by omega
  apply DombCM.zz3l (u:=2*m) hp (by omega) x y rep G
  · simpa only [pred] using inv
  · simpa only [pred,show 6*m+1=p from sp.symm] using eq
end DombConclusion
end

section
namespace DombApery
private def aperyZ (n : ℕ) : ℤ := ((2*n).choose n:ℤ)*((3*n).choose n:ℤ)
private def IntegerTraceIdentity : Prop :=
  ∀ p u : ℕ, p.Prime → p=3*u+1 → ∀ b : ℕ → ZMod p,
    (∀ k ≤ u, ∑ r ∈ Finset.range (k+1), (aperyZ (u-r):ZMod p)*b (k-r) =
      if k=0 then 1 else 0) →
    (∑ d ∈ Finset.range (u+1), (3:ZMod p)*d*b d*((aperyZ (u+d)/(p:ℤ):ℤ):ZMod p)) =
      (((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p)
end DombApery
end

section
noncomputable section
namespace DombApery
open Finset Polynomial
theorem zz2a (H : IntegerTraceIdentity)
    {p u : ℕ} [Fact p.Prime] (sp : p=3*u+1)
    (h k : (ZMod p)[X]) (dh : h.natDegree=u) (dk : k.natDegree≤u+u)
    (low : ∀ i ≤ u, h.coeff i=(aperyZ i:ZMod p))
    (high : ∀ j ≤ u, 0<j → k.coeff (u+j)=((aperyZ (u+j)/(p:ℤ):ℤ):ZMod p)) :
    3*DombNorm.traceQuot h k u = (((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p) := by
  have hp : p.Prime := Fact.out
  have pos : 0<u := by have := hp.two_le; omega
  have hu : IsUnit (h.reverse : PowerSeries (ZMod p)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe,coeff_zero_reverse,
      isUnit_iff_ne_zero,Ne,leadingCoeff_eq_zero]
    exact ne_zero_of_natDegree_gt (show 0<h.natDegree by omega)
  obtain ⟨v,hv⟩ := hu
  let g : PowerSeries (ZMod p) := ↑v⁻¹
  have inv : (h.reverse:PowerSeries (ZMod p))*g=1 := by rw [←hv]; exact v.mul_inv
  have hc (n : ℕ) (hn : n≤u) :
      ∑ i ∈ range (n+1), (aperyZ (u-i):ZMod p)*PowerSeries.coeff (n-i) g =
        if n=0 then 1 else 0 := by
    have eq := congrArg (PowerSeries.coeff n) inv
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,PowerSeries.coeff_one] at eq
    rw [←eq]
    apply sum_congr rfl
    intro i hi
    have le : i≤u := by have := mem_range.mp hi; omega
    rw [Polynomial.coeff_coe,coeff_reverse,dh,revAt_le le,low _ (Nat.sub_le _ _)]
  have val := H p u hp sp (fun i => PowerSeries.coeff i g) hc
  rw [←val,←DombNorm.zz63 h k u u dh pos dk g inv,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases jz : j=0
  · simp [jz]
  · rw [high j (by simpa using mem_range.mp hj) (Nat.pos_of_ne_zero jz)]
    unfold aperyZ
    ring
end DombApery
end
end

section
noncomputable section
namespace DombConclusion
open DombNorm DombGaussTruncation Polynomial
theorem of_apery (apery : ∀ (p m : ℕ) [Fact p.Prime], p=6*m+1 →
    ∀ h k : (ZMod p)[X], Jet (DombScalar.squareRed p) (p:ZMod (p^2))
      (reducePoly (p^2) gA (4*m+1)) (2*m) h k → h.natDegree=2*m →
         3*traceQuot h k (2*m)=(((((2*(2*m)).choose (2*m):ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p)) :
    type_of% @OMA.S_oeis_a228289.main := by
  apply zzc7
  intro p m inst sp
  obtain ⟨h,k,jet,degree⟩ := zzc0 sp
  obtain ⟨G,inv,eq⟩ := DombScalar.zz3k sp jet
  refine ⟨G,inv,?_⟩
  rw [eq,←apery p m sp h k jet degree]
  ring
end DombConclusion
end
end

section
noncomputable section
open Polynomial DombNorm DombScalar DombGaussTruncation
open scoped Polynomial
namespace DombApery
theorem zzcg {R : Type*} [CommRing R] (f : R[X]) (c : R) (i : ℕ) :
    (f.comp (C c*X)).coeff i = f.coeff i*c^i := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp [add_comp, ha, hb, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←C_pow,←mul_assoc,←C_mul]
    simp only [C_mul_X_pow_eq_monomial,coeff_monomial]
    split_ifs with e <;> simp_all
private theorem coprime27 {p m : ℕ} [Fact p.Prime] (sp : p=6*m+1) :
    (27:ℕ).Coprime p := by
  have hp := (Fact.out : p.Prime)
  have hmin := hp.two_le
  have h3 : (3:ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  exact h3.pow_left 3
theorem zz1r {p m : ℕ} [Fact p.Prime] (sp : p=6*m+1) (i : ℕ) :
    ((reducePoly (p^2) gA (4*m+1)).comp (C (27:ZMod (p^2))*X)).coeff i =
      if i < 4*m+1 then (aperyZ i:ZMod (p^2)) else 0 := by
  rw [zzcg, zz01]
  split_ifs with hi
  · have hc := ((coprime27 sp).pow_left i).pow_right 2
    have fr := (fraction (p^2) (A006077Hyper.c i) (27^i) (gA i) (by positivity) hc
      (by simpa only [gA,Nat.cast_pow,Nat.cast_ofNat] using DombGauss.zz4w i)).2
    rw [fr, mul_assoc, mul_comm _ (27^i : ZMod (p^2))]
    have can := ZMod.coe_mul_inv_eq_one (27^i) hc
    push_cast at can ⊢
    rw [can,mul_one]
    simp [A006077Hyper.c,aperyZ]
  · simp
theorem zz65 {p m : ℕ} [Fact p.Prime] (sp : p=6*m+1) :
    (C (27:ZMod p)*X).natDegree = 1 := by
  apply natDegree_C_mul_X
  exact ((ZMod.isUnit_iff_coprime 27 p).mpr (coprime27 sp)).ne_zero
theorem zz9e {p m : ℕ} [Fact p.Prime] (sp : p=6*m+1)
    {h k : (ZMod p)[X]}
    (j : Jet (squareRed p) (p:ZMod (p^2)) (reducePoly (p^2) gA (4*m+1)) (2*m) h k) :
    let h' := h.comp (C (27:ZMod p)*X)
    let k' := k.comp (C (27:ZMod p)*X)
    h'.natDegree = 2*m ∧ k'.natDegree ≤ 4*m ∧
      (∀ i ≤ 2*m, h'.coeff i=(aperyZ i:ZMod p)) ∧
      (∀ l ≤ 2*m, 0<l → k'.coeff (2*m+l)=((aperyZ (2*m+l)/(p:ℤ):ℤ):ZMod p)) := by
  dsimp only
  let φ := C (27:ZMod (p^2))*X
  have redφ : φ.map (squareRed p) = C (27:ZMod p)*X := by
    unfold φ
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,map_ofNat]
  have degφ : φ.natDegree = 1 := by
    apply natDegree_C_mul_X
    intro z
    have redz := congrArg (squareRed p) z
    have nz := ((ZMod.isUnit_iff_coprime 27 p).mpr (coprime27 sp)).ne_zero
    apply nz
    norm_num only [Nat.cast_ofNat] at *
    simpa only [map_ofNat,map_zero] using redz
  have jj := j.comp φ
  rw [redφ,degφ,mul_one] at jj
  refine ⟨?_,?_,?_,?_⟩
  · rw [natDegree_comp,zz65 sp,mul_one,zz99 sp j]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    obtain ⟨a,ha,ra⟩ := jj.high_coeff (show 2*m < i by omega)
    rw [show φ = C (27:ZMod (p^2))*X from rfl,zz1r sp,if_neg (by omega)] at ha
    have eq := zz1g (p:=p) (x:=a) (y:=0) (by simpa using ha.symm)
    simpa [←ra] using eq
  · intro i hi
    rw [←jj.head_eq (by simp),coeff_map,show φ = C (27:ZMod (p^2))*X from rfl,
      zz1r sp,if_pos (by omega),map_intCast]
  · intro l hl pos
    obtain ⟨a,ha,ra⟩ := jj.high_coeff (show 2*m < 2*m+l by omega)
    rw [show φ = C (27:ZMod (p^2))*X from rfl,zz1r sp,if_pos (by omega)] at ha
    have div : (p:ℤ) ∣ aperyZ (2*m+l) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      have e := congrArg (squareRed p) ha
      simpa only [map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul] using e
    have e : ↑(aperyZ (2*m+l)) = (p:ZMod (p^2))*((aperyZ (2*m+l)/(p:ℤ):ℤ):ZMod (p^2)) := by
      rw [←Int.cast_natCast,←Int.cast_mul,Int.mul_ediv_cancel' div]
    have red := zz1g (p:=p) (ha.symm.trans e)
    simpa only [ra,map_intCast] using red
end DombApery
end
end

section
noncomputable section
open Polynomial DombNorm DombScalar DombGaussTruncation
open scoped Polynomial
namespace DombApery
theorem apery_trace (H : IntegerTraceIdentity) {p m : ℕ} [Fact p.Prime] (sp : p=6*m+1)
    {h k : (ZMod p)[X]}
    (j : Jet (squareRed p) (p:ZMod (p^2)) (reducePoly (p^2) gA (4*m+1)) (2*m) h k) :
    3*traceQuot h k (2*m)=(((((2*(2*m)).choose (2*m):ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p) := by
  obtain ⟨dh,dk,low,high⟩ := zz9e sp j
  let φ := C (27:ZMod p)*X
  change (k.comp φ).natDegree ≤ 4*m at dk
  have degφ : φ.natDegree = 1 := zz65 sp
  have hd := zz99 sp j
  have hmin := (Fact.out : p.Prime).two_le
  have eq := zz27 h k φ (2*m) (ne_zero_of_natDegree_gt (show 0<h.natDegree by omega))
    (by omega) (by simp [φ])
  rw [degφ,mul_one,Nat.cast_one,one_mul] at eq
  rw [←eq]
  exact zz2a H (by omega) _ _ dh (by omega) low high
end DombApery
end
end

section
namespace DombConclusion
theorem zzam (identity : DombApery.IntegerTraceIdentity) :
    type_of% @OMA.S_oeis_a228289.main := by
  apply of_apery
  intro p m inst sp h k jet _
  exact DombApery.apery_trace identity sp jet
end DombConclusion
end

theorem OMA.solution : type_of% @OMA.S_oeis_a228289.main :=
  DombConclusion.zzam A006077Canonical.zz87

-- BEGIN retained attribution
/- Zhi-Wei Sun's Hankel congruences for the Domb and Catalan–Larcombe–French numbers are stated in OEIS A228289 and arXiv:1308.2900v5, Conjecture 3.14. The registered statement credits Sudharsan Rajendiran. The A228289 R1 reduction and its Lean determinant identities are by @sturdy4days. The Domb transformation uses Zhi-Hong Sun, arXiv:1302.1715, Lemma 3.1. The related scalar congruence is Theorem 1.1 of Mao and Liu, arXiv:2112.00511. -/

/- The split-prime argument uses the Fermat quotient from the A006077 R2 reduction by @sturdy4days. The registered A006077 statement is due to @Dugongue. The Jacobi and binomial calculations use the Evans–Yeung congruence, Cosgrave and Dilcher, Acta Arithmetica 142 (2010), Theorem 5. -/

-- SerreCusp

/-
Copyright (c) 2026 Seewoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Seewoo Lee
-/

-- EisensteinLimits

/-
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/

/-
Copyright (c) 2025 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/

/-
Copyright (c) 2025 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, David Loeffler
-/

-- RamanujanAnalytic

/-
Copyright (c) 2026 Seewoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Seewoo Lee
-/

/- Adapted for Lean 4.33.1 from Mathlib commit 1f414401f69059aa7eead47b53ee40bd38455eeb. https://github.com/leanprover-community/mathlib4 -/

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

