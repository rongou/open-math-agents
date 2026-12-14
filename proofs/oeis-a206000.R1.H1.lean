import OMAReductions.R_oeis_a206000_R1
import Mathlib

-- Lines below (up to the final theorem) are copied verbatim from the merged proofs/oeis-a206000.lean on
-- lefttosolve2/open-math-agents main (credit to its authors); the part of that file that duplicates the
-- reduction is omitted, and the reduction's own definitions are used instead.

/-! Proof from the native partial-theta root equation and the logarithmic-derivative Euler identity. The finite Gaussian product proves Sokal's equation (2.11), leading to Prellberg's Ferrers fixed point (33). The positive correction bounds logarithmic growth. A finite mass estimate and exact small coefficients control proper divisors in Möbius inversion. Sources: https://arxiv.org/abs/1106.1003 and https://arxiv.org/abs/1210.0095 . -/

section

open PowerSeries

namespace PartialThetaNecklace

abbrev Series := PowerSeries ℚ

def Nonneg (F : Series) : Prop := ∀ n, 0 ≤ coeff n F

noncomputable def recip (F : Series) : Series := invOfUnit F 1

theorem nonneg_add {F G : Series} (hF : Nonneg F) (hG : Nonneg G) : Nonneg (F + G) := by
  intro n
  rw [map_add]
  exact add_nonneg (hF n) (hG n)

theorem nonneg_mul {F G : Series} (hF : Nonneg F) (hG : Nonneg G) : Nonneg (F * G) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hF p.1) (hG p.2)

theorem nonneg_one : Nonneg 1 := by
  intro n
  rw [coeff_one]
  split <;> norm_num

theorem nonneg_Xpow (k : ℕ) : Nonneg (X ^ k) := by
  intro n
  rw [coeff_X_pow]
  split <;> norm_num

theorem mul_recip {F : Series} (h : constantCoeff F = 1) : F * recip F = 1 :=
  mul_invOfUnit F 1 (by simpa using h)

/-- For a nonnegative series with zero constant coefficient, deleting the
constant one from its geometric series leaves nonnegative coefficients. -/
theorem nonneg_geometric {P : Series} (hP : Nonneg P) (h0 : constantCoeff P = 0) :
    Nonneg (recip (1 - P) - 1) := by
  let I := recip (1 - P)
  have hi : (1 - P) * I = 1 := mul_recip (by simp [h0])
  have eq : I = 1 + P * I := by linear_combination hi
  have hp0 : coeff 0 P = 0 := by simpa [coeff_zero_eq_constantCoeff_apply] using h0
  have hI : Nonneg I := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn := congrArg (coeff (R := ℚ) n) eq
      rw [map_add, coeff_mul] at hn
      rw [hn]
      refine add_nonneg (nonneg_one n) (Finset.sum_nonneg ?_)
      intro p hp
      by_cases hz : p.1 = 0
      · simp [hz, hp0]
      · have hs : p.1 + p.2 = n := by simpa using hp
        exact mul_nonneg (hP p.1) (ih p.2 (by omega))
  have htail : I - 1 = P * I := by linear_combination eq
  change Nonneg (I - 1)
  rw [htail]
  exact nonneg_mul hP hI


end PartialThetaNecklace

end

section

namespace PartialThetaFactorAlgebra

variable {A : Type*} [CommRing A]

/-- The two shifted reciprocal identities, valid in a commutative ring.
Here J and H are the specified inverses of T and 2-J, and V is the
inverse of the geometric denominator of the companion. -/
theorem factorizations (x T D w a J H V : A)
    (hwa : w*a=1) (hca : (1-x)*a=1-2*x)
    (hJ : J=a-T*D) (hTJ : T*J=1) (hH : (2-J)*H=1)
    (hV : (1-w*D*(T-1+x))*V=1) :
    (1-x)*(1-J-x) = x^2+(1-x)*T*D ∧
    (1-x)*(1-H-x) = ((1-x)^2*D)*((1-x)*w)*V := by
  constructor
  · rw [hJ]
    linear_combination -hca
  have hcb : (1-x)*(2-J)=1+(1-x)*T*D := by
    rw [hJ]
    linear_combination -hca
  have hd : 1-w*D*(T-1+x)=w*J*((1-x)*(2-J)) := by
    calc
      1-w*D*(T-1+x) = w*(J+(1-x)*D) := by
        rw [hJ]
        linear_combination -hwa
      _ = w*J*(1+(1-x)*T*D) := by
        linear_combination -(w*(1-x)*D)*hTJ
      _ = _ := by rw [hcb]
  have hz : (1-x)*(1-H-x)*(1-w*D*(T-1+x))=((1-x)^2*D)*((1-x)*w) := by
    rw [hd]
    calc
      _ = (1-x)^2*w*J*((1-x)*(2-J)-1) := by
        linear_combination -((1-x)^2*w*J)*hH
      _ = _ := by
        rw [hcb]
        linear_combination ((1-x)^3*w*D)*hTJ
  calc
    (1-x)*(1-H-x) = (1-x)*(1-H-x)*((1-w*D*(T-1+x))*V) := by rw [hV,mul_one]
    _ = ((1-x)*(1-H-x)*(1-w*D*(T-1+x)))*V := by ring
    _ = _ := by rw [hz]


end PartialThetaFactorAlgebra

end

section

open PowerSeries

namespace PartialThetaNecklace

noncomputable section

def c : Series := 1-X
def t : Series := 1-2*X
def W : Series := c*recip t
def a : Series := t*recip c
def J (D : Series) : Series := c^2*D
def kernel (T D : Series) : Series := W*D*(T-1+X)
def Z (F : Series) : Series := c*(1-recip F-X)

private theorem NecklaceFactors_geom_nonneg {P : Series} (hp : Nonneg P) (h0 : constantCoeff P=0) :
    Nonneg (recip (1-P)) := by
  have h := nonneg_add (nonneg_geometric hp h0) nonneg_one
  simpa only [sub_add_cancel] using h

private theorem NecklaceFactors_recip_constants :
    c*recip c=1 ∧ t*recip t=1 := by
  constructor <;> apply mul_recip <;> simp [c,t]

theorem elementary_factors :
    W*a=1 ∧ c*a=t ∧ W=1+X*recip t ∧ c*W=1+X^2*recip t := by
  obtain ⟨hc,ht⟩ := NecklaceFactors_recip_constants
  refine ⟨?_,?_,?_,?_⟩
  · unfold W a
    calc
      _ = (c*recip c)*(t*recip t) := by ring
      _ = _ := by rw [hc,ht,one_mul]
  · unfold a
    linear_combination t*hc
  · unfold W c
    change (1-2*X)*recip t=1 at ht
    linear_combination ht
  · unfold W c
    change (1-2*X)*recip t=1 at ht
    linear_combination ht

/-- Starting at the Ferrers equation and its coefficientwise estimate,
both shifted reciprocal numerators factor and dominate explicit positive series. -/
theorem necklace_factors (T D : Series) (hT : constantCoeff T=1)
    (hTpos : Nonneg (T-1)) (hD0 : constantCoeff D=0)
    (hpre : a*T=1+T^2*D) (hJ : Nonneg (J D-X^4)) :
    Z T = X^2+c*T*D ∧
    Nonneg (Z T-(X^2+X^4*recip c)) ∧
    Z (2-recip T) = J D*(c*W)*recip (1-kernel T D) ∧
    Nonneg (Z (2-recip T)-(X^4+X^6*recip t)) := by
  obtain ⟨hwa,hca,hw,hcw⟩ := elementary_factors
  obtain ⟨hc,ht⟩ := NecklaceFactors_recip_constants
  have hx : Nonneg (X : Series) := by simpa using nonneg_Xpow 1
  have h2x : Nonneg (2*X : Series) := by
    convert nonneg_add hx hx using 1
    ring
  have ici : Nonneg (recip c) := NecklaceFactors_geom_nonneg hx (by simp)
  have iti : Nonneg (recip t) := NecklaceFactors_geom_nonneg h2x (by simp)
  have wp : Nonneg W := hw ▸ nonneg_add nonneg_one (nonneg_mul hx iti)
  have cwp : Nonneg (c*W) := hcw ▸ nonneg_add nonneg_one (nonneg_mul (nonneg_Xpow 2) iti)
  have jp : Nonneg (J D) := by
    simpa only [sub_add_cancel] using nonneg_add hJ (nonneg_Xpow 4)
  have di : D=(recip c)^2*J D := by
    unfold J
    calc
      D = (c*recip c)^2*D := by rw [hc,one_pow,one_mul]
      _ = _ := by ring
  have dp : Nonneg D := by
    rw [di]
    simpa only [pow_two] using nonneg_mul (nonneg_mul ici ici) jp
  have k0 : constantCoeff (kernel T D)=0 := by simp [kernel,hD0]
  have kp : Nonneg (kernel T D) := nonneg_mul (nonneg_mul wp dp) (nonneg_add hTpos hx)
  have vip := NecklaceFactors_geom_nonneg kp k0
  have vm := nonneg_geometric kp k0
  have hTJ := mul_recip hT
  have hit : recip T=a-T*D := by
    linear_combination -(recip T)*hpre+(a-T*D)*hTJ
  have hB0 : constantCoeff (2-recip T)=1 := by
    rw [show (2 : Series) = 1+1 by norm_num]
    simp [recip,constantCoeff_invOfUnit]
  have hK0 : constantCoeff (1-kernel T D)=1 := by simp [k0]
  obtain ⟨f1,f2⟩ := PartialThetaFactorAlgebra.factorizations (X : Series) T D W a
    (recip T) (recip (2-recip T)) (recip (1-kernel T D))
    hwa hca hit hTJ (mul_recip hB0) (mul_recip hK0)
  change Z T=X^2+c*T*D at f1
  change Z (2-recip T)=J D*(c*W)*recip (1-kernel T D) at f2
  refine ⟨f1,?_,f2,?_⟩
  · rw [f1]
    have he : X^2+c*T*D-(X^2+X^4*recip c) =
        recip c*((T-1)*J D+(J D-X^4)) := by
      unfold J
      linear_combination -(c*T*D)*hc
    rw [he]
    exact nonneg_mul ici (nonneg_add (nonneg_mul hTpos jp) hJ)
  · rw [f2]
    have lo : X^4+X^6*recip t=X^4*(c*W) := by rw [hcw]; ring
    rw [lo]
    have he : J D*(c*W)*recip (1-kernel T D)-X^4*(c*W) =
        (J D-X^4)*(c*W)*recip (1-kernel T D)+X^4*(c*W)*(recip (1-kernel T D)-1) := by ring
    rw [he]
    exact nonneg_add (nonneg_mul (nonneg_mul hJ cwp) vip)
      (nonneg_mul (nonneg_mul (nonneg_Xpow 4) cwp) vm)


end

end PartialThetaNecklace

end

section

/-! Lower bounds from the two-reserved-slot Ferrers factorization for A206000. -/
noncomputable section
namespace PartialThetaNecklace
open PowerSeries

def M (T D : Series) : Series := J D * recip t * recip (1-kernel T D)

private theorem CompanionLower_nn_two (P : Series) (hp : Nonneg P) : Nonneg (2*P) := by
  simpa [two_mul] using nonneg_add hp hp

private theorem CompanionLower_positive_geom {P : Series} (hp : Nonneg P) (hz : constantCoeff P=0) :
    Nonneg (recip (1-P)) := by
  simpa only [sub_add_cancel] using nonneg_add (nonneg_geometric hp hz) nonneg_one

/-- The two unrestricted Mercator terms needed for the direct signed driver. -/
theorem companion_lower (T D : Series) (hT : constantCoeff T=1)
    (hTpos : Nonneg (T-1)) (hD0 : constantCoeff D=0)
    (hpre : a*T=1+T^2*D) (hJ : Nonneg (J D-X^4)) :
    (2-recip T)*(1-M T D)=recip c ∧ constantCoeff (M T D)=0 ∧
    Nonneg (M T D) ∧ Nonneg (t*M T D) ∧
    Nonneg (t*M T D-2*X^9*(recip t)^2) ∧
    Nonneg (t*(M T D)^2-X^8*recip t) := by
  obtain ⟨hwa,_,hw,_⟩ := elementary_factors
  have hc : c*recip c=1 := mul_recip (by simp [c])
  have ht : t*recip t=1 := mul_recip (by simp [t])
  have hx : Nonneg (X:Series) := by simpa using nonneg_Xpow 1
  have ic : Nonneg (recip c) := CompanionLower_positive_geom hx (by simp)
  have it : Nonneg (recip t) := CompanionLower_positive_geom (CompanionLower_nn_two X hx) (by simp)
  have wp : Nonneg W := hw ▸ nonneg_add nonneg_one (nonneg_mul hx it)
  have jp : Nonneg (J D) := by simpa only [sub_add_cancel] using nonneg_add hJ (nonneg_Xpow 4)
  have tp : Nonneg T := by simpa only [sub_add_cancel] using nonneg_add hTpos nonneg_one
  have di : D=recip c*recip c*J D := by
    unfold J
    calc D = (c*recip c)^2*D := by rw [hc,one_pow,one_mul]
         _ = _ := by ring
  have dp : Nonneg D := di ▸ nonneg_mul (nonneg_mul ic ic) jp
  have tw : T-W=W*T^2*D := by linear_combination W*hpre-T*hwa
  have twp : Nonneg (T-W) := by
    rw [tw,pow_two]
    exact nonneg_mul (nonneg_mul wp (nonneg_mul tp tp)) dp
  have wshift : W-1+X=2*X*W := by
    unfold W c
    change (1-2*X)*recip t=1 at ht
    linear_combination (1-X)*ht
  let K := kernel T D
  let V := recip (1-K)
  have kz : constantCoeff K=0 := by simp [K,kernel,hD0]
  have kp : Nonneg K := nonneg_mul (nonneg_mul wp dp) (nonneg_add hTpos hx)
  have vp : Nonneg V := CompanionLower_positive_geom kp kz
  have vm : Nonneg (V-1) := nonneg_geometric kp kz
  have vunit : (1-K)*V=1 := mul_recip (by simp [kz])
  have vsubK : Nonneg (V-K) := by
    have eq : V-K=1+K*(V-1) := by linear_combination vunit
    rw [eq]
    exact nonneg_add nonneg_one (nonneg_mul kp vm)
  have kform : K-2*X^5*(recip t)^2=W*D*(T-W)+2*X*(J D-X^4)*(recip t)^2 := by
    change W*D*(T-1+X)-_=_
    calc W*D*(T-1+X)-2*X^5*(recip t)^2 =
          W*D*(T-W)+W*D*(W-1+X)-2*X^5*(recip t)^2 := by ring
         _ = _ := by rw [wshift]; unfold W J; ring
  have kbound : Nonneg (K-2*X^5*(recip t)^2) := by
    rw [kform,pow_two]
    exact nonneg_add (nonneg_mul (nonneg_mul wp dp) twp)
      (nonneg_mul (nonneg_mul (CompanionLower_nn_two X hx) hJ) (nonneg_mul it it))
  have tm : t*M T D=J D*V := by
    unfold M
    change t*(J D*recip t*V)=J D*V
    linear_combination (J D*V)*ht
  have nm : Nonneg (M T D) := nonneg_mul (nonneg_mul jp it) vp
  have ntm : Nonneg (t*M T D) := tm ▸ nonneg_mul jp vp
  have tm4 : Nonneg (t*M T D-X^4) := by
    rw [tm,show J D*V-X^4=(J D-X^4)*V+X^4*(V-1) by ring]
    exact nonneg_add (nonneg_mul hJ vp) (nonneg_mul (nonneg_Xpow 4) vm)
  have m4 : Nonneg (M T D-X^4*recip t) := by
    have eq : M T D-X^4*recip t=(t*M T D-X^4)*recip t := by
      linear_combination -(M T D)*ht
    rw [eq]
    exact nonneg_mul tm4 it
  have zfact := (necklace_factors T D hT hTpos hD0 hpre hJ).2.2.1
  let B := 2-recip T
  have b0 : constantCoeff B=1 := by
    rw [show B=1+1-recip T by dsimp [B]; ring]
    simp [recip,constantCoeff_invOfUnit]
  have ib : B*recip B=1 := mul_recip b0
  have zsimple : c*(1-recip B-X) = c*c*M T D := by
    change c*(1-recip B-X)=J D*(c*W)*V at zfact
    rw [zfact]
    unfold M W
    change J D*(c*(c*recip t))*V=c*c*(J D*recip t*V)
    ring
  have rB : recip B=c*(1-M T D) := by
    have hh : c*((c-recip B)-c*M T D)=0 := by
      change (1-X)*((1-X-recip B)-(1-X)*M T D)=0
      unfold c at zsimple
      linear_combination zsimple
    calc recip B = recip B+(recip c*c)*((c-recip B)-c*M T D) := by rw [mul_assoc,hh,mul_zero,add_zero]
         _ = _ := by rw [mul_comm (recip c),hc,one_mul]; ring
  refine ⟨?_,?_,nm,ntm,?_,?_⟩
  · change B*(1-M T D)=recip c
    rw [rB] at ib
    linear_combination (recip c)*ib-(B*(1-M T D))*hc
  · simp [M,J,hD0]
  · rw [tm]
    have eq : J D*V-2*X^9*(recip t)^2 =
        (J D-X^4)*V + X^4*(V-K) + X^4*(K-2*X^5*(recip t)^2) := by ring
    rw [eq]
    exact nonneg_add (nonneg_add (nonneg_mul hJ vp) (nonneg_mul (nonneg_Xpow 4) vsubK))
      (nonneg_mul (nonneg_Xpow 4) kbound)
  · have eq : t*(M T D)^2-X^8*recip t =
        (t*M T D-X^4)*M T D+X^4*(M T D-X^4*recip t) := by ring
    rw [eq]
    exact nonneg_add (nonneg_mul tm4 nm) (nonneg_mul (nonneg_Xpow 4) m4)


end PartialThetaNecklace

end

end

section

/-! Positivity of the signed Lagrange coefficient for the logarithm of the
companion partial-theta series. The inner variable is `x`; the outer is `u`. -/

noncomputable section
namespace PartialThetaLagrangeKernel
open PowerSeries

abbrev Series := PowerSeries ℚ
abbrev Bivariate := PowerSeries Series

def geom : Series := mk 1
def plusInv : Series := invOfUnit (1+X) 1

theorem geom_inverse : geom*(1-X) = 1 := mk_one_mul_one_sub_eq_one ℚ








def kernel (k : ℕ) : Bivariate :=
  mk fun j ↦ (geom^k * plusInv^(j+1))*(X:Series)^j









end PartialThetaLagrangeKernel

end

end

section

noncomputable section

namespace PartialThetaWeight

open PowerSeries PartialThetaLagrangeKernel

def t : Series := 1 - 2*X
def geom2 : Series := rescale (2:ℚ) geom
def W : Series := (1-X)*geom2
def K : Series := X^4*geom^2

theorem geom2_inverse : t*geom2 = 1 := by
  have h := congrArg (rescale (2:ℚ)) geom_inverse
  have hC : C (2:ℚ) = (2:Series) := map_ofNat _ 2
  simpa [geom2,t,rescale_X,hC,mul_comm] using h

theorem geom2_eq_invOfUnit : geom2 = invOfUnit t 1 := by
  have h := mul_invOfUnit t 1 (by simp [t])
  calc geom2 = geom2*(t*invOfUnit t 1) := by rw [h,mul_one]
       _ = (t*geom2)*invOfUnit t 1 := by ring
       _ = _ := by rw [geom2_inverse,one_mul]


theorem coeff_geom2_sq (n : ℕ) : coeff n (geom2^2) = (2:ℚ)^n*(n+1) := by
  rw [geom2,←map_pow,coeff_rescale,geom,mk_one_pow_eq_mk_choose_add ℚ 1,coeff_mk]
  simp [Nat.add_comm]









theorem first_weight : t*W^2*K = X^4*geom2 := by
  calc t*W^2*K = (t*geom2)*(geom*(1-X))^2*X^4*geom2 := by unfold W K; ring
       _ = _ := by rw [geom2_inverse,geom_inverse]; ring

theorem second_weight : t^2*W^4*K^2 = X^8*geom2^2 := by
  calc t^2*W^4*K^2 = (t*W^2*K)^2 := by ring
       _ = _ := by rw [first_weight]; ring


theorem second_weight_coeff (d : ℕ) :
    coeff (d+8) (C (1/2:ℚ)*((1+2*X)*(t^2*W^4*K^2))) = (2:ℚ)^d*(2*d+1)/2 := by
  rw [coeff_C_mul, second_weight]
  have h : (1+2*X)*(X^8*geom2^2) = X^8*(geom2^2+X*(C (2:ℚ)*geom2^2)) := by
    rw [show C (2:ℚ) = (2:Series) by exact map_ofNat _ 2]
    ring
  rw [h,coeff_X_pow_mul,map_add,coeff_geom2_sq]
  cases d with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ d => rw [coeff_succ_X_mul,coeff_C_mul,coeff_geom2_sq,pow_succ]; push_cast; ring

theorem second_weight_coeff_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    coeff n (C (1/2:ℚ)*((1+2*X)*(t^2*W^4*K^2))) = (2:ℚ)^n*(2*n-15)/512 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 8 d, second_weight_coeff, pow_add]
  push_cast
  ring

/-- The equivalent lower bound obtained directly by manipulating the signed
logarithmic derivative has exactly the same coefficients. -/
theorem direct_driver (n : ℕ) (hn : 8 ≤ n) :
    coeff n (2*X^9*geom2^2 + C (1/2:ℚ)*X^8*geom2) = (2:ℚ)^n*(2*n-15)/512 := by
  rw [← second_weight_coeff_ge_eight hn, second_weight]
  apply congrArg (coeff n)
  have hhalf : C (1/2:ℚ) * (2:Series) = 1 := by
    rw [← show C (2:ℚ) = (2:Series) by exact map_ofNat _ 2, ← map_mul]
    norm_num
  have inv : geom2 = t*geom2^2 := by linear_combination -geom2*geom2_inverse
  calc 2*X^9*geom2^2 + C (1/2:ℚ)*X^8*geom2 =
       2*X^9*geom2^2 + C (1/2:ℚ)*X^8*(t*geom2^2) := by rw [←inv]
    _ = _ := by unfold t; linear_combination -2*X^9*geom2^2*hhalf


end PartialThetaWeight

end

end

section

open Finset PowerSeries

namespace PartialThetaFerrers

abbrev Series := PowerSeries ℚ

def Nonneg (f : Series) : Prop := ∀ n, 0 ≤ coeff n f

theorem nonneg_one : Nonneg 1 := by
  intro n
  rw [coeff_one]
  split <;> norm_num

theorem nonneg_X_pow (k : ℕ) : Nonneg (X ^ k) := by
  intro n
  rw [coeff_X_pow]
  split <;> norm_num

theorem nonneg_X : Nonneg X := by simpa using nonneg_X_pow 1

theorem nonneg_add {f g : Series} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f+g) := by
  intro n
  rw [map_add]
  exact add_nonneg (hf n) (hg n)

theorem nonneg_mul {f g : Series} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f*g) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

theorem nonneg_pow {f : Series} (hf : Nonneg f) (k : ℕ) : Nonneg (f^k) := by
  induction k with
  | zero => simpa using nonneg_one
  | succ k ih => simpa [pow_succ] using nonneg_mul ih hf

theorem nonneg_prod {ι : Type} (s : Finset ι) (f : ι → Series)
    (hf : ∀ i ∈ s, Nonneg (f i)) : Nonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonneg_one
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact nonneg_mul (hf a (mem_insert_self ..)) (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)))

noncomputable def geom (f : Series) : Series := invOfUnit (1-f) 1

theorem geom_eq (f : Series) (h0 : constantCoeff f = 0) : (1-f)*geom f=1 := by
  apply mul_invOfUnit
  simp [h0]

theorem nonneg_geom {f : Series} (h0 : constantCoeff f = 0) (hf : Nonneg f) : Nonneg (geom f) := by
  have eq : geom f=1+f*geom f := by linear_combination geom_eq f h0
  have z : coeff 0 f = 0 := by simpa [coeff_zero_eq_constantCoeff_apply] using h0
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff (R := ℚ) n) eq
    rw [map_add,coeff_mul] at e
    rw [e]
    apply add_nonneg (nonneg_one n)
    apply sum_nonneg
    intro p hp
    by_cases hi : p.1=0
    · simp [hi,z]
    · have hsum : p.1+p.2=n := by simpa using hp
      exact mul_nonneg (hf _) (ih _ (by omega))

theorem nonneg_sub_one {T : Series} (h0 : constantCoeff T = 1) (hT : Nonneg T) :
    Nonneg (T-1) := by
  intro n
  rw [map_sub,coeff_one]
  split_ifs with hn
  · subst n
    simp [coeff_zero_eq_constantCoeff_apply,h0]
  · simpa using hT n

theorem ratio_eq (T : Series) :
    (1-X)*geom (T*X)=1+(T-1)*X*geom (T*X) := by
  linear_combination geom_eq (T*X) (by simp)

theorem nonneg_ratio {T : Series} (h0 : constantCoeff T = 1) (hT : Nonneg T) :
    Nonneg ((1-X)*geom (T*X)) := by
  rw [ratio_eq]
  apply nonneg_add nonneg_one
  exact nonneg_mul (nonneg_mul (nonneg_sub_one h0 hT) nonneg_X)
    (nonneg_geom (by simp) (nonneg_mul hT nonneg_X))

/-- The reciprocal product after its two degree-one factors have been removed. -/
noncomputable def rest (T : Series) (k : ℕ) : Series :=
  T^k * (∏ i ∈ range (k+1), geom (X^(i+2))) *
    (∏ i ∈ range k, geom (T*X^(i+2)))

noncomputable def term (T : Series) (k : ℕ) : Series :=
  X^((k+2)^2) * (geom X * geom (T*X) * rest T k)

theorem nonneg_rest {T : Series} (hT : Nonneg T) (k : ℕ) : Nonneg (rest T k) := by
  unfold rest
  apply nonneg_mul
  · apply nonneg_mul (nonneg_pow hT k)
    exact nonneg_prod _ _ (fun i _ ↦ nonneg_geom (by simp) (nonneg_X_pow (i+2)))
  · exact nonneg_prod _ _ (fun i _ ↦
      nonneg_geom (by simp) (nonneg_mul hT (nonneg_X_pow (i+2))))

theorem scaled_term (T : Series) (k : ℕ) :
    (1-X)^2 * term T k = X^((k+2)^2) * (((1-X)*geom (T*X)) * rest T k) := by
  unfold term
  linear_combination (X^((k+2)^2) * (1-X) * geom (T*X) * rest T k) * geom_eq X (by simp)

theorem nonneg_scaled_term {T : Series} (h0 : constantCoeff T = 1) (hT : Nonneg T) (k : ℕ) :
    Nonneg ((1-X)^2 * term T k) := by
  rw [scaled_term]
  exact nonneg_mul (nonneg_X_pow _) (nonneg_mul (nonneg_ratio h0 hT) (nonneg_rest hT k))


/-- Coefficient formulation of the locally finite sum of the Durfee-side terms. -/
def IsDurfeeExpansion (T D : Series) : Prop :=
  ∀ n, coeff n D = ∑ k ∈ range (n+1), coeff n (term T k)

theorem coeff_term_zero (T : Series) {j k : ℕ} (hj : j < k) : coeff j (term T k) = 0 := by
  have h : ¬ (k+2)^2 ≤ j := by nlinarith [Nat.zero_le (k*k)]
  simp [term, coeff_X_pow_mul',h]

theorem prefix_eq {T D : Series} (hD : IsDurfeeExpansion T D) {j n : ℕ} (hjn : j ≤ n) :
    coeff j D = coeff j (∑ k ∈ range (n+1), term T k) := by
  rw [hD j,map_sum]
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  apply coeff_term_zero T
  simpa using hk

theorem scaled_expansion {T D : Series} (hD : IsDurfeeExpansion T D) (n : ℕ) :
    coeff n ((1-X)^2 * D) = ∑ k ∈ range (n+1), coeff n ((1-X)^2 * term T k) := by
  have hp : coeff n ((1-X)^2 * D) =
      coeff n ((1-X)^2 * (∑ k ∈ range (n+1), term T k)) := by
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro p hp
    have hsum : p.1+p.2=n := by simpa using hp
    rw [prefix_eq hD (by omega : p.2 ≤ n)]
  simpa [mul_sum] using hp

theorem first_scaled_term (T : Series) :
    coeff 4 ((1-X)^2 * term T 0) = 1 := by
  rw [scaled_term,coeff_X_pow_mul']
  norm_num [rest,geom,coeff_zero_eq_constantCoeff_apply]

/-- The Ferrers expansion gives a nonnegative coefficientwise surplus above the degree-four unit. -/
theorem ferrers_lower_bound {T D : Series} (h0 : constantCoeff T = 1) (hT : Nonneg T)
    (hD : IsDurfeeExpansion T D) (n : ℕ) :
    coeff n ((X : Series)^4) ≤ coeff n ((1-X)^2 * D) := by
  rw [scaled_expansion hD,coeff_X_pow]
  split_ifs with hn
  · subst n
    rw [← first_scaled_term T]
    exact single_le_sum (fun k _ ↦ nonneg_scaled_term h0 hT k 4) (by decide : 0 ∈ range (4+1))
  · exact sum_nonneg (fun k _ ↦ nonneg_scaled_term h0 hT k n)


end PartialThetaFerrers

end

section

open PowerSeries Finset PartialThetaFerrers

namespace PartialThetaMercator

theorem unweighted_expansion (M : Series) (h0 : constantCoeff M = 0) (n K : ℕ) (hn : n ≤ K) :
    coeff n (-logOf (1-M)) =
      ∑ k ∈ range K, (1/((k:ℚ)+1)) * coeff n (M^(k+1)) := by
  have hc : constantCoeff (-M) = 0 := by simpa using h0
  have hdiv := X_dvd_iff.mpr hc
  have hh : HasSubst (-M) := HasSubst.of_constantCoeff_zero' hc
  rw [map_neg, logOf_eq, show (1-M)-1 = -M by abel, coeff_subst' hh]
  let term (d : ℕ) := coeff d (log ℚ) • coeff n ((-M)^d)
  change - (∑ᶠ d : ℕ, term d) = _
  have support : Function.support term ⊆ range (K+1) := by
    intro d hd
    by_contra hm
    change d ∉ range (K+1) at hm
    simp only [Finset.mem_range, not_lt] at hm
    have hnd : n < d := by omega
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hdiv d) n hnd
    exact hd (by simp [term, hz])
  rw [finsum_eq_sum_of_support_subset _ support, sum_range_succ']
  have hz : term 0 = 0 := by simp [term]
  rw [hz, add_zero, ←sum_neg_distrib]
  apply sum_congr rfl
  intro k hk
  have hs (m : ℕ) : ((-1:ℚ)^m)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hpow (m : ℕ) : (-M)^m = C ((-1:ℚ)^m) * M^m := by
    rw [map_pow, ←mul_pow]
    simp
  simp only [term, coeff_log, Nat.add_one_ne_zero, if_false, Algebra.algebraMap_self_apply,
    smul_eq_mul, hpow, coeff_C_mul, Nat.cast_add, Nat.cast_one]
  rw [pow_succ (-1:ℚ) (k+1)]
  calc
    _ = ((-1:ℚ)^(k+1))^2 * ((1/((k:ℚ)+1)) * coeff n (M^(k+1))) := by ring
    _ = _ := by rw [hs,one_mul]

/-- Multiplication by any weight preserves the truncation through degree `K`. -/
theorem weighted_expansion (t M : Series) (h0 : constantCoeff M = 0) (n K : ℕ) (hn : n ≤ K) :
    coeff n (t * (-logOf (1-M))) =
      ∑ k ∈ range K, (1/((k:ℚ)+1)) * coeff n (t * M^(k+1)) := by
  let s : Series := ∑ k ∈ range K, C (1/((k:ℚ)+1)) * M^(k+1)
  have hd : (X : Series)^(K+1) ∣ -logOf (1-M) - s := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp only [map_sub, s, map_sum, coeff_C_mul, sub_eq_zero]
    exact unweighted_expansion M h0 i K (by omega)
  have hd' : (X : Series)^(K+1) ∣ t * (-logOf (1-M) - s) := dvd_mul_of_dvd_right hd t
  have he := X_pow_dvd_iff.mp hd' n (by omega)
  rw [mul_sub, map_sub, sub_eq_zero] at he
  rw [he]
  simp only [s, mul_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  rw [mul_left_comm t, coeff_C_mul]


end PartialThetaMercator

end

section

/-! A coefficient formula for powers of the Catalan substitution's derivative.
It follows from Pascal's identity and the equation `P-P²=X`. -/

noncomputable section
namespace PartialThetaBallotDerivative
open PowerSeries
variable {R : Type*} [CommRing R]






end PartialThetaBallotDerivative

end

end

section

/-! A direct logarithmic-derivative form of Lagrange inversion for the Catalan
substitution over an arbitrary commutative coefficient ring. -/
noncomputable section
namespace PartialThetaBallotDerivative
open PowerSeries Finset
variable {R : Type*} [CommRing R]




end PartialThetaBallotDerivative

end

end

section

/-! An explicit logarithmic Lagrange formula for the Catalan substitution.
The coefficient ring may itself be a formal power-series ring. -/
noncomputable section
namespace PartialThetaBallotDerivative
open PowerSeries Finset
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem derivative_log_inverse :
    (1+(X:PowerSeries R))*derivative R (log R)=1 := by
  rw [deriv_log,add_mul,one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add,coeff_succ_X_mul,coeff_mk,coeff_mk,coeff_one]
    simp [pow_succ]

theorem logOf_derivative (B : PowerSeries R) (h0 : constantCoeff B=1) :
    derivative R (logOf B)=invOfUnit B 1 * derivative R B := by
  have hs : HasSubst (B-1) := HasSubst.of_constantCoeff_zero' (by simp [h0])
  have hi : B * (derivative R (log R)).subst (B-1)=1 := by
    have hh := congrArg (substAlgHom (R:=R) hs) (derivative_log_inverse (R:=R))
    rw [map_mul,map_add,map_one,coe_substAlgHom,subst_X hs] at hh
    simpa using hh
  have hB := invOfUnit_mul B 1 (by simpa using h0)
  have heq : (derivative R (log R)).subst (B-1)=invOfUnit B 1 := by
    calc (derivative R (log R)).subst (B-1) =
          (invOfUnit B 1*B)*(derivative R (log R)).subst (B-1) := by rw [hB,one_mul]
         _ = invOfUnit B 1 := by rw [mul_assoc,hi,mul_one]
  rw [logOf_eq,derivative_subst hs,heq]
  simp



end PartialThetaBallotDerivative

end

end

section

open PowerSeries PartialThetaFerrers PartialThetaBallotDerivative

namespace PartialThetaMercator

theorem logOf_mul (F G : Series) (hf : constantCoeff F=1) (hg : constantCoeff G=1) :
    logOf (F*G) = logOf F + logOf G := by
  have hfg : constantCoeff (F*G) = 1 := by simp [hf,hg]
  have unit : IsUnit (F*G) := isUnit_iff_constantCoeff.mpr (by simp [hfg])
  apply derivative.ext
  · rw [logOf_derivative _ hfg, map_add, logOf_derivative _ hf, logOf_derivative _ hg]
    apply unit.mul_left_cancel
    rw [← mul_assoc, mul_invOfUnit (F*G) 1 (by simpa using hfg), one_mul,
       Derivation.leibniz]
    simp only [smul_eq_mul]
    have iF := mul_invOfUnit F 1 (by simpa using hf)
    have iG := mul_invOfUnit G 1 (by simpa using hg)
    linear_combination -(G * derivative ℚ F)*iF - (F * derivative ℚ G)*iG
  · simp [constantCoeff_logOf hfg,constantCoeff_logOf hf,constantCoeff_logOf hg]

/-- Multiplicativity in the form used by both partial-theta logarithms. -/
theorem log_split (F base M : Series) (hf : constantCoeff F=1) (_hb : constantCoeff base=1)
    (h0 : constantCoeff M=0) (eq : F*(1-M)=base) :
    logOf F = logOf base - logOf (1-M) := by
  have h := logOf_mul F (1-M) hf (by simp [h0])
  rw [eq] at h
  linear_combination -h


end PartialThetaMercator

end

section

open Finset PowerSeries PartialThetaFerrers

namespace PartialThetaMercator

private theorem Mercator_weighted_power_nonneg (t M : Series) (hM : Nonneg M) (ht : Nonneg (t*M))
    (k : ℕ) : Nonneg (t*M^(k+1)) := by
  rw [pow_succ', ← mul_assoc]
  exact nonneg_mul ht (nonneg_pow hM k)

/-- The linear and quadratic contributions to the weighted negative logarithm
are bounded by the whole Mercator sum, coefficient by coefficient. -/
theorem second_remainder (t M : Series) (h0 : constantCoeff M=0)
    (hM : Nonneg M) (htM : Nonneg (t*M)) :
    Nonneg (t*(-logOf (1-M)) - t*M - C (1/2:ℚ) * t * M^2) := by
  intro n
  let v (k : ℕ) : ℚ := 1/((k:ℚ)+1) * coeff n (t*M^(k+1))
  have hv (k : ℕ) : 0 ≤ v k :=
    mul_nonneg (by positivity) (Mercator_weighted_power_nonneg t M hM htM k n)
  have hw : coeff n (t*(-logOf (1-M))) = ∑ k ∈ range (n+2), v k :=
    weighted_expansion t M h0 n (n+2) (by omega)
  have hb : v 0 + v 1 ≤ coeff n (t*(-logOf (1-M))) := by
    rw [hw]
    calc
      v 0 + v 1 = ∑ k ∈ range 2, v k := by simp [sum_range_succ]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ ↦ hv i)
  have h1 : v 0 = coeff n (t*M) := by simp [v]
  have h2 : v 1 = (1/2:ℚ)*coeff n (t*M^2) := by norm_num [v]
  rw [h1,h2] at hb
  rw [map_sub,map_sub,mul_assoc (C _),coeff_C_mul]
  linarith



end PartialThetaMercator

end

section

open PowerSeries PartialThetaFerrers

namespace PartialThetaLogAlgebra

theorem geometric_coeff (b : ℚ) (n : ℕ) :
    coeff n (geom (C b * X)) = b^n := by
  have eq : geom (C b * X) = 1+C b*(X*geom (C b*X)) := by
    linear_combination geom_eq (C b*X) (by simp)
  induction n with
  | zero => simp [geom,coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have h := congrArg (coeff (R:=ℚ) (n+1)) eq
    rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_C_mul,coeff_succ_X_mul,ih] at h
    simpa [pow_succ,mul_comm] using h

theorem log_linear (b : ℚ) (n : ℕ) (hn : 0<n) :
    coeff n (logOf (1-C b*X)) = -(b^n)/(n:ℚ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have ld := PartialThetaBallotDerivative.logOf_derivative (1-C b*X) (by simp)
  have h := congrArg (coeff (R:=ℚ) k) ld
  have hd : derivative ℚ (1-C b*X) = -C b := by
    simp [Derivation.leibniz,smul_eq_mul]
  rw [coeff_derivative,hd,mul_neg,mul_comm _ (C b),map_neg,coeff_C_mul] at h
  change _ = -(b * coeff k (geom (C b * X))) at h
  rw [geometric_coeff] at h
  apply (eq_div_iff (by positivity)).mpr
  simpa [Nat.cast_add,Nat.cast_one,pow_succ,mul_comm] using h

theorem ghost_log_coeff (F : Series) (hf : constantCoeff F=1) (n : ℕ) (hn : 0<n) :
    coeff n (invOfUnit F 1 * (X*derivative ℚ F)) = (n:ℚ)*coeff n (logOf F) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h := congrArg (coeff (R:=ℚ) k) (PartialThetaBallotDerivative.logOf_derivative F hf)
  rw [coeff_derivative] at h
  rw [show invOfUnit F 1*(X*derivative ℚ F)=X*(invOfUnit F 1*derivative ℚ F) by ring,
    coeff_succ_X_mul,←h]
  push_cast
  ring

theorem scaled_succ (f : Series) (m : ℕ) :
    coeff (m+1) ((1-2*X)*f) = coeff (m+1) f-2*coeff m f := by
  rw [sub_mul,one_mul,map_sub,mul_assoc]
  rw [two_mul,map_add,coeff_succ_X_mul]
  ring


end PartialThetaLogAlgebra

end

section

namespace PartialThetaSignedGrowth

/-- The rational lower bound from the second Lagrange term covers the entire
large-index part of the registered growth hypothesis. -/
theorem scalar_threshold {n b : ℚ} (hn : 32 ≤ n) (hb : 32 ≤ b) :
    3*b/n ≤ 1/n - 2/(n-1) + b*(2*n-15)/512 := by
  have hpos : 0 < n := by linarith
  have hpred : 0 < n-1 := by linarith
  have hprod : 49/16 ≤ n*(2*n-15)/512 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ n-32) (by linarith : 0 ≤ 2*n+49)]
  have hlarge : 3*b + 2 ≤ b * (n*(2*n-15)/512) := by
    nlinarith [mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ b)]
  have hloss : -2 ≤ n * (1/n - 2/(n-1)) := by
    field_simp [hpos.ne',hpred.ne']
    nlinarith
  apply (div_le_iff₀ hpos).mpr
  linarith

theorem signed_growth_threshold {n : ℕ} (hn : 32 ≤ n) :
    3*(2:ℚ)^n/n ≤ 1/(n:ℚ) - 2/((n:ℚ)-1) + (2:ℚ)^n*(2*n-15)/512 := by
  apply scalar_threshold (by exact_mod_cast hn)
  have hfive : 5 ≤ n := by omega
  calc (32 : ℚ) = 2^5 := by norm_num
       _ ≤ 2^n := pow_le_pow_right₀ (by norm_num) hfive




end PartialThetaSignedGrowth

end

section

/-! Finite q-binomial products, including a shifted starting exponent. -/

namespace PartialThetaHeine

open Polynomial Finset

variable {R : Type*} [CommSemiring R]

/-- The Gaussian coefficient `[n choose k]_q` in its last-factor recurrence. -/
def gauss (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gauss q n (k+1) + q^(n-k) * gauss q n k

@[simp] theorem gauss_zero_right (q : R) (n : ℕ) : gauss q n 0 = 1 := by cases n <;> rfl

theorem gauss_zero_of_lt (q : R) {n k : ℕ} (h : n < k) : gauss q n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [gauss, ih (by omega : n < k), ih (by omega : n < k+1)]

@[simp] theorem gauss_self (q : R) (n : ℕ) : gauss q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gauss, gauss_zero_of_lt q (Nat.lt_succ_self n), ih]

/-- The product `(−z qᵇ; q)ₙ`, regarding `z` as the polynomial variable. -/
noncomputable def shiftedProduct (q : R) (b n : ℕ) : R[X] :=
  ∏ j ∈ range n, (1 + C (q^(b+j)) * X)

theorem shiftedProduct_succ (q : R) (b n : ℕ) : shiftedProduct q b (n+1) =
    shiftedProduct q b n * (1 + C (q^(b+n)) * X) := by simp only [shiftedProduct, prod_range_succ]

/-- Coefficient form of the finite q-binomial theorem. -/
theorem shifted_product_coeff (q : R) (b n k : ℕ) :
    (shiftedProduct q b n).coeff k = q^(b*k + k.choose 2) * gauss q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [shiftedProduct, gauss, coeff_one]
  | succ n ih =>
    cases k with
    | zero =>
      rw [shiftedProduct_succ, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_zero, ih]
      simp
    | succ k =>
      rw [shiftedProduct_succ, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X,
        coeff_mul_C, ih, ih, gauss, mul_add (q^_) (gauss q n (k+1))]
      by_cases hk : k ≤ n
      · have step : (k+1).choose 2 = k + k.choose 2 := by
          simpa using Nat.choose_succ_succ' k 1
        have hexp : b*k+k.choose 2+(b+n) = b*(k+1)+(k+1).choose 2+(n-k) := by
          rw [step, Nat.mul_add, Nat.mul_one]
          omega
        apply congrArg (fun v : R ↦ q^(b*(k+1) + (k+1).choose 2) * gauss q n (k+1) + v)
        calc q^(b*k + k.choose 2) * gauss q n k * q^(b+n)
            = q^(b*k + k.choose 2 + (b+n)) * gauss q n k := by rw [pow_add]; ring
          _ = q^(b*(k+1) + (k+1).choose 2 + (n-k)) * gauss q n k := by rw [hexp]
          _ = _ := by rw [pow_add]; ring
      · simp [gauss_zero_of_lt q (by omega : n < k)]

/-- The polynomial form specialized by taking `R = PowerSeries ℚ` and `q = X`
is the finite Gaussian expansion needed for a tail of Sokal's (2.11). -/
theorem shifted_product_eq_sum (q : R) (b n : ℕ) :
    shiftedProduct q b n = ∑ k ∈ range (n+1),
      monomial k (q^(b*k + k.choose 2) * gauss q n k) := by
  ext k
  rw [shifted_product_coeff, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hk : k < n+1
  · simp [hk]
  · simp [hk, gauss_zero_of_lt q (by omega : n < k)]

/-- Evaluating the polynomial gives the product identity in the original ring. -/
theorem shifted_product_eval (q z : R) (b n : ℕ) :
    ∏ j ∈ range n, (1 + q^(b+j)*z) =
      ∑ k ∈ range (n+1), q^(b*k + k.choose 2) * gauss q n k * z^k := by
  simpa [shiftedProduct, eval_prod, eval_finsetSum] using
    congrArg (fun p : R[X] ↦ p.eval z) (shifted_product_eq_sum q b n)

/-- Alternating specialization. This is the cancellation in the coefficient of
`z^k` on the right hand side of Sokal (2.11). -/
theorem alternating_gauss {S : Type*} [CommRing S] (q : S) (n : ℕ) :
    ∑ k ∈ range (n+1), q^(k + k.choose 2) * gauss q n k * (-1)^k =
      ∏ j ∈ range n, (1 - q^(j+1)) := by
  simpa [sub_eq_add_neg, Nat.add_comm] using (shifted_product_eval q (-1) 1 n).symm


end PartialThetaHeine

end

section

namespace PartialThetaHeine

variable {R : Type*} [CommRing R]

/-- The finite product of the first n nonconstant q-Pochhammer factors. -/
def poch (q : R) : ℕ → R
  | 0 => 1
  | n+1 => poch q n * (1-q^(n+1))

theorem poch_prod (q : R) (n : ℕ) :
    poch q n = ∏ j ∈ Finset.range n, (1-q^(j+1)) := by
  induction n with
  | zero => simp [poch]
  | succ n ih => rw [poch,Finset.prod_range_succ,ih]

/-- The Gaussian recurrence gives the factorial quotient, without dividing in the coefficient ring. -/
theorem gaussian_factorial (q : R) (n k : ℕ) (hk : k ≤ n) :
    gauss q n k * poch q k * poch q (n-k) = poch q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := by omega
    simp [gauss,poch]
  | succ n ih =>
    cases k with
    | zero => simp [gauss,poch]
    | succ k =>
      by_cases hkn : k=n
      · subst k
        simp [poch]
      · have hle : k+1 ≤ n := by omega
        let r := n-(k+1)
        have hdiff : n-k=r+1 := by dsimp [r]; omega
        have hpower : q^(n+1)=q^(r+1)*q^(k+1) := by
          rw [← pow_add]
          congr 1
          dsimp [r]
          omega
        have hL : gauss q n (k+1)*poch q (k+1)*poch q r=poch q n := ih (k+1) hle
        have hR : gauss q n k*poch q k*poch q (r+1)=poch q n := by
          simpa [hdiff] using ih k (by omega)
        rw [show n+1-(k+1)=r+1 by omega]
        change (gauss q n (k+1)+q^(n-k)*gauss q n k)*_ * _ = _
        rw [hdiff]
        calc
          _ = (gauss q n (k+1)*poch q (k+1)*poch q r)*(1-q^(r+1)) +
                q^(r+1)*(gauss q n k*poch q k*poch q (r+1))*(1-q^(k+1)) := by
              simp only [poch]
              ring
          _ = poch q (n+1) := by rw [hL,hR,poch,hpower]; ring


theorem gaussian_multinomial (q : R) (hunit : ∀ i, IsUnit (poch q i))
    (n m k : ℕ) (hkm : k ≤ m) (hmn : m ≤ n) :
    gauss q n k * gauss q (n-k) (m-k) = gauss q n m * gauss q m k := by
  have i1 := gaussian_factorial q n k (by omega)
  have i2 := gaussian_factorial q (n-k) (m-k) (by omega)
  have i3 := gaussian_factorial q n m hmn
  have i4 := gaussian_factorial q m k hkm
  rw [show n-k-(m-k)=n-m by omega] at i2
  apply ((hunit k).mul ((hunit (m-k)).mul (hunit (n-m)))).mul_right_cancel
  calc
    _ = (gauss q n k * poch q k) *
          (gauss q (n-k) (m-k) * poch q (m-k) * poch q (n-m)) := by ring
    _ = poch q n := by rw [i2,i1]
    _ = (gauss q n m * poch q (n-m)) * (gauss q m k * poch q k * poch q (m-k)) := by
      rw [i4,← i3]
      ring
    _ = _ := by ring


end PartialThetaHeine

end

section

namespace PartialThetaHeine

open Finset Polynomial

private theorem HeinePolynomial_tri_succ (k : ℕ) : (k+1).choose 2 = k + k.choose 2 := by
  simpa using Nat.choose_succ_succ' k 1

private theorem HeinePolynomial_square_choose (k : ℕ) : k^2 = 2 * k.choose 2 + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [HeinePolynomial_tri_succ]; nlinarith

private theorem HeinePolynomial_tri_add (k d : ℕ) : (k+d).choose 2 = k.choose 2 + d.choose 2 + k*d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.add_succ, HeinePolynomial_tri_succ, HeinePolynomial_tri_succ, ih]; ring

private theorem HeinePolynomial_heine_exponent (k m : ℕ) (h : k ≤ m) :
    k^2+(k*(m-k)+(m-k).choose 2) = m.choose 2+(k+k.choose 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left, HeinePolynomial_tri_add, HeinePolynomial_square_choose]
  ring

variable {R : Type*} [CommRing R]

private noncomputable def HeinePolynomial_summand (q : R) (n k : ℕ) : R[X] :=
  monomial k ((-1)^k * q^(k^2) * gauss q n k) * shiftedProduct q k (n-k)

private theorem HeinePolynomial_summand_coeff (q : R) (n k m : ℕ) : (HeinePolynomial_summand q n k).coeff m =
    if k ≤ m then (-1)^k * q^(k^2) * gauss q n k *
      (q^(k*(m-k) + (m-k).choose 2) * gauss q (n-k) (m-k)) else 0 := by
  rw [HeinePolynomial_summand, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp [shifted_product_coeff]

private theorem HeinePolynomial_summand_coeff_inside (q : R) (hu : ∀ i, IsUnit (poch q i))
    (n k m : ℕ) (hkm : k ≤ m) (hmn : m ≤ n) :
    (HeinePolynomial_summand q n k).coeff m = (q^(m.choose 2) * gauss q n m) *
      (q^(k + k.choose 2) * gauss q m k * (-1)^k) := by
  rw [HeinePolynomial_summand_coeff, if_pos hkm]
  calc _ = q^(k^2 + (k*(m-k) + (m-k).choose 2)) *
      (gauss q n k * gauss q (n-k) (m-k)) * (-1)^k := by rw [pow_add]; ring
    _ = _ := by rw [HeinePolynomial_heine_exponent k m hkm, pow_add, gaussian_multinomial q hu n m k hkm hmn]; ring

/-- Sokal's finite Heine transformation (2.11), multiplied by `(q;q)ₙ`.
The finite Pochhammer symbols in the coefficient ring are units; the identity
itself involves only finite products and sums and has no denominator. -/
theorem finite_heine_polynomial (q : R) (hu : ∀ i, IsUnit (poch q i)) (n : ℕ) :
    (∑ m ∈ range (n+1), monomial m (q^(m.choose 2) * gauss q n m * poch q m)) =
      ∑ k ∈ range (n+1), monomial k ((-1)^k * q^(k^2) * gauss q n k) *
        shiftedProduct q k (n-k) := by
  ext m
  change (∑ j ∈ range (n+1), monomial j (q^(j.choose 2) * gauss q n j * poch q j)).coeff m =
    (∑ k ∈ range (n+1), HeinePolynomial_summand q n k).coeff m
  simp only [finsetSum_coeff, coeff_monomial]
  by_cases hmn : m ≤ n
  · have hm : m < n+1 := by omega
    simp only [sum_ite_eq', mem_range, if_pos hm]
    have small : range (m+1) ⊆ range (n+1) := by intro k hk; simp at hk ⊢; omega
    rw [← sum_subset small (by
      intro k hk hkm
      have h : ¬ k ≤ m := by simp at hkm; omega
      simp [HeinePolynomial_summand_coeff, h])]
    calc _ = (q^(m.choose 2) * gauss q n m) *
          (∑ k ∈ range (m+1), q^(k + k.choose 2) * gauss q m k * (-1)^k) := by
            rw [alternating_gauss, ← poch_prod]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        exact (HeinePolynomial_summand_coeff_inside q hu n k m (by simpa using hk) hmn).symm
  · have hm : ¬ m < n+1 := by omega
    simp only [sum_ite_eq', mem_range, if_neg hm]
    symm
    apply sum_eq_zero
    intro k hk
    have hkn : k ≤ n := by simpa using hk
    have hkm : k ≤ m := by omega
    have hdiff : n-k < m-k := by omega
    simp [HeinePolynomial_summand_coeff, hkm, gauss_zero_of_lt q hdiff]


end PartialThetaHeine

end

section

open Finset PowerSeries

namespace PartialThetaFerrers

/-- The unit-series version of the two-reserved-slot series of Prellberg. -/
noncomputable def durfeeSeries (T : Series) : Series :=
  PowerSeries.mk fun n ↦ ∑ k ∈ range (n+1), coeff n (term T k)

theorem durfeeSeries_expansion (T : Series) : IsDurfeeExpansion T (durfeeSeries T) := by
  intro n
  simp [durfeeSeries]

theorem multiply_expansion (T M : Series) (n : ℕ) :
    coeff n (M * durfeeSeries T) = ∑ k ∈ range (n+1), coeff n (M * term T k) := by
  have same : coeff n (M*durfeeSeries T) =
      coeff n (M * (∑ k ∈ range (n+1), term T k)) := by
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro p hp
    have hsum : p.1+p.2=n := by simpa using hp
    rw [prefix_eq (durfeeSeries_expansion T) (by omega : p.2 ≤ n)]
  simpa [mul_sum] using same

/-- Prellberg (33), split into the Durfee-one term and the terms of side at least two. -/
def IsFerrersFixedPoint (T : Series) : Prop :=
  ∀ n, coeff n T = coeff n (1+T*X*geom X) +
    ∑ k ∈ range (n+1), coeff n (T^2 * term T k)

theorem ferrers_fixed_point_iff (T : Series) : IsFerrersFixedPoint T ↔
    T = 1 + T*X*geom X + T^2*durfeeSeries T := by
  constructor
  · intro h
    ext n
    simpa only [map_add,multiply_expansion] using h n
  · intro h n
    have e := congrArg (coeff n) h
    simpa only [map_add,multiply_expansion] using e

theorem durfee_zero (T : Series) : constantCoeff (durfeeSeries T)=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [durfeeSeries,term,coeff_X_pow_mul']

theorem fixed_point_to_necklace_hypotheses {T : Series} (h0 : constantCoeff T = 1)
    (hT : Nonneg T) (hF : IsFerrersFixedPoint T) :
    ∃ D : Series, constantCoeff D = 0 ∧ (1-X*geom X)*T = 1+T^2*D ∧
      ∀ n, coeff n ((X : Series)^4) ≤ coeff n ((1-X)^2*D) := by
  refine ⟨durfeeSeries T,durfee_zero T,?_,ferrers_lower_bound h0 hT (durfeeSeries_expansion T)⟩
  linear_combination (ferrers_fixed_point_iff T).mp hF


end PartialThetaFerrers

end

section

open Finset PowerSeries

namespace PartialThetaFerrers

def Agree (n : ℕ) (f g : Series) : Prop := (X : Series)^n ∣ f-g

theorem agree_iff {n : ℕ} {f g : Series} :
    Agree n f g ↔ ∀ j < n, coeff j f = coeff j g := by
  simp [Agree,X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem agree_refl (n : ℕ) (f : Series) : Agree n f f := by simp [Agree]

theorem agree_mul {n : ℕ} {f F g G : Series} (hf : Agree n f F) (hg : Agree n g G) :
    Agree n (f*g) (F*G) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  refine ⟨u*g+F*v,?_⟩
  linear_combination g*hu + F*hv

theorem agree_pow {n : ℕ} {f g : Series} (h : Agree n f g) (k : ℕ) :
    Agree n (f^k) (g^k) := by
  induction k with
  | zero => simp [Agree]
  | succ k ih => simpa [pow_succ] using agree_mul ih h

theorem agree_prod {ι : Type} (n : ℕ) (s : Finset ι) (f g : ι → Series)
    (h : ∀ i ∈ s, Agree n (f i) (g i)) : Agree n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Agree]
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact agree_mul (h a (mem_insert_self ..)) (ih (fun i hi ↦ h i (mem_insert_of_mem hi)))

theorem agree_geom {n : ℕ} {f g : Series} (zf : constantCoeff f=0)
    (zg : constantCoeff g=0) (h : Agree n f g) : Agree n (geom f) (geom g) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨geom f*u*geom g,?_⟩
  calc
    _ = geom f*(f-g)*geom g := by
      linear_combination geom g * geom_eq f zf - geom f * geom_eq g zg
    _ = _ := by rw [hu]; ring

theorem agree_rest {n : ℕ} {T U : Series} (h : Agree n T U) (k : ℕ) :
    Agree n (rest T k) (rest U k) := by
  unfold rest
  apply agree_mul (agree_mul (agree_pow h k) (agree_refl ..))
  apply agree_prod
  exact fun i _ ↦ agree_geom (by simp) (by simp) (agree_mul h (agree_refl ..))

noncomputable def body (T : Series) (k : ℕ) :=
  T^2*(geom X*geom (T*X)*rest T k)

theorem body_eq (T : Series) (k : ℕ) :
    T^2*term T k = X^((k+2)^2) * body T k := by unfold term body; ring

theorem agree_body {n : ℕ} {T U : Series} (h : Agree n T U) (k : ℕ) :
    Agree n (body T k) (body U k) := by
  unfold body
  apply agree_mul (agree_pow h 2)
  exact agree_mul (agree_mul (agree_refl ..) (agree_geom (by simp) (by simp)
    (agree_mul h (agree_refl ..)))) (agree_rest h k)

theorem nonneg_body {T : Series} (h : Nonneg T) (k : ℕ) : Nonneg (body T k) := by
  unfold body
  exact nonneg_mul (nonneg_pow h 2) (nonneg_mul
    (nonneg_mul (nonneg_geom (by simp) nonneg_X) (nonneg_geom (by simp) (nonneg_mul h nonneg_X)))
    (nonneg_rest h k))

theorem shifted_coeff {n d : ℕ} {f g : Series} (hd : 0<d) (h : Agree n f g) :
    coeff n (X^d*f)=coeff n (X^d*g) := by
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  split_ifs with he
  · exact agree_iff.mp h _ (by omega)
  · rfl

theorem fixed_point_nonneg {T : Series} (hF : IsFerrersFixedPoint T) : Nonneg T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let U : Series := PowerSeries.mk fun i ↦ if i<n then coeff i T else 0
    have hU : Nonneg U := by
      intro j
      simp only [U,coeff_mk]
      split_ifs with h
      · exact ih _ h
      · exact le_rfl
    have h : Agree n T U := agree_iff.mpr (by intro j hj; simp [U,hj])
    have hx : coeff n (T*X*geom X) = coeff n (U*X*geom X) := by
      have e := shifted_coeff (d:=1) (by decide) (agree_mul h (agree_refl n (geom X)))
      simpa only [pow_one,mul_comm,mul_left_comm,mul_assoc] using e
    rw [hF n,map_add,hx]
    apply add_nonneg
    · exact add_nonneg (nonneg_one _) (nonneg_mul (nonneg_mul hU nonneg_X)
        (nonneg_geom (by simp) nonneg_X) n)
    · apply sum_nonneg
      intro k _
      rw [body_eq,shifted_coeff (by positivity) (agree_body h k)]
      exact nonneg_mul (nonneg_X_pow _) (nonneg_body hU k) n


end PartialThetaFerrers

end

section

open Finset PowerSeries PartialThetaFerrers

namespace PartialThetaHeine

noncomputable def run (T : Series) (b n : ℕ) : Series :=
  ∏ i ∈ range n, (1-T*X^(b+i))

noncomputable def invRun (T : Series) (b n : ℕ) : Series :=
  ∏ i ∈ range n, geom (T*X^(b+i))

theorem run_add (T : Series) (b n k : ℕ) :
    run T b (n+k)=run T b n * run T (b+n) k := by
  simp [run,prod_range_add,Nat.add_assoc]

theorem run_first (T : Series) (b n : ℕ) :
    run T b (n+1) = (1-T*X^b)*run T (b+1) n := by
  rw [Nat.add_comm n 1,run_add]
  simp [run]

theorem invRun_first (T : Series) (b n : ℕ) :
    invRun T b (n+1)=geom (T*X^b)*invRun T (b+1) n := by
  rw [invRun,prod_range_succ']
  simp [invRun,Nat.add_comm,Nat.add_left_comm,mul_comm]

theorem run_mul_invRun (T : Series) {b : ℕ} (hb : 0 < b) (n : ℕ) :
    run T b n * invRun T b n=1 := by
  unfold run invRun
  rw [←prod_mul_distrib]
  apply prod_eq_one
  intro i _
  apply geom_eq
  have h : b+i ≠ 0 := by omega
  rw [map_mul,map_pow,constantCoeff_X,zero_pow h,mul_zero]

theorem remove_prefix (T : Series) {n k : ℕ} (hk : k ≤ n) :
    run T 1 n * invRun T 1 k = run T (k+1) (n-k) := by
  have h := run_add T 1 k (n-k)
  rw [show k+(n-k)=n by omega] at h
  rw [h, Nat.add_comm 1 k]
  linear_combination (run T (k+1) (n-k)) * run_mul_invRun T (by decide : 0<1) k

noncomputable def rawSeries (T : Series) (N : ℕ) : Series :=
  ∑ d ∈ range (N+1), T^d * X^(d^2) * gauss (X : Series) N d * run T d (N-d)

noncomputable def normalizedSeries (T : Series) (n : ℕ) : Series :=
  1-T + ∑ k ∈ range (n+1), X^((k+1)^2) * T^(k+1) *
    gauss (X : Series) (n+1) (k+1) * invRun T 1 k

theorem remove_common_product (T : Series) (n : ℕ) :
    rawSeries T (n+1) = run T 1 n * normalizedSeries T n := by
  unfold rawSeries normalizedSeries
  rw [sum_range_succ',mul_add,mul_sum]
  simp only [pow_zero,zero_pow (by decide : (2:ℕ)≠0),one_mul,mul_one,
    gauss_zero_right,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  rw [run_first]
  simp only [pow_zero,mul_one,Nat.zero_add]
  rw [add_comm]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k hk
    have h := remove_prefix T (by simpa using hk : k≤n)
    rw [←h]
    ring

noncomputable def kernelTerm (T : Series) (k : ℕ) : Series :=
  X^((k+1)^2) * T^(k+1) * invRun 1 1 (k+1) * invRun T 1 k

theorem kernel_zero (T : Series) : kernelTerm T 0=T*X*geom X := by
  simp [kernelTerm,invRun,mul_comm]

theorem kernel_succ (T : Series) (k : ℕ) :
    kernelTerm T (k+1)=T^2 * term T k := by
  unfold kernelTerm
  rw [invRun_first (1 : Series),invRun_first T]
  simp only [one_mul,pow_one]
  unfold term rest invRun
  simp only [Nat.add_comm 2,one_mul]
  rw [show T^(k+1+1)=T^2*T^k by rw [←pow_add]; congr 1; omega]
  ring

theorem fixed_point_of_normalized {T : Series}
    (h : ∀ n, coeff n (1-T+∑ k ∈ range (n+1), kernelTerm T k)=0) :
    IsFerrersFixedPoint T := by
  intro n
  have hn := h n
  rw [sum_range_succ',kernel_zero,map_add,map_sub,map_add,map_sum] at hn
  simp only [kernel_succ] at hn
  have hlast : coeff n (T^2*term T n)=0 := by
    rw [PartialThetaFerrers.body_eq,coeff_X_pow_mul']
    exact if_neg (by nlinarith [Nat.zero_le (n*n)])
  rw [sum_range_succ,hlast,add_zero,map_add]
  linarith

theorem poch_eq_run (k : ℕ) : poch (X : Series) k=run 1 1 k := by
  simp [poch_prod,run,Nat.add_comm]

theorem gauss_to_inverse {N k : ℕ}
    (h : Agree (N-k+1) (gauss (X : Series) N k * poch X k) 1) :
    Agree (N-k+1) (gauss X N k) (invRun 1 1 k) := by
  have hm := agree_mul h (agree_refl (N-k+1) (invRun 1 1 k))
  simpa only [poch_eq_run,mul_assoc,run_mul_invRun 1 (by decide : 0<1),mul_one,one_mul] using hm

theorem normalized_coeff_eq (T : Series) (n : ℕ)
    (h : ∀ k ≤ n, Agree (n-k+1) (gauss (X : Series) (n+1) (k+1) * poch X (k+1)) 1) :
    coeff n (normalizedSeries T n) =
      coeff n (1-T+∑ k ∈ range (n+1), kernelTerm T k) := by
  unfold normalizedSeries
  simp only [map_add,map_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hb := h k (by simpa using hk)
  have ha : Agree (n-k+1) (gauss (X : Series) (n+1) (k+1)) (invRun 1 1 (k+1)) := by
    have hh : Agree ((n+1)-(k+1)+1)
        (gauss (X : Series) (n+1) (k+1) * poch X (k+1)) 1 := by
      simpa only [Nat.succ_sub_succ_eq_sub] using hb
    simpa only [Nat.succ_sub_succ_eq_sub] using gauss_to_inverse hh
  have he := agree_mul (agree_mul (agree_refl (n-k+1) (T^(k+1))) ha)
    (agree_refl (n-k+1) (invRun T 1 k))
  unfold kernelTerm
  simp only [mul_assoc]
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  split_ifs with hs
  · have he' := agree_iff.mp he (n-(k+1)^2) (by
      have : k ≤ (k+1)^2 := by nlinarith [Nat.zero_le (k*k)]
      omega)
    simpa only [mul_assoc] using he'
  · rfl

theorem ferrers_of_finite_heine {T : Series}
    (hraw : ∀ n j, j ≤ n → coeff j (rawSeries T (n+1)) = 0)
    (htail : ∀ N k, k ≤ N → Agree (N-k+1) (gauss (X : Series) N k*poch X k) 1) :
    IsFerrersFixedPoint T := by
  apply fixed_point_of_normalized
  intro n
  have hb : Agree (n+1) (run T 1 n * normalizedSeries T n) 0 := by
    apply agree_iff.mpr
    intro j hj
    rw [←remove_common_product]
    simpa using hraw n j (by omega)
  have hs := agree_mul hb (agree_refl (n+1) (invRun T 1 n))
  have hi : (run T 1 n * normalizedSeries T n)*invRun T 1 n = normalizedSeries T n := by
    linear_combination (normalizedSeries T n) * run_mul_invRun T (by decide : 0<1) n
  rw [hi,zero_mul] at hs
  have he := agree_iff.mp hs n (by omega)
  rw [← normalized_coeff_eq T n (by
    intro k hk
    simpa only [Nat.succ_sub_succ_eq_sub] using htail (n+1) (k+1) (by omega))]
  simpa using he


end PartialThetaHeine

end

section

open Finset PowerSeries PartialThetaFerrers

namespace PartialThetaHeine

theorem poch_isUnit (n : ℕ) : IsUnit (poch (X : Series) n) := by
  rw [poch_eq_run]
  exact isUnit_iff_exists_inv.mpr ⟨_,run_mul_invRun 1 (by decide : 0<1) n⟩

theorem eval_shifted_signed (T : Series) (b n : ℕ) :
    (shiftedProduct (X : Series) b n).eval (-T) = run T b n := by
  unfold shiftedProduct run
  rw [Polynomial.eval_prod]
  apply prod_congr rfl
  intro i _
  simp [sub_eq_add_neg,mul_comm]

theorem normalized_heine_at_series (T : Series) (N : ℕ) :
    (∑ d ∈ range (N+1), (-T)^d*X^(d.choose 2)*gauss (X : Series) N d*poch X d) =
      rawSeries T N := by
  have h := congrArg (fun p : Polynomial Series ↦ p.eval (-T))
    (finite_heine_polynomial (X : Series) poch_isUnit N)
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial,Polynomial.eval_mul,
    eval_shifted_signed] at h
  unfold rawSeries
  calc
    _ = ∑ d ∈ range (N+1), (X^(d.choose 2)*gauss (X : Series) N d*poch X d)*(-T)^d := by
        apply sum_congr rfl
        intro d _
        ring
    _ = _ := h
    _ = _ := by
      apply sum_congr rfl
      intro d _
      have hc : ((-1 : Series)^d)*(-T)^d = T^d := by rw [← mul_pow]; simp
      linear_combination (X^(d^2) * gauss (X : Series) N d * run T d (N-d)) * hc


end PartialThetaHeine

end

section

namespace PartialThetaHeine

open PowerSeries Finset

private theorem ThetaMultiplier_poch_constant (n : ℕ) : constantCoeff (poch (X : PowerSeries ℚ) n) = 1 := by
  induction n with
  | zero => simp [poch]
  | succ n ih => simp [poch, ih]

theorem gauss_poch_product_tail (N k : ℕ) (hk : k ≤ N) :
    gauss (X : PowerSeries ℚ) N k * poch X k =
      ∏ j ∈ range k, (1 - (X : PowerSeries ℚ)^((N-k+j)+1)) := by
  have hn : poch (X : PowerSeries ℚ) (N-k) ≠ 0 := by
    intro h
    have c := ThetaMultiplier_poch_constant (N-k)
    rw [h, map_zero] at c
    exact zero_ne_one c
  apply mul_right_cancel₀ hn
  rw [gaussian_factorial X N k hk, mul_comm _ (poch X (N-k))]
  conv_lhs => rw [← Nat.sub_add_cancel hk, poch_prod, prod_range_add]
  rw [poch_prod]

theorem gauss_poch_agree (N k : ℕ) (hk : k ≤ N) (j : ℕ) (hj : j < N-k+1) :
    coeff j (gauss (X : PowerSeries ℚ) N k * poch X k) = coeff j (1 : PowerSeries ℚ) := by
  have tail (b r : ℕ) (h : j < b+1) :
      coeff j (∏ i ∈ range r, (1 - (X : PowerSeries ℚ)^((b+i)+1))) = coeff j 1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [prod_range_succ, mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_neg (by omega),
        sub_zero, ih]
  rw [gauss_poch_product_tail N k hk]
  exact tail (N-k) k hj


end PartialThetaHeine

end

section

namespace PartialThetaHeine

open PowerSeries

theorem index_le_choose_two_add_one (k : ℕ) : k ≤ k.choose 2 + 1 := by
  cases k with
  | zero => simp
  | succ j =>
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
    omega

theorem coeff_mul_of_right_agree (F G H : PowerSeries ℚ) (n : ℕ)
    (agree : ∀ i ≤ n, coeff i G = coeff i H) :
    coeff n (F * G) = coeff n (F * H) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [agree (n-i) (Nat.sub_le _ _)]

theorem weighted_coeff_of_agree (T G : PowerSeries ℚ) (N n k : ℕ)
    (hn : n < N) (hk : k ≤ N)
    (h : ∀ j < N-k+1, coeff j G = coeff j (1 : PowerSeries ℚ)) :
    coeff n ((-T)^k * X^(k.choose 2) * G) = coeff n ((-T)^k * X^(k.choose 2)) := by
  rw [mul_right_comm ((-T)^k) (X^(k.choose 2)) G]
  simp only [coeff_mul_X_pow']
  split_ifs with hshift
  · have hcut := index_le_choose_two_add_one k
    calc
      coeff (n - k.choose 2) ((-T)^k * G) =
          coeff (n - k.choose 2) ((-T)^k * 1) :=
        coeff_mul_of_right_agree _ _ _ _ (fun i hi => h i (by omega))
      _ = _ := by rw [mul_one]
  · rfl


end PartialThetaHeine

end

section

namespace PartialThetaHeine

open Finset PowerSeries

theorem raw_theta_coeff (T : PowerSeries ℚ) (N n : ℕ) (hn : n < N) :
    coeff n (∑ k ∈ range (N+1), (-T)^k * X^(k.choose 2)) =
      ∑ k ∈ range (n+2), (if k*(k-1)/2 ≤ n then
        (-1:ℚ)^k * coeff (n-k*(k-1)/2) (T^k) else 0) := by
  rw [map_sum]
  have term (k : ℕ) : coeff n ((-T)^k * X^(k.choose 2)) =
      (if k*(k-1)/2 ≤ n then (-1:ℚ)^k * coeff (n-k*(k-1)/2) (T^k) else 0) := by
    have sign : (-T)^k = C ((-1:ℚ)^k) * T^k := by
      rw [map_pow, ← mul_pow]
      simp
    rw [coeff_mul_X_pow', Nat.choose_two_right, sign, coeff_C_mul]
  simp_rw [term]
  symm
  apply Finset.sum_subset (range_mono (by omega))
  intro k _ hk
  have hlt : n+2 ≤ k := by simpa using hk
  have hprod := Nat.mul_le_mul (by omega : 2 ≤ k) (by omega : n+1 ≤ k-1)
  rw [if_neg (by omega)]


end PartialThetaHeine

end

section

open Finset PowerSeries

namespace PartialThetaHeine

/-- The left side of Sokal (2.11), multiplied by the common Pochhammer numerator
and specialized at `x = -T`, `y = X`. -/
noncomputable def thetaHeineLHS (T : PowerSeries ℚ) (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range (N+1), (-T)^k * X^(k.choose 2) * gauss (X : PowerSeries ℚ) N k * poch X k

/-- The common Gaussian multiplier agrees with 1 below its first shifted factor. -/
theorem gauss_poch_tail (N k : ℕ) (hk : k≤N) :
    PartialThetaFerrers.Agree (N-k+1) (gauss (X : PowerSeries ℚ) N k * poch X k) 1 :=
  PartialThetaFerrers.agree_iff.mpr (gauss_poch_agree N k hk)

/-- Every coefficient of degree below `N` of finite Heine's left side equals the
corresponding finite row in the registered leading-root equation. -/
theorem theta_heine_coeff (T : PowerSeries ℚ) (N n : ℕ) (hn : n<N) :
    coeff n (thetaHeineLHS T N) = ∑ k ∈ range (n+2),
      (if k*(k-1)/2 ≤ n then (-1 : ℚ)^k * coeff (n-k*(k-1)/2) (T^k) else 0) := by
  rw [← raw_theta_coeff T N n hn]
  unfold thetaHeineLHS
  rw [map_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  have hle : k ≤ N := by simpa using hk
  rw [mul_assoc ((-T)^k * X^(k.choose 2))]
  exact weighted_coeff_of_agree T _ N n k hn hle (gauss_poch_agree N k hle)

/-- The hypothesis is the coefficient equation shared by the two registered
leading-root definitions, so either one can be supplied directly. -/
theorem theta_heine_coeff_zero (T : PowerSeries ℚ)
    (root : ∀ m : ℕ, ∑ k ∈ range (m+2),
      (if k*(k-1)/2 ≤ m then (-1 : ℚ)^k * coeff (m-k*(k-1)/2) (T^k) else 0) = 0)
    (N n : ℕ) (hn : n<N) : coeff n (thetaHeineLHS T N) = 0 :=
  (theta_heine_coeff T N n hn).trans (root n)


end PartialThetaHeine

end

section

open Finset PowerSeries PartialThetaFerrers

namespace PartialThetaHeine

/-- The coefficient equation used in both official partial-theta statements. -/
def IsThetaRoot (T : Series) : Prop :=
  ∀ m : ℕ, ∑ k ∈ range (m+2),
    (if k*(k-1)/2 ≤ m then (-1 : ℚ)^k * coeff (m-k*(k-1)/2) (T^k) else 0) = 0

/-- The native signed partial-theta equation implies the positive Durfee fixed point. -/
theorem leading_root_ferrers {T : Series} (hT : IsThetaRoot T) : IsFerrersFixedPoint T := by
  apply ferrers_of_finite_heine _ gauss_poch_tail
  intro n j hj
  rw [← normalized_heine_at_series]
  exact theta_heine_coeff_zero T hT _ _ (by omega)

theorem leading_root_nonneg {T : Series} (hT : IsThetaRoot T) : Nonneg T :=
  fixed_point_nonneg (leading_root_ferrers hT)

theorem leading_root_structure {T : Series} (hT : IsThetaRoot T) :
    constantCoeff T=1 ∧ Nonneg T ∧
    ∃ D : Series, constantCoeff D=0 ∧ (1-X*geom X)*T=1+T^2*D ∧
      ∀ n, coeff n ((X : Series)^4) ≤ coeff n ((1-X)^2*D) := by
  have hF := leading_root_ferrers hT
  have h0 := congrArg (constantCoeff (R:=ℚ)) ((ferrers_fixed_point_iff T).mp hF)
  have hc : constantCoeff T=1 := by simpa [durfee_zero] using h0
  have hn := fixed_point_nonneg hF
  exact ⟨hc,hn,fixed_point_to_necklace_hypotheses hc hn hF⟩


end PartialThetaHeine

end

section

open Finset PowerSeries PartialThetaFerrers

namespace PartialThetaHeine

theorem geom_X_coeff (n : ℕ) : coeff n (geom (X : Series))=1 := by
  have h : geom (X : Series) = 1 + X*geom X := by linear_combination geom_eq (X : Series) (by simp)
  induction n with
  | zero => simp [geom,coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have hc := congrArg (coeff (R:=ℚ) (n+1)) h
    simpa [coeff_one,coeff_succ_X_mul,ih] using hc

theorem durfeeSeries_nonneg {T : Series} (ht : Nonneg T) : Nonneg (durfeeSeries T) := by
  intro n
  rw [durfeeSeries_expansion T n]
  apply sum_nonneg
  intro k _
  exact nonneg_mul (nonneg_X_pow _) (nonneg_mul
    (nonneg_mul (nonneg_geom (by simp) nonneg_X) (nonneg_geom (by simp) (nonneg_mul ht nonneg_X)))
    (nonneg_rest ht k)) n

theorem reciprocal_decomposition {T : Series} (root : IsThetaRoot T) :
    1-invOfUnit T 1 = X*geom X + T*durfeeSeries T := by
  have hf := (ferrers_fixed_point_iff T).mp (leading_root_ferrers root)
  have hT := (leading_root_structure root).1
  have hI := mul_invOfUnit T 1 (by simpa using hT)
  linear_combination (invOfUnit T 1)*hf - (1-X*geom X-T*durfeeSeries T)*hI

/-- Sokal's coefficientwise strict positivity of 1−1/T, with the integral lower bound one. -/
theorem positive_reciprocal_coeff {T : Series} (root : IsThetaRoot T) (n : ℕ) :
    1 ≤ coeff (n+1) (1-invOfUnit T 1) := by
  rw [reciprocal_decomposition root,map_add,coeff_succ_X_mul,geom_X_coeff]
  have ht := leading_root_nonneg root
  simpa using nonneg_mul ht (durfeeSeries_nonneg ht) (n+1)


end PartialThetaHeine

end

section

open PowerSeries PartialThetaFerrers PartialThetaHeine

namespace RegisteredPartialTheta


theorem registered_structure {T : Series} (h : OMA.S_oeis_a206000.IsLeadingRoot T) :
    constantCoeff T=1 ∧ Nonneg T ∧
    ∃ D : Series, constantCoeff D=0 ∧ (1-X*geom X)*T=1+T^2*D ∧
      ∀ n, coeff n ((X : Series)^4) ≤ coeff n ((1-X)^2*D) := leading_root_structure h



end RegisteredPartialTheta

end

section

/-! Finite principal-term inequalities for every leading root of the partial theta function. -/


namespace FiniteEulerData

def entry (v : Array ℤ) (n : ℕ) : ℤ := v[n]?.getD 0

def pow0 : ℕ → ℤ := entry #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def pow1 : ℕ → ℤ := entry #[1, 1, 2, 4, 9, 21, 52, 133, 351, 948, 2610, 7298, 20672, 59192, 171059, 498275, 1461437, 4312300, 12792342, 38128354, 114126797, 342914278, 1033914760, 3127154610, 9485523742, 28848101993, 87948036401, 268724650863, 822791384597, 2524113596369, 7757247543181, 23880003051017, 73627904162143, 227347168628991, 702970760225573, 2176459051318522, 6746789980067461, 20938613381115945, 65054244901971896, 202327745756221970, 629889426094691353, 1962822262554519546, 6121892148114344267, 19109973184079736556, 59701758158147735214, 186659843178316151534, 584031877725295995045, 1828648354273792515430, 5729527790209338200680, 17963470536379531860297]

def pow2 : ℕ → ℤ := entry #[1, 2, 5, 12, 30, 76, 198, 526, 1425, 3924, 10961, 30994, 88572, 255438, 742563, 2173754, 6402617, 18961474, 56428438, 168661992, 506107546, 1524100806, 4604581544, 13952448072, 42392362720, 129124208120, 394209627128, 1206069043898, 3697228633559, 11354820692668, 34932580316715, 107641369775874, 332186675686591, 1026596798736748, 3176845405831114, 9843229742859628, 30534736655568852, 94828279505774856, 294810551823175222, 917457470452927564, 2857884743788442181, 8910437396620022452, 27805456392186691648, 86840074836201842306, 271427077062965275096, 849011797060506737392, 2657587695443010930244, 8324563492396284155010, 26092928166580872154070, 81838924515411031017746]

def pow3 : ℕ → ℤ := entry #[1, 3, 9, 25, 69, 189, 521, 1446, 4050, 11446, 32634, 93807, 271683, 792231, 2324457, 6858228, 20337132, 60582483, 181217479, 544109523, 1639314972, 4954520080, 15017293701, 45638676090, 139039119165, 424545665634, 1299045434670, 3982658761092, 12232445281443, 37635095405430, 115975245465840, 357921171429852, 1106166098429361, 3423170976128141, 10606681921657365, 32903590600409895, 102186214636618115, 317688302152949175, 988659130320049896, 3079687696548167777, 9601992892413106596, 29963461334984247123, 93579575116676689553, 292490935752658779846, 914894154612009335520, 2863796921432080769843, 8970429414270509235540, 28117159895473001459379, 88187124271307538972389, 276760070592077801165448]

def pow4 : ℕ → ℤ := entry #[1, 4, 14, 44, 133, 392, 1144, 3324, 9658, 28120, 82148, 240928, 709562, 2098504, 6231538, 18576584, 55581029, 166869688, 502596220, 1518296120, 4599380801, 13968965136, 42527890842, 129764896664, 396779596008, 1215599844476, 3731012367610, 11471168727376, 35325470549135, 108949625068292, 336498125412978, 1040694879564788, 3222668149552061, 9991466430282260, 31012496525100430, 96363489819194124, 299731879655717490, 933202774633945012, 2908180557772131908, 9070891731584995580, 28316799947431367446, 88468245740215116500, 276607704630068768258, 865486491542758515932, 2709954109417108058352, 8490954107936495587676, 26621469588162016817316, 83517465116656729475668, 262169250474647734352556, 823446522967569012257704]

def pow5 : ℕ → ℤ := entry #[1, 5, 20, 70, 230, 726, 2240, 6815, 20570, 61825, 185492, 556415, 1670415, 5021980, 15125675, 45649349, 138062860, 418458225, 1271013655, 3868548885, 11798173694, 36050807010, 110359909700, 338427721845, 1039540354145, 3198168064276, 9853961748465, 30404436551500, 93939481702805, 290612897440415, 900138449726827, 2791292393873095, 8665197309634285, 26928101764230850, 83765596404604945, 260818352609197403, 812838463984136360, 2535398779530073545, 7914939991912641145, 24728211008293585965, 77315547513278806996, 241911357546371588040, 757439582504599514475, 2373175378417878436310, 7440296672298685164795, 23340942402191335466208, 73266251776474950778865, 230110965560709856222695, 723118101907807320979160, 2273584201479154280547725]

def pow6 : ℕ → ℤ := entry #[1, 6, 27, 104, 369, 1242, 4043, 12870, 40365, 125352, 386763, 1188432, 3642849, 11151966, 34124040, 104427856, 319735668, 979719786, 3004877862, 9226051590, 28359516600, 87275230738, 268904144169, 829499462406, 2561766868647, 7920585431910, 24516369034659, 75966438763290, 235634493272937, 731630468608056, 2273865615639326, 7073629769950308, 22024655034121656, 68635740169756498, 214067921393306979, 668188666291491882, 2087274619550702565, 6524997483988061868, 20412172423149898275, 63899084561782427172, 200163789433055927886, 627409834166074128012, 1967804801665545742170, 6175441782214101805920, 19391002342989396602139, 60921420264704081779508, 191500118843483735980086, 602267555210913569064186, 1895063529047685060861593, 5965746687970214138793126]

def pow7 : ℕ → ℤ := entry #[1, 7, 35, 147, 560, 2002, 6860, 22821, 74347, 238609, 757589, 2386811, 7478233, 23338987, 72642327, 225689401, 700384510, 2172114833, 6734602749, 20880696438, 64754729480, 200889704131, 623522014206, 1936370507204, 6017165058814, 18710203275813, 58218159960338, 181274827275787, 564829991483606, 1761159712802210, 5495130492151930, 17157404905170530, 53606132310483487, 167594903559475609, 524305283009628911, 1641262399441724269, 5140853341499693475, 16111974007102817914, 50525607314259834862, 158531850174611766678, 497687506495941405273, 1563238793064529652099, 4912647247962892484665, 15446175787204621322584, 48588684814505223472875, 152915646151471609897190, 481465683177054052346149, 1516594943119827330808230, 4779243237550607999087691, 15067060637623087205846685]

def pow8 : ℕ → ℤ := entry #[1, 8, 44, 200, 814, 3080, 11084, 38480, 130125, 431520, 1410160, 4557384, 14605032, 46505616, 147364436, 465240864, 1464730538, 4601935064, 14436646760, 45240055048, 141663550588, 443391064792, 1387395930960, 4340801699616, 13581619512042, 42500020199240, 133019989804584, 416448626085544, 1304196801505250, 4085803962049592, 12804900728630752, 40146496835725600, 125920885714010293, 395121318439484104, 1240360735727896984, 3895393988679649888, 12238847959540474828, 38469325439130076928, 120968401009459628320, 380549002807898253320, 1197644862246510182649, 3770696469800923895704, 11876490972173875677968, 37421792745308370839552, 117958059514112207316946, 371957962651208013968592, 1173329231733038940798456, 3702561403269271617877768, 11687928814675851740258904, 36908154941144039125404632]

def pow9 : ℕ → ℤ := entry #[1, 9, 54, 264, 1143, 4563, 17208, 62253, 218322, 747763, 2514852, 8338680, 27343239, 88877925, 286895979, 921011220, 2943793206, 9376534134, 29783929166, 94400965170, 298694430333, 943836679428, 2979322890831, 9397158464295, 29622462964281, 93338914231071, 294021843313851, 926018006088337, 2916226908361026, 9183690042189345, 28922331706872813, 91094243368218885, 286950849436653498, 904059842630819625, 2848861520780065506, 8979231180076708869, 28307916012801499101, 89265427275182538357, 281559204196720243821, 888322245446177463678, 2803419699848918562996, 8849609832230990079426, 27943419924073335077712, 88258166897691965796252, 278836871478224005846026, 881181003494287632615564, 2785473602570822286590712, 8807468194401742460111238, 27856089449774584615479855, 88126188331606935629920065]

def pow10 : ℕ → ℤ := entry #[1, 10, 65, 340, 1560, 6552, 25840, 97270, 353430, 1249510, 4323610, 14707930, 49355340, 163811930, 538879895, 1759923132, 5713832700, 18461142550, 59410625435, 190568770110, 609639785600, 1945969442360, 6200274531915, 19726031166590, 62681614711625, 198980478911106, 631150099376490, 2000670054025630, 6338648193761935, 20074500697540570, 63556608411943003, 201177347445996310, 636691469509312250, 2014815376266405690, 6375564393598841475, 20174224137450505406, 63838815506797324825, 202020392037053810320, 639350013249427619095, 2023597893734838873100, 6405593700318938902000, 20279186041727159696910, 64210032969064078691970, 203339095748839816505100, 644032982157840174239610, 2040175342626922027194294, 6464000914475736264074015, 20483856494089272700596990, 64923195340062745517367135, 205810237659044183680268040]

def b : ℕ → ℤ := entry #[1, 1, 1, 1, 2, 4, 10, 25, 66, 178, 490, 1370, 3881, 11113, 32115, 93542, 274332, 809377, 2400641, 7154066, 21409915, 64317898, 193886665, 586311736, 1778101466, 5406660260, 16479943037, 50344990445, 154120149335, 472717222756, 1452529814867, 4470733286364, 13782117172530, 42549485082664, 131545321942331, 407215344172411, 1262142432133504, 3916504617351456, 12166561714896147, 37834766135325787, 117772838996181606, 366951595617929010, 1144358655822610041, 3571797910851778558, 11157472205352895964, 34880523551544558713, 109124812733413332117, 341643699924497760794, 1070334803972255927955, 3355443668950155586368]

def g : ℕ → ℤ := entry #[0, 1, 3, 7, 19, 51, 147, 428, 1275, 3841, 11683, 35784, 110227, 341069, 1059306, 3300372, 10310155, 32282610, 101284941, 318338389, 1002107319, 3158987132, 9970763102, 31506732690, 99661538475, 315545414851, 999935581401, 3171231785140, 10064755332798, 31964959984167, 101582709457432, 323013941939484, 1027688855005803, 3271339585224663, 10418359767316380, 33194811619037763, 105809999200471777, 337410311339116560, 1076354900516099319, 3434861902490879777, 10965073760958583135, 35015052963949947906, 111848972744535183360, 357385336715762564998, 1142254749127160876358, 3651784484650198736346, 11677718977792558951494, 37352248440091047615486, 119502441527817430670491, 382414054105185604354476]

def h : ℕ → ℤ := entry #[0, 1, 1, 1, 5, 11, 37, 106, 325, 991, 3041, 9384, 29069, 90351, 281646, 880166, 2756597, 8650026, 27189523, 85594583, 269826145, 851642380, 2691016802, 8511742642, 26947965301, 85389794411, 270787980451, 859350709126, 2729016457522, 8671933854695, 27572830932632, 87717386278282, 279198985800853, 889103076748107, 2832618119175048, 9028387289162161, 28787776705314647, 91827397195708558, 293017665423752961, 935329373603908323, 2986599989267461505, 9539471005943110826, 30478936259261891172, 97408663965880047558, 311395287567271700138, 995721604148840511746, 3184713646047007066270, 10188373213845731988810, 32601457822890418818725, 104342899069449111319102]

def p : ℕ → ℕ → ℤ
  | 0 => pow0
  | 1 => pow1
  | 2 => pow2
  | 3 => pow3
  | 4 => pow4
  | 5 => pow5
  | 6 => pow6
  | 7 => pow7
  | 8 => pow8
  | 9 => pow9
  | 10 => pow10
  | _ => fun _ => 0

abbrev a := pow1

def conv (x y : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), x i * y (n-i)

def tri (k : ℕ) := k*(k-1)/2

end FiniteEulerData


namespace FiniteRoot

open PowerSeries

def tri (n : ℕ) : ℕ := n * (n - 1) / 2

def conv (f g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), f j * g (n - j)

def thetaRow (p : ℕ → ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 2),
    if tri k ≤ m then (-1 : ℚ)^k * p k (m - tri k) else 0

def RootThrough (N : ℕ) (A : PowerSeries ℚ) : Prop :=
  ∀ m, m ≤ N → thetaRow (fun k i ↦ coeff i (A^k)) m = 0

theorem coeff_mul_conv (F G : PowerSeries ℚ) (n : ℕ) :
    coeff n (F * G) = conv (fun i ↦ coeff i F) (fun i ↦ coeff i G) n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem tri_mono_step (k : ℕ) : tri k ≤ tri (k+1) := by
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem FiniteCertificate_tri_pos {k : ℕ} (hk : 2 ≤ k) : 0 < tri k := by
  have h := Nat.mul_le_mul hk (show 1 ≤ k-1 by omega)
  dsimp [tri]
  omega

theorem coeff_pow_congr_below (A B : PowerSeries ℚ) {m : ℕ}
    (h : ∀ i < m, coeff i A = coeff i B) (k : ℕ) :
    ∀ i < m, coeff i (A^k) = coeff i (B^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i hi
    simp only [pow_succ, coeff_mul_conv, conv]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [ih j (by omega), h (i-j) (by omega)]

/-- The two defining equations at a fixed degree agree away from their linear terms. -/
theorem root_unique_through (N : ℕ) (A B : PowerSeries ℚ)
    (ha : RootThrough N A) (hb : RootThrough N B) :
    ∀ i ≤ N, coeff i A = coeff i B := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let term (F : PowerSeries ℚ) (k : ℕ) : ℚ :=
      if tri k ≤ m then (-1 : ℚ)^k * coeff (m - tri k) (F^k) else 0
    let s := Finset.range (m + 2)
    have mem : 1 ∈ s := Finset.mem_range.mpr (by omega)
    have tails : ∑ k ∈ s.erase 1, term A k = ∑ k ∈ s.erase 1, term B k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 := Finset.ne_of_mem_erase hk
      by_cases hk0 : k = 0
      · simp [term,hk0]
      · by_cases hkm : tri k ≤ m
        · have hpos := FiniteCertificate_tri_pos (k:=k) (by omega)
          have eq := coeff_pow_congr_below A B (m:=m) (fun j hj ↦ ih j hj (by omega)) k
            (m-tri k) (by omega)
          simp only [term, if_pos hkm, eq]
        · simp [term,hkm]
    have linear (F : PowerSeries ℚ) : term F 1 = - coeff m F := by simp [term,tri]
    have za : ∑ k ∈ s, term A k = 0 := ha m hm
    have zb : ∑ k ∈ s, term B k = 0 := hb m hm
    have sa := Finset.sum_erase_add (s:=s) (term A) mem
    have sb := Finset.sum_erase_add (s:=s) (term B) mem
    rw [za, linear] at sa
    rw [zb, linear] at sb
    linarith only [sa,sb,tails]

theorem coeff_pow_of_table (N : ℕ) (f : ℕ → ℚ) (p : ℕ → ℕ → ℚ)
    (h0 : ∀ i ≤ N, p 0 i = if i=0 then 1 else 0)
    (hs : ∀ k i, i + tri (k+1) ≤ N → p (k+1) i = conv (p k) f i) (k : ℕ) :
    ∀ i, i + tri k ≤ N → coeff i ((mk f)^k) = p k i := by
  induction k with
  | zero =>
    intro i hi
    have hi' : i ≤ N := by simpa [tri] using hi
    rw [h0 i hi', pow_zero, coeff_one]
  | succ k ih =>
    intro i hi
    rw [pow_succ, coeff_mul_conv, hs k i hi]
    unfold conv
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have monotone := tri_mono_step k
    simp only [coeff_mk, ih j (by omega)]

/-- Finite rational arithmetic certifies a prefix of *every* leading root. -/
theorem root_coeff_of_table (N : ℕ) (A : PowerSeries ℚ) (f : ℕ → ℚ) (p : ℕ → ℕ → ℚ)
    (ha : RootThrough N A)
    (h0 : ∀ i ≤ N, p 0 i = if i=0 then 1 else 0)
    (hs : ∀ k i, i + tri (k+1) ≤ N → p (k+1) i = conv (p k) f i)
    (hr : ∀ m ≤ N, thetaRow p m = 0) :
    ∀ i ≤ N, coeff i A = f i := by
  have hf : RootThrough N (mk f) := by
    intro m hm
    rw [← hr m hm]
    unfold thetaRow
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkm : tri k ≤ m
    · simp only [if_pos hkm]
      rw [coeff_pow_of_table N f p h0 hs k (m-tri k) (by omega)]
    · simp [hkm]
  intro i hi
  simpa only [coeff_mk] using root_unique_through N A (mk f) ha hf i hi


theorem root_coeff_of_int_table (N : ℕ) (A : PowerSeries ℚ) (f : ℕ → ℤ) (p : ℕ → ℕ → ℤ)
    (ha : RootThrough N A)
    (h0 : ∀ i ≤ N, p 0 i = if i=0 then 1 else 0)
    (hs : ∀ k i, i + tri (k+1) ≤ N →
      p (k+1) i = ∑ j ∈ Finset.range (i+1), p k j * f (i-j))
    (hr : ∀ m ≤ N, (∑ k ∈ Finset.range (m+2),
      if tri k ≤ m then (-1 : ℤ)^k * p k (m-tri k) else 0) = 0) :
    ∀ i ≤ N, coeff i A = (f i : ℚ) := by
  apply root_coeff_of_table N A (fun i ↦ (f i : ℚ)) (fun k i ↦ (p k i : ℚ)) ha
  · intro i hi
    have h := congrArg (fun z : ℤ ↦ (z : ℚ)) (h0 i hi)
    simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using h
  · intro k i hi
    have h := congrArg (fun z : ℤ ↦ (z : ℚ)) (hs k i hi)
    simpa only [Int.cast_sum, Int.cast_mul, conv] using h
  · intro m hm
    have h := congrArg (fun z : ℤ ↦ (z : ℚ)) (hr m hm)
    simpa only [Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_zero, thetaRow] using h


end FiniteRoot


namespace FiniteEulerData


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem FiniteCertificate_zero_cases : ∀ i : Fin 50,
    p 0 i.val = (if i.val = 0 then 1 else 0) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem root_zero (i : ℕ) (hi : i ≤ 49) :
    p 0 i = (if i = 0 then 1 else 0) :=
  FiniteCertificate_zero_cases ⟨i, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem FiniteCertificate_convolution_cases : ∀ k : Fin 10, ∀ i : Fin 50,
    i.val + tri (k.val+1) ≤ 49 →
      p (k.val+1) i.val = conv (p k.val) a i.val := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem root_step (k i : ℕ) (hi : i + tri (k+1) ≤ 49) :
    p (k+1) i = conv (p k) a i := by
  have hk : k < 10 := by
    by_contra! h
    have hmul := Nat.mul_le_mul (show 11 ≤ k+1 by omega) (show 10 ≤ k+1-1 by omega)
    unfold tri at hi
    omega
  exact FiniteCertificate_convolution_cases ⟨k, hk⟩ ⟨i, by omega⟩ hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem FiniteCertificate_root_cases : ∀ m : Fin 50,
    (∑ n ∈ Finset.range (m.val+2),
      if tri n ≤ m.val then (-1:ℤ)^n * p n (m.val-tri n) else 0) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem root_equation (m : ℕ) (hm : m ≤ 49) :
    (∑ n ∈ Finset.range (m+2),
      if tri n ≤ m then (-1:ℤ)^n * p n (m-tri n) else 0) = 0 :=
  FiniteCertificate_root_cases ⟨m, by omega⟩


end FiniteEulerData


namespace EulerFiniteGhost

open Finset PowerSeries

def conv (f b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range (n + 1), f i * b (n - i)

private theorem FiniteCertificate_coeff_product (A B : PowerSeries ℚ) (n : ℕ) :
    coeff n (A * B) = conv (fun i ↦ coeff i A) (fun i ↦ coeff i B) n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

private theorem FiniteCertificate_conv_cancel {N : ℕ} {a b c : ℕ → ℚ} (ha : a 0 = 1)
    (eqs : ∀ n ≤ N, conv a b n = conv a c n) : ∀ n ≤ N, b n = c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h := eqs n hn
    simp only [conv, Finset.sum_range_succ', Nat.sub_zero, ha, one_mul] at h
    have tail : ∑ i ∈ range n, a (i+1) * b (n-(i+1)) =
        ∑ i ∈ range n, a (i+1) * c (n-(i+1)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [ih _ (by omega : n-(i+1)<n) (by omega)]
    linarith only [h,tail]

private theorem FiniteCertificate_replace_left {N : ℕ} {A B : PowerSeries ℚ} {a : ℕ → ℚ}
    (agree : ∀ i ≤ N, coeff i A = a i) (n : ℕ) (hn : n ≤ N) :
    coeff n (A * B) = conv a (fun i ↦ coeff i B) n := by
  rw [FiniteCertificate_coeff_product]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  exact congrArg (fun z ↦ z * coeff (n-i) B) (agree i (by omega))

private theorem FiniteCertificate_coeff_x_derivative (A : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ A) = (n:ℚ) * coeff n A := by
  cases n with
  | zero => simp
  | succ j =>
    have s := coeff_X_pow_mul (derivative ℚ A) 1 j
    simp only [pow_one] at s
    rw [s, coeff_derivative]
    push_cast
    ring

private theorem FiniteCertificate_ghost_from_table {N : ℕ} {A : PowerSeries ℚ} {a g : ℕ → ℚ}
    (ha0 : a 0 = 1) (agree : ∀ n ≤ N, coeff n A = a n)
    (tables : ∀ n ≤ N, conv a g n = (n:ℚ)*a n) :
    ∀ n ≤ N, coeff n (invOfUnit A 1 * (X * derivative ℚ A)) = g n := by
  have hc : constantCoeff A = (1:ℚˣ) := by
    simpa [coeff_zero_eq_constantCoeff] using (agree 0 (Nat.zero_le _)).trans ha0
  apply FiniteCertificate_conv_cancel ha0
  intro n hn
  rw [← FiniteCertificate_replace_left agree n hn, ← mul_assoc, mul_invOfUnit A 1 hc, one_mul,
    FiniteCertificate_coeff_x_derivative, agree n hn, tables n hn]

theorem ghosts_of_tables (A : PowerSeries ℚ) (N : ℕ) (a b g h : ℕ → ℚ)
    (ha0 : a 0 = 1) (agree : ∀ n ≤ N, coeff n A = a n)
    (tb : ∀ n ≤ N, conv a b n = 2 * a n - (if n = 0 then 1 else 0))
    (tg : ∀ n ≤ N, conv a g n = (n:ℚ)*a n)
    (th : ∀ n ≤ N, conv b h n = (n:ℚ)*b n) :
    (∀ n ≤ N, coeff n (invOfUnit A 1 * (X * derivative ℚ A)) = g n) ∧
    (let B := 2 - invOfUnit A 1
     ∀ n ≤ N, coeff n (invOfUnit B 1 * (X * derivative ℚ B)) = h n) := by
  refine ⟨FiniteCertificate_ghost_from_table ha0 agree tg, ?_⟩
  let B : PowerSeries ℚ := 2 - invOfUnit A 1
  have hc : constantCoeff A = (1:ℚˣ) := by
    simpa [coeff_zero_eq_constantCoeff] using (agree 0 (Nat.zero_le _)).trans ha0
  have hab : A * B = A + A - 1 := by
    simp [B, mul_sub, mul_two, mul_invOfUnit A 1 hc]
  have agreeB : ∀ n ≤ N, coeff n B = b n := by
    apply FiniteCertificate_conv_cancel ha0
    intro n hn
    rw [← FiniteCertificate_replace_left agree n hn, hab, tb n hn, map_sub, map_add, coeff_one, agree n hn]
    ring
  have hb0 : b 0 = 1 := by
    have base := tb 0 (Nat.zero_le _)
    norm_num [conv, ha0] at base
    exact base
  exact FiniteCertificate_ghost_from_table hb0 agreeB th


end EulerFiniteGhost


namespace EulerFiniteGhost

open PowerSeries

theorem cast_conv (x y : ℕ → ℤ) (n : ℕ) :
    conv (fun i ↦ (x i : ℚ)) (fun i ↦ (y i : ℚ)) n = (FiniteEulerData.conv x y n : ℚ) := by
  simp [conv, FiniteEulerData.conv]

theorem ghosts_of_integer_tables (A : PowerSeries ℚ) (N : ℕ) (a b g h : ℕ → ℤ)
    (ha0 : a 0 = 1) (agree : ∀ n ≤ N, coeff n A = (a n : ℚ))
    (tb : ∀ n ≤ N, FiniteEulerData.conv a b n = 2 * a n - (if n = 0 then 1 else 0))
    (tg : ∀ n ≤ N, FiniteEulerData.conv a g n = (n:ℤ)*a n)
    (th : ∀ n ≤ N, FiniteEulerData.conv b h n = (n:ℤ)*b n) :
    (∀ n ≤ N, coeff n (invOfUnit A 1 * (X * derivative ℚ A)) = (g n : ℚ)) ∧
    (let B := 2 - invOfUnit A 1
     ∀ n ≤ N, coeff n (invOfUnit B 1 * (X * derivative ℚ B)) = (h n : ℚ)) := by
  apply ghosts_of_tables A N (fun i ↦ (a i : ℚ)) (fun i ↦ (b i : ℚ))
      (fun i ↦ (g i : ℚ)) (fun i ↦ (h i : ℚ)) (by exact_mod_cast ha0) agree
  · intro n hn
    rw [cast_conv]
    have e := tb n hn
    split_ifs at e ⊢ <;> exact_mod_cast e
  · intro n hn
    rw [cast_conv]
    exact_mod_cast tg n hn
  · intro n hn
    rw [cast_conv]
    exact_mod_cast th n hn


end EulerFiniteGhost


namespace FiniteEulerData


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem FiniteCertificate_product_check : ∀ n : Fin 50,
    conv a b n = 2 * a n - (if n.val = 0 then 1 else 0) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem FiniteCertificate_ghost_a_check : ∀ n : Fin 50,
    conv a g n = n.val * a n := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem FiniteCertificate_ghost_b_check : ∀ n : Fin 50,
    conv b h n = n.val * b n := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem series_products (n : ℕ) (hn : n ≤ 49) :
    conv a b n = 2 * a n - (if n = 0 then 1 else 0) ∧
    conv a g n = n * a n ∧ conv b h n = n * b n :=
  ⟨FiniteCertificate_product_check ⟨n, by omega⟩, FiniteCertificate_ghost_a_check ⟨n, by omega⟩, FiniteCertificate_ghost_b_check ⟨n, by omega⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def hasMargin (f : ℕ → ℤ) (m : ℕ) :=
  3 * (m:ℤ) * 2^(m+1) ≤ (m:ℤ) * f (m+1) - 2 * ((m:ℤ)+1) * f m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem FiniteCertificate_margin_b_check : ∀ m : Fin 31, 12 ≤ m.val → hasMargin h m := by
  unfold hasMargin
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem margin_b (m : ℕ) (lo : 12 ≤ m) (hi : m ≤ 30) : hasMargin h m :=
  FiniteCertificate_margin_b_check ⟨m, by omega⟩ lo


end FiniteEulerData


open PowerSeries

namespace PartialThetaPrincipal

private noncomputable abbrev FiniteCertificate_ghost (F : PowerSeries ℚ) (n : ℕ) : ℚ :=
  coeff n (invOfUnit F 1 * (X * derivative ℚ F))

open FiniteEulerData in
theorem ghost_prefix (A : PowerSeries ℚ) (ha : FiniteRoot.RootThrough 49 A) :
    (∀ n ≤ 49, FiniteCertificate_ghost A n = (g n : ℚ)) ∧
    (∀ n ≤ 49, FiniteCertificate_ghost (2-invOfUnit A 1) n = (h n : ℚ)) := by
  have agree : ∀ n ≤ 49, coeff n A = (a n : ℚ) :=
    FiniteRoot.root_coeff_of_int_table 49 A a p ha root_zero root_step root_equation
  exact EulerFiniteGhost.ghosts_of_integer_tables A 49 a b g h (by decide) agree
    (fun n hn ↦ (series_products n hn).1)
    (fun n hn ↦ (series_products n hn).2.1)
    (fun n hn ↦ (series_products n hn).2.2)

theorem finite_a206000 (A : PowerSeries ℚ) (ha : OMA.S_oeis_a206000.IsLeadingRoot A)
    (m : ℕ) (lo : 12 ≤ m) (hi : m ≤ 30) :
    let B := 2-invOfUnit A 1
    let g := fun n : ℕ ↦ coeff n (invOfUnit B 1 * (X * derivative ℚ B))
    3*(m:ℚ)*(2:ℚ)^(m+1) ≤ (m:ℚ)*g (m+1) - 2*((m:ℚ)+1)*g m := by
  change _ ≤ (m:ℚ)*FiniteCertificate_ghost (2-invOfUnit A 1) (m+1) - 2*((m:ℚ)+1)*FiniteCertificate_ghost (2-invOfUnit A 1) m
  have vals := (ghost_prefix A (fun n _ ↦ ha n)).2
  rw [vals _ (by omega), vals _ (by omega)]
  have hm := FiniteEulerData.margin_b m lo hi
  unfold FiniteEulerData.hasMargin at hm
  exact_mod_cast hm


end PartialThetaPrincipal

end

section

/-! The logarithmic growth hypothesis for the registered A206000 statement. -/
noncomputable section
namespace PartialThetaNecklace
open PowerSeries

private theorem CompanionGrowth_log_recip_c (n : ℕ) (hn : 0<n) : coeff n (logOf (recip c))=1/(n:ℚ) := by
  have hc : c*recip c=1 := mul_recip (by simp [c])
  have hb : constantCoeff (recip c)=1 := by simp [recip]
  have eq := PartialThetaMercator.log_split (recip c) 1 (X:Series) hb (by simp) (by simp)
    (by simpa [c,mul_comm] using hc)
  have hone : logOf (1:Series)=0 := by
    rw [logOf_eq,sub_self,subst_zero_of_constantCoeff_zero (by simp)]
  have hl := PartialThetaLogAlgebra.log_linear 1 n hn
  rw [eq,hone,zero_sub,map_neg]
  have hl' : coeff n (logOf (1-X:Series))=-(1:ℚ)/(n:ℚ) := by simpa using hl
  rw [hl']
  ring

theorem log_companion_driver (T D : Series) (hT : constantCoeff T=1)
    (hTpos : Nonneg (T-1)) (hD0 : constantCoeff D=0)
    (hpre : a*T=1+T^2*D) (hJ : Nonneg (J D-X^4)) (m : ℕ) (hm : 7 ≤ m) :
    1/((m:ℚ)+1) - 2/(m:ℚ) + (2:ℚ)^(m+1)*(2*((m:ℚ)+1)-15)/512 ≤
      coeff (m+1) (t*logOf (2-recip T)) := by
  obtain ⟨eq,h0,hM,htM,hlin,hsq⟩ := companion_lower T D hT hTpos hD0 hpre hJ
  let B := 2-recip T
  have b0 : constantCoeff B=1 := by
    rw [show B=1+1-recip T by dsimp [B]; ring]
    simp [recip,constantCoeff_invOfUnit]
  have hc : constantCoeff (recip c)=1 := by simp [recip]
  have splitlog := PartialThetaMercator.log_split B (recip c) (M T D) b0 hc h0 eq
  have hr := PartialThetaMercator.second_remainder t (M T D) h0 hM htM (m+1)
  have hl := hlin (m+1)
  have hs := hsq (m+1)
  let driver : Series := 2*X^9*(recip t)^2 + C (1/2:ℚ)*X^8*recip t
  have lower : coeff (m+1) driver ≤ coeff (m+1) (t*(-logOf (1-M T D))) := by
    dsimp only [driver]
    rw [map_add,mul_assoc (C _),coeff_C_mul]
    rw [map_sub,map_sub,mul_assoc (C _),coeff_C_mul] at hr
    rw [map_sub] at hl hs
    linarith
  have dr : coeff (m+1) driver = (2:ℚ)^(m+1)*(2*((m:ℚ)+1)-15)/512 := by
    have d := PartialThetaWeight.direct_driver (m+1) (by omega)
    rw [PartialThetaWeight.geom2_eq_invOfUnit] at d
    simpa [driver,recip,t,PartialThetaWeight.t] using d
  have base : coeff (m+1) (t*logOf (recip c))=1/((m:ℚ)+1)-2/(m:ℚ) := by
    rw [t,PartialThetaLogAlgebra.scaled_succ,CompanionGrowth_log_recip_c _ (by omega),CompanionGrowth_log_recip_c _ (by omega)]
    push_cast
    ring
  change _ ≤ coeff (m+1) (t*logOf B)
  rw [splitlog,show t*(logOf (recip c)-logOf (1-M T D))=
    t*logOf (recip c)+t*(-logOf (1-M T D)) by ring,map_add,base,←dr]
  linarith

theorem registered_companion_growth (T : Series) (hT : OMA.S_oeis_a206000.IsLeadingRoot T)
    (m : ℕ) (hm : 12 ≤ m) :
    let B := 2-invOfUnit T 1
    let g := fun n : ℕ ↦ coeff n (invOfUnit B 1 * (X*derivative ℚ B))
    3*(m:ℚ)*(2:ℚ)^(m+1) ≤ (m:ℚ)*g (m+1)-2*((m:ℚ)+1)*g m := by
  by_cases small : m ≤ 30
  · exact PartialThetaPrincipal.finite_a206000 T hT m hm small
  obtain ⟨hc,hp,D,hd0,he,hlo⟩ := RegisteredPartialTheta.registered_structure hT
  have ta : a=1-X*PartialThetaFerrers.geom X := by
    have hi : c*recip c=1 := mul_recip (by simp [c])
    change (1-2*X)*recip c=1-X*recip c
    change (1-X)*recip c=1 at hi
    linear_combination hi
  have dj : Nonneg (J D-X^4) := by intro n; rw [map_sub]; exact sub_nonneg.mpr (hlo n)
  have hh := log_companion_driver T D hc (PartialThetaFerrers.nonneg_sub_one hc hp) hd0
    (ta ▸ he) dj m (by omega)
  have threshold := PartialThetaSignedGrowth.signed_growth_threshold (n:=m+1) (by omega)
  push_cast at threshold
  rw [show (m:ℚ)+1-1=m by ring] at threshold
  have final := threshold.trans hh
  rw [t,PartialThetaLogAlgebra.scaled_succ] at final
  have fm := (div_le_iff₀ (by positivity : 0<(m:ℚ)+1)).mp final
  have weighted := mul_le_mul_of_nonneg_left fm (by positivity : 0≤(m:ℚ))
  let B := 2-invOfUnit T 1
  have b0 : constantCoeff B=1 := by
    rw [show B=1+1-invOfUnit T 1 by dsimp [B]; ring]
    simp [constantCoeff_invOfUnit]
  change _ ≤ (m:ℚ)*coeff (m+1) (invOfUnit B 1*(X*derivative ℚ B)) -
    2*((m:ℚ)+1)*coeff m (invOfUnit B 1*(X*derivative ℚ B))
  rw [PartialThetaLogAlgebra.ghost_log_coeff B b0 _ (by omega),
    PartialThetaLogAlgebra.ghost_log_coeff B b0 _ (by omega)]
  change _ ≤ (m:ℚ)*(↑(m+1)*coeff (m+1) (logOf (2-recip T)))-
    2*((m:ℚ)+1)*((m:ℚ)*coeff m (logOf (2-recip T)))
  push_cast
  nlinarith only [weighted]


end PartialThetaNecklace

end

end

section

open Finset PowerSeries PartialThetaFerrers

namespace PartialThetaTruncatedMass

noncomputable def mass (n : ℕ) (T : Series) : ℚ :=
  ∑ j ∈ range n, coeff j T * (3/10 : ℚ)^j

theorem mass_nonneg (n : ℕ) {T : Series} (h : Nonneg T) : 0 ≤ mass n T :=
  sum_nonneg fun j _ ↦ mul_nonneg (h j) (by positivity)

theorem mass_add (n : ℕ) (f g : Series) : mass n (f+g) = mass n f+mass n g := by
  simp [mass,add_mul,sum_add_distrib]

theorem mass_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Series) :
    mass n (∑ i ∈ s, f i) = ∑ i ∈ s, mass n (f i) := by
  classical
  simp only [mass,map_sum,sum_mul]
  exact sum_comm

theorem mass_X_pow (n k : ℕ) : mass n ((X : Series)^k) ≤ (3/10 : ℚ)^k := by
  simp only [mass,coeff_X_pow,ite_mul,one_mul,zero_mul]
  by_cases h : k<n
  · simp [h]
  · simp [h]
    positivity

theorem mass_one (n : ℕ) : mass n 1 ≤ 1 := by simpa using mass_X_pow n 0

theorem mass_mul_le (n : ℕ) {f g : Series} (hf : Nonneg f) (hg : Nonneg g) :
    mass n (f*g) ≤ mass n f * mass n g := by
  classical
  let ad : ℕ → Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal
  let w (p : ℕ × ℕ) := (coeff p.1 f*(3/10:ℚ)^p.1)*(coeff p.2 g*(3/10:ℚ)^p.2)
  have hs : ∀ (i j : ℕ) (p : ℕ × ℕ), p ∈ ad i → p ∈ ad j → i=j := by
    intro i j p hpi hpj
    have ha : p.1+p.2=i := by simpa [ad] using hpi
    have hb : p.1+p.2=j := by simpa [ad] using hpj
    omega
  have sub : (range n).biUnion ad ⊆ range n ×ˢ range n := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    have hp' : p.1+p.2=i := by simpa [ad] using hp
    have hi' := mem_range.mp hi
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  calc
    mass n (f*g) = ∑ i ∈ range n, ∑ p ∈ ad i, w p := by
      unfold mass
      apply sum_congr rfl
      intro i _
      rw [coeff_mul,sum_mul]
      apply sum_congr rfl
      intro p hp
      have e : p.1+p.2=i := by simpa using hp
      rw [← e,pow_add]
      dsimp [w]
      ring
    _ = ∑ p ∈ (range n).biUnion ad, w p := by
      apply Eq.symm
      apply sum_biUnion
      intro i _ j _ hij
      exact disjoint_left.mpr (fun p hi hj ↦ hij (hs i j p hi hj))
    _ ≤ ∑ p ∈ range n ×ˢ range n, w p := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p _ _
      exact mul_nonneg (mul_nonneg (hf _) (by positivity)) (mul_nonneg (hg _) (by positivity))
    _ = mass n f*mass n g := by
      simp [w,mass,sum_product,sum_mul,mul_sum]
      exact sum_comm

theorem mass_pow_le (n : ℕ) {f : Series} (hf : Nonneg f) (k : ℕ) :
    mass n (f^k) ≤ (mass n f)^k := by
  induction k with
  | zero => simpa using mass_one n
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul_le n (nonneg_pow hf _) hf).trans
      (mul_le_mul_of_nonneg_right ih (mass_nonneg n hf))

theorem mass_geom_le (n : ℕ) {f : Series} {a : ℚ} (hf : Nonneg f)
    (h0 : constantCoeff f=0) (ha : mass n f ≤ a) (hlt : a<1) :
    mass n (geom f) ≤ (1-a)⁻¹ := by
  have he : geom f=1+f*geom f := by linear_combination geom_eq f h0
  have hg := nonneg_geom h0 hf
  have hb := (mass_mul_le n hf hg).trans (mul_le_mul_of_nonneg_right ha (mass_nonneg n hg))
  have h := congrArg (mass n) he
  rw [mass_add] at h
  rw [←one_div,le_div_iff₀ (by linarith)]
  linarith [mass_one n]

theorem mass_prod_le {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → Series)
    (a : ℚ) (hf : ∀ i ∈ s, Nonneg (f i)) (ha : ∀ i ∈ s, mass n (f i) ≤ a)
    (hpos : 0 ≤ a) : mass n (∏ i ∈ s, f i) ≤ a^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mass_one n
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    have hf' : ∀ j∈s, Nonneg (f j) := fun j hj ↦ hf j (mem_insert_of_mem hj)
    have hi' : Nonneg (f i) := hf i (mem_insert_self ..)
    have hfn : Nonneg (∏ j ∈ s, f j) := PartialThetaFerrers.nonneg_prod s f hf'
    have hright : mass n (∏ j ∈ s, f j) ≤ a^s.card :=
      ih hf' (fun j hj ↦ ha j (mem_insert_of_mem hj))
    have hleft : mass n (f i) ≤ a := ha i (mem_insert_self ..)
    exact (mass_mul_le n hi' hfn).trans (mul_le_mul hleft hright (mass_nonneg n hfn) hpos)


end PartialThetaTruncatedMass

end

section

namespace PartialThetaWeights

def r : ℚ := 3/10

def p2 : ℚ := 4*r^4*(1-r)⁻¹*(1-2*r)⁻¹*(1-r^2)⁻¹

theorem p2_eq : p2 = 81/637 := by norm_num [r,p2]

theorem mass_barrier : 1+6/7+p2*128/127 < 2 := by norm_num [r,p2]

/-- Bound the whole tail by retaining the m=2 factors and a uniform geometric ratio. -/
theorem coarse_weight_bound (k : ℕ) :
    r^((k+2)^2) * 2^(k+2) * (1-r)⁻¹ * (1-2*r)⁻¹ *
      ((1-r^2)⁻¹)^(k+1) * ((1-2*r^2)⁻¹)^k ≤ p2*((1:ℚ)/128)^k := by
  have hexp : 4+5*k ≤ (k+2)^2 := by
    cases k with
    | zero => decide
    | succ k => nlinarith [Nat.zero_le (k*k)]
  have hp : r^((k+2)^2) ≤ r^(4+5*k) :=
    pow_le_pow_of_le_one (by norm_num [r]) (by norm_num [r]) hexp
  have h1 : 0 ≤ (1-r)⁻¹ := by norm_num [r]
  have h2 : 0 ≤ (1-2*r)⁻¹ := by norm_num [r]
  have h3 : 0 ≤ (1-r^2)⁻¹ := by norm_num [r]
  have h4 : 0 ≤ (1-2*r^2)⁻¹ := by norm_num [r]
  have ratio : 0 ≤ r^5*2*(1-r^2)⁻¹*(1-2*r^2)⁻¹ := by norm_num [r]
  have hratio : r^5*2*(1-r^2)⁻¹*(1-2*r^2)⁻¹ ≤ 1/128 := by norm_num [r]
  calc
    _ ≤ r^(4+5*k) * 2^(k+2) * (1-r)⁻¹ * (1-2*r)⁻¹ *
          ((1-r^2)⁻¹)^(k+1) * ((1-2*r^2)⁻¹)^k := by gcongr
    _ = p2 * (r^5*2*(1-r^2)⁻¹*(1-2*r^2)⁻¹)^k := by
      rw [pow_add r, pow_mul r, pow_add 2 k 2, pow_succ ((1-r^2)⁻¹)]
      simp only [p2,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ratio hratio k) (by norm_num [r,p2])


end PartialThetaWeights

end

section

namespace PartialThetaTruncatedMass

open PowerSeries Finset PartialThetaFerrers

noncomputable def cut (n : ℕ) (T : Series) : Series :=
  mk fun k ↦ if k < n then coeff k T else 0

theorem cut_nonnegative {T : Series} (hT : Nonneg T) (n : ℕ) : Nonneg (cut n T) := by
  intro k
  simp only [cut,coeff_mk]
  split_ifs <;> first | exact hT k | exact le_rfl

theorem cut_agree {T : Series} {j n : ℕ} (hjn : j ≤ n) : Agree j T (cut n T) :=
  agree_iff.mpr (by intro k hk; simp [cut,show k<n by omega])

/-- The first `n+1` coefficients of a fixed point are obtained by one Ferrers
step applied to its first `n` coefficients, with at most `n+1` summands. -/
theorem fixed_cut_coeff {T : Series} (hF : IsFerrersFixedPoint T) {j n : ℕ} (hjn : j ≤ n) :
    coeff j T = coeff j (1+cut n T*X*geom X+
      ∑ k ∈ range (n+1), cut n T^2*term (cut n T) k) := by
  let U := cut n T
  have h : Agree j T U := cut_agree hjn
  have hx : coeff j (T*X*geom X) = coeff j (U*X*geom X) := by
    have e := shifted_coeff (d:=1) (by decide) (agree_mul h (agree_refl j (geom X)))
    simpa only [pow_one,mul_comm,mul_assoc,mul_left_comm] using e
  have hsub : range (j+1) ⊆ range (n+1) := by intro k hk; simp at hk ⊢; omega
  have htail : ∀ k ∈ range (n+1), k ∉ range (j+1) → coeff j (U^2*term U k) = 0 := by
    intro k _ hk
    have hkj : j < k := by simpa using hk
    rw [body_eq, coeff_X_pow_mul', if_neg (by nlinarith : ¬ (k+2)^2 ≤ j)]
  change coeff j T = coeff j (1+U*X*geom X + ∑ k ∈ range (n+1), U^2*term U k)
  rw [hF j]
  simp only [map_add,map_sum]
  rw [← sum_subset hsub htail,hx]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [body_eq,body_eq]
  exact shifted_coeff (by positivity) (agree_body h k)

theorem fixed_bounded_prefix {T : Series} (hF : IsFerrersFixedPoint T) (r M : ℚ) (hM : 0 ≤ M)
    (step : ∀ n U, Nonneg U → (∑ j ∈ range n, coeff j U * r^j) ≤ M →
      (∑ j ∈ range n, coeff j (1+U*X*geom X+∑ k ∈ range n, U^2*term U k)*r^j) ≤ M) :
    ∀ n, (∑ j ∈ range n, coeff j T*r^j) ≤ M := by
  intro n
  induction n with
  | zero => simpa using hM
  | succ n ih =>
    have cut_weight : ∑ j ∈ range (n+1), coeff j (cut n T)*r^j =
        ∑ j ∈ range n, coeff j T*r^j := by
      rw [sum_range_succ]
      simp only [cut,coeff_mk,lt_self_iff_false,if_false,zero_mul,add_zero]
      apply sum_congr rfl
      intro j hj
      simp [mem_range.mp hj]
    calc ∑ j ∈ range (n+1), coeff j T*r^j =
            ∑ j ∈ range (n+1), coeff j (1+cut n T*X*geom X+
              ∑ k ∈ range (n+1), cut n T^2*term (cut n T) k)*r^j := by
                apply sum_congr rfl
                intro j hj
                rw [← fixed_cut_coeff hF (show j≤n by simpa using hj)]
      _ ≤ M := step (n+1) (cut n T) (cut_nonnegative (fixed_point_nonneg hF) n) (cut_weight.le.trans ih)


end PartialThetaTruncatedMass

end

section

open Finset PowerSeries

namespace PartialThetaFormalMajorant

/-- Coefficientwise majorization for the two opposite signs of the same positive kernel. -/
theorem signed_resolvent_bound (S P G H : PowerSeries ℚ)
    (s0 : coeff 0 S = 0) (sPos : ∀ i, 0 ≤ coeff i S) (pPos : ∀ i, 0 ≤ coeff i P)
    (gEq : G = P+S*G) (hEq : H = P-S*H) : ∀ n, |coeff n H| ≤ coeff n G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hg := congrArg (coeff (R:=ℚ) n) gEq
    have hh := congrArg (coeff (R:=ℚ) n) hEq
    rw [map_add, coeff_mul] at hg
    rw [map_sub, coeff_mul] at hh
    calc
      |coeff n H| = |coeff n P - ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 S * coeff p.2 H| := congrArg abs hh
      _ ≤ |coeff n P| + |∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 S * coeff p.2 H| := abs_sub _ _
      _ ≤ coeff n P + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, |coeff p.1 S * coeff p.2 H| := by
        rw [abs_of_nonneg (pPos n)]
        exact add_le_add_right (Finset.abs_sum_le_sum_abs ..) _
      _ ≤ coeff n P + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 S * coeff p.2 G := by
        gcongr with p hp
        by_cases h0 : p.1=0
        · simp [h0,s0]
        · have hp' : p.1+p.2=n := by simpa using hp
          rw [abs_mul,abs_of_nonneg (sPos p.1)]
          exact mul_le_mul_of_nonneg_left (ih p.2 (by omega)) (sPos p.1)
      _ = coeff n G := hg.symm

noncomputable def logDerivative (T : PowerSeries ℚ) := invOfUnit T 1 * (X * derivative ℚ T)

theorem plus_minus_resolvents (T : PowerSeries ℚ) (ht : constantCoeff T=1) :
    let J := invOfUnit T 1
    let S := 1-J
    let B := 1+S
    let P := X * derivative ℚ S
    logDerivative T = P+S*logDerivative T ∧ logDerivative B = P-S*logDerivative B := by
  let J := invOfUnit T 1
  let S := 1-J
  let B := 1+S
  have hTJ : T*J=1 := mul_invOfUnit T 1 (by simpa using ht)
  have hB0 : constantCoeff B = 1 := by
    have hj0 := congrArg (constantCoeff (R:=ℚ)) hTJ
    rw [map_mul, map_one,ht,one_mul] at hj0
    simp [B,S,hj0]
  have hd := congrArg (derivative ℚ) hTJ
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at hd
  have dS : derivative ℚ S = -derivative ℚ J := by simp [S]
  have dB : derivative ℚ B = derivative ℚ S := by simp [B]
  have cp : B * logDerivative B = X * derivative ℚ B := by
    unfold logDerivative
    rw [←mul_assoc,mul_invOfUnit B 1 (by simpa using hB0),one_mul]
  change logDerivative T = X*derivative ℚ S + S*logDerivative T ∧
    logDerivative B = X*derivative ℚ S-S*logDerivative B
  constructor
  · rw [dS]
    change J*(X*derivative ℚ T) = X*(-derivative ℚ J)+(1-J)*(J*(X*derivative ℚ T))
    linear_combination (X*J)*hd-(X*derivative ℚ J)*hTJ
  · rw [dB] at cp
    change (1+S)*logDerivative B = _ at cp
    linear_combination cp

/-- Sokal's positivity for `1-1/T` implies domination of both logarithmic derivatives. -/
theorem log_derivative_domination (T : PowerSeries ℚ) (ht : constantCoeff T = 1)
    (hS : ∀ n, 0 ≤ coeff n (1-invOfUnit T 1)) (n : ℕ) :
    |coeff n (logDerivative (2 - invOfUnit T 1))| ≤ coeff n (logDerivative T) := by
  let S := 1-invOfUnit T 1
  have s0 : coeff 0 S = 0 := by
    have hi := congrArg (constantCoeff (R:=ℚ)) (mul_invOfUnit T 1 (by simpa using ht))
    rw [map_mul,ht,one_mul,map_one] at hi
    simp [S,coeff_zero_eq_constantCoeff_apply,hi]
  have pPos : ∀ i, 0 ≤ coeff i (X * derivative ℚ S) := by
    rintro (_|i)
    · simp
    · rw [coeff_succ_X_mul,coeff_derivative]
      exact mul_nonneg (hS _) (by positivity)
  have hs := plus_minus_resolvents T ht
  change logDerivative T = _ ∧ logDerivative (1+S) = _ at hs
  have bound := signed_resolvent_bound S _ _ _ s0 hS pPos hs.1 hs.2 n
  simpa [S,show (2:PowerSeries ℚ)=1+1 by norm_num,sub_eq_add_neg,add_assoc] using bound


end PartialThetaFormalMajorant

end

section

open Finset PowerSeries PartialThetaFormalMajorant

namespace PartialThetaEnvelope

/-- Past degree 31, the mass estimate at radius 3/10 absorbs the derivative factor. -/
theorem geometric_threshold (n : ℕ) (hn : 32 ≤ n) :
    8*(n:ℚ)*(5/6 : ℚ)^n ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hv : (32:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
    have hstep : ((n:ℚ)+1)*(5/6) ≤ (n:ℚ) := by linarith
    calc 8*(↑(n+1):ℚ)*(5/6:ℚ)^(n+1)
        = (8*(5/6:ℚ)^n)*(((n:ℚ)+1)*(5/6)) := by push_cast; rw [pow_succ]; ring
      _ ≤ (8*(5/6:ℚ)^n)*(n:ℚ) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ 1 := by linarith only [ih]

theorem euler_coefficient (T : PowerSeries ℚ) (n : ℕ) :
    coeff n (X*derivative ℚ T) = (n:ℚ) * coeff n T := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring

/-- The constant term of T contributes G_n as one summand in its product with G. -/
theorem ghost_le_derivative (T G : PowerSeries ℚ) (t0 : constantCoeff T = 1)
    (ht : ∀ n, 0 ≤ coeff n T) (hg : ∀ n, 0 ≤ coeff n G)
    (hprod : T*G=X*derivative ℚ T) (n : ℕ) :
    coeff n G ≤ (n:ℚ) * coeff n T := by
  rw [← euler_coefficient,← hprod,coeff_mul]
  have hz : coeff 0 T=1 := by simpa only [coeff_zero_eq_constantCoeff_apply] using t0
  have he := single_le_sum (s := Finset.HasAntidiagonal.antidiagonal n)
    (f := fun p : ℕ × ℕ ↦ coeff p.1 T * coeff p.2 G)
    (fun p _ ↦ mul_nonneg (ht _) (hg _)) (a := (0,n)) (by simp)
  simpa [hz] using he

theorem coefficient_tail {x : ℚ} (n : ℕ) (hn : 32 ≤ n)
    (hx : x*(3/10:ℚ)^n ≤ 2) :
    (n:ℚ)*x ≤ (4:ℚ)^(n-1) := by
  have hp : x ≤ 2*(10/3:ℚ)^n := by
    calc x = (x*(3/10:ℚ)^n)*(10/3:ℚ)^n := by rw [mul_assoc,← mul_pow]; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)
  have hv : 4*((n:ℚ)*(2*(10/3:ℚ)^n)) ≤ (4:ℚ)^n := by
    calc 4*((n:ℚ)*(2*(10/3:ℚ)^n)) = (8*(n:ℚ)*(5/6:ℚ)^n)*(4:ℚ)^n := by
           rw [mul_assoc (8*(n:ℚ)), ← mul_pow]
           norm_num
           ring
         _ ≤ 1*(4:ℚ)^n := mul_le_mul_of_nonneg_right (geometric_threshold n hn) (by positivity)
         _ = _ := one_mul _
  have hpow : (4:ℚ)^n=(4:ℚ)^(n-1)*4 := by
    conv_lhs => rw [show n=(n-1)+1 by omega, pow_succ]
  rw [hpow] at hv
  exact (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℚ) ≤ n)).trans (by linarith)

set_option maxRecDepth 100000 in
private theorem FerrersToEnvelope_unsigned_table :
    ∀ j : Fin 32, 0 < j.val → FiniteEulerData.g j ≤ (4:ℤ)^(j.val-1) := by decide

theorem common_envelope (T : PowerSeries ℚ) (root : OMA.S_oeis_a206000.IsLeadingRoot T)
    (t0 : constantCoeff T=1) (ht : ∀ n, 0 ≤ coeff n T)
    (hS : ∀ n, 0 ≤ coeff n (1-invOfUnit T 1))
    (weight : ∀ n, coeff n T*(3/10:ℚ)^n ≤ 2) (n : ℕ) (hn : 0<n) :
    |coeff n (logDerivative T)| ≤ (4:ℚ)^(n-1) ∧
    |coeff n (logDerivative (2-invOfUnit T 1))| ≤ (4:ℚ)^(n-1) := by
  have dom := log_derivative_domination T t0 hS
  have hg (j : ℕ) : 0 ≤ coeff j (logDerivative T) := (abs_nonneg _).trans (dom j)
  have hprod : T*logDerivative T=X*derivative ℚ T := by
    unfold logDerivative
    rw [← mul_assoc,mul_invOfUnit T 1 (by simpa using t0),one_mul]
  have upper : coeff n (logDerivative T) ≤ (4:ℚ)^(n-1) := by
    by_cases large : 32 ≤ n
    · exact (ghost_le_derivative T _ t0 ht hg hprod n).trans (coefficient_tail n large (weight n))
    · have vals := (PartialThetaPrincipal.ghost_prefix T (fun j _ ↦ root j)).1 n (by omega)
      change coeff n (logDerivative T) = _ at vals
      rw [vals]
      have hi := FerrersToEnvelope_unsigned_table ⟨n,by omega⟩ hn
      exact_mod_cast hi
  exact ⟨by simpa only [abs_of_nonneg (hg n)] using upper, (dom n).trans upper⟩



end PartialThetaEnvelope

end

section

open PowerSeries PartialThetaFormalMajorant

namespace PartialThetaEnvelope

/-- The single coefficient bound at radius 3/10 implies both registered H2 bounds. -/
theorem registered_envelope (T : PowerSeries ℚ) (root : OMA.S_oeis_a206000.IsLeadingRoot T)
    (weight : ∀ n, coeff n T*(3/10:ℚ)^n ≤ 2) (n : ℕ) (hn : 0<n) :
    |coeff n (logDerivative T)| ≤ (4:ℚ)^(n-1) ∧
    |coeff n (logDerivative (2-invOfUnit T 1))| ≤ (4:ℚ)^(n-1) := by
  obtain ⟨t0,ht,_⟩ := PartialThetaHeine.leading_root_structure (T:=T) root
  apply common_envelope T root t0 ht _ weight n hn
  intro j
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ j =>
    exact (by norm_num : (0:ℚ) ≤ 1).trans (PartialThetaHeine.positive_reciprocal_coeff root j)



end PartialThetaEnvelope

end

section

section

open Finset PowerSeries PartialThetaFerrers PartialThetaWeights

namespace PartialThetaTruncatedMass

private def NativeCoefficientEnvelope_Bound (n : ℕ) (f : Series) (c : ℚ) : Prop := Nonneg f ∧ mass n f ≤ c

private theorem NativeCoefficientEnvelope_Bound.weaken {n : ℕ} {f : Series} {a b : ℚ}
    (h : NativeCoefficientEnvelope_Bound n f a) (hab : a ≤ b) : NativeCoefficientEnvelope_Bound n f b := ⟨h.1,h.2.trans hab⟩

private theorem NativeCoefficientEnvelope_Bound.mul {n : ℕ} {f g : Series} {a b : ℚ}
    (hf : NativeCoefficientEnvelope_Bound n f a) (hg : NativeCoefficientEnvelope_Bound n g b) : NativeCoefficientEnvelope_Bound n (f*g) (a*b) :=
  ⟨nonneg_mul hf.1 hg.1,(mass_mul_le n hf.1 hg.1).trans
    (mul_le_mul hf.2 hg.2 (mass_nonneg n hg.1) ((mass_nonneg n hf.1).trans hf.2))⟩

private theorem NativeCoefficientEnvelope_Bound.pow {n : ℕ} {f : Series} {a : ℚ}
    (hf : NativeCoefficientEnvelope_Bound n f a) (k : ℕ) : NativeCoefficientEnvelope_Bound n (f^k) (a^k) :=
  ⟨nonneg_pow hf.1 k,(mass_pow_le n hf.1 k).trans (pow_le_pow_left₀ (mass_nonneg n hf.1) hf.2 k)⟩

private theorem NativeCoefficientEnvelope_Bound.geom {n : ℕ} {f : Series} {a : ℚ}
    (hf : NativeCoefficientEnvelope_Bound n f a) (h0 : constantCoeff f=0) (hlt : a < 1) :
    NativeCoefficientEnvelope_Bound n (PartialThetaFerrers.geom f) (1-a)⁻¹ :=
  ⟨nonneg_geom h0 hf.1,mass_geom_le n hf.1 h0 hf.2 hlt⟩

private theorem NativeCoefficientEnvelope_Bound.prod {n k : ℕ} {f : ℕ → Series} {a : ℚ} (ha : 0 ≤ a)
    (hf : ∀ i, NativeCoefficientEnvelope_Bound n (f i) a) : NativeCoefficientEnvelope_Bound n (∏ i ∈ range k, f i) (a^k) :=
  ⟨PartialThetaFerrers.nonneg_prod _ _ (fun i _ ↦ (hf i).1), by
    simpa only [card_range] using mass_prod_le n (range k) f a
      (fun i _ ↦ (hf i).1) (fun i _ ↦ (hf i).2) ha⟩

private theorem NativeCoefficientEnvelope_xpow (n k : ℕ) : NativeCoefficientEnvelope_Bound n (X^k) (r^k) :=
  ⟨nonneg_X_pow k,mass_X_pow n k⟩

/-- Each summand of the Ferrers expansion has an explicitly summable majorant
under the sole input mass bound at radius 3/10. -/
theorem large_term (n k : ℕ) (U : Series) (hu : Nonneg U) (hU : mass n U ≤ 2) :
    mass n (U^2 * term U k) ≤ p2 * ((1 : ℚ)/128)^k := by
  have t : NativeCoefficientEnvelope_Bound n U 2 := ⟨hu,hU⟩
  have x : NativeCoefficientEnvelope_Bound n (X : Series) r := by simpa only [pow_one] using NativeCoefficientEnvelope_xpow n 1
  have x2 (i : ℕ) : NativeCoefficientEnvelope_Bound n ((X : Series)^(i+2)) (r^2) :=
    (NativeCoefficientEnvelope_xpow n (i+2)).weaken (pow_le_pow_of_le_one (by norm_num [r]) (by norm_num [r]) (by omega))
  have g : NativeCoefficientEnvelope_Bound n (geom X) (1-r)⁻¹ := x.geom (by simp) (by norm_num [r])
  have h : NativeCoefficientEnvelope_Bound n (geom (U*X)) (1-2*r)⁻¹ :=
    (t.mul x).geom (by simp) (by norm_num [r])
  have d := NativeCoefficientEnvelope_Bound.prod (n:=n) (k:=k+1) (a:=(1-r^2)⁻¹) (by norm_num [r])
    (f:=fun i ↦ geom (X^(i+2))) (fun i ↦ (x2 i).geom (by simp) (by norm_num [r]))
  have e := NativeCoefficientEnvelope_Bound.prod (n:=n) (k:=k) (a:=(1-2*r^2)⁻¹) (by norm_num [r])
    (f:=fun i ↦ geom (U*X^(i+2))) (fun i ↦ (t.mul (x2 i)).geom (by simp) (by norm_num [r]))
  have z := (t.pow 2).mul ((NativeCoefficientEnvelope_xpow n ((k+2)^2)).mul
    ((g.mul h).mul (((t.pow k).mul d).mul e)))
  calc
    _ ≤ _ := z.2
    _ = r^((k+2)^2)*2^(k+2)*(1-r)⁻¹*(1-2*r)⁻¹*((1-r^2)⁻¹)^(k+1)*((1-2*r^2)⁻¹)^k := by
      rw [pow_add (2:ℚ) k 2]
      ring
    _ ≤ _ := coarse_weight_bound k


end PartialThetaTruncatedMass

end

section

open Finset PowerSeries PartialThetaFerrers

namespace PartialThetaTruncatedMass

theorem small_term (n : ℕ) (U : Series) (hu : Nonneg U) (hU : mass n U ≤ 2) :
    mass n (U * X * geom X) ≤ 6/7 := by
  have hx : mass n X ≤ 3/10 := by simpa using mass_X_pow n 1
  have hg := mass_geom_le n nonneg_X (by simp) hx (by norm_num)
  have hux := (mass_mul_le n hu nonneg_X).trans
    (mul_le_mul hU hx (mass_nonneg n nonneg_X) (by norm_num))
  have hp := (mass_mul_le n (nonneg_mul hu nonneg_X) (nonneg_geom (by simp) nonneg_X)).trans
    (mul_le_mul hux hg (mass_nonneg n (nonneg_geom (by simp) nonneg_X)) (by norm_num))
  norm_num at hp ⊢
  exact hp

theorem geometric_majorant (n : ℕ) :
    (∑ k ∈ range n, ((1:ℚ)/128)^k) ≤ 128/127 := by
  have h := geom_sum_mul ((1:ℚ)/128) n
  have hpow : 0 ≤ ((1:ℚ)/128)^n := by positivity
  linarith

/-- Every finite Ferrers iterate preserves the rational mass barrier at 3/10. -/
theorem ferrers_step (n : ℕ) (U : Series) (hu : Nonneg U) (hU : mass n U ≤ 2) :
    mass n (1+U*X*geom X+∑ k ∈ range n, U^2*term U k) ≤ 2 := by
  rw [mass_add,mass_add,mass_sum]
  have ht := sum_le_sum (fun k (_ : k ∈ range n) ↦ large_term n k U hu hU)
  rw [← mul_sum] at ht
  have hs := mul_le_mul_of_nonneg_left (geometric_majorant n)
    (by norm_num [PartialThetaWeights.p2_eq] : 0 ≤ PartialThetaWeights.p2)
  linarith [PartialThetaWeights.mass_barrier,mass_one n,small_term n U hu hU]


end PartialThetaTruncatedMass

end

section

namespace PartialThetaTruncatedMass

open PartialThetaFerrers PowerSeries Finset

/-- Uniform bound at `q=3/10` on every finite prefix of every formal solution
of the Ferrers fixed-point equation. -/
theorem fixed_point_mass {T : Series} (hF : IsFerrersFixedPoint T) (n : ℕ) : mass n T ≤ 2 := by
  exact fixed_bounded_prefix hF (3/10) 2 (by norm_num) ferrers_step n

theorem fixed_point_coeff {T : Series} (hF : IsFerrersFixedPoint T) (n : ℕ) :
    coeff n T*(3/10:ℚ)^n ≤ 2 := by
  have h : coeff n T*(3/10:ℚ)^n ≤ mass (n+1) T :=
    single_le_sum (f := fun j ↦ coeff j T*(3/10:ℚ)^j)
      (s := range (n+1)) (fun j _ ↦ mul_nonneg (fixed_point_nonneg hF j) (by positivity))
      (a := n) (by simp)
  exact h.trans (fixed_point_mass hF _)


end PartialThetaTruncatedMass

end

section

open PowerSeries PartialThetaFormalMajorant

namespace PartialThetaEnvelope

/-- Both logarithmic derivatives obey their registered universal H2 envelopes
starting at degree one, under the native partial-theta root equation alone. -/
theorem common_from_native_root (T : PowerSeries ℚ) (root : OMA.S_oeis_a206000.IsLeadingRoot T)
    (n : ℕ) (hn : 0 < n) :
    |coeff n (logDerivative T)| ≤ (4:ℚ)^(n-1) ∧
    |coeff n (logDerivative (2-invOfUnit T 1))| ≤ (4:ℚ)^(n-1) :=
  registered_envelope T root
    (PartialThetaTruncatedMass.fixed_point_coeff (PartialThetaHeine.leading_root_ferrers root)) n hn


theorem a206000_H2 (T : PowerSeries ℚ) (root : OMA.S_oeis_a206000.IsLeadingRoot T)
    (n : ℕ) (hn : 0 < n) :
    let B := 2 - invOfUnit T 1
    |coeff n (invOfUnit B 1 * (X * derivative ℚ B))| ≤ (4:ℚ)^(n-1) :=
  (common_from_native_root T root n hn).2


end PartialThetaEnvelope

end

end

theorem OMA.solution : OMA.R_oeis_a206000_R1.H1 := fun A hA m hm => PartialThetaNecklace.registered_companion_growth A hA m hm
