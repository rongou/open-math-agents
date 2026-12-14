import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! # Prime-interval discrepancies from the Bombieri–Vinogradov theorem -/
-- Credit: @carterleffen

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
open Finset Real Filter ArithmeticFunction
open scoped Classical
def H1 : Prop := ∀ θ : ℝ, θ < 1/2 → ∀ A : ℝ, 0 < A → ∃ C > (0:ℝ),
  ∀ x : ℕ, 2 < x → ∃ M : ℕ → ℝ,
  (∀ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
    |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
      - 1 / q.totient) * (Λ n : ℝ)| ≤ M q) ∧
  ∑ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, M q ≤ C*x/(Real.log x)^A



def H2 : Prop := ∀ (x : ℕ) (f : ℕ → ℝ) (M : ℝ), 2 ≤ x →
  (∀ n ≤ x, |f n| ≤ 1) →
  (∀ t ≤ x, |∑ n ∈ Icc 1 t, f n * (Λ n : ℝ)| ≤ M) →
  |∑ p ∈ Nat.primesLE x, f p| ≤ (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2

lemma power_saving {θ A c : ℝ} (ht : θ < 1/2) (ha : 0<A) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2<x →
      (⌊(x:ℝ)^θ⌋₊:ℝ) * (c * sqrt x) ≤ D*x/(Real.log x)^A := by
  let K := max c 1
  have hk : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let e := (1/2-θ)/A
  have he : 0<e := div_pos (sub_pos.mpr ht) ha
  refine ⟨K/e^A,by positivity,?_⟩
  intro x hx
  have xp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have xl : (1:ℝ)<x := by exact_mod_cast (by omega : 1<x)
  have lg := log_pos xl
  have lw := rpow_le_rpow lg.le (log_natCast_le_rpow_div x he) ha.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have expid : θ + 1/2 + e*A = 1 := by dsimp [e]; field_simp; ring
  apply (le_div_iff₀ (rpow_pos_of_pos lg A)).2
  calc
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (Real.log x)^A := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg lg.le A)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left c 1) (sqrt_nonneg _)) (Nat.cast_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (rpow_nonneg xp.le θ)) (mul_nonneg hk.le (sqrt_nonneg _))
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (x^(e*A)/e^A) := by gcongr
    _ = K/e^A*((x:ℝ)^θ*x^(1/2:ℝ)*x^(e*A)) := by rw [sqrt_eq_rpow]; ring
    _ = _ := by rw [← rpow_add xp,← rpow_add xp,expid,rpow_one]


lemma interval_bound (weighted : H1) (abel : H2) :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
  classical
  intro A hA
  obtain ⟨C,hC,h⟩ := weighted (1/4) (by norm_num) A hA
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let k := max c 1
  have hk : 0 ≤ k := (zero_le_one.trans (le_max_right _ _))
  obtain ⟨D,hD,err⟩ := power_saving (c := k) (θ := 1/4) (by norm_num) hA
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨6*(C+D)/Real.log 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ)] with R hR
  intro V hV hVR
  let x := ⌈2*R⌉₊
  let l := ⌊R⌋₊
  let r := ⌊R+V⌋₊
  let Q := ⌊(x:ℝ)^(1/4:ℝ)⌋₊
  let L := ⌊R^(1/4:ℝ)⌋₊
  have hxR : R ≤ (x:ℝ) := by have := Nat.le_ceil (2*R);dsimp [x];linarith
  have hx : 2 < x := by exact_mod_cast (show (2:ℝ)<x by linarith)
  have hx3 : (x:ℝ) ≤ 3*R := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 2*R by linarith);dsimp [x];linarith
  have hL : L ≤ Q := Nat.floor_mono (Real.rpow_le_rpow (by linarith) hxR (by norm_num))
  have lh : 2 ≤ l := (Nat.le_floor_iff (by linarith : 0 ≤ R)).mpr (by norm_num;linarith)
  have lr : l ≤ r := Nat.floor_mono (by linarith)
  have rx : r ≤ x := by
    have ht : (r:ℝ) ≤ R+V := Nat.floor_le (by linarith)
    exact_mod_cast (show (r:ℝ) ≤ x by have := Nat.le_ceil (2*R);dsimp [x];linarith)
  obtain ⟨M,major,mean⟩ := h x hx
  have sub : Icc 1 L ⊆ Icc 1 Q := fun q hq =>
    mem_Icc.mpr ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2.trans hL⟩
  have mnon (q : ℕ) (hq : q∈Icc 1 Q) : 0 ≤ M q := (abs_nonneg _).trans (major q hq 1 0 (Nat.zero_le _))
  let B := fun q => (M q+k*sqrt x)/Real.log 2
  refine ⟨fun q => 2*B q,?_,?_⟩
  · intro q hq u hu huc
    have hqQ := sub hq
    have hq1 := (mem_Icc.mp hqQ).1
    let a : (ZMod q)ˣ := ((ZMod.isUnit_iff_coprime u q).mpr huc).unit
    have eq (n : ℕ) : (n:ZMod q)=(a:ZMod q) ↔ n%q=u := by
      have ha : (a:ZMod q)=(u:ZMod q) := IsUnit.unit_spec _
      rw [ha,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hu]
    let f := fun n : ℕ => (if (n:ZMod q)=(a:ZMod q) then (1:ℝ) else 0)-1/q.totient
    have fbound (n : ℕ) : |f n| ≤ 1 := by
      have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
      have nn : (0:ℝ) ≤ 1/q.totient := by positivity
      have le : (1:ℝ)/q.totient ≤ 1 := (div_le_one (by linarith)).mpr hφ
      dsimp [f]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have endpt (n : ℕ) (hn : 2 ≤ n) (hnx : n ≤ x) : |∑ p∈Nat.primesLE n,f p| ≤ B q := by
      refine (abel n f (M q) hn (fun p _ => fbound p) (fun t ht => major q hqQ a t (ht.trans hnx))).trans ?_
      apply div_le_div_of_nonneg_right _ hl.le
      exact add_le_add le_rfl ((hc n).trans ((mul_le_mul_of_nonneg_right (le_max_left c 1) (sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hnx)) hk)))
    let J := Nat.primesLE r \ Nat.primesLE l
    have hs := Finset.sum_sdiff (Nat.primesLE_mono lr) (f:=f)
    have hsum : (∑ p∈J,f p) = (∑ p∈Nat.primesLE r,f p)-(∑ p∈Nat.primesLE l,f p) :=
      eq_sub_of_add_eq hs
    have disc : (∑ p∈J,f p) = ((J.filter fun p => p%q=u).card:ℝ)-(J.card:ℝ)/q.totient := by
      simp only [f,eq,Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul]
      ring
    rw [←disc,hsum]
    exact (abs_sub _ _).trans (by linarith [endpt r (lh.trans lr) rx,endpt l lh (lr.trans rx)])
  · have logR : 0 < Real.log R := Real.log_pos (by linarith)
    have logx := Real.log_le_log (by linarith : 0<R) hxR
    have hscale : (x:ℝ)/(Real.log x)^A ≤ 3*R/(Real.log R)^A :=
      div_le_div₀ (by positivity) hx3 (Real.rpow_pos_of_pos logR _) (Real.rpow_le_rpow logR.le logx hA.le)
    have majorant : (∑ q∈Icc 1 L,B q) ≤ ∑ q∈Icc 1 Q,B q := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro q hq _
      exact div_nonneg (add_nonneg (mnon q hq) (mul_nonneg hk (Real.sqrt_nonneg _))) hl.le
    have total : (∑ q∈Icc 1 Q,B q) ≤ (C+D)*((x:ℝ)/(Real.log x)^A)/Real.log 2 := by
      dsimp [B]
      rw [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      apply div_le_div_of_nonneg_right _ hl.le
      calc
        _ ≤ C*x/(Real.log x)^A + D*x/(Real.log x)^A := add_le_add mean (err x hx)
        _ = _ := by ring
    rw [←mul_sum]
    calc
      _ ≤ 2*((C+D)*((x:ℝ)/(Real.log x)^A)/Real.log 2) :=
        mul_le_mul_of_nonneg_left (majorant.trans total) (by norm_num)
      _ ≤ 2*((C+D)*(3*R/(Real.log R)^A)/Real.log 2) := by gcongr
      _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := interval_bound
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1


namespace OMACombCase1


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Credit: @LordMike
-- Port of reductions/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.lean by its author onto the identical hypothesis statement Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1.

/-! The two inputs are the imprimitive character reduction and the primitive
maximal mean. Their common conductor weight uses the normalization of
@kimihiro64's Bombieri–Vinogradov project, commit
7a1748306e026825ed6a5555516cc2f28989b2ac (Apache-2.0). -/
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1

open Finset Real Filter ArithmeticFunction
open scoped Classical

/-- Orthogonality, induction of characters and the summed Euler correction. -/
def H1 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ x Q : ℕ, 2 < x → ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 Q, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
      |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
        - 1/q.totient) * (Λ n : ℝ)| ≤ M q) ∧
    ∑ q ∈ Icc 1 Q, M q ≤ (1 + Real.log Q)^2 * (∑ d ∈ Icc 1 Q, P x d) +
      Q * Real.log Q * Real.log x / Real.log 2

/-- Arbitrary logarithmic saving in the primitive nonprincipal conductor mean. -/
def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ θ : ℝ, θ < 1/2 → ∀ B : ℝ, 0 < B → ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
    ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, P x d ≤ C*x/(Real.log x)^B

lemma cutoff_log_cost {θ B : ℝ} (ht : θ < 1) (hb : 0 < B) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2 < x → (⌊(x:ℝ)^θ⌋₊:ℝ) * (Real.log x)^B ≤ D*x := by
  let e := (1-θ)/B
  have he : 0<e := div_pos (sub_pos.mpr ht) hb
  refine ⟨1/e^B, by positivity, ?_⟩
  intro x hx
  have xp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1≤x)
  have lw := rpow_le_rpow (log_nonneg x1) (log_natCast_le_rpow_div x he) hb.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have powId : θ+e*B = 1 := by dsimp [e]; field_simp; ring
  calc
    _ ≤ (x:ℝ)^θ * (x^(e*B)/e^B) :=
      mul_le_mul (Nat.floor_le (rpow_nonneg xp.le θ)) lw (rpow_nonneg (log_nonneg x1) _) (rpow_nonneg xp.le _)
    _ = (x:ℝ)^(θ+e*B)/e^B := by rw [rpow_add xp]; ring
    _ = _ := by rw [powId,rpow_one]; ring

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro lift prim θ ht A ha
  obtain ⟨C,hC,hm⟩ := prim θ ht (A+2) (by linarith)
  obtain ⟨D,hD,hd⟩ := cutoff_log_cost (B := A+2) (by linarith : θ<1) (by linarith)
  have l2 : 0 < Real.log 2 := log_pos (by norm_num)
  refine ⟨4*C+D/Real.log 2, by positivity, ?_⟩
  intro x hx
  let Q := ⌊(x:ℝ)^θ⌋₊
  obtain ⟨M,major,total⟩ := lift x Q hx
  refine ⟨M,major,total.trans ?_⟩
  have x3 : (3:ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
  have xp : (0:ℝ)<x := by linarith
  have x1 : (1:ℝ) ≤ x := by linarith
  have L : 1 ≤ Real.log x := (le_log_iff_exp_le xp).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have lpos : 0 < Real.log x := by linarith
  have qx : (Q:ℝ) ≤ x := (Nat.floor_le (rpow_nonneg xp.le θ)).trans (by
    simpa using (rpow_le_rpow_of_exponent_le x1 (by linarith : θ ≤ 1)))
  have lq : 0 ≤ Real.log Q ∧ Real.log Q ≤ Real.log x := by
    by_cases z : Q=0
    · simp [z, lpos.le]
    have q1 : (1:ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact ⟨log_nonneg q1,log_le_log (by linarith) qx⟩
  have logs : (1+Real.log Q)^2 ≤ 4*(Real.log x)^2 := by
    have lo : 0 ≤ 2*Real.log x-(1+Real.log Q) := by linarith [lq.2]
    have hi : 0 ≤ 2*Real.log x+(1+Real.log Q) := by linarith [lq.1]
    nlinarith [mul_nonneg lo hi]
  have prod : (Real.log x)^(A+2) = (Real.log x)^A * (Real.log x)^2 := by rw [rpow_add lpos,rpow_two]
  have liftBound := mul_le_mul_of_nonneg_left (hm x hx) (sq_nonneg (1+Real.log Q))
  refine (add_le_add liftBound (le_refl _)).trans ?_
  have lA := rpow_pos_of_pos lpos A
  have first : (1+Real.log Q)^2 * (C*x/(Real.log x)^(A+2)) ≤ 4*C*x/(Real.log x)^A := by
    calc
      _ ≤ 4*(Real.log x)^2 * (C*x/(Real.log x)^(A+2)) := by gcongr
      _ = _ := by rw [prod]; field_simp
  have second : (Q:ℝ)*Real.log Q*Real.log x/Real.log 2 ≤ (D/Real.log 2)*x/(Real.log x)^A := by
    apply (le_div_iff₀ lA).mpr
    have est : (Q:ℝ) * (Real.log x)^A * (Real.log x)^2 ≤ D*x := by
      simpa only [prod, mul_assoc] using hd x hx
    have hqmul := mul_le_mul_of_nonneg_left lq.2 (show 0 ≤ (Q:ℝ)*Real.log x*(Real.log x)^A by positivity)
    calc
      _ = ((Q:ℝ)*Real.log Q*Real.log x*(Real.log x)^A)/Real.log 2 := by ring
      _ ≤ (D*x)/Real.log 2 := div_le_div_of_nonneg_right (by nlinarith) l2.le
      _ = _ := by ring
  calc
    _ ≤ 4*C*x/(Real.log x)^A + (D/Real.log 2)*x/(Real.log x)^A := add_le_add first second
    _ = _ := by ring
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1



namespace OMACombCase1


-- Port of proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H1.lean by its author onto the identical hypothesis statement of this step.

/- Adapted from Bombieri–Vinogradov in Lean, by Jonas Whidden (@kimihiro64),
commit 7a1748306e026825ed6a5555516cc2f28989b2ac, used under Apache-2.0.
The character lifting bound and the maximal endpoint estimate come from the
CharacterReduction and CenteredPsiMax modules. -/
section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.LargeSieve


def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive


end BombieriVinogradov.LargeSieve
end

section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.VaughanMeanValue

open BombieriVinogradov.LargeSieve


def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)


def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖


end BombieriVinogradov.VaughanMeanValue
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real :=
  Finset.sum ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)


noncomputable def primitiveConductorMean (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q)
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt


noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real :=
  Finset.sum (Finset.Icc 1 x)
    (fun n => if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))


noncomputable def averageWeightedDiscrepancy (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_maximalPsiNorm {X : Real} {y q : Nat}
    (chi : _root_.DirichletCharacter Complex q) (hy : y <= Nat.floor X) :
    norm (psiCharacterSum y q chi) <= maximalPsiNorm X chi := by
  unfold maximalPsiNorm
  exact Finset.le_sup' (fun n => norm (psiCharacterSum n q chi))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))

theorem maximalPsiNorm_nonneg (X : Real) {q : Nat}
    (chi : _root_.DirichletCharacter Complex q) : 0 <= maximalPsiNorm X chi :=
  (norm_nonneg (psiCharacterSum 0 q chi)).trans
    (norm_psiCharacterSum_le_maximalPsiNorm chi (Nat.zero_le _))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem nonprincipalPrimitiveMaximalSum_nonneg (X : Real) (q : Nat) :
    0 <= nonprincipalPrimitiveMaximalSum X q := by
  unfold nonprincipalPrimitiveMaximalSum
  exact Finset.sum_nonneg (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi)


end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov

theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)

theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := Finset.mem_sigma.mp hp
  have hRange := Finset.mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (Finset.Icc 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (Finset.Icc 1 Q : Set Nat) a ->
      (Finset.Icc 1 Q : Set Nat) b -> 0 <= g a b) :
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      Finset.sum_le_sum (fun p hp =>
        hBound p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (Finset.sum_image (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => g z.1 z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (Finset.mem_product.mp hz).1
          (Finset.mem_product.mp hz).2)
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_nat_eq_divisor_reciprocal_product {n d : Nat} (hd : Dvd.dvd d n) :
    1 / (n : Real) = 1 / (d : Real) * (1 / ((n / d : Nat) : Real)) := by
  rw [one_div_mul_one_div, <- Nat.cast_mul, Nat.mul_div_cancel' hd]

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_divisor_card_div_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  have hExpand :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := by
    rw [Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
      (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real))]
    apply Finset.sum_congr rfl
    intro n _hn
    change (n.divisors.card : Real) / (n : Real) =
      Finset.sum n.divisors (fun _ => 1 / (n : Real))
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hSubset : forall z : Prod Nat Nat,
      ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat)) z := by
    intro z hz
    have hData := Finset.mem_image.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := hExpand
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
          (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := by
      rw [Finset.sum_image (divisorSigma_pair_inj Q)]
      apply Finset.sum_congr rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg z.1))
          (one_div_nonneg.mpr (Nat.cast_nonneg z.2)))
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q)
        (fun b => 1 / (a : Real) * (1 / (b : Real)))) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun z : Prod Nat Nat => 1 / (z.1 : Real) * (1 / (z.2 : Real)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
      rw [<- Finset.sum_mul_sum]
      ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov

theorem le_totient_mul_card_divisors {n : Nat} (hn : 0 < n) :
    n <= n.totient * n.divisors.card := by
  calc
    n = Finset.sum n.divisors Nat.totient := (Nat.sum_totient n).symm
    _ <= Finset.sum n.divisors (fun _ => n.totient) :=
      Finset.sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = n.totient * n.divisors.card := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_totient_le_divisor_card_div {n : Nat} (hn : 0 < n) :
    1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := by
  have hnReal : (0 : Real) < (n : Real) := Nat.cast_pos.mpr hn
  have hPhi : (0 : Real) < (n.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hCast : (n : Real) <= ((n.totient * n.divisors.card : Nat) : Real) :=
    Nat.cast_le.mpr (le_totient_mul_card_divisors hn)
  rw [Nat.cast_mul] at hCast
  have hFirst := div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient : Real) * (n.divisors.card : Real)) / (n.totient : Real) =
        (n.divisors.card : Real) := by field_simp
  rw [hCancel] at hFirst
  have hSecond := div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n : Real) / (n.totient : Real) / (n : Real) = 1 / (n.totient : Real) := by field_simp
  rw [hNormalize] at hSecond
  exact hSecond

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_one_div_totient_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) :=
      Finset.sum_le_sum (fun n hn => one_div_totient_le_divisor_card_div
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q

theorem sum_one_div_totient_le_one_add_log_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + Real.log (Q : Real)) ^ 2 := by
  have hUpper := RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg : 0 <= Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) :=
    Finset.sum_nonneg (fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hSquare :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) := by ring
    _ <= (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) := hSquare
    _ = (1 + Real.log (Q : Real)) ^ 2 := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_totient_mul_le_product {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    1 / ((a * b).totient : Real) <=
      1 / (a.totient : Real) * (1 / (b.totient : Real)) := by
  have hPositive : (0 : Real) < (a.totient : Real) * (b.totient : Real) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha))
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb))
  have hCast : ((a.totient * b.totient : Nat) : Real) <= ((a * b).totient : Real) :=
    Nat.cast_le.mpr (Nat.totient_super_multiplicative a b)
  rw [Nat.cast_mul] at hCast
  calc
    1 / ((a * b).totient : Real) <= 1 / ((a.totient : Real) * (b.totient : Real)) :=
      one_div_le_one_div_of_le hPositive hCast
    _ = 1 / (a.totient : Real) * (1 / (b.totient : Real)) :=
      (one_div_mul_one_div (a := (a.totient : Real)) (b := (b.totient : Real))).symm

theorem div_totient_le_divisor_quotient_weight {n d : Nat}
    (hn : 0 < n) (hd : Dvd.dvd d n) (hdPos : 0 < d) (w : Real) (hw : 0 <= w) :
    w / (n.totient : Real) <=
      w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by
  have hQuotientPos := Nat.div_pos (Nat.le_of_dvd hn hd) hdPos
  have hWeight := one_div_totient_mul_le_product hdPos hQuotientPos
  rw [Nat.mul_div_cancel' hd] at hWeight
  calc
    w / (n.totient : Real) = w * (1 / (n.totient : Real)) := by ring
    _ <= w * (1 / (d.totient : Real) * (1 / ((n / d).totient : Real))) :=
      mul_le_mul_of_nonneg_left hWeight hw
    _ = w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov


theorem sum_weighted_divisors_div_totient_le_product (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) := by
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) =
        Finset.sum (Finset.Icc 1 Q)
          (fun n => Finset.sum n.divisors (fun d => F d / (n.totient : Real))) :=
      Finset.sum_congr rfl (fun n _ => Finset.sum_div n.divisors F (n.totient : Real))
    _ <= Finset.sum (Finset.Icc 1 Q) (fun d => Finset.sum (Finset.Icc 1 Q)
        (fun k => F d / (d.totient : Real) * (1 / (k.totient : Real)))) :=
      sum_divisors_le_sum_product Q
        (fun n d => F d / (n.totient : Real))
        (fun d k => F d / (d.totient : Real) * (1 / (k.totient : Real)))
        (fun n d hn hd => div_totient_le_divisor_quotient_weight
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
          (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) (F d) (hF d))
        (fun a b _ _ => mul_nonneg (div_nonneg (hF a) (Nat.cast_nonneg a.totient))
          (one_div_nonneg.mpr (Nat.cast_nonneg b.totient)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      (Finset.sum_mul_sum (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun d => F d / (d.totient : Real)) (fun k => 1 / (k.totient : Real))).symm


theorem sum_weighted_divisors_div_totient_le_log_sq (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (1 + Real.log Q) ^ 2 *
        Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) := by
  have hNonneg : 0 <=
      Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
    Finset.sum_nonneg (fun d _ => div_nonneg (hF d) (Nat.cast_nonneg d.totient))
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
          Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      sum_weighted_divisors_div_totient_le_product Q F hF
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        (1 + Real.log Q) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_one_div_totient_le_one_add_log_sq Q) hNonneg
    _ = (1 + Real.log Q) ^ 2 *
        Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
      mul_comm _ _

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_log_mul_log_div_log_two_le (Q : Nat) {X : Real} (hX : 1 <= X) :
    Finset.sum (Finset.Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
      (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hLogX : 0 <= Real.log X := Real.log_nonneg hX
  have hLogTwo : 0 <= Real.log (2 : Real) := Real.log_nonneg (by norm_num)
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
        Finset.sum (Finset.Icc 1 Q)
          (fun _ => Real.log Q * Real.log X / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      have hCast : (q : Real) <= (Q : Real) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2
      have hLog : Real.log q <= Real.log Q :=
        Real.log_le_log (Nat.cast_pos.mpr hqPos) hCast
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLog hLogX) hLogTwo
    _ = (Q : Real) * (Real.log Q * Real.log X / Real.log (2 : Real)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp
    _ = (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem psiGlobal_zero : psiGlobal 0 = 0 := by
  simp [psiGlobal]

theorem psiProgression_zero (N : Nat) (a : ZMod N) : psiProgression 0 N a = 0 := by
  simp [psiProgression]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem log_mul_log_nat_le_of_le_floor {N y : Nat} {X : Real}
    (hX : 0 <= X) (hy : 0 < y) (hyX : y <= Nat.floor X) :
    Real.log N * Real.log y / Real.log (2 : Real) <=
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hLog := Real.log_le_log (Nat.cast_pos.mpr hy)
    ((Nat.cast_le.mpr hyX).trans (Nat.floor_le hX))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLog (Real.log_natCast_nonneg N))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le

theorem log_mul_log_div_log_two_nonneg (N : Nat) {X : Real} (hX : 1 <= X) :
    0 <= Real.log N * Real.log X / Real.log (2 : Real) :=
  div_nonneg (mul_nonneg (Real.log_natCast_nonneg N) (Real.log_nonneg hX))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.DirichletCharacter


theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl

theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov

theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (Nat.Prime p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : Nat.Prime p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : Nat.Coprime p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : Nat.Coprime (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : Nat.Coprime n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    Nat.mem_primeFactors.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (Nat.mem_primeFactors.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        (Nat.log 2 x : Real) * Real.log N := by
  classical
  let s : Finset Nat := (Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (ArithmeticFunction.vonMangoldt m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (ArithmeticFunction.vonMangoldt n) 0) :=
      (Finset.mem_filter (s := s) (a := n)
        (p := fun m : Nat => Ne (ArithmeticFunction.vonMangoldt m) 0)).mp hn
    have hBadData :
        And ((Finset.Icc 1 x : Set Nat) n) (Not (Nat.Coprime n N)) :=
      (Finset.mem_filter (s := Finset.Icc 1 x) (a := n)
        (p := fun m : Nat => Not (Nat.Coprime m N))).mp hNonzeroData.1
    have hnLe : n <= x := (Finset.mem_Icc.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hNonzeroData.2)
    exact Nat.mem_divisors.mpr (And.intro hDiv hPowerNe)
  change Finset.sum s ArithmeticFunction.vonMangoldt <= _
  calc
    Finset.sum s ArithmeticFunction.vonMangoldt =
        Finset.sum (s.filter (fun n => Ne (ArithmeticFunction.vonMangoldt n) 0))
          ArithmeticFunction.vonMangoldt :=
      (Finset.sum_filter_ne_zero s).symm
    _ <= Finset.sum (N ^ Nat.log 2 x).divisors ArithmeticFunction.vonMangoldt :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((N ^ Nat.log 2 x : Nat) : Real) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : Real) * Real.log N := by
      rw [Nat.cast_pow, Real.log_pow]

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= Real.log x / Real.log (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    Nat.cast_le.mpr hPower
  norm_num only [Nat.cast_pow] at hRaw
  have hLogPower : Real.log ((2 : Real) ^ Nat.log 2 x) <= Real.log x :=
    Real.log_le_log (by positivity) hRaw
  rw [Real.log_pow] at hLogPower
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogTwoNe : Ne (Real.log (2 : Real)) 0 := by linarith
  have hCancel :
      (Real.log x / Real.log (2 : Real)) * Real.log (2 : Real) = Real.log x := by
    field_simp [hLogTwoNe]
  nlinarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  calc
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt <=
          (Nat.log 2 x : Real) * Real.log N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (Real.log x / Real.log (2 : Real)) * Real.log N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (Real.log_natCast_nonneg N)
    _ = Real.log N * Real.log x / Real.log (2 : Real) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if Nat.Coprime n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
    rw [hZero]
    ring

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((ArithmeticFunction.vonMangoldt n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (chi.primitiveCharacter.norm_le_one n)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <=
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
          ArithmeticFunction.vonMangoldt := by
  classical
  unfold psiCharacterSum
  rw [<- Finset.sum_sub_distrib]
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
          (ArithmeticFunction.vonMangoldt n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        Finset.sum (Finset.Icc 1 x) (fun n => norm
          ((ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
            (ArithmeticFunction.vonMangoldt n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= Finset.sum (Finset.Icc 1 x) (fun n =>
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : Nat.Coprime n N
      case pos =>
        have hh : Not (Not (Nat.Coprime n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_primitive_add_log_mul_log
    {N x : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N) (hx : 0 < x) :
    norm (psiCharacterSum x N chi) <=
      norm (psiCharacterSum x chi.conductor chi.primitiveCharacter) +
        Real.log N * Real.log x / Real.log (2 : Real) := by
  exact (norm_le_norm_add_norm_sub' (psiCharacterSum x N chi)
    (psiCharacterSum x chi.conductor chi.primitiveCharacter)).trans
    (add_le_add (le_refl _) ((norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
      (nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx)))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_div_add_error_div_le_sum_div_add_error
    {I : Type} (s : Finset I) (f g : I -> Real) {B t : Real}
    (ht : 0 < t) (hCard : (s.card : Real) + 1 = t)
    (hfg : forall i : I, (s : Set I) i -> f i <= g i + B) :
    Finset.sum s f / t + B / t <= Finset.sum s g / t + B := by
  have hSum := Finset.sum_le_sum hfg
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum ht.le
  have hCancel : t * B / t = B := by field_simp
  calc
    Finset.sum s f / t + B / t <=
        (Finset.sum s g + (s.card : Real) * B) / t + B / t :=
      add_le_add hDiv (le_refl _)
    _ = Finset.sum s g / t + ((s.card : Real) + 1) * B / t := by ring
    _ = Finset.sum s g / t + B := by rw [hCard, hCancel]

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem ofReal_psiGlobal (x : Nat) :
    (psiGlobal x : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by
  rw [psiGlobal, Complex.ofReal_sum]

theorem ofReal_psiProgression (x N : Nat) (a : ZMod N) :
    (psiProgression x N a : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n =>
        if a = (n : ZMod N) then (ArithmeticFunction.vonMangoldt n : Complex) else 0) := by
  rw [psiProgression, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases h : a = (n : ZMod N)
  case pos => simp only [if_pos h]
  case neg => simp only [if_neg h, Complex.ofReal_zero]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  calc
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := Finset.sum_erase_add
    (Finset.univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem norm_totient_mul_residue_sub_sum_le
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
      norm (Finset.sum s f - Finset.sum s (fun n => f n *
        (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := by
  have hRest :
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro chi _hchi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (Inv.inv (a : ZMod N)))
  calc
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) =
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) -
        (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)))) := by
      rw [totient_mul_residue_eq_nonprincipal_add_principal]
      congr 1
      ring
    _ <= norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := norm_sub_le _ _
    _ <= Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) :=
      add_le_add hRest (le_refl _)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_sub_principal_eq_sum_filter (N : Nat)
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum s f - Finset.sum s (fun n =>
      f n * (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) =
      Finset.sum (s.filter (fun n => Not (Nat.Coprime n N))) f := by
  rw [<- Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [principal_natCast_eq_indicator]
  by_cases h : Nat.Coprime n N
  case pos =>
    have hNot : Not (Not (Nat.Coprime n N)) := fun hBad => hBad h
    rw [if_pos h, if_neg hNot, mul_one, sub_self]
  case neg =>
    rw [if_neg h, if_pos h, mul_zero, sub_zero]

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- Complex.ofReal_sum]
  rw [Complex.norm_of_nonneg
    (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.RealAnalysis

theorem abs_sub_div_le_of_abs_mul_sub_le {t p q B : Real}
    (ht : 0 < t) (h : abs (t * p - q) <= B) :
    abs (p - q / t) <= B / t := by
  have hId : t * (p - q / t) = t * p - q := by field_simp
  have hQuotient : t * (B / t) = B := by field_simp
  have hAbs : abs (t * p - q) = t * abs (p - q / t) := by
    rw [<- hId, abs_mul, abs_of_pos ht]
  have hScaled : t * abs (p - q / t) <= t * (B / t) := by
    rw [<- hAbs, hQuotient]
    exact h
  exact le_of_mul_le_mul_left hScaled ht

end BombieriVinogradov.RealAnalysis
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) / (N.totient : Real) +
      Real.log N * Real.log x / ((N.totient : Real) * Real.log (2 : Real)) := by
  have hFinite := DirichletCharacter.norm_totient_mul_residue_sub_sum_le a
    (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
  rw [<- ofReal_psiProgression, <- ofReal_psiGlobal] at hFinite
  change norm ((N.totient : Complex) * (psiProgression x N (a : ZMod N) : Complex) -
      (psiGlobal x : Complex)) <=
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) +
    norm ((psiGlobal x : Complex) - VaughanMeanValue.psiCharacterSum x N
      (1 : _root_.DirichletCharacter Complex N)) at hFinite
  have hBound := hFinite.trans (add_le_add (le_refl _)
    (DirichletCharacter.norm_psiGlobal_sub_principal_le_log_mul_log hx))
  rw [<- Complex.ofReal_natCast N.totient, <- Complex.ofReal_mul,
    <- Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hBound
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hNormalized := RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le hTotient hBound
  simpa only [add_div, div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)]
    using hNormalized

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_primitive
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => norm (VaughanMeanValue.psiCharacterSum x d chi))) / (N.totient : Real) +
      Real.log N * Real.log x / Real.log (2 : Real) := by
  have hCard :
      ((Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card : Real) + 1 =
        (N.totient : Real) := by
    have hCast := congrArg (fun m : Nat => (m : Real))
      (DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := N))
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hAverage := RealAnalysis.sum_div_add_error_div_le_sum_div_add_error
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter))
    hTotient hCard
    (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_primitive_add_log_mul_log chi hx)
  simp only [div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)] at hAverage
  have hCombined := (abs_psiProgression_sub_psiGlobal_div_totient_le a hx).trans hAverage
  rw [DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := N)
    (fun d chi => norm (VaughanMeanValue.psiCharacterSum x d chi))] at hCombined
  exact hCombined

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
    {X : Real} {N y : Nat} [NeZero N] (a : Units (ZMod N))
    (hX : 2 <= X) (hy : y <= Nat.floor X) :
    abs (psiProgression y N (a : ZMod N) - psiGlobal y / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => VaughanMeanValue.maximalPsiNorm X chi)) / (N.totient : Real) +
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hX0 : 0 <= X := by linarith
  have hX1 : 1 <= X := by linarith
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  by_cases hZero : y = 0
  case pos =>
    subst y
    rw [psiProgression_zero, psiGlobal_zero, zero_div, sub_zero, abs_zero]
    exact add_nonneg (div_nonneg
      (Finset.sum_nonneg (fun d _ => Finset.sum_nonneg
        (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi))) hTotient.le)
      (RealAnalysis.log_mul_log_div_log_two_nonneg N hX1)
  case neg =>
    apply (abs_psiProgression_sub_psiGlobal_div_totient_le_primitive a
      (Nat.pos_of_ne_zero hZero)).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun d _ => Finset.sum_le_sum
        (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_maximalPsiNorm chi hy)))
      hTotient.le) (RealAnalysis.log_mul_log_nat_le_of_le_floor hX0
        (Nat.pos_of_ne_zero hZero) hy)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem maximalWeightedDiscrepancy_le_primitive
    {X : Real} {N : Nat} [NeZero N] (hX : 2 <= X) :
    maximalWeightedDiscrepancy X N <=
      Finset.sum N.divisors (nonprincipalPrimitiveMaximalSum X) / (N.totient : Real) +
        Real.log N * Real.log X / Real.log (2 : Real) := by
  unfold maximalWeightedDiscrepancy
  exact ciSup_le (fun a => ciSup_le (fun y =>
    abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
      a hX (Nat.le_of_lt_succ y.isLt)))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem averageWeightedDiscrepancy_le_primitiveConductorMean
    (Q : Nat) {X : Real} (hX : 2 <= X) :
    averageWeightedDiscrepancy X Q <=
      (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hX1 : 1 <= X := by linarith
  unfold averageWeightedDiscrepancy
  calc
    Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X) <=
        Finset.sum (Finset.Icc 1 Q) (fun q =>
          Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) / (q.totient : Real) +
            Real.log q * Real.log X / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      let : NeZero q := NeZero.mk (Nat.ne_of_gt hqPos)
      exact maximalWeightedDiscrepancy_le_primitive hX
    _ = Finset.sum (Finset.Icc 1 Q)
          (fun q => Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) /
            (q.totient : Real)) +
        Finset.sum (Finset.Icc 1 Q)
          (fun q => Real.log q * Real.log X / Real.log (2 : Real)) :=
      Finset.sum_add_distrib
    _ <= (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) :=
      add_le_add
        (sum_weighted_divisors_div_totient_le_log_sq Q
          (nonprincipalPrimitiveMaximalSum X) (nonprincipalPrimitiveMaximalSum_nonneg X))
        (RealAnalysis.sum_log_mul_log_div_log_two_le Q (X := X) hX1)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.PrimeCountingConversion


noncomputable def centeredPsiCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
    ArithmeticFunction.vonMangoldt n / (q.totient : Real)


end BombieriVinogradov.PrimeCountingConversion
end

section
namespace BombieriVinogradov.PrimeCountingConversion


theorem sum_centeredPsiCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real) := by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [Finset.sum_sub_distrib, Finset.sum_div]


end BombieriVinogradov.PrimeCountingConversion
end

section
namespace BombieriVinogradov.PrimeCountingConversion


theorem abs_sum_centeredPsiCoefficient_le_maximal {X : Real} {q k : Nat}
    (a : Units (ZMod q)) (hk : k <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q := by
  let F : Units (ZMod q) -> Real := fun u =>
    iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real)))
  let H : Fin (Nat.floor X + 1) -> Real := fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a : ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) :=
    { val := k, isLt := Nat.lt_succ_of_le hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (Finset.sum (Finset.Icc 1 k)
    (fun n => centeredPsiCoefficient n q (a : ZMod q))) <= iSup F
  calc
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) = H y := by
        dsimp [H, y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H := le_ciSup (Set.finite_range H).bddAbove y
    _ = F a := by rfl
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove a

end BombieriVinogradov.PrimeCountingConversion
end

open Finset ArithmeticFunction BombieriVinogradov BombieriVinogradov.WeightedBombieriVinogradov

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_case1Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro x Q hx
  refine ⟨maximalWeightedDiscrepancy x, ?_, ?_⟩
  · intro q _ a t ht
    have he := PrimeCountingConversion.abs_sum_centeredPsiCoefficient_le_maximal (X := (x:ℝ)) a
      (show t ≤ ⌊(x:ℝ)⌋₊ by simpa using ht)
    have ee : (∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
        - 1/q.totient) * (Λ n : ℝ)) =
        ∑ n ∈ Icc 1 t, PrimeCountingConversion.centeredPsiCoefficient n q a := by
      apply sum_congr rfl
      intro n hn
      unfold PrimeCountingConversion.centeredPsiCoefficient
      by_cases h : (n : ZMod q) = (a : ZMod q)
      · simp [h,sub_mul,div_eq_mul_inv,mul_comm]
      · simp [h,Ne.symm h,div_eq_mul_inv,mul_comm]
    simpa only [ee] using he
  · have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx.le
    simpa only [averageWeightedDiscrepancy,primitiveConductorMean,nonprincipalPrimitiveMaximalSum,
      LargeSieve.primitiveCharacters,VaughanMeanValue.maximalPsiNorm,VaughanMeanValue.psiCharacterSum,
      Nat.floor_natCast] using averageWeightedDiscrepancy_le_primitiveConductorMean Q hx'


end
end
end OMACombCase1


namespace OMACombCase2


/- Combined proof assembled from the merged child components. Credits to the original authors. -/

-- Credit: @LordMike
-- Port of reductions/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.

/- Scalar cutoff, reciprocal Abel summation and logarithmic estimates adapted from
Jonas Whidden (@kimihiro64), Bombieri–Vinogradov in Lean, commit
7a1748306e026825ed6a5555516cc2f28989b2ac, used under Apache-2.0. -/
section
namespace BombieriVinogradov.RealAnalysis


theorem floor_half_bounds {T : Real} (hT : 2 <= T) :
    And (1 <= Nat.floor T)
      (And ((Nat.floor T : Real) <= T) (T / 2 <= (Nat.floor T : Real))) := by
  have hOne : (1 : Real) <= T := by linarith
  have hRaw : (((1 : Nat) : Real) <= T) := by simpa only [Nat.cast_one] using hOne
  have hUpper : (Nat.floor T : Real) <= T := Nat.floor_le (show 0 <= T by linarith)
  refine And.intro (Nat.le_floor hRaw) (And.intro hUpper ?_)
  have hFloor := Nat.lt_floor_add_one T
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem polylog_floor_cutoff_bounds {X B : Real}
    (hX : Real.exp (4 : Real) <= X) (hB : 1 <= B) :
    And (1 <= Nat.floor ((Real.log X) ^ B))
      (And ((Nat.floor ((Real.log X) ^ B) : Real) <= (Real.log X) ^ B)
        ((Real.log X) ^ B / 2 <= (Nat.floor ((Real.log X) ^ B) : Real))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hPower : Real.log X <= (Real.log X) ^ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLogOne hB
  have hTwo : 2 <= (Real.log X) ^ B := by linarith
  exact floor_half_bounds hTwo

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem exists_bounded_half_power_gap {theta : Real} (hTheta : theta < 1 / 2) :
    exists delta : Real, And (0 < delta) (And (delta <= 1 / 6) (theta + delta <= 1 / 2)) := by
  have hPos : 0 < min (1 / 6 : Real) (1 / 2 - theta) :=
    lt_min (by linarith) (by linarith)
  have hCap := min_le_left (1 / 6 : Real) (1 / 2 - theta)
  have hGap := min_le_right (1 / 6 : Real) (1 / 2 - theta)
  exact Exists.intro (min (1 / 6 : Real) (1 / 2 - theta))
    (And.intro hPos (And.intro hCap (by linarith)))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem eventually_log_rpow_le_rpow (b : Real) {delta : Real} (hDelta : 0 < delta) :
    Filter.Eventually (fun X : Real => (Real.log X) ^ b <= X ^ delta) Filter.atTop := by
  have hBound := (_root_.isLittleO_log_rpow_rpow_atTop b hDelta).def
    (show (0 : Real) < 1 from zero_lt_one)
  refine (hBound.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hX : 0 <= X := zero_le_one.trans h.2
  have hLog : 0 <= (Real.log X) ^ b := Real.rpow_nonneg (Real.log_nonneg h.2) b
  have hPower : 0 <= X ^ delta := Real.rpow_nonneg hX delta
  simpa only [Real.norm_of_nonneg hLog, Real.norm_of_nonneg hPower, one_mul] using h.1

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Icc_le_sum_Icc_add_sum_Ioc (F : Nat -> Real) (hF : forall n, 0 <= F n)
    (R Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) F <=
      Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F := by
  have hCover : forall n, (Finset.Icc 1 Q : Set Nat) n ->
      ((Union.union (Finset.Icc 1 R) (Finset.Ioc R Q) : Finset Nat) : Set Nat) n := by
    intro n hn
    have hAlternatives : Or ((Finset.Icc 1 R : Set Nat) n)
        ((Finset.Ioc R Q : Set Nat) n) := by
      by_cases hnR : n <= R
      case pos =>
        exact Or.inl (Finset.mem_Icc.mpr (And.intro (Finset.mem_Icc.mp hn).1 hnR))
      case neg =>
        exact Or.inr (Finset.mem_Ioc.mpr (And.intro (Nat.lt_of_not_ge hnR)
          (Finset.mem_Icc.mp hn).2))
    exact (Finset.mem_union (a := n) (s := Finset.Icc 1 R)
      (t := Finset.Ioc R Q)).mpr hAlternatives
  have hDisjoint : Disjoint (Finset.Icc 1 R) (Finset.Ioc R Q) :=
    Finset.disjoint_left.mpr (fun _ hn hnTail =>
      (Nat.not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hnTail).1)
  calc
    Finset.sum (Finset.Icc 1 Q) F <=
        Finset.sum (Union.union (Finset.Icc 1 R) (Finset.Ioc R Q)) F :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun n _ _ => hF n)
    _ = Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F :=
      Finset.sum_union hDisjoint

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem quadratic_div_boundary_le (a b c q r : Real)
    (ha : 0 <= a) (hr : 0 < r) (hrq : r <= q) :
    (a + b * q + c * q ^ 2) / q <= a / r + b + c * q := by
  have hq : 0 < q := hr.trans_le hrq
  have hqZero : Ne q 0 := by positivity
  have hIdentity : (a + b * q + c * q ^ 2) / q = a / q + b + c * q := by
    field_simp
  have hConstant : a / q <= a / r := div_le_div_of_nonneg_left ha hr hrq
  rw [hIdentity]
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem quadratic_div_reciprocal_kernel_le (a b c k : Real) (hc : 0 <= c) (hk : 0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) <=
      a / (k * (k + 1)) + b / (k + 1) + c := by
  have hkZero : Ne k 0 := by positivity
  have hkOne : Ne (k + 1) 0 := by positivity
  have hIdentity : (a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1) := by
    field_simp
    ring
  have hRemainder : 0 <= c / (k + 1) := by positivity
  rw [hIdentity]
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem mul_sub_reciprocal_eq_div_mul (a x : Real)
    (hx : Ne x 0) (hxOne : Ne (x + 1) 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)) := by
  field_simp
  ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_reciprocal_product_Ico {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) =
      1 / (R : Real) - 1 / (Q : Real) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal : (0 : Real) < (Q : Real) := Nat.cast_pos.mpr hQ
    have hDiff : 1 / (Q : Real) - 1 / ((Q : Real) + 1) =
        1 / ((Q : Real) * ((Q : Real) + 1)) := by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q : Real)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ, ih, <- hDiff]
    simp only [Nat.cast_add, Nat.cast_one]
    ring


theorem sum_reciprocal_product_Ico_le {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) <=
      1 / (R : Real) := by
  rw [sum_reciprocal_product_Ico hR hRQ]
  have hInv : (0 : Real) <= 1 / (Q : Real) := by positivity
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_one_div_add_one_Ico_le {R Q : Nat} (hR : 1 <= R) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
      1 + Real.log (Q : Real) := by
  have hSubset : forall k, (Finset.Ico R Q : Set Nat) k ->
      (Finset.Icc 1 Q : Set Nat) k := by
    intro k hk
    exact Finset.mem_Icc.mpr (And.intro (hR.trans (Finset.mem_Ico.mp hk).1)
      (Finset.mem_Ico.mp hk).2.le)
  calc
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
        Finset.sum (Finset.Ico R Q) (fun k => 1 / (k : Real)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
      exact one_div_le_one_div_of_le hkReal (by linarith)
    _ <= Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k : Real)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun k _ _ => by positivity)
    _ <= 1 + Real.log (Q : Real) := sum_one_div_Icc_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_quadratic_div_reciprocal_kernel_le (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
      a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
  have hCard : ((Finset.Ico R Q).card : Real) <= (Q : Real) := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le Q R)
  have hConstant := mul_le_mul_of_nonneg_left
    (sum_reciprocal_product_Ico_le hR hRQ) ha
  have hLinear := mul_le_mul_of_nonneg_left
    (sum_one_div_add_one_Ico_le (Q := Q) hR) hb
  have hQuadratic := mul_le_mul_of_nonneg_right hCard hc
  calc
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
        Finset.sum (Finset.Ico R Q)
          (fun k => a / ((k : Real) * ((k : Real) + 1)) +
            b / ((k : Real) + 1) + c) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      exact quadratic_div_reciprocal_kernel_le a b c (k : Real) hc
        (Nat.cast_pos.mpr hkPos)
    _ = a * Finset.sum (Finset.Ico R Q)
          (fun k => 1 / ((k : Real) * ((k : Real) + 1))) +
        b * Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) +
        ((Finset.Ico R Q).card : Real) * c := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum, mul_one_div]
    _ <= a * (1 / (R : Real)) + b * (1 + Real.log (Q : Real)) + (Q : Real) * c :=
      add_le_add (add_le_add hConstant hLinear) hQuadratic
    _ = a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
      rw [mul_one_div]
      ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_mul_eq_abel (F g : Nat -> Real) {R Q : Nat} (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Finset.Icc 1 Q) F * g Q -
        Finset.sum (Finset.Icc 1 R) F * g R +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F * (g k - g (k + 1))) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_div_eq_abel (F : Nat -> Real) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) =
      Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / (n : Real)) hRQ
  simp only [mul_one_div] at hAbel
  rw [hAbel]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (hR.trans (Finset.mem_Ico.mp hk).1)
  have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
  simp only [Nat.cast_add, Nat.cast_one]
  exact mul_sub_reciprocal_eq_div_mul (Finset.sum (Finset.Icc 1 k) F) (k : Real)
    (by positivity) (by positivity)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_div_le_of_quadratic_partial_sums (F : Nat -> Real) (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= a + b * (k : Real) + c * (k : Real) ^ 2) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) + 2 * c * (Q : Real) := by
  have hRReal : (0 : Real) < (R : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hRQReal : (R : Real) <= (Q : Real) := Nat.cast_le.mpr hRQ
  have hBoundary : Finset.sum (Finset.Icc 1 Q) F / (Q : Real) <=
      a / (R : Real) + b + c * (Q : Real) :=
    (div_le_div_of_nonneg_right (hBound Q (hR.trans hRQ) (Nat.le_refl Q))
      (Nat.cast_nonneg Q)).trans
      (quadratic_div_boundary_le a b c (Q : Real) (R : Real) ha hRReal hRQReal)
  have hKernel :
      Finset.sum (Finset.Ico R Q)
        (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
      Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) := by
    apply Finset.sum_le_sum
    intro k hk
    exact div_le_div_of_nonneg_right
      (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
      (by positivity)
  have hKernelBound := hKernel.trans
    (sum_quadratic_div_reciprocal_kernel_le a b c ha hb hc hR hRQ)
  have hDiscard : 0 <= Finset.sum (Finset.Icc 1 R) F / (R : Real) :=
    div_nonneg (Finset.sum_nonneg (fun n _ => hF n)) (Nat.cast_nonneg R)
  rw [sum_Ioc_div_eq_abel F hR hRQ]
  calc
    Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
        (a / (R : Real) + b + c * (Q : Real)) +
          (a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real)) := by
      linarith
    _ = 2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real) := by ring


theorem sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F : Nat -> Real) (L a b c : Real) (hL : 0 <= L)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= L * (a + b * (k : Real) + c * (k : Real) ^ 2)) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by
  have hScaled : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <=
        L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by
    intro k hk hkQ
    calc
      Finset.sum (Finset.Icc 1 k) F <=
          L * (a + b * (k : Real) + c * (k : Real) ^ 2) := hBound k hk hkQ
      _ = L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by ring
  calc
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
        2 * (L * a) / (R : Real) + (L * b) * (2 + Real.log (Q : Real)) +
          2 * (L * c) * (Q : Real) :=
      sum_Ioc_div_le_of_quadratic_partial_sums F (L * a) (L * b) (L * c)
        (by positivity) (by positivity) (by positivity) hF hR hRQ hScaled
    _ = L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem log_mul_nat_nonneg {X : Real} {m : Nat} (hX : 1 <= X) (hm : 1 <= m) :
    0 <= Real.log (X * (m : Real)) := by
  apply Real.log_nonneg
  have hRaw : (((1 : Nat) : Real) <= (m : Real)) := Nat.cast_le.mpr hm
  have hM : (1 : Real) <= (m : Real) := by simpa only [Nat.cast_one] using hRaw
  calc
    (1 : Real) = 1 * 1 := by ring
    _ <= X * (m : Real) := by gcongr


theorem log_mul_nat_pow_le {X : Real} {m n : Nat}
    (hX : 1 <= X) (hm : 1 <= m) (hmn : m <= n) (p : Nat) :
    Real.log (X * (m : Real)) ^ p <= Real.log (X * (n : Real)) ^ p := by
  have hXPos : 0 < X := by linarith
  have hMPos : (0 : Real) < (m : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hProductPos : 0 < X * (m : Real) := by positivity
  have hProduct : X * (m : Real) <= X * (n : Real) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hXPos.le
  have hLog := Real.log_le_log hProductPos hProduct
  have hNonneg := log_mul_nat_nonneg hX hm
  gcongr

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem conductor_log_range {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (4 <= Real.log X)
      (And (0 <= Real.log (Q : Real))
        (And (Real.log (Q : Real) <= Real.log X)
          (And (0 <= Real.log (X * (Q : Real)))
            (Real.log (X * (Q : Real)) <= 2 * Real.log X)))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hQPos : (0 : Real) < (Q : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ)
  have hQNonneg : 0 <= Real.log (Q : Real) := Real.log_natCast_nonneg Q
  have hQLe : Real.log (Q : Real) <= Real.log X := Real.log_le_log hQPos hQX
  have hProduct : Real.log (X * (Q : Real)) = Real.log X + Real.log (Q : Real) :=
    Real.log_mul (ne_of_gt hXPos) (ne_of_gt hQPos)
  have hProductNonneg : 0 <= Real.log (X * (Q : Real)) := by rw [hProduct]; linarith
  have hProductLe : Real.log (X * (Q : Real)) <= 2 * Real.log X := by rw [hProduct]; linarith
  exact And.intro hLogFour (And.intro hQNonneg
    (And.intro hQLe (And.intro hProductNonneg hProductLe)))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem conductor_log_envelopes {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3)
      (And ((1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2)
        (2 + Real.log (Q : Real) <= 3 * Real.log X)) := by
  have hRange := conductor_log_range hX hQ hQX
  have hLogFour := hRange.1
  have hQNonneg := hRange.2.1
  have hQLe := hRange.2.2.1
  have hProductNonneg := hRange.2.2.2.1
  have hProductLe := hRange.2.2.2.2
  have hCube : Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3 := by
    calc
      Real.log (X * (Q : Real)) ^ 3 <= (2 * Real.log X) ^ 3 := by gcongr
      _ = 8 * (Real.log X) ^ 3 := by ring
  have hSquareRange : 1 + Real.log (Q : Real) <= 2 * Real.log X := by linarith
  have hSquareNonneg : 0 <= 1 + Real.log (Q : Real) := by linarith
  have hSquare : (1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2 := by
    calc
      (1 + Real.log (Q : Real)) ^ 2 <= (2 * Real.log X) ^ 2 := by gcongr
      _ = 4 * (Real.log X) ^ 2 := by ring
  exact And.intro hCube (And.intro hSquare (by linarith))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem two_mul_div_le_of_half_le {T r X : Real}
    (hT : 0 < T) (hCut : T / 2 <= r) (hX : 0 <= X) :
    2 * X / r <= 4 * X / T := by
  calc
    2 * X / r <= 2 * X / (T / 2) :=
      div_le_div_of_nonneg_left (a := 2 * X) (b := r) (c := T / 2)
        (by positivity) (by positivity) hCut
    _ = 4 * X / T := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem rpow_mul_div_le_div {L X u v w : Real}
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : u + w <= v) :
    L ^ u * (X / L ^ v) <= X / L ^ w := by
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hVPos : 0 < L ^ v := Real.rpow_pos_of_pos hLPos v
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hVNe : Ne (L ^ v) 0 := ne_of_gt hVPos
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hProduct : (L ^ u * (X / L ^ v)) * L ^ w <= X := by
    calc
      (L ^ u * (X / L ^ v)) * L ^ w = X * L ^ (u + w) / L ^ v := by
        rw [Real.rpow_add hLPos u w]
        ring
      _ <= X * L ^ v / L ^ v :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hDegree) hX)
          hVPos.le
      _ = X := by field_simp
  calc
    L ^ u * (X / L ^ v) = (L ^ u * (X / L ^ v)) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le


theorem pow_mul_div_le_div {L X v w : Real} (n : Nat)
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : (n : Real) + w <= v) :
    L ^ n * (X / L ^ v) <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_div_le_div (L := L) (X := X) (u := (n : Real)) (v := v) (w := w)
      hL hX hDegree)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_inverse_term {X A C : Real} {R Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hR : (Real.log X) ^ (A + 8) / 2 <= (R : Real)) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
      32 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hLogPos : 0 < Real.log X := by linarith
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hInverse := RealAnalysis.two_mul_div_le_of_half_le
    (T := (Real.log X) ^ (A + 8)) (r := (R : Real)) (X := X)
    (Real.rpow_pos_of_pos hLogPos (A + 8)) hR hXPos.le
  have hDenominator := RealAnalysis.pow_mul_div_le_div
    (L := Real.log X) (X := X) (v := A + 8) (w := A + 2) 3
    hLogOne hXPos.le (show (3 : Real) + (A + 2) <= A + 8 by linarith)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (4 * X / (Real.log X) ^ (A + 8)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hInverse
        (by positivity) (by positivity)
    _ = 32 * C * ((Real.log X) ^ 3 * (X / (Real.log X) ^ (A + 8))) := by ring
    _ <= 32 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hDenominator (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis


theorem rpow_mul_rpow_le_div_of_saving {X L b t delta w p : Real}
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + p <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hLogDegree : L ^ (w + p) <= X ^ delta :=
    (Real.rpow_le_rpow_of_exponent_le hL hDegree).trans hLog
  have hProduct : (X ^ t * L ^ p) * L ^ w <= X := by
    calc
      (X ^ t * L ^ p) * L ^ w = X ^ t * L ^ (w + p) := by
        rw [Real.rpow_add hLPos w p]
        ring
      _ <= X ^ t * X ^ delta :=
        mul_le_mul_of_nonneg_left hLogDegree (Real.rpow_nonneg hXPos.le t)
      _ = X ^ (t + delta) := (Real.rpow_add hXPos t delta).symm
      _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hGap
      _ = X := Real.rpow_one X
  calc
    X ^ t * L ^ p = (X ^ t * L ^ p) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le


theorem rpow_mul_pow_le_div_of_saving {X L b t delta w : Real} (p : Nat)
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + (p : Real) <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_rpow_le_div_of_saving (X := X) (L := L) (b := b) (t := t)
      (delta := delta) (w := w) (p := (p : Real)) hX hL hLog hDegree hGap)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_mixed_term {X A C delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta) (hDelta : delta <= 1 / 6) :
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      24 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hQLogNonneg : 0 <= Real.log (Q : Real) := hRange.2.1
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (5 / 6 : Real))
    (delta := delta) (w := A + 2) 4 hXOne hLogOne hSaving
    (show (A + 2) + (4 : Real) <= A + 8 by linarith) (by linarith)
  have hLinear : X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) <=
      X ^ (5 / 6 : Real) * (3 * Real.log X) :=
    mul_le_mul_of_nonneg_left hEnvelope.2.2 (Real.rpow_nonneg hXPos.le (5 / 6))
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      (C * (8 * (Real.log X) ^ 3)) * (X ^ (5 / 6 : Real) * (3 * Real.log X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hLinear
        (by positivity) (by positivity)
    _ = 24 * C * (X ^ (5 / 6 : Real) * (Real.log X) ^ 4) := by ring
    _ <= 24 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_root_term {X A C theta delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X) (hPowerQ : (Q : Real) <= X ^ theta)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta)
    (hGap : theta + delta <= 1 / 2) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
      16 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (1 / 2 : Real) + theta)
    (delta := delta) (w := A + 2) 3 hXOne hLogOne hSaving
    (show (A + 2) + (3 : Real) <= A + 8 by linarith) (by linarith)
  have hRoot : 2 * X ^ (1 / 2 : Real) * (Q : Real) <=
      2 * X ^ (1 / 2 : Real) * X ^ theta :=
    mul_le_mul_of_nonneg_left hPowerQ (by positivity)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (2 * X ^ (1 / 2 : Real) * X ^ theta) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hRoot
        (by positivity) (by positivity)
    _ = 16 * C * (X ^ ((1 / 2 : Real) + theta) * (Real.log X) ^ 3) := by
      rw [Real.rpow_add hXPos (1 / 2) theta]
      ring
    _ <= 16 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
open Finset Real Filter ArithmeticFunction
open scoped Classical

/-- Maximal Siegel-Walfisz estimate for individual nonprincipal primitive characters. -/
def H1 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A

/-- Vaughan's cumulative mean-value estimate, before reciprocal Abel summation. -/
def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2)

lemma finite_initial_bound (F : ℕ → ℝ) (B C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ x : ℕ in atTop, F x ≤ C*x/(Real.log x)^B) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2 < x → F x ≤ D*x/(Real.log x)^B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let T := ∑ i ∈ range N, |F i * (Real.log i)^B / i|
  have t0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C+T,by linarith,?_⟩
  intro x hx
  have xp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have L : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1<x))
  have lb := Real.rpow_pos_of_pos L B
  by_cases hnx : N ≤ x
  · exact (hN x hnx).trans (by gcongr; linarith)
  have hk : F x * (Real.log x)^B / x ≤ T := (le_abs_self _).trans
    (single_le_sum (fun (i : ℕ) _ => abs_nonneg (F i * (Real.log i)^B / i))
      (mem_range.mpr (by omega : x < N)))
  apply (le_div_iff₀ lb).mpr
  exact (div_le_iff₀ xp).mp (by linarith : F x * (Real.log x)^B / x ≤ C+T)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro small large θ ht B hB
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  obtain ⟨V,hV,vaughan⟩ := large
  obtain ⟨δ,hδ,hcap,hgap⟩ := BombieriVinogradov.RealAnalysis.exists_bounded_half_power_gap ht
  let A := B-2
  let E := A+8
  have epos : 0<E := by dsimp [E,A]; linarith
  have aB : A+2=B := by dsimp [A]; ring
  obtain ⟨S,hS,hs⟩ := small (B+E) E (by linarith) epos
  apply finite_initial_bound (fun x => ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, P x d) B (S+72*V) (by positivity)
  have natlim := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs, natlim.eventually (eventually_ge_atTop (Real.exp 4)),
    natlim.eventually (BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow E hδ)] with x hs hx hsav
  let X := (x:ℝ)
  have hx4 : Real.exp 4 ≤ X := hx
  have xp : 0<X := (Real.exp_pos _).trans_le hx4
  have L4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le xp).2 hx4
  have lp : 0 < Real.log X := by linarith
  have x2 : 2 ≤ x := by
    have hh := Real.add_one_le_exp (4:ℝ)
    have : (2:ℝ) ≤ X := by linarith
    change (2:ℝ) ≤ (x:ℝ) at this
    exact_mod_cast this
  have x1 : 1 ≤ X := by change (1:ℝ) ≤ (x:ℝ); exact_mod_cast (by omega : 1≤x)
  let R := ⌊(Real.log X)^E⌋₊
  let Q := ⌊X^θ⌋₊
  have cut := BombieriVinogradov.RealAnalysis.polylog_floor_cutoff_bounds (B := E) hx4
    (by dsimp [E,A]; linarith)
  have hR : 1 ≤ R := cut.1
  have hP (d : ℕ) : 0 ≤ P x d := by
    dsimp [P]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro χ _
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y => ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖) (by simp : 0 ∈ range (x+1)))
  have sBound : ∑ d ∈ Icc 1 R, P x d ≤ S*X/(Real.log X)^B := by
    let K := S*X/(Real.log X)^(B+E)
    have kn : 0 ≤ K := by dsimp [K]; positivity
    have each (d : ℕ) (hd : d ∈ Icc 1 R) : P x d ≤ K := by
      have h1 := (mem_Icc.mp hd).1
      have dr : (d:ℝ) ≤ (Real.log X)^E := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans cut.2.1
      have tot : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<d)
      dsimp only [P]
      apply (div_le_iff₀ tot).2
      let T := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1
      have cc : T.card ≤ d.totient := by
        have bound := card_le_univ T
        haveI : NeZero d := ⟨by omega⟩
        simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using bound
      calc
        _ ≤ ∑ χ ∈ T, K := by
          dsimp only [T]
          apply sum_le_sum
          intro χ hc
          apply Finset.sup'_le
          intro y hy
          exact hs d h1 dr χ (mem_filter.mp (mem_erase.mp hc).2).2 (mem_erase.mp hc).1 y
            (by have := mem_range.mp hy; omega)
        _ = (T.card:ℝ)*K := by simp
        _ ≤ _ := by rw [mul_comm K]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cc) kn
    calc
      _ ≤ ∑ _d ∈ Icc 1 R, K := sum_le_sum each
      _ = (R:ℝ)*K := by simp
      _ ≤ (Real.log X)^E*K := mul_le_mul_of_nonneg_right cut.2.1 kn
      _ = _ := by dsimp [K]; rw [Real.rpow_add lp B E]; field_simp <;> ring
  by_cases hrq : R ≤ Q
  · have hQ : 1 ≤ Q := hR.trans hrq
    have powQ : (Q:ℝ) ≤ X^θ := Nat.floor_le (Real.rpow_nonneg xp.le _)
    have qx : (Q:ℝ) ≤ X := powQ.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le x1 (by linarith : θ ≤ 1))
    have scale := BombieriVinogradov.RealAnalysis.log_mul_nat_nonneg x1 hQ
    have tail := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
      (fun d => (d:ℝ)*P x d) (V*Real.log (X*Q)^3) X (X^(5/6:ℝ)) (X^(1/2:ℝ))
      (by positivity) xp.le (by positivity) (by positivity) (fun d => mul_nonneg (Nat.cast_nonneg _) (hP d)) hR hrq
      (fun k hk hq => (vaughan x k x2 hk).trans (by
        have logle := BombieriVinogradov.RealAnalysis.log_mul_nat_pow_le x1 hk hq 3
        change (V*Real.log (X*k)^3)*_ ≤ (V*Real.log (X*Q)^3)*_
        gcongr))
    have cutid : ∑ d ∈ Ioc R Q, P x d = ∑ d ∈ Ioc R Q, (d:ℝ)*P x d/d := by
      apply sum_congr rfl
      intro d hd
      have pos : (0:ℝ)<d := by exact_mod_cast (by have := (mem_Ioc.mp hd).1; omega : 0<d)
      field_simp
    have iB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_inverse_term (A:=A) hx4 hV.le hQ qx cut.2.2
    have mB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_mixed_term (A:=A) hx4 hV.le hQ qx hsav hcap
    have rB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_root_term (A:=A) hx4 hV.le hQ qx powQ hsav hgap
    rw [aB] at iB mB rB
    have split := BombieriVinogradov.RealAnalysis.sum_Icc_le_sum_Icc_add_sum_Ioc (P x) hP R Q
    rw [cutid] at split
    change ∑ d ∈ Icc 1 Q, P x d ≤ (S+72*V)*X/(Real.log X)^B
    refine (split.trans (add_le_add sBound tail)).trans ?_
    change V*Real.log (X*Q)^3*(2*X/(R:ℝ)) ≤ _ at iB
    ring_nf at iB mB rB ⊢
    linarith only [iB,mB,rB]
  · have sub : Icc 1 Q ⊆ Icc 1 R := Icc_subset_Icc_right (by omega)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hP d)).trans (sBound.trans ?_)
    gcongr; linarith

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1


/- Siegel-Walfisz theorem; adapted from Whidden, PrimeNumberTheoremAnd, Robin1984, and openai/math (Apache-2.0). -/

noncomputable section
abbrev Ā := DirichletCharacter ℂ
abbrev ā := ArithmeticFunction.vonMangoldt
abbrev Ă := Real.log
abbrev ă := @mul_le_mul_of_nonneg_left
abbrev Ą := @mul_le_mul_of_nonneg_right
abbrev ą {N M : ℕ} := @DirichletCharacter.mul ℂ _ N M
abbrev Ć (n : ℕ) := NeZero n
abbrev ć := @toArithmeticFunction ℂ _
abbrev Ĉ (n : ℕ) := ArithmeticFunction.vonMangoldt_nonneg (n := n)
abbrev ĉ {N : ℕ} [NeZero N] {χ : Ā N} (h : χ ≠ 1) := DirichletCharacter.differentiable_LFunction h
abbrev Ċ {N : ℕ} [NeZero N] (χ : Ā N) {s : ℂ} (h : 1 < s.re) := DirichletCharacter.LFunction_eq_LSeries χ h
abbrev ċ {x : ℝ} (h : 0 < x) (y : ℝ) := Real.rpow_pos_of_pos h y
abbrev Č {x y z : ℝ} (h1 : 1 ≤ x) (h2 : y ≤ z) := Real.rpow_le_rpow_of_exponent_le h1 h2
abbrev č {x y z : ℝ} (h1 : 0 < x) (h2 : x ≤ y) (h3 : z ≤ 0) := Real.rpow_le_rpow_of_nonpos h1 h2 h3
abbrev Ď {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_nonneg h y
abbrev ď {x : ℝ} (h : 0 < x) (y z : ℝ) := Real.rpow_add h y z
abbrev Đ {x : ℝ} (h : 1 ≤ x) := Real.log_nonneg h
abbrev đ {x y : ℝ} (h1 : 0 < x) (h2 : x ≤ y) := Real.log_le_log h1 h2
abbrev Ē (x : ℝ) := Real.norm_eq_abs x
abbrev ē {E : Type*} [SeminormedRing E] [NormMulClass E] (a b : E) := norm_mul a b
abbrev Ĕ {E : Type*} [SeminormedAddCommGroup E] (a : E) := norm_nonneg a
abbrev ĕ {α : Type*} [MulZeroClass α] [PartialOrder α] [PosMulMono α] {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) := mul_nonneg ha hb
abbrev Ė (n : ℕ) [NeZero n] := NeZero.pos n
abbrev ė {G : Type*} [DivisionMonoid G] (a b : G) := div_eq_mul_inv a b
abbrev Ę {a : ℝ} (h : 0 ≤ a) := abs_of_nonneg h
abbrev ę := Finset.range
abbrev Ě := @Finset.Icc ℕ _
abbrev ě {x : ℝ} (hx : 0 < x) (y : ℂ) := Complex.norm_cpow_eq_rpow_re_of_pos hx y
abbrev Ĝ {α : Type*} {f : Filter α} {p : α → Prop} (h : ∀ x, p x) := Filter.Eventually.of_forall (f := f) h
abbrev Ğ (n : ℕ) := Complex.ofReal_natCast n
abbrev ğ : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
abbrev Ġ {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) := mul_le_mul h1 h2 hc hb
abbrev Ĥ {a : ℝ} (h : a ≠ 0) : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
abbrev ĥ {f g : ArithmeticFunction ℂ} {s : ℂ} (hf : LSeriesSummable (f ·) s) (hg : LSeriesSummable (g ·) s) := ArithmeticFunction.LSeriesSummable_mul hf hg
abbrev Ħ {N M : ℕ} (h : N ∣ M) := DirichletCharacter.changeLevel (R := ℂ) h
abbrev Ĩ := ArithmeticFunction
abbrev ĩ {E : Type*} [SeminormedAddCommGroup E] (a b : E) := norm_add_le a b
abbrev Ī {E : Type*} [SeminormedAddCommGroup E] (a b : E) := norm_sub_le a b
abbrev ī {E : Type*} [NormedDivisionRing E] (a b : E) := norm_div a b
abbrev Ĭ (r : ℝ) := Complex.norm_real r
abbrev ĭ {a : ℝ} (h : 1 ≤ a) : 0 < a := zero_lt_one.trans_le h
abbrev Į {a : ℝ} (h : 1 ≤ a) : 0 ≤ a := zero_le_one.trans h
abbrev į {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_left h1 h2
abbrev İ {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_right h1 h2
abbrev ı {a b : ℝ} (h1 : 0 < a) (h2 : a ≤ b) := one_div_le_one_div_of_le h1 h2
abbrev Ĳ {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) := lt_of_lt_of_le h1 h2
abbrev ĳ (a : ℝ) := Filter.eventually_ge_atTop a
abbrev ĵ {N : ℕ} (χ : Ā N) (a : ℤ) := DirichletCharacter.apply_eq_zero_iff χ a
abbrev Ķ {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) := div_le_div_of_nonneg_right h1 h2
abbrev ķ {a b c : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : 0 ≤ c) := Real.rpow_le_rpow h1 h2 h3
abbrev ĸ {a : ℝ} (h : 0 < a) := abs_of_pos h
abbrev Ĺ {a : ℝ} (h : 1 < a) := Real.log_pos h
abbrev ĺ {a b : ℝ} (h1 : a ≠ 0) (h2 : b ≠ 0) := Real.log_mul h1 h2
abbrev Ļ := @Finset.sum_le_sum


section
open Complex Filter LSeries Metric Set Topology
namespace H
variable (t : ℝ)
lemma ń0 {s : ℂ} (ϊ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at ϊ
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma ł9 {s : ℂ} (ϊ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at ϊ
  have h := norm_sub_norm_le s (2+I*t)
  have h' := ĩ (2:ℂ) (I*t)
  simp at h'
  linarith
def ņ {N : ℕ} [Ć N]
    (χ : Ā N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

lemma ï {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    ņ χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [ņ]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one ϊ, zero_mul, sub_zero]
lemma þ {N : ℕ} [Ć N]
    (χ : Ā N) (ϋ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (ņ χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have ώ : N ≠ 1 := by
    intro h
    subst N
    exact ϋ (Subsingleton.elim _ _)
  rw [show ņ χ k = λ s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact ï χ ϋ k s]
  intro s ϐ
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j ϑ
  by_cases ϊ : j = 0
  · subst j
    rw [χ.map_zero' ώ]
    simp
  · have ύ : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have Ϗ : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr ϊ
        omega)
    have ό : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl ύ)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl ό))).const_mul (χ j)
lemma ļ3 {s : ℂ} {x y : ℝ} (ϑ : 1 ≤ x) (Ϗ : x ≤ y)
    (ń0 : (1 / 4 : ℝ) ≤ s.re) (ϓ : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have ϒ : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at ń0
  have ύ (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (λ u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (Ĳ zero_lt_one (ϑ.trans ht.1)))
      ϒ).hasDerivWithinAt
  have ώ (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have ό : 0 < u := Ĳ zero_lt_one (ϑ.trans ht.1)
    have ϋ : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Č
      · exact ϑ.trans ht.1
      · linarith
    have ϊ : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact č (Ĳ zero_lt_one ϑ) ht.1 (by norm_num)
    rw [ē, norm_neg, ě ό]
    exact Ġ ϓ (ϋ.trans ϊ) (Ď ό.le _) (by positivity)
  have ϐ := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    ύ ώ (left_mem_Icc.mpr Ϗ) (right_mem_Icc.mpr Ϗ)
  rw [norm_sub_rev, Ē, Ę (sub_nonneg.mpr Ϗ)] at ϐ
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := ϐ
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring
def ś (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma ż {N : ℕ} [Ć N]
    (χ : Ā N) (ϗ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (Ϙ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖ņ χ k s‖ ≤ ś t N k := by
  have ϙ : N ≠ 1 := by
    intro h
    subst N
    exact ϗ (Subsingleton.elim _ _)
  rw [ï χ ϗ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Ļ
      intro j Ϝ
      by_cases ϕ : j = 0
      · subst j
        rw [χ.map_zero' ϙ]
        simp only [zero_mul, norm_zero]
        positivity
      · have Ϛ : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr ϕ
        have ϋ : 1 ≤ k * N + j.val := by omega
        have ϊ : k * N + j.val ≤ (k + 1) * N := by
          have ϒ := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have ό : (k + 1) * N - (k * N + j.val) ≤ N := by
          have ϒ := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have ύ : k + 1 ≤ k * N + j.val := by
          have ϖ := Ė N
          have ϛ : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k ϖ
          omega
        have ώ : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast ϋ
        have ϓ : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast ϊ
        have ϑ : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub ϊ]
          exact_mod_cast ό
        have ϔ : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast ύ
        have ϐ : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact č (by positivity) ϔ (by norm_num)
        have Ϗ := ļ3 t ώ ϓ
          (le_of_lt (ń0 t Ϙ))
          (ł9 t Ϙ)
        rw [ē]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            ă Ϗ (Ĕ _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact Ą
              (ă ϑ (by positivity)) (Ď (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact ă ϐ (by positivity)
    _ = ś t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [ś]
      ring
def ō {N : ℕ} [Ć N]
    (χ : Ā N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, ņ χ k s

lemma Ŭ (N : ℕ) :
    Summable (ś t N) := by
  have ϋ : Summable (λ n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have ϊ := (summable_nat_add_iff 1).mpr ϋ
  change Summable (λ k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact ϊ.mul_left ((4+|t|) * (N : ℝ) ^ 2)
lemma ä {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) :
    DifferentiableOn ℂ (ō χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (λ s ↦ ∑' k : ℕ, ņ χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (Ŭ t N)
    (λ k ↦ þ t χ ϊ k)
    (by exact Metric.isOpen_ball)
    (λ k s hs ↦ ż t χ ϊ k hs)
lemma Ť {N : ℕ} [Ć N]
    (χ : Ā N) (ϕ : N ≠ 1) {s : ℂ} (ϓ : 1 < s.re) :
    χ.LFunction s = ō χ s ∧ Summable (λ k ↦ ņ χ k s) := by
  have ϊ : (λ n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' ϕ
  have ό : Summable (λ n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ ϊ s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ ϓ
  have ϋ (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have Ϗ : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [Ϗ]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have ύ (j : ZMod N) :
      Summable (λ k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have ϐ : Function.Injective (λ k : ℕ ↦ j.val + N * k) := by
      intro a b ϑ
      exact Nat.mul_left_cancel (Ė N) (Nat.add_left_cancel ϑ)
    have h := ό.comp_injective ϐ
    exact h.congr (ϋ j)
  have ώ := Summable.tsum_finsetSum (s := Finset.univ)
    (λ j _hj ↦ ύ j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := Ċ χ ϓ
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ ϊ]
      congr 1
      funext n
      rw [Complex.cpow_neg, ė]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses ό N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j ϔ
      exact tsum_congr (ϋ j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using ώ.symm
    _ = ō χ s := rfl

  · classical
    have ϒ (S : Finset (ZMod N)) : Summable (λ k : ℕ ↦ ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S ϔ ih => simpa [Finset.sum_insert ϔ] using (ύ j).add ih
    exact ϒ _
lemma Ç {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) {s : ℂ}
    (ό : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = ō χ s := by
  have ώ : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (ĉ ϊ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have Ϗ : AnalyticOnNhd ℂ (ō χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (ä t χ ϊ).analyticOnNhd Metric.isOpen_ball
  have ϐ : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] ō χ := by
    have ύ : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [ύ] with z ϋ
    exact (Ť χ (by rintro rfl; exact ϊ (Subsingleton.elim _ _)) ϋ).1
  exact ώ.eqOn_of_preconnected_of_eventuallyEq Ϗ
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected ϐ heq ό
lemma ô (N : ℕ) [Ć N] :
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) ≤ 2 * (harmonic N : ℝ) := by
  calc
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) = ∑ i : Fin N, ((i.val : ℝ)⁻¹) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
      intro i
      change ((i.val : ℝ)⁻¹) = ((((ZMod.finEquiv N) i).val : ℝ)⁻¹)
      congr 2
      obtain _ | n := N
      · exact (NeZero.ne 0 rfl).elim
      · rfl
    _ ≤ ∑ i : Fin N, 2 * ((((i.val + 1 : ℕ) : ℝ))⁻¹) := by
      apply Ļ
      intro i Ϗ
      by_cases ύ : i.val = 0
      · simp [ύ]
      · have ϋ : (0 : ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero ύ
        have ϊ : (0 : ℝ) < i.val + 1 := by positivity
        rw [← one_div, ← ė]
        norm_num only [Nat.cast_add, Nat.cast_one]
        rw [div_le_div_iff₀ ϋ ϊ]
        norm_num
        have ό : i.val + 1 ≤ 2 * i.val := by omega
        exact_mod_cast ό
    _ = 2 * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_fin_eq_sum_range, harmonic, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro x ώ
      simp [Finset.mem_range.mp ώ]
lemma ł3 {s : ℂ} {x U : ℝ} (ύ : 1 ≤ x) (ϋ : x ≤ U)
    (h : (1-s.re)*Ă U ≤ 1) : ‖(x:ℂ)^(-s)‖ ≤ Real.exp 1 / x := by
  have ϊ : 0 < x := by linarith
  rw [ě ϊ, neg_re, le_div_iff₀ ϊ]
  nth_rw 2 [← Real.rpow_one x]
  rw [← ď ϊ]
  rw [Real.rpow_def_of_pos ϊ, Real.exp_le_exp]
  by_cases ό : 0 ≤ 1-s.re
  · nlinarith [ă (đ ϊ ϋ) ό]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ό) (Đ ύ)]
lemma first {N : ℕ} [Ć N] (χ : Ā N) (ϊ : N ≠ 1)
    {s : ℂ} {U : ℝ} (ύ : (N:ℝ) ≤ U) (h : (1-s.re)*Ă U ≤ 1) :
    ‖ņ χ 0 s‖ ≤ Real.exp 1 * (2*(1+Ă N)) := by
  simp only [ņ, zero_mul, zero_add]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : ZMod N, Real.exp 1 * (j.val : ℝ)⁻¹ := by
      apply Ļ; intro j _
      by_cases ό : j = 0
      · subst j; simp [χ.map_zero' ϊ]
      have ϋ : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero j).mpr ό)
      rw [ē]
      apply (į (Ĕ _) (χ.norm_le_one j)).trans
      simpa only [ofReal_natCast, ė] using ł3 (s:=s) (x:=(j.val:ℝ)) (by exact_mod_cast ϋ)
        ((show (j.val:ℝ) ≤ N by exact_mod_cast j.val_lt.le).trans ύ) h
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact (ô N).trans (by gcongr; exact harmonic_le_one_add_log N)
lemma ł4 {N : ℕ} [Ć N] (χ : Ā N)
    (k : ℕ) {s : ℂ} {U : ℝ} (ύ : ((k+2:ℕ):ℝ)*N ≤ U) (h : (1-s.re)*Ă U ≤ 1) :
    ‖ņ χ (k+1) s‖ ≤ Real.exp 1 / (k+1) := by
  have ϋ : 0 < ((k+1)*N) := Nat.mul_pos (by omega) (Ė N)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : ZMod N, Real.exp 1 / (((k+1)*N:ℕ):ℝ) := by
      apply Ļ; intro j _
      let n := (k+1)*N+j.val
      have ό : 1 ≤ n := by dsimp [n]; omega
      have ϊ : n ≤ (k+2)*N := by
        dsimp [n]
        have ώ := j.val_lt
        nlinarith
      rw [ē]; apply (į (Ĕ _) (χ.norm_le_one j)).trans
      change ‖(n:ℂ)^(-s)‖ ≤ _
      rw [← Ğ n]
      apply (ł3 (s:=s) (x:=(n:ℝ)) (by exact_mod_cast ό) ((show (n:ℝ) ≤ ((k+2:ℕ):ℝ)*N by exact_mod_cast ϊ).trans ύ) h).trans
      gcongr; first | exact_mod_cast ϋ | exact_mod_cast Nat.le_add_right ((k+1)*N) j.val
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [NeZero.ne N]
def Ľ9 : ℝ := ∑' i : ℕ, ((i+1:ℕ):ℝ)^(-9/8:ℝ)
lemma Ł3 : Summable (λ i : ℕ ↦ ((i+1:ℕ):ℝ)^(-9/8:ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))

lemma Ł4 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    {s : ℂ} (ό : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (K : ℕ) {U : ℝ} (Ϗ : ((K+2:ℕ):ℝ)*N ≤ U)
    (h : (1-s.re)*Ă U ≤ 1) (ϕ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖χ.LFunction s‖ ≤ Real.exp 1 * (2*(1+Ă N) + (1+Ă K)) + Ľ9 := by
  let f := λ i ↦ ‖ņ χ i s‖
  have ύ : Summable f := (Ŭ t N).of_nonneg_of_le
    (λ _ ↦ Ĕ _) (λ i ↦ ż t χ ϋ i ό)
  rw [Ç t χ ϋ ό, ō]
  apply (norm_tsum_le_tsum_norm ύ).trans
  change ∑' i, f i ≤ _
  rw [← ύ.sum_add_tsum_nat_add (K+1), Finset.sum_range_succ' f K]
  have ϊ := first χ (by rintro rfl; exact ϋ (Subsingleton.elim _ _)) (show (N:ℝ) ≤ U by apply le_trans _ Ϗ; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, ĕ (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have ϐ : ∑ i ∈ ę K, f (i+1) ≤ Real.exp 1 * (1+Ă K) := by
    calc
      _ ≤ ∑ i ∈ ę K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Ļ; intro i ϓ
        simpa only [ė, Nat.cast_add, Nat.cast_one] using ł4 χ i (s:=s) (U:=U) (by apply le_trans _ Ϗ; gcongr; exact (Finset.mem_range.mp ϓ).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have ώ : (∑' i : ℕ, f (i+(K+1))) ≤ Ľ9 := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff _).mpr ύ) Ł3
    intro i
    let y : ℝ := ((i+(K+1)+1:ℕ):ℝ)
    have ϑ : 0 < y := by dsimp [y]; positivity
    have ϒ : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ i+(K+1)+1)
    have ϖ : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have ϔ := ķ (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (ϕ.trans ϒ) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at ϔ
    apply (ż t χ ϋ _ ό).trans
    change (4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ ≤ y^(1/8:ℝ)*y^(-5/4:ℝ) := by gcongr
      _ = y^(-9/8:ℝ) := by rw [← ď ϑ]; norm_num
      _ ≤ _ := č (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ i+(K+1)+1)) (by norm_num)
  change f 0 ≤ _ at ϊ
  linarith
def Q (N : ℕ) (t : ℝ) := 2+(N:ℝ)*(2+|t|)
def C := 30*Real.exp 1 + |Ľ9|
lemma Ł2 {N : ℕ} [Ć N] : 4+|t| ≤ Q N t := by
  have ϊ : (1:ℝ) ≤ N := by exact_mod_cast Ė N
  unfold Q; nlinarith [Ą ϊ (show 0 ≤ 2+|t| by positivity)]
lemma ŀ0 {N : ℕ} [Ć N] : 1 ≤ Ă (Q N t) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith [Ł2 (N:=N) t, abs_nonneg t])]
  linarith [Real.exp_one_lt_d9, Ł2 (N:=N) t, abs_nonneg t]

lemma ŀ1 {N : ℕ} [Ć N] (χ : Ā N) (ϓ : χ ≠ 1)
    {s : ℂ} (ϐ : dist s (1+I*t) ≤ 1/(26*Ă (Q N t))) :
    ‖χ.LFunction s‖ ≤ C*Ă (Q N t) := by
  let A := Q N t
  have Ϙ : 4 ≤ A := by linarith [Ł2 (N:=N) t, abs_nonneg t]
  have ό : 1 ≤ Ă A := ŀ0 t
  have ϕ : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [ĕ (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have ϑ : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ϗ : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have ώ : (0:ℝ) < K := Ĳ (by positivity) ϑ
  have ϊ := đ ώ (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at ϊ
  have ύ := đ (show (0:ℝ) < N by exact_mod_cast Ė N) ϕ
  change dist s _ ≤ 1/(26*Ă A) at ϐ
  have Ϗ := (le_div_iff₀ (by positivity : 0 < 26*Ă A)).mp ϐ
  have ϔ : dist s (1+I*t) ≤ 1/26 := by nlinarith [ă ό (dist_nonneg (x:=s) (y:=1+I*t))]
  have ϖ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    have H := dist_triangle s (1+I*t) (2+I*t)
    rw [dist_add_right] at H; norm_num [dist_eq_norm] at H ϔ ⊢; linarith
  apply (Ł4 t χ ϓ ϖ K (U:=A^26) (by
    push_cast; rw [pow_succ A 25]; gcongr) (by
    dsimp [Ă]; rw [Real.log_pow]; have ϒ := abs_re_le_norm (s-(1+I*t))
    norm_num [sub_re, add_re, mul_re] at ϒ
    rw [dist_eq_norm] at Ϗ
    norm_num only [Nat.cast_ofNat]
    apply le_trans _ Ϗ
    apply Ą _ (by positivity)
    linarith [neg_le_abs (s.re-1)]) (by
    apply le_trans _ ϑ
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Ł2 t
      _ = _ := by ring)).trans
  change _ ≤ C*Ă A
  norm_num only [Nat.cast_ofNat] at ϊ
  unfold C; have ϋ := Real.exp_pos 1
  nlinarith [ă ύ ϋ.le, ă ϊ ϋ.le,
    ă ό (abs_nonneg Ľ9), le_abs_self Ľ9,
    ă ό ϋ.le]
lemma Ł6 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    {s : ℂ} (ώ : dist s (1+I*t) ≤ 1/(52*Ă (Q N t))) :
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Ă (Q N t))^2 := by
  have h := ŀ0 (N:=N) t
  let R := 1/(52*Ă (Q N t))
  have ό : 0 < R := by dsimp [R]; positivity
  have H := norm_deriv_le_of_forall_mem_sphere_norm_le (f:=χ.LFunction) (c:=s) ό
    (ĉ ϋ).diffContOnCl (C:=C*Ă (Q N t)) (by
      intro z ϊ; apply ŀ1 t χ ϋ
      apply (dist_triangle z s _).trans
      rw [mem_sphere_iff_norm] at ϊ
      rw [dist_eq_norm z s, ϊ]; change R+_ ≤ _
      have ύ : R+R = 1/(26*Ă (Q N t)) := by dsimp [R]; ring
      rw [← ύ]; gcongr)
  apply H.trans_eq; dsimp [R]; rw [div_div_eq_mul_div, div_one]; ring
def ŀ3 {N : ℕ} (χ : Ā N) [Ć N] : ℂ :=
  (∑ j : ZMod N, χ j) / N
lemma Ł9 {N : ℕ} [Ć N] (χ : Ā N) : ‖ŀ3 χ‖ ≤ 1 := by
  have ϊ : (0:ℝ) < N := by exact_mod_cast Ė N
  rw [ŀ3, ī, Complex.norm_natCast, div_le_iff₀ ϊ, one_mul]
  apply (norm_sum_le _ _).trans
  simpa using Ļ (s:=Finset.univ) (λ (j : ZMod N) _ ↦ χ.norm_le_one j)
def Ŀ6 (N k : ℕ) (s : ℂ) : ℂ :=
  (((k*N:ℕ):ℂ)^(-s+1))/(-s+1)
lemma Ń3 {N k : ℕ} (ϊ : 0 < k*N) {s : ℂ} (ϋ : 1 < s.re) :
    ‖Ŀ6 N k s‖ ≤ 1/‖-s+1‖ := by
  rw [Ŀ6,ī]; gcongr
  rw [← ofReal_natCast, ě (by exact_mod_cast ϊ)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ϊ); simp; linarith
lemma ł6 {N : ℕ} [Ć N] (χ : Ā N)
    {s : ℂ} (Ϗ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϔ : 1 < s.re) {k : ℕ} (ϒ : 1 ≤ k) :
    ‖ņ χ k s - ŀ3 χ * (Ŀ6 N (k+1) s - Ŀ6 N k s)‖ ≤
    2*(4+|t|)*(N:ℝ)^2*(k:ℝ)^(-5/4:ℝ) := by
  let a : ℝ := (k*N:ℕ)
  let b : ℝ := ((k+1)*N:ℕ)
  let F := λ x : ℝ ↦ (x:ℂ)^(-s)
  have ϋ : (k:ℝ) ≤ a := by dsimp [a]; exact_mod_cast (Nat.le_mul_of_pos_right k (Ė N))
  have ύ : (1:ℝ) ≤ k := by exact_mod_cast ϒ
  have ώ : b-a=N := by dsimp [a,b]; push_cast; ring
  have ϐ : (0:ℝ) < N := by exact_mod_cast Ė N
  have hab' : a ≤ b := by linarith
  have var (x : ℝ) (ϊ : x ∈ Icc a b) : ‖F x - F b‖ ≤ (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
    apply (ļ3 t (ύ.trans (ϋ.trans ϊ.1)) ϊ.2 (ń0 t Ϗ).le (ł9 t Ϗ)).trans
    apply Ġ (ă (by linarith [ϊ.1]) (by positivity))
      (č (by positivity) (ϋ.trans ϊ.1) (by norm_num)) (Ď (by linarith [ϊ.1]) _) (by positivity)
  let S := ∑ j : ZMod N, χ j
  have H1 : ‖ņ χ k s-S*F b‖ ≤ N*((4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) := by
    unfold ņ; dsimp only [S]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : ZMod N, (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
        apply Ļ; intro j _; rw [← mul_sub,ē]
        apply (į (Ĕ _) (χ.norm_le_one j)).trans
        simpa only [F,ofReal_natCast] using var ((k*N+j.val:ℕ):ℝ) (by
          change _ ≤ _ ∧ _ ≤ _; dsimp [a,b]; exact_mod_cast (show k*N ≤ k*N+j.val ∧ k*N+j.val ≤ (k+1)*N by have := j.val_lt; constructor <;> nlinarith))
      _ = _ := by simp
  have intF : IntervalIntegrable F MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x ϊ; apply (hasDerivAt_ofReal_cpow_const (x:=x) _ _).continuousAt.continuousWithinAt
    · rw [uIcc_of_le hab'] at ϊ; linarith [ϊ.1]
    · intro H; have H' := congrArg Complex.re H; simp at H'; linarith
  have H2 := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=λ x ↦ F b - F x) (C:=(4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) (by
    intro x ϊ; rw [uIoc_of_le hab'] at ϊ; rw [norm_sub_rev]; exact var _ ⟨ϊ.1.le,ϊ.2⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const intF, intervalIntegral.integral_const, ώ,ĸ ϐ] at H2
  have ϓ : (∫ x in a..b, F x) = Ŀ6 N (k+1) s - Ŀ6 N k s := by
    dsimp only [F]; rw [integral_cpow (Or.inr ⟨by intro H; have ό := congrArg Complex.re H; simp at ό; linarith, by rw [uIcc_of_le hab']; intro ό; linarith [ό.1]⟩),sub_div]; simp [Ŀ6,a,b]
  rw [ϓ, Complex.real_smul] at H2
  have he' : ŀ3 χ*(N:ℂ)=S := by dsimp [ŀ3,S]; field_simp [NeZero.ne N]
  calc
    _ = ‖(ņ χ k s-S*F b)+ŀ3 χ*((N:ℂ)*F b-(Ŀ6 N (k+1) s-Ŀ6 N k s))‖ := by congr 1; rw [← he']; ring
    _ ≤ _ := by apply (ĩ _ _).trans; rw [ē]; have ϑ := Ł9 χ; push_cast at H2; nlinarith [į (Ĕ ((N:ℂ)*F b-(Ŀ6 N (k+1) s-Ŀ6 N k s))) ϑ]
lemma Ł1 {N : ℕ} [Ć N] (χ : Ā N)
    {s : ℂ} (ώ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϊ : 1 < s.re) (K m : ℕ) (ϑ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖∑ i ∈ ę m, ņ χ (K+1+i) s‖ ≤ 2*Ľ9+2/‖-s+1‖ := by
  let p := λ i ↦ Ŀ6 N (K+1+i) s
  let f := λ i ↦ ņ χ (K+1+i) s
  let e := λ i ↦ f i-ŀ3 χ*(p (i+1)-p i)
  have err (i : ℕ) : ‖e i‖ ≤ 2*((i+1:ℕ):ℝ)^(-9/8:ℝ) := by
    let y : ℝ := ((K+1+i:ℕ):ℝ)
    have ό : 0 < y := by dsimp [y]; positivity
    have ύ : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ K+1+i)
    have ϒ : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have Ϗ := ķ (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (ϑ.trans ύ) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at Ϗ
    apply (ł6 t χ ώ ϊ (k:=K+1+i) (by omega)).trans
    change 2*(4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ = 2*(((4+|t|)*(N:ℝ)^2)*y^(-5/4:ℝ)) := by ring
      _ ≤ 2*(y^(1/8:ℝ)*y^(-5/4:ℝ)) := by gcongr
      _ = 2*y^(-9/8:ℝ) := by rw [← ď ό]; norm_num
      _ ≤ _ := ă (č (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ K+1+i)) (by norm_num)) (by norm_num)
  have ϐ : ‖∑ i ∈ ę m, e i‖ ≤ 2*Ľ9 := by
    apply (norm_sum_le _ _).trans; apply (Ļ (λ i _ ↦ err i)).trans
    rw [← Finset.mul_sum]; gcongr; exact Ł3.sum_le_tsum _ (by intros; positivity)
  have ϋ (i : ℕ) : ‖p i‖ ≤ 1/‖-s+1‖ := Ń3 (Nat.mul_pos (by omega) (Ė N)) ϊ
  have H : ‖ŀ3 χ*(p m-p 0)‖ ≤ 2/‖-s+1‖ := by
    rw [ē]; apply (į (Ĕ _) (Ł9 χ)).trans
    apply (Ī _ _).trans
    apply (add_le_add (ϋ m) (ϋ 0)).trans_eq; ring
  have eqn : ∑ i ∈ ę m, e i = ∑ i ∈ ę m, f i-ŀ3 χ*(p m-p 0) := by
    dsimp only [e]; rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_range_sub]
  change ‖∑ i ∈ ę m, f i‖ ≤ _
  rw [← sub_add_cancel (∑ i ∈ ę m, f i) (ŀ3 χ*(p m-p 0)), ← eqn]
  exact (ĩ _ _).trans (add_le_add ϐ H)
lemma Ł5 {N : ℕ} [Ć N] (χ : Ā N) (ώ : N ≠ 1)
    {s : ℂ} (ϗ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϑ : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 2*C*Ă (Q N t) + 2/‖-s+1‖ := by
  let A := Q N t
  have ϝ : 4 ≤ A := by linarith [Ł2 (N:=N) t, abs_nonneg t]
  have ϔ : 1 ≤ Ă A := ŀ0 t
  have ϙ : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [ĕ (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have ϒ : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ϛ : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have ϐ : (0:ℝ) < K := Ĳ (by positivity) ϒ
  have ό := đ ϐ (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at ό
  have Ϗ := đ (show (0:ℝ) < N by exact_mod_cast Ė N) ϙ
  let U := A^26
  have ϕ : ((K+2:ℕ):ℝ)*N ≤ U := by dsimp [U]; push_cast; rw [pow_succ A 25]; gcongr
  have h : (1-s.re)*Ă U ≤ 1 := by
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Đ (one_le_pow₀ (by linarith)))) (by norm_num)
  let f := λ k ↦ ‖ņ χ k s‖
  have ϊ := first χ ώ (show (N:ℝ) ≤ U by apply le_trans _ ϕ; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, ĕ (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have ϖ : ∑ i ∈ ę K, f (i+1) ≤ Real.exp 1 * (1+Ă K) := by
    calc
      _ ≤ ∑ i ∈ ę K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Ļ; intro i Ϙ
        simpa only [ė, Nat.cast_add, Nat.cast_one] using ł4 χ i (s:=s) (U:=U) (by apply le_trans _ ϕ; gcongr; exact (Finset.mem_range.mp Ϙ).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have Ϛ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K := by
    apply le_trans _ ϒ
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Ł2 t
      _ = _ := by ring
  obtain ⟨ύ,ϓ⟩ := Ť χ ώ ϑ
  rw [ύ,ō,← ϓ.sum_add_tsum_nat_add (K+1)]
  apply (ĩ _ _).trans
  have ϋ := norm_sum_le (ę (K+1)) (λ i ↦ ņ χ i s)
  change _ ≤ ∑ i ∈ ę (K+1), f i at ϋ
  rw [Finset.sum_range_succ' f K] at ϋ; change f 0 ≤ _ at ϊ
  have H := ((summable_nat_add_iff (K+1)).mpr ϓ).tendsto_sum_tsum_nat.norm
  have Ϝ := le_of_tendsto H (Ĝ (λ m ↦ by simpa only [Nat.add_comm _ (K+1)] using Ł1 t χ ϗ ϑ K m Ϛ))
  change _ ≤ 2*C*Ă A + _
  have HC : Real.exp 1 * (2*(1+Ă N)+(1+Ă K)) + 2*Ľ9 ≤ 2*C*Ă A := by
    norm_num only [Nat.cast_ofNat] at ό
    unfold C; have ύ := Real.exp_pos 1
    nlinarith [ă Ϗ ύ.le, ă ό ύ.le,
      ă ϔ (abs_nonneg Ľ9), le_abs_self Ľ9,
      ă ϔ ύ.le]
  linarith
lemma Ń4 {N : ℕ} [Ć N] (χ : Ā N) (ώ : χ ≠ 1)
    {x : ℝ} (ϓ : 0 < x) (ϒ : x ≤ 1) (ϋ : t ≠ 0) :
    ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ 2*C*Ă (Q N (2*t)) + 1/|t| := by
  let s : ℂ := 1+x+2*I*t
  have ϑ : N ≠ 1 := by rintro rfl; exact ώ (Subsingleton.elim _ _)
  have ύ : 1 < s.re := by dsimp [s]; norm_num [add_re,mul_re,mul_im]; linarith
  have ό : s ∈ ball (2+I*(2*t:ℝ):ℂ) (7/4:ℝ) := by
    rw [mem_ball,dist_eq_norm]; have eqn : s-(2+I*(2*t:ℝ)) = ((x-1:ℝ):ℂ) := by dsimp [s]; push_cast; ring
    rw [eqn,norm_real,Ē,abs_of_nonpos (by linarith)]; linarith
  apply (Ł5 (2*t) (χ^2) ϑ ό ύ).trans; apply add_le_add le_rfl
  have ϐ := abs_im_le_norm (-s+1)
  have Ϗ : (-s+1).im = -(2*t) := by dsimp [s]; norm_num [add_im,mul_im,mul_re]
  rw [Ϗ, abs_neg,abs_mul,ĸ (by norm_num : (0:ℝ)<2)] at ϐ
  have ϊ := abs_pos.mpr ϋ
  exact (div_le_div_iff₀ (by linarith : 0 < ‖-s+1‖) ϊ).mpr (by linarith)
lemma Ń6 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    (s : ℂ) (ϊ : |s.re-1| ≤ 1/(52*Ă (Q N s.im))) :
    ‖χ.LFunction s‖ ≤ C*Ă (Q N s.im) ∧
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Ă (Q N s.im))^2 := by
  have e : dist s (1+I*s.im) = |s.re-1| := by
    rw [dist_eq_norm]; have ό : s-(1+I*s.im) = ((s.re-1:ℝ):ℂ) := by apply Complex.ext <;> simp [mul_re,mul_im]
    rw [ό,norm_real,Ē]
  rw [← e] at ϊ
  refine ⟨ŀ1 s.im χ ϋ (ϊ.trans ?_),Ł6 s.im χ ϋ ϊ⟩
  have := ŀ0 (N:=N) s.im
  apply ı (by positivity); linarith

end H
end

section
open Filter LSeries Metric Set Topology ArithmeticFunction
open scoped ComplexOrder
namespace S


def ľ : Ā 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma Š : ľ ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

lemma ŗ : ľ ≠ 1 := by
  rw [ľ, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  intro ώ
  have ϊ := congrArg (λ chi : MulChar (ZMod 4) ℤ ↦ chi (3 : ℕ)) ώ
  have ό : ZMod.χ₄ (3 : ℕ) = -1 :=
    ZMod.χ₄_nat_three_mod_four (by norm_num)
  rw [ό] at ϊ
  have ύ : IsUnit (3 : ZMod 4) := by decide
  have ϋ : (1 : MulChar (ZMod 4) ℤ) ((3 : ℕ) : ZMod 4) = 1 :=
    MulChar.one_apply ύ
  rw [ϋ] at ϊ
  norm_num at ϊ
lemma î {N : ℕ} [Ć N]
    (ϋ : Ā N) (ϊ : ϋ ≠ 1) : 3 ≤ N := by
  by_contra hN
  have ό : N ≤ 2 := by omega
  interval_cases N
  · exact (NeZero.ne 0) rfl
  · exact ϊ (Subsingleton.elim _ _)
  · apply ϊ
    ext x
    have ύ : x = 1 := Subsingleton.elim _ _
    subst x
    simp
lemma Ű {N : ℕ} [Ć N]
    (ϋ : Ā N) (ό : ϋ ≠ 1) :
    ϋ.primitiveCharacter ≠ 1 := by
  intro ϊ
  apply ό
  rw [← ϋ.changeLevel_primitiveCharacter, ϊ]
  simp
lemma Ž {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϋ : ϊ ^ 2 = 1) :
    ϊ.primitiveCharacter ^ 2 = 1 := by
  apply DirichletCharacter.changeLevel_injective ϊ.conductor_dvd_level
  rw [map_pow, ϊ.changeLevel_primitiveCharacter, ϋ, map_one]
lemma ļ8 {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϋ : ϊ ≠ 1) :
    3 ≤ ϊ.conductor := by
  let _ : Ć ϊ.conductor := ⟨ϊ.conductor_ne_zero⟩
  exact î ϊ.primitiveCharacter
    (Ű ϊ ϋ)
lemma ŧ :
    DirichletCharacter.IsPrimitive ľ := by
  rw [DirichletCharacter.IsPrimitive]
  have ό := ļ8 ľ
    ŗ
  have ϊ := ľ.conductor_dvd_level
  have ϋ : ľ.conductor ≤ 4 :=
    Nat.le_of_dvd (by norm_num) ϊ
  interval_cases ľ.conductor
  · norm_num at ϊ
  · rfl
lemma ó {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1) :
    ą ύ ό ^ 2 = 1 := by
  change (Ħ (Nat.dvd_lcm_left N M) ύ *
      Ħ (Nat.dvd_lcm_right N M) ό) ^ 2 = 1
  rw [mul_pow, ← map_pow, ϋ, map_one, ← map_pow, ϊ, map_one, one_mul]
lemma ŵ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϋ : Ā M)
    (ϐ : DirichletCharacter.IsPrimitive ό)
    (ώ : DirichletCharacter.IsPrimitive ϋ) (ϑ : N ≠ M) :
    ą ό ϋ ≠ 1 := by
  intro ύ
  change Ħ (Nat.dvd_lcm_left N M) ό *
      Ħ (Nat.dvd_lcm_right N M) ϋ = 1 at ύ
  have Ϗ : Ħ (Nat.dvd_lcm_left N M) ό =
      (Ħ (Nat.dvd_lcm_right N M) ϋ)⁻¹ :=
    eq_inv_of_mul_eq_one_left ύ
  have ϊ := congrArg DirichletCharacter.conductor Ϗ
  rw [DirichletCharacter.conductor_changeLevel,
    DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel,
    ϐ, ώ] at ϊ
  exact ϑ ϊ
lemma ŝ {N : ℕ} (χ : Ā N)
    (ϊ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr ϊ n
def Ì {N : ℕ} [Ć N]
    (ϊ : Ā N) (s : ℝ) : ℂ :=
  ∏ p ∈ N.primeFactors,
    (1 - ϊ.primitiveCharacter p * (p : ℂ) ^ (-(s : ℂ)))
lemma Ľ3 {N : ℕ} [Ć N]
    (ώ : Ā N) (ϋ : ώ ^ 2 = 1)
    {s : ℝ} (ϑ : 0 < s) : 0 < Ì ώ s := by
  rw [Ì]
  apply Finset.prod_pos
  intro p ϒ
  have ύ : p.Prime := Nat.prime_of_mem_primeFactors ϒ
  have ϐ : (1 : ℝ) < p := by exact_mod_cast ύ.one_lt
  have ϊ : (0 : ℝ) ≤ p := by positivity
  have Ϗ : 0 < (p : ℝ) ^ (-s) := ċ (by positivity) _
  have ό : (p : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg ϐ (neg_neg_of_pos ϑ)
  rcases ŝ ώ.primitiveCharacter
      (Ž ώ ϋ) p with hzero | hone | hneg
  · simp [hzero]
  · rw [hone, one_mul, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ p, ← Complex.ofReal_cpow ϊ (-s),
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_lt_real.mpr (sub_pos.mpr ό)
  · rw [hneg, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ p, ← Complex.ofReal_cpow ϊ (-s)]
    convert Complex.zero_lt_real.mpr (show 0 < 1 + (p : ℝ) ^ (-s) by positivity) using 1
    norm_num [Complex.ofReal_add]
lemma ë {N : ℕ} [Ć N]
    (ϊ : Ā N) [Ć ϊ.conductor]
    (ύ : ϊ ≠ 1) {s : ℝ} :
    ϊ.LFunction s =
      ϊ.primitiveCharacter.LFunction s * Ì ϊ s := by
  have ό := Ű ϊ ύ
  have ϋ := DirichletCharacter.LFunction_changeLevel ϊ.conductor_dvd_level
    ϊ.primitiveCharacter (s := (s : ℂ)) (.inl ό)
  rw [ϊ.changeLevel_primitiveCharacter] at ϋ
  exact ϋ
lemma Ũ {N : ℕ} [Ć N]
    (ϊ : Ā N) (ώ : ϊ ^ 2 = 1)
    {x : ℝ} (Ϗ : 1 < x) : (ϊ.LFunction x).im = 0 := by
  rw [Ċ ϊ (by simpa using Ϗ)]
  rw [LSeries, Complex.im_tsum (ϊ.LSeriesSummable_of_one_lt_re (by simpa using Ϗ))]
  convert tsum_zero with n
  rcases eq_or_ne n 0 with rfl | ϐ
  · simp
  · rw [LSeries.term_of_ne_zero ϐ]
    rcases ŝ ϊ ώ n with ϋ | ό | ύ
    · simp [ϋ]
    · rw [ό, ← Ğ, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
    · rw [ύ, ← Ğ, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
lemma Ů {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϑ : ϊ ^ 2 = 1) (ϋ : ϊ ≠ 1) :
    (ϊ.LFunction 1).im = 0 := by
  let f : ℝ → ℝ := λ x ↦ (ϊ.LFunction x).im
  have Ϗ : ContinuousAt ϊ.LFunction (1 : ℂ) :=
    (ϊ.differentiableAt_LFunction 1 (.inr ϋ)).continuousAt
  have ώ : ContinuousAt (λ x : ℝ ↦ ϊ.LFunction x) 1 :=
    Ϗ.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  have ύ : ContinuousAt f 1 :=
    Complex.continuous_im.continuousAt.comp' ώ
  have ό : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds (f 1)) :=
    ύ.mono_left inf_le_left
  have ϐ : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x ϒ
    exact (Ũ ϊ ϑ ϒ).symm
  exact tendsto_nhds_unique ό ϐ
lemma Ţ {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϖ : ϊ ^ 2 = 1) (ϋ : ϊ ≠ 1) :
    0 < (ϊ.LFunction 1).re := by
  have ϛ : LSeries.abscissaOfAbsConv (ϊ ·) < ⊤ := by
    rw [DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne N) ϊ]
    exact EReal.coe_lt_top 1
  have ϑ : Tendsto (λ x : ℝ ↦ LSeries (ϊ ·) x) atTop (nhds 1) := by
    simpa using LSeries.tendsto_atTop ϛ
  have ϡ : Tendsto (λ x : ℝ ↦ ϊ.LFunction x) atTop (nhds 1) := by
    apply ϑ.congr'
    filter_upwards [eventually_gt_atTop 1] with x Ϡ
    exact (Ċ ϊ (by simpa using Ϡ)).symm
  have Ϝ : Tendsto (λ x : ℝ ↦ (ϊ.LFunction x).re) atTop (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp ϡ using 1 <;>
      simp [Function.comp_def]
  have ό : ∀ᶠ x : ℝ in atTop, 0 < (ϊ.LFunction x).re :=
    Ϝ (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X, ϗ, Ϙ⟩ :=
    (ό.and (eventually_gt_atTop (a := (1 : ℝ)))).exists
  by_contra hnot
  have Ϗ := Ů ϊ ϖ ϋ
  have ώ : (ϊ.LFunction 1).re ≠ 0 := by
    intro ϒ
    apply ϊ.LFunction_apply_one_ne_zero ϋ
    apply Complex.ext
    · simpa using ϒ
    · simpa using Ϗ
  have ύ : (ϊ.LFunction 1).re < 0 :=
    lt_of_le_of_ne (le_of_not_gt hnot) ώ
  let f : ℝ → ℝ := λ x ↦ (ϊ.LFunction x).re
  have ϓ : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ϕ : ContinuousAt ϊ.LFunction (x : ℂ) :=
      (ϊ.differentiable_LFunction ϋ).continuous.continuousAt
    have ϔ : ContinuousAt (λ y : ℝ ↦ ϊ.LFunction y) x :=
      ϕ.comp_of_eq Complex.continuous_ofReal.continuousAt rfl
    exact Complex.continuous_re.continuousAt.comp' ϔ
  have ϐ : 0 ∈ Icc (f 1) (f X) := ⟨ύ.le, ϗ.le⟩
  obtain ⟨y, ϟ, ϝ⟩ := intermediate_value_Icc Ϙ.le ϓ.continuousOn ϐ
  have Ϛ : (ϊ.LFunction y).im = 0 := by
    rcases ϟ.1.eq_or_lt with rfl | ϙ
    · exact Ϗ
    · exact Ũ ϊ ϖ ϙ
  have Ϟ : ϊ.LFunction y = 0 := by
    apply Complex.ext
    · simpa [f] using ϝ
    · simpa using Ϛ
  exact ϊ.LFunction_ne_zero_of_one_le_re (.inl ϋ) (by simpa using ϟ.1) Ϟ
lemma ù {N : ℕ} [Ć N]
    (ϋ : Ā N) (ό : ϋ ^ 2 = 1) (ϊ : ϋ ≠ 1) :
    ‖ϋ.LFunction 1‖ = (ϋ.LFunction 1).re := by
  have ώ := Ů ϋ ό ϊ
  have ύ := Ţ ϋ ό ϊ
  rw [Complex.norm_def, Complex.normSq_apply, ώ]
  norm_num [← pow_two, Real.sqrt_sq_eq_abs, ĸ ύ]
abbrev ű (N : ℕ) :=
  Σ M : Fin (N + 1), Ā M.val

def ů (ϊ : ℝ) {N : ℕ}
    (entry : ű N) : ℝ := by
  classical
  exact if hlevel : 0 < entry.1.val then
      let _ : Ć entry.1.val := ⟨hlevel.ne'⟩
      if hquadratic : entry.2 ^ 2 = 1 ∧ Ne entry.2 1 then
        (entry.2.LFunction 1).re * (entry.1.val : ℝ) ^ ϊ
      else
        1
    else
      1
lemma Ŀ8 (ϊ : ℝ) {N : ℕ}
    (entry : ű N) :
    0 < ů ϊ entry := by
  classical
  rw [ů]
  split
  · next hlevel =>
      let _ : Ć entry.1.val := ⟨hlevel.ne'⟩
      split
      · next hquadratic =>
          have ϋ : (0 : ℝ) < (entry.1.val : ℕ) := by
            exact_mod_cast hlevel
          exact mul_pos
            (Ţ entry.2 hquadratic.1 hquadratic.2)
            (ċ ϋ ϊ)
      · norm_num
  · norm_num
def Ş (ϊ : ℝ) (N : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (ű N)).image
    (ů ϊ)
lemma ß (ϊ : ℝ) (N : ℕ) :
    (Ş ϊ N).Nonempty := by
  classical
  unfold Ş
  exact Finset.image_nonempty.mpr Finset.univ_nonempty
def ş (ϊ : ℝ) (N : ℕ) : ℝ :=
  (Ş ϊ N).min' (ß ϊ N)
lemma ľ6 (ϊ : ℝ) (N : ℕ) :
    0 < ş ϊ N := by
  classical
  have ό := Finset.min'_mem (Ş ϊ N)
    (ß ϊ N)
  unfold Ş at ό
  obtain ⟨entry, _, ϋ⟩ := Finset.mem_image.mp ό
  unfold ş
  unfold Ş
  rw [← ϋ]
  exact Ŀ8 ϊ entry
lemma Ľ1 {ϊ : ℝ} {N M : ℕ}
    [Ć M] (ϖ : M ≤ N) (ϗ : 3 ≤ M)
    (Ϗ : Ā M) (ώ : Ϗ ^ 2 = 1)
    (ϕ : Ne Ϗ 1) :
    ş ϊ N * (M : ℝ) ^ (-ϊ) ≤
      (Ϗ.LFunction 1).re := by
  classical
  let ό : Fin (N + 1) := ⟨M, Nat.lt_succ_of_le ϖ⟩
  let entry : ű N := ⟨ό, Ϗ⟩
  have ϓ : 0 < ό.val := by
    dsimp [ό]
    omega
  have ύ : ů ϊ entry =
      (Ϗ.LFunction 1).re * (M : ℝ) ^ ϊ := by
    rw [ů]
    simp [entry, ό, ϓ, ώ, ϕ]
  have ϐ : ů ϊ entry ∈ Ş ϊ N := by
    rw [Ş]
    exact Finset.mem_image.mpr ⟨entry, Finset.mem_univ _, rfl⟩
  have ϋ : ş ϊ N ≤ ů ϊ entry := by
    exact Finset.min'_le _ _ ϐ
  rw [ύ] at ϋ
  have ϑ : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ϔ : (0 : ℝ) < M := by exact_mod_cast Ė M
  have ϒ := Ą ϋ
    (Ď ϑ (-ϊ))
  calc
    ş ϊ N * (M : ℝ) ^ (-ϊ) ≤
        ((Ϗ.LFunction 1).re * (M : ℝ) ^ ϊ) *
          (M : ℝ) ^ (-ϊ) := ϒ
    _ = (Ϗ.LFunction 1).re := by
      rw [mul_assoc, ← ď ϔ]
      norm_num
def Í (ϊ : ℝ) (D : ℕ) : ℝ :=
  max (7 / 8) (1 - ϊ / (2 * ((D : ℝ) + 1)))
lemma í (ϊ : ℝ) (D : ℕ) :
    7 / 8 ≤ Í ϊ D :=
  le_max_left _ _
lemma Ľ8 {ϊ : ℝ} (ό : 0 < ϊ)
    (D : ℕ) : Í ϊ D < 1 := by
  apply max_lt
  · norm_num
  · have ϋ : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have : 0 < ϊ / (2 * ((D : ℝ) + 1)) := div_pos ό ϋ
    linarith
lemma ľ3 {ϊ s : ℝ} (ϋ : 0 < ϊ)
    (D : ℕ) (ϓ : Í ϊ D ≤ s) :
    (D : ℝ) * (1 - s) + ϊ / 2 ≤ ϊ := by
  have ό : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have ώ : 0 < (D : ℝ) + 1 := by positivity
  have ϒ : 1 - ϊ / (2 * ((D : ℝ) + 1)) ≤ s :=
    (le_max_right (7 / 8) (1 - ϊ / (2 * ((D : ℝ) + 1)))).trans ϓ
  have Ϗ : 1 - s ≤ ϊ / (2 * ((D : ℝ) + 1)) := by linarith
  have ϐ : (D : ℝ) * (1 - s) ≤
      (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) :=
    ă Ϗ ό
  have ύ : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 :=
    (div_le_one ώ).2 (by linarith)
  have ϑ : (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) ≤ ϊ / 2 := by
    calc
      (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) =
          (ϊ / 2) * ((D : ℝ) / ((D : ℝ) + 1)) := by
        field_simp
      _ ≤ ϊ / 2 :=
        İ (div_nonneg ϋ.le zero_le_two) ύ
  linarith
def Ŝ : Set ℂ := sphere 2 (3 / 2 : ℝ)

lemma š {s : ℂ}
    (ύ : s ∈ Ŝ) : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
  have ϋ : dist s (2 : ℂ) = (3 / 2 : ℝ) := by
    simpa only [Ŝ, mem_sphere] using ύ
  have ϊ : dist s (2 : ℂ) ≤ dist s (1 : ℂ) + dist (1 : ℂ) (2 : ℂ) :=
    dist_triangle _ _ _
  rw [ϋ] at ϊ
  simp only [Complex.dist_eq] at ϊ
  norm_num at ϊ
  have ό : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  try rw [ό] at ϊ
  linarith
lemma å {s : ℂ} (ϋ : s ∈ Ŝ) : s ≠ 1 := by
  intro h
  subst s
  have ϊ := š ϋ
  norm_num at ϊ
def Ō : Set ℂ := ball 2 (7 / 4 : ℝ)

lemma Ü :
    ∀ {s : ℂ}, s ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ) → s ∈ Ō := by
  intro s ϊ
  rw [Metric.mem_sphere] at ϊ
  rw [Ō, mem_ball, ϊ]
  norm_num
abbrev Ö {N : ℕ} [Ć N] := @H.ņ N _
abbrev ÿ {N : ℕ} [Ć N] := @H.ō N _
abbrev Ż (N k : ℕ) : ℝ := H.ś 0 N k

lemma Ë (N : ℕ) :
    Summable (Ż N) := H.Ŭ 0 N

lemma Ñ {N : ℕ} [Ć N] (χ : Ā N) (ϊ : χ ≠ 1)
    (k : ℕ) {s : ℂ} (ϋ : s ∈ Ō) :
    ‖Ö χ k s‖ ≤ Ż N k :=
  H.ż 0 χ ϊ k (by simpa [Ō] using ϋ)
lemma Æ {N : ℕ} [Ć N] (χ : Ā N)
    (ϊ : χ ≠ 1) {s : ℂ} (ϋ : s ∈ Ō) :
    χ.LFunction s = ÿ χ s :=
  H.Ç 0 χ ϊ (by simpa [Ō] using ϋ)
def ł : ℝ := 3 * H.C

lemma ų : 0 < ł := by
  unfold ł H.C
  have := Real.exp_pos 1
  have := abs_nonneg H.Ľ9
  linarith

lemma æ {N : ℕ} [Ć N]
    (χ : Ā N) (ό : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ ł * (1 + Ă N) := by
  have ϐ := H.ŀ1 0 χ ό (s := 1) (by
    simp only [Complex.ofReal_zero, mul_zero, add_zero, dist_self]
    have := H.ŀ0 (N := N) 0
    positivity)
  have ώ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have ύ : H.Q N 0 ≤ 4 * N := by unfold H.Q; simp; linarith
  have ϊ : Ă (H.Q N 0) ≤ 3 * (1 + Ă N) := by
    have ϋ := đ (by unfold H.Q; positivity) ύ
    rw [ĺ (by norm_num) (by positivity)] at ϋ
    have ϑ : Ă 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
    linarith [Đ ώ]
  have Ϗ : 0 ≤ H.C := by unfold H.C; positivity
  calc ‖χ.LFunction 1‖ ≤ H.C * Ă (H.Q N 0) := ϐ
    _ ≤ H.C * (3 * (1 + Ă N)) := ă ϊ Ϗ
    _ = ł * (1 + Ă N) := by unfold ł; ring
def Ľ : ℝ :=
  1 + ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma Â : 0 < Ľ := by
  have ϊ : 0 ≤ ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) :=
    tsum_nonneg λ k ↦ by positivity
  unfold Ľ; linarith
lemma Ŏ {N : ℕ} [Ć N]
    (χ : Ā N) (ό : χ ≠ 1) {s : ℂ} (ύ : s ∈ Ō) :
    ‖χ.LFunction s‖ ≤ Ľ * (N : ℝ) ^ 2 := by
  rw [Æ χ ό ύ]
  have ϊ := Ë N
  have ϋ : Summable (λ k : ℕ ↦ ‖Ö χ k s‖) :=
    ϊ.of_nonneg_of_le (λ _ ↦ Ĕ _) (λ k ↦ Ñ χ ό k ύ)
  refine (norm_tsum_le_tsum_norm ϋ).trans ((ϋ.tsum_le_tsum (λ k ↦ Ñ χ ό k ύ) ϊ).trans ?_)
  have heq : (∑' k : ℕ, Ż N k) =
      (N : ℝ) ^ 2 * ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr λ k ↦ ?_
    unfold Ż H.ś
    simp only [abs_zero, add_zero]; ring
  rw [heq]
  have ώ : (∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) ≤ Ľ := by
    unfold Ľ; linarith
  calc _ ≤ (N : ℝ) ^ 2 * Ľ := ă ώ (by positivity)
    _ = Ľ * (N : ℝ) ^ 2 := mul_comm _ _
lemma ž {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ Ľ * (N : ℝ) ^ 2 :=
  Ŏ χ ϊ (by rw [Ō, mem_ball]; norm_num [Complex.dist_eq])
lemma ŕ (f g : Ĩ ℂ)
    {p r : ℕ} (ϊ : p.Prime) :
    (f * g) (p ^ r) = ∑ i ∈ ę (r + 1), f (p ^ i) * g (p ^ (r - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (λ x y ↦ f x * g y),
    Nat.sum_divisors_prime_pow ϊ]
  apply Finset.sum_congr rfl
  intro i ϋ
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp ϋ)) ϊ.pos]
def ń {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) : Ĩ ℂ :=
  ć λ n ↦ χ n * ψ n

lemma è (f : ℕ → ℂ) {n : ℕ} (ϊ : n ≠ 0) :
    ć f n = f n := by
  simp [toArithmeticFunction, ϊ]
lemma Ý {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    (ń χ ψ).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, λ {m n} hm hn _ ↦ ?_⟩
  · simp [ń, toArithmeticFunction]
  · simp [ń, toArithmeticFunction, hm, hn, map_mul]
    ring

lemma ľ1 {p i : ℕ} (ϊ : p.Prime) :
    (ArithmeticFunction.zeta : Ĩ ℂ) (p ^ i) = 1 := by
  simp [ϊ.ne_zero]
lemma Ŵ {N : ℕ} (χ : Ā N)
    {p i : ℕ} (ϊ : p.Prime) :
    ć (χ ·) (p ^ i) = (χ p) ^ i := by
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero i ϊ.ne_zero), Nat.cast_pow,
    map_pow]
lemma Å {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p i : ℕ} (ϋ : p.Prime) :
    ń χ ψ (p ^ i) = (χ p * ψ p) ^ i := by
  have ϊ : p ^ i ≠ 0 := pow_ne_zero i ϋ.ne_zero
  rw [ń, è _ ϊ]
  simp only [Nat.cast_pow, map_pow, mul_pow]
def Ŀ {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) : Ĩ ℂ :=
  ArithmeticFunction.zeta * ć (χ ·) * ć (ψ ·) *
    ń χ ψ

lemma ŭ {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    (Ŀ χ ψ).IsMultiplicative := by
  exact (((isMultiplicative_zeta.natCast.mul χ.isMultiplicative_toArithmeticFunction).mul
    ψ.isMultiplicative_toArithmeticFunction).mul (Ý χ ψ))

lemma ö {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ =
      ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (χ ·)) *
        (ć (ψ ·) * ń χ ψ) := by
  rw [Ŀ, mul_assoc]

lemma Ź {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ =
      ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (ψ ·)) *
        (ć (χ ·) * ń χ ψ) := by
  rw [Ŀ]
  ring

def Ń (a b : ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ ę (r + 1), a ^ i * b ^ (r - i)

lemma Ő
    (f g : Ĩ ℂ) (a b : ℂ) {p r : ℕ} (ϊ : p.Prime)
    (ό : ∀ i : ℕ, f (p ^ i) = a ^ i) (ϋ : ∀ i : ℕ, g (p ^ i) = b ^ i) :
    (f * g) (p ^ r) = Ń a b r := by
  rw [ŕ f g ϊ, Ń]
  apply Finset.sum_congr rfl
  intro i _
  rw [ό, ϋ]
lemma ç (a b : ℂ) (r : ℕ) :
    Ń a b r = Ń b a r := by
  simpa [Ń] using (Commute.all a b).geom_sum₂_comm (r + 1)

lemma ê (b : ℂ) (r : ℕ) :
    Ń 1 b r = ∑ i ∈ ę (r + 1), b ^ i := by
  calc
    Ń 1 b r = Ń b 1 r :=
      ç 1 b r
    _ = ∑ i ∈ ę (r + 1), b ^ i := by
      simp [Ń]

lemma Ŋ (b : ℂ)
    (ϊ : b = 0 ∨ b = 1 ∨ b = -1) (r : ℕ) :
    0 ≤ Ń 1 b r := by
  rw [ê]
  rcases ϊ with rfl | rfl | rfl
  · simp [zero_geom_sum]
  · simp only [one_geom_sum]
    exact_mod_cast Nat.zero_le (r + 1)
  · rw [neg_one_geom_sum]
    split_ifs <;> simp
lemma é (a : ℂ)
    (ϊ : a = 0 ∨ a = 1 ∨ a = -1) (r : ℕ) :
    0 ≤ Ń a 1 r := by
  rw [ç]
  exact Ŋ a ϊ r
lemma ſ (r : ℕ) :
    0 ≤ Ń 0 0 r := by
  cases r with
  | zero => simp [Ń]
  | succ r =>
      rw [Ń]
      apply Finset.sum_nonneg
      intro i ϋ
      rcases eq_or_ne i 0 with rfl | ϊ
      · simp
      · simp [zero_pow ϊ]
lemma ŷ {N : ℕ} (χ : Ā N)
    {p r : ℕ} (ϊ : p.Prime) :
    ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (χ ·))
        (p ^ r) = Ń 1 (χ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ by simpa using ľ1 ϊ)
    (λ _ ↦ Ŵ χ ϊ)
lemma Ù {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p r : ℕ} (ϊ : p.Prime) :
    (ć (χ ·) * ń χ ψ) (p ^ r) =
      Ń (χ p) (χ p * ψ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ Ŵ χ ϊ)
    (λ _ ↦ Å χ ψ ϊ)
lemma ò {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p r : ℕ} (ϊ : p.Prime) :
    (ć (ψ ·) * ń χ ψ) (p ^ r) =
      Ń (ψ p) (χ p * ψ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ Ŵ ψ ϊ)
    (λ _ ↦ Å χ ψ ϊ)
lemma Ú {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    (Ϗ : χ ^ 2 = 1) (ύ : ψ ^ 2 = 1) {p r : ℕ} (ό : p.Prime) :
    0 ≤ Ŀ χ ψ (p ^ r) := by
  rcases ŝ χ Ϗ p with ϊ | ϊ | ϊ
  · rw [Ź,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ ψ ό]
      exact Ŋ _ (ŝ ψ ύ p) i
    · rw [Ù χ ψ ό, ϊ, zero_mul]
      exact ſ (r - i)
  · rw [Ź,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ ψ ό]
      exact Ŋ _ (ŝ ψ ύ p) i
    · rw [Ù χ ψ ό, ϊ, one_mul]
      exact Ŋ _ (ŝ ψ ύ p) (r - i)
  · rw [ö,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ χ ό, ϊ]
      exact Ŋ (-1) (Or.inr (Or.inr rfl)) i
    · rw [ò χ ψ ό, ϊ]
      rcases ŝ ψ ύ p with ϋ | ϋ | ϋ
      · rw [ϋ]
        norm_num
        exact ſ (r - i)
      · rw [ϋ]
        norm_num
        exact Ŋ (-1) (Or.inr (Or.inr rfl)) (r - i)
      · rw [ϋ]
        norm_num
        exact é (-1) (Or.inr (Or.inr rfl)) (r - i)
lemma Ê {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    (ϋ : χ ^ 2 = 1) (ϊ : ψ ^ 2 = 1) (n : ℕ) :
    0 ≤ Ŀ χ ψ n := by
  rcases eq_or_ne n 0 with rfl | ό
  · simp only [ArithmeticFunction.map_zero, le_refl]
  · simpa only [(ŭ χ ψ).multiplicative_factorization
      _ ό] using!
      Finset.prod_nonneg λ p hp ↦
        Ú χ ψ ϋ ϊ
          (Nat.prime_of_mem_primeFactors hp)
lemma ļ4 {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ 1 = 1 :=
  (ŭ χ ψ).map_one

lemma ľ7 {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) (n : ℕ) :
    ą χ ψ n = χ n * ψ n := by
  unfold ą DirichletCharacter.mul; rw [MulChar.mul_apply]
  by_cases ϒ : n.Coprime N
  · by_cases ϓ : n.Coprime M
    · have ό : n.Coprime (N.lcm M) :=
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul N M) (ϒ.mul_right ϓ)
      have ϊ : IsCoprime (n : ℤ) (N.lcm M) :=
        Nat.isCoprime_iff_coprime.mpr ό
      have Ϗ :
          Ħ (Nat.dvd_lcm_left N M) χ n = χ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _ ϊ
      have ώ :
          Ħ (Nat.dvd_lcm_right N M) ψ n = ψ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ _ ϊ
      rw [Ϗ, ώ]
    · have ό : ¬n.Coprime (N.lcm M) := λ h ↦
        ϓ (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_right N M) h)
      have ϊ : ¬IsCoprime (n : ℤ) (N.lcm M) := λ h ↦
        ό (Nat.isCoprime_iff_coprime.mp h)
      have ϑ : ¬IsCoprime (n : ℤ) M := λ h ↦
        ϓ (Nat.isCoprime_iff_coprime.mp h)
      have ϋ :
          Ħ (Nat.dvd_lcm_right N M) ψ n = 0 := by
        simpa using (ĵ _ _).mpr ϊ
      have ύ : ψ n = 0 := by
        simpa using (ĵ _ _).mpr ϑ
      rw [ϋ, ύ, mul_zero, mul_zero]
  · have ό : ¬n.Coprime (N.lcm M) := λ h ↦
      ϒ (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left N M) h)
    have ϊ : ¬IsCoprime (n : ℤ) (N.lcm M) := λ h ↦
      ό (Nat.isCoprime_iff_coprime.mp h)
    have ϐ : ¬IsCoprime (n : ℤ) N := λ h ↦
      ϒ (Nat.isCoprime_iff_coprime.mp h)
    have ϋ :
        Ħ (Nat.dvd_lcm_left N M) χ n = 0 := by
      simpa using (ĵ _ _).mpr ϊ
    have ύ : χ n = 0 := by
      simpa using (ĵ _ _).mpr ϐ
    rw [ϋ, ύ, zero_mul, zero_mul]
lemma À {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    ń χ ψ =
      ć (ą χ ψ ·) := by
  rw [ń]
  apply toArithmeticFunction_congr
  intro n _
  exact (ľ7 χ ψ n).symm

lemma ŏ {N : ℕ}
    (χ : Ā N) {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (ć (χ ·)) s := by
  exact (LSeriesSummable_congr s λ hn ↦
    (χ.apply_eq_toArithmeticFunction_apply hn).symm).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ ϊ)
lemma Ŷ {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (ń χ ψ) s := by
  rw [À]
  exact ŏ (ą χ ψ) ϊ
lemma Ų {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (Ŀ χ ψ) s := by
  rw [Ŀ]
  exact ĥ
    (ĥ
      (ĥ
        (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ϊ)
        (ŏ χ ϊ))
      (ŏ ψ ϊ))
    (Ŷ χ ψ ϊ)
lemma ř {N : ℕ} [Ć N]
    (χ : Ā N) {s : ℂ} (ϊ : 1 < s.re) :
    LSeries (ć (χ ·)) s = χ.LFunction s := by
  rw [LSeries_congr (λ hn ↦ (χ.apply_eq_toArithmeticFunction_apply hn).symm) s]
  exact (Ċ χ ϊ).symm
lemma Õ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeries (ń χ ψ) s =
      (ą χ ψ).LFunction s := by
  rw [À]
  exact ř (ą χ ψ) ϊ
lemma ľ2 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϋ : 1 < s.re) :
    LSeries (Ŀ χ ψ) s =
      riemannZeta s * χ.LFunction s * ψ.LFunction s *
        (ą χ ψ).LFunction s := by
  have ϊ : LSeriesSummable (ArithmeticFunction.zeta : Ĩ ℂ) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ϋ
  have ύ := ŏ χ ϋ
  have ώ := ŏ ψ ϋ
  have ό := Ŷ χ ψ ϋ
  rw [Ŀ,
    ArithmeticFunction.LSeries_mul'
      (ĥ
        (ĥ ϊ ύ) ώ) ό,
    ArithmeticFunction.LSeries_mul'
      (ĥ ϊ ύ) ώ,
    ArithmeticFunction.LSeries_mul' ϊ ύ,
    ř χ ϋ,
    ř ψ ϋ,
    Õ χ ψ ϋ]
  simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta ϋ,
    ← ArithmeticFunction.natCoe_apply]
def Ŕ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M) (s : ℂ) : ℂ :=
  χ.LFunction s * ψ.LFunction s * (ą χ ψ).LFunction s

def ļ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M) : ℂ :=
  χ.LFunction 1 * ψ.LFunction 1 * (ą χ ψ).LFunction 1

lemma Ø {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ό : χ ≠ 1) (ϋ : ψ ≠ 1) (ϊ : ą χ ψ ≠ 1) :
    Differentiable ℂ (Ŕ χ ψ) := by
  exact ((ĉ ό).mul
    (ĉ ϋ)).mul
      (ĉ ϊ)
lemma ŀ2 {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M) :
    Ŕ χ ψ 1 = ļ χ ψ :=
  rfl

def Ņ : ℝ := Ľ ^ 3

lemma Ô : 0 < Ņ := by
  rw [Ņ]
  exact pow_pos Â 3

lemma Ľ0 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ϕ : χ ≠ 1) (ϔ : ψ ≠ 1) (ώ : ą χ ψ ≠ 1) :
    ‖ļ χ ψ‖ ≤
      Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have ϒ := ž χ ϕ
  have ϐ := ž ψ ϔ
  have ύ := ž (ą χ ψ) ώ
  have Ϗ : 0 ≤ Ľ := Â.le
  have ό : 0 < N * M := Nat.mul_pos (Ė N) (Ė M)
  have ϊ : N.lcm M ≤ N * M := Nat.le_of_dvd ό (Nat.lcm_dvd_mul N M)
  have ϓ : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast ϊ
  have ϋ : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [ļ, ē, ē]
  calc
    ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ‖(ą χ ψ).LFunction 1‖
        ≤ (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) *
              (Ľ * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have ϑ : ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ ≤
          (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) := by
        exact Ġ ϒ ϐ (Ĕ _) (ĕ Ϗ (sq_nonneg _))
      exact Ġ ϑ ύ (Ĕ _) (ĕ
        (ĕ Ϗ (sq_nonneg _)) (ĕ Ϗ (sq_nonneg _)))
    _ = Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact ă ϋ
        (ĕ (pow_nonneg Ϗ _) (sq_nonneg _))
    _ = Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [Ņ]
      ring
lemma Ŀ1 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ϖ : χ ≠ 1) (ϕ : ψ ≠ 1) (Ϗ : ą χ ψ ≠ 1)
    {s : ℂ} (ϗ : s ∈ Ŝ) :
    ‖Ŕ χ ψ s‖ ≤
      Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have ϊ := Ü ϗ
  have ϓ := Ŏ χ ϖ ϊ
  have ϑ := Ŏ ψ ϕ ϊ
  have ώ := Ŏ
    (ą χ ψ) Ϗ ϊ
  have ϐ : 0 ≤ Ľ := Â.le
  have ύ : 0 < N * M := Nat.mul_pos (Ė N) (Ė M)
  have ϋ : N.lcm M ≤ N * M := Nat.le_of_dvd ύ (Nat.lcm_dvd_mul N M)
  have ϔ : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast ϋ
  have ό : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [Ŕ, ē, ē]
  calc
    ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ * ‖(ą χ ψ).LFunction s‖
        ≤ (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) *
              (Ľ * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have ϒ : ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ ≤
          (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) := by
        exact Ġ ϓ ϑ (Ĕ _) (ĕ ϐ (sq_nonneg _))
      exact Ġ ϒ ώ (Ĕ _) (ĕ
        (ĕ ϐ (sq_nonneg _)) (ĕ ϐ (sq_nonneg _)))
    _ = Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact ă ό
        (ĕ (pow_nonneg ϐ _) (sq_nonneg _))
    _ = Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [Ņ]
      ring
lemma Ò : Differentiable ℂ riemannZeta₀ :=
  differentiable_riemannZeta₀

lemma Ã {s : ℂ} (ϊ : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s :=
  riemannZeta_eq_inv_sub_add ϊ
lemma ñ :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ŝ, ‖riemannZeta₀ s‖ ≤ C := by
  obtain ⟨M, ϋ⟩ := (isCompact_sphere (2 : ℂ) (3 / 2 : ℝ)).bddAbove_image
    Ò.continuous.norm.continuousOn
  refine ⟨max 1 M, Ĳ zero_lt_one (le_max_left _ _), ?_⟩
  intro s ϊ
  exact (ϋ (mem_image_of_mem _ ϊ)).trans (le_max_right _ _)
lemma ļ1 :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ŝ, ‖riemannZeta s‖ ≤ C := by
  obtain ⟨C, Ϗ, ϊ⟩ := ñ
  refine ⟨2 + C, by linarith, ?_⟩
  intro s ώ
  have ό := š ώ
  have ϋ : 0 < ‖s - 1‖ := Ĳ (by norm_num) ό
  have ύ : ‖(s - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ ϋ]
      linarith
    simpa using this
  rw [Ã (å ώ)]
  exact (ĩ _ _).trans ((add_le_add ύ (ϊ s ώ)).trans_eq (by ring))
def Ś (f : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  Function.update (λ z ↦ (f z - f c) / (z - c)) c (deriv f c)

lemma Ä (f : ℂ → ℂ) {c z : ℂ} (ϊ : z ≠ c) :
    Ś f c z = (f z - f c) / (z - c) := by
  rw [Ś, Function.update_of_ne ϊ]
lemma Ŧ (f : ℂ → ℂ) {c z : ℂ}
    (ώ : Differentiable ℂ f) (ό : z ≠ c) :
    DifferentiableAt ℂ (Ś f c) z := by
  apply DifferentiableAt.congr_of_eventuallyEq
  · have ϊ : DifferentiableAt ℂ (λ _ : ℂ ↦ f c) z := by fun_prop
    have ϋ : DifferentiableAt ℂ (λ w : ℂ ↦ w - c) z := by fun_prop
    exact ((ώ z).sub ϊ).div ϋ (sub_ne_zero.mpr ό)
  · filter_upwards [eventually_ne_nhds ό] with w ύ
    exact Ä f ύ
lemma ã (f : ℂ → ℂ) (c : ℂ)
    (ϊ : Differentiable ℂ f) :
    Differentiable ℂ (Ś f c) := by
  intro z
  rcases eq_or_ne z c with rfl | ϋ
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w ό
      exact Ŧ f ϊ (by simpa using ό)
    · simpa [Ś] using (ϊ z).hasDerivAt.continuousAt_div
  · exact Ŧ f ϊ ϋ
def Ł {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M) :
    ℂ → ℂ := λ s ↦
  riemannZeta₀ s * Ŕ χ ψ s +
    Ś (Ŕ χ ψ) 1 s

lemma Ÿ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ό : χ ≠ 1) (ϋ : ψ ≠ 1) (ϊ : ą χ ψ ≠ 1) :
    Differentiable ℂ (Ł χ ψ) := by
  exact Ò.mul (Ø χ ψ ό ϋ ϊ) |>.add
    (ã _ _
      (Ø χ ψ ό ϋ ϊ))
lemma ū {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : s ≠ 1) :
    Ł χ ψ s =
      riemannZeta s * Ŕ χ ψ s - ļ χ ψ / (s - 1) := by
  rw [Ł, Ä _ ϊ,
    ŀ2, Ã ϊ]
  field_simp [sub_ne_zero.mpr ϊ]
  ring
lemma ø :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (χ : Ā N) (ψ : Ā M),
        χ ≠ 1 → ψ ≠ 1 → ą χ ψ ≠ 1 →
          ∀ {s : ℂ}, s ∈ Ŝ →
            ‖Ł χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K := by
  obtain ⟨ϊ, ϋ, ώ⟩ := ļ1
  refine ⟨(ϊ + 2) * Ņ,
    mul_pos (by linarith) Ô, 4, ?_⟩
  intro N M ϔ ϕ ϒ χ ψ ϗ ϖ ύ s ϓ
  have Ϙ := Ŀ1 χ ψ ϗ ϖ ύ ϓ
  have ϐ := Ľ0 χ ψ ϗ ϖ ύ
  have Ϗ := š ϓ
  have ό : 0 < ‖s - 1‖ := Ĳ (by norm_num) Ϗ
  have ϑ : ‖s - 1‖⁻¹ ≤ 2 := by
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ ό]
      linarith
    simpa using this
  rw [ū χ ψ (å ϓ)]
  calc
    ‖riemannZeta s * Ŕ χ ψ s - ļ χ ψ / (s - 1)‖
        ≤ ‖riemannZeta s * Ŕ χ ψ s‖ +
          ‖ļ χ ψ / (s - 1)‖ := Ī _ _
    _ = ‖riemannZeta s‖ * ‖Ŕ χ ψ s‖ +
          ‖ļ χ ψ‖ * ‖s - 1‖⁻¹ := by
      rw [ē, ī, ė]
    _ ≤ ϊ * (Ņ * ((N : ℝ) * (M : ℝ)) ^ 4) +
          (Ņ * ((N : ℝ) * (M : ℝ)) ^ 4) * 2 := by
      apply add_le_add
      · exact Ġ (ώ s ϓ) Ϙ (Ĕ _) ϋ.le
      · exact Ġ ϐ ϑ (inv_nonneg.mpr (Ĕ _))
          (ĕ Ô.le (pow_nonneg (by positivity) _))
    _ = ((ϊ + 2) * Ņ) * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      ring
def ŋ (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f c / (n.factorial : ℂ)

lemma ľ0 {f : ℂ → ℂ} {c : ℂ} {R C : ℝ}
    (n : ℕ) (ύ : 0 < R) (ό : Differentiable ℂ f)
    (ώ : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) :
    ‖ŋ f c n‖ ≤ C / R ^ n := by
  have ϊ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n ύ ό.diffContOnCl ώ
  have ϋ : 0 < (n.factorial : ℝ) := by positivity
  rw [ŋ, ī]
  simp only [norm_natCast]
  calc
    ‖iteratedDeriv n f c‖ / n.factorial ≤
        (n.factorial * C / R ^ n) / n.factorial :=
      (div_le_div_iff_of_pos_right ϋ).2 ϊ
    _ = C / R ^ n := by
      field_simp [Nat.factorial_ne_zero]
def ŀ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * ŋ
    (Ł χ ψ) 2 m

lemma ļ6 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (m : ℕ) :
    ‖ŀ χ ψ m‖ =
      ‖ŋ
        (Ł χ ψ) 2 m‖ := by
  rw [ŀ, ē, norm_pow, norm_neg]
  have ϊ : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  rw [ϊ, one_pow, one_mul]
lemma É
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    (ώ : χ ≠ 1) (ύ : ψ ≠ 1) (ό : ą χ ψ ≠ 1)
    {C : ℝ} {K : ℕ}
    (ϊ : ∀ {s : ℂ}, s ∈ Ŝ →
      ‖Ł χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K)
    (m : ℕ) :
    ‖ŀ χ ψ m‖ ≤
      C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  rw [ļ6]
  have ϋ := ľ0
    m (by norm_num : (0 : ℝ) < 3 / 2)
    (Ÿ χ ψ ώ ύ ό)
    (λ z hz ↦ ϊ hz)
  calc
    ‖ŋ
        (Ł χ ψ) 2 m‖
        ≤ (C * ((N : ℝ) * (M : ℝ)) ^ K) / (3 / 2 : ℝ) ^ m := ϋ
    _ = C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
      rw [ė, ← inv_pow]
      norm_num
lemma Î :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (χ : Ā N) (ψ : Ā M),
        χ ≠ 1 → ψ ≠ 1 → ą χ ψ ≠ 1 →
          ∀ m : ℕ, ‖ŀ χ ψ m‖ ≤
            C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  obtain ⟨C, ϑ, K, ϊ⟩ := ø
  refine ⟨C, ϑ, K, ?_⟩
  intro N M ύ ώ ό χ ψ ϐ Ϗ ϋ m
  exact É χ ψ ϐ Ϗ ϋ
    (ϊ χ ψ ϐ Ϗ ϋ) m
lemma ļ0 {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (Ϗ : ϋ ≠ 1) (ό : ϊ ≠ 1)
    (ώ : ą ϋ ϊ ≠ 1) (s : ℂ) :
    HasSum (λ m : ℕ ↦ ŀ ϋ ϊ m * (2 - s) ^ m)
      (Ł ϋ ϊ s) := by
  have h := Complex.hasSum_taylorSeries_of_entire
    (Ÿ ϋ ϊ Ϗ ό ώ) 2 s
  refine HasSum.congr_fun h (λ m ↦ ?_)
  unfold ŀ ŋ
  simp only [smul_eq_mul]
  have ύ : (s - 2) ^ m = (-1 : ℂ) ^ m * (2 - s) ^ m := by
    rw [show s - 2 = -(2 - s) by ring, neg_pow]
  rw [ύ]
  field_simp [Nat.factorial_ne_zero]
def ň {N M : ℕ}
    (ϋ : Ā N) (ϊ : Ā M) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * ŋ
    (LSeries (Ŀ ϋ ϊ)) 2 m
lemma Ó {N M : ℕ}
    (ό : Ā N) (ϋ : Ā M)
    (ϐ : ό ^ 2 = 1) (Ϗ : ϋ ^ 2 = 1) (m : ℕ) :
    0 ≤ ň ό ϋ m := by
  have ώ : LSeriesSummable (Ŀ ό ϋ) (3 / 2 : ℂ) :=
    Ų ό ϋ (by norm_num)
  have ϑ : LSeries.abscissaOfAbsConv (Ŀ ό ϋ) < (2 : ℝ) :=
    ώ.abscissaOfAbsConv_le.trans_lt (by norm_num)
  have ύ := LSeries.iteratedDeriv_alternating
    (Ê ό ϋ ϐ Ϗ) ϑ m
  have ϊ : (0 : ℂ) ≤ m.factorial := by positivity
  simpa [ň,
    ŋ, mul_div_assoc] using
      div_nonneg ύ ϊ
lemma ð {N M : ℕ}
    (ϋ : Ā N) (ϊ : Ā M)
    (ώ : ϋ ^ 2 = 1) (ύ : ϊ ^ 2 = 1) :
    (1 : ℂ) ≤ ň ϋ ϊ 0 := by
  rw [ň,
    ŋ]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [LSeries]
  have ό : Summable (LSeries.term (Ŀ ϋ ϊ) 2) :=
    Ų ϋ ϊ (by norm_num)
  calc
    (1 : ℂ) = ∑ n ∈ {1}, LSeries.term (Ŀ ϋ ϊ) 2 n := by
      simp [LSeries.term_def, ļ4]
    _ ≤ ∑' n, LSeries.term (Ŀ ϋ ϊ) 2 n :=
      ό.sum_le_tsum {1} λ n _ ↦
        LSeries.term_nonneg (Ê ϋ ϊ ώ ύ n) 2
lemma ľ4 (ϊ : ℂ) (m : ℕ) :
    (-1 : ℂ) ^ m * ŋ
      (λ s : ℂ ↦ ϊ / (s - 1)) 2 m = ϊ := by
  rw [ŋ,
    show (λ s : ℂ ↦ ϊ / (s - 1)) = λ s : ℂ ↦ ϊ * (s - 1)⁻¹ by
      funext s
      rw [ė],
    iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_eq_iterate]
  have ό : deriv^[m] (λ s : ℂ ↦ (s - 1)⁻¹) 2 =
      (-1 : ℂ) ^ m * m.factorial := by
    have h := congrFun (iter_deriv_inv_linear_sub m (1 : ℂ) 1) 2
    norm_num at h
    simpa using h
  rw [ό]
  field_simp [Nat.factorial_ne_zero]
  have ϋ : (((-1 : ℂ) ^ m) ^ 2) = 1 := by
    rw [← pow_mul]
    simp
  rw [ϋ, one_mul]
lemma ť {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (ϖ : ϋ ≠ 1) (ϔ : ϊ ≠ 1)
    (ϕ : ą ϋ ϊ ≠ 1) (m : ℕ) :
    ň ϋ ϊ m =
      ŀ ϋ ϊ m + ļ ϋ ϊ := by
  let ό : Set ℂ := {s | 1 < s.re}
  have ϒ : IsOpen ό := isOpen_lt continuous_const Complex.continuous_re
  have ϓ : (2 : ℂ) ∈ ό := by norm_num [ό]
  have heq : ό.EqOn (LSeries (Ŀ ϋ ϊ))
      (λ s ↦ Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1)) := by
    intro s ϗ
    have ϐ : s ≠ 1 := by
      intro h
      subst s
      norm_num [ό] at ϗ
    rw [ľ2 ϋ ϊ ϗ]
    change _ = Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1)
    rw [ū ϋ ϊ ϐ]
    rw [Ŕ]
    ring
  have ώ := heq.iteratedDeriv_of_isOpen ϒ m ϓ
  have Ϗ : ContDiffAt ℂ m (Ł ϋ ϊ) 2 :=
    (Ÿ ϋ ϊ ϖ ϔ ϕ).contDiff.contDiffAt
  have ϑ : ContDiffAt ℂ m
      (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 := by
    fun_prop (disch := norm_num)
  change iteratedDeriv m (LSeries (Ŀ ϋ ϊ)) 2 =
    iteratedDeriv m
      (Ł ϋ ϊ +
        λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 at ώ
  rw [iteratedDeriv_add Ϗ ϑ] at ώ
  rw [ň, ŀ,
    ŋ,
    ŋ, ώ]
  calc
    (-1 : ℂ) ^ m *
          ((iteratedDeriv m (Ł ϋ ϊ) 2 +
            iteratedDeriv m (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2) /
            (m.factorial : ℂ)) =
        (-1 : ℂ) ^ m *
            (iteratedDeriv m (Ł ϋ ϊ) 2 / (m.factorial : ℂ)) +
          (-1 : ℂ) ^ m *
            (iteratedDeriv m (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 /
              (m.factorial : ℂ)) := by ring
    _ = (-1 : ℂ) ^ m *
          (iteratedDeriv m (Ł ϋ ϊ) 2 / (m.factorial : ℂ)) +
        ļ ϋ ϊ := by
      have ύ := ľ4 (ļ ϋ ϊ) m
      rw [ŋ] at ύ
      rw [ύ]
def ũ {N M : ℕ}
    (ό : Ā N) (ϋ : Ā M)
    (ϊ : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ ę ϊ, ň ό ϋ m * (t : ℂ) ^ m
lemma ļ5 {N M : ℕ}
    (ώ : Ā N) (ύ : Ā M)
    (ϋ : ώ ^ 2 = 1) (ϊ : ύ ^ 2 = 1)
    {ό : ℕ} (Ϗ : 0 < ό) {t : ℝ} (ϐ : 0 ≤ t) :
    (1 : ℂ) ≤ ũ ώ ύ ό t := by
  calc
    (1 : ℂ) ≤ ň ώ ύ 0 :=
      ð ώ ύ ϋ ϊ
    _ = ň ώ ύ 0 * (t : ℂ) ^ 0 := by simp
    _ ≤ ∑ m ∈ ę ό,
        ň ώ ύ m * (t : ℂ) ^ m := by
      exact Finset.single_le_sum
        (λ m _ ↦ ĕ
          (Ó ώ ύ ϋ ϊ m)
          (pow_nonneg (by exact_mod_cast ϐ) m))
        (Finset.mem_range.mpr Ϗ)
lemma Þ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϋ : Ā M)
    (Ϗ : ό ≠ 1) (ύ : ϋ ≠ 1)
    (ώ : ą ό ϋ ≠ 1)
    (ϊ : ℕ) (t : ℝ) :
    (∑ m ∈ ę ϊ,
        ŀ ό ϋ m * (t : ℂ) ^ m) =
      ũ ό ϋ ϊ t -
        ļ ό ϋ * ∑ m ∈ ę ϊ, (t : ℂ) ^ m := by
  rw [ũ]
  simp_rw [ť ό ϋ Ϗ ύ ώ]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring
def Ū
    (a : ℕ → ℂ) (ϊ : ℕ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, a (ϊ + k) * (t : ℂ) ^ (ϊ + k)
lemma ļ2
    (a : ℕ → ℂ) {A t : ℝ} (ϊ : ℕ)
    (ϑ : 0 ≤ A) (ώ : 0 ≤ t) (ϐ : t ≤ 9 / 8)
    (Ϗ : ∀ m, ‖a m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    ‖Ū a ϊ t‖ ≤
      4 * A * (3 / 4 : ℝ) ^ ϊ := by
  have ό (k : ℕ) :
      ‖a (ϊ + k) * (t : ℂ) ^ (ϊ + k)‖ ≤
        A * (3 / 4 : ℝ) ^ (ϊ + k) := by
    rw [ē, norm_pow, Ĭ, Ē, Ę ώ]
    calc
      ‖a (ϊ + k)‖ * t ^ (ϊ + k) ≤
          (A * (2 / 3 : ℝ) ^ (ϊ + k)) * t ^ (ϊ + k) :=
        Ą (Ϗ _) (pow_nonneg ώ _)
      _ = A * ((2 / 3 : ℝ) * t) ^ (ϊ + k) := by
        rw [mul_assoc, mul_pow]
      _ ≤ A * (3 / 4 : ℝ) ^ (ϊ + k) := by
        gcongr
        nlinarith
  have ύ : HasSum (λ k : ℕ ↦ (3 / 4 : ℝ) ^ k) 4 := by
    have h := hasSum_geometric_of_norm_lt_one (ξ := (3 / 4 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have ϋ : HasSum (λ k : ℕ ↦ A * (3 / 4 : ℝ) ^ (ϊ + k))
      (4 * A * (3 / 4 : ℝ) ^ ϊ) := by
    have h := ύ.mul_left (A * (3 / 4 : ℝ) ^ ϊ)
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h
  exact tsum_of_norm_bounded ϋ ό
def Ň {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M) (s : ℂ) : ℂ :=
  riemannZeta s * Ŕ ϋ ϊ s
lemma â {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    {s : ℂ} (ό : s ≠ 1) :
    Ň ϋ ϊ s =
      Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1) := by
  rw [ū ϋ ϊ ό]
  unfold Ň
  ring
lemma û {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ώ : Ā N) (ύ : Ā M)
    (ϕ : ώ ≠ 1) (ϓ : ύ ≠ 1)
    (ϔ : ą ώ ύ ≠ 1)
    (ϋ : ℕ) {ϊ : ℝ} (ϒ : 0 < ϊ) :
    Ň ώ ύ (1 - ϊ) =
      ũ ώ ύ ϋ (1 + ϊ) +
        Ū (ŀ ώ ύ) ϋ (1 + ϊ) -
          ļ ώ ύ * ((1 + ϊ : ℝ) : ℂ) ^ ϋ / ϊ := by
  let s : ℂ := (1 - ϊ : ℝ)
  let t : ℝ := 1 + ϊ
  have Ϛ : s ≠ 1 := by
    intro h
    have Ϗ := congrArg Complex.re h
    dsimp [s] at Ϗ
    norm_num at Ϗ
    linarith
  have ό := ļ0 ώ ύ ϕ ϓ ϔ s
  have ϑ : Ł ώ ύ s =
      (∑ m ∈ ę ϋ, ŀ ώ ύ m * (t : ℂ) ^ m) +
        Ū (ŀ ώ ύ) ϋ t := by
    have ϐ := ό.summable.sum_add_tsum_nat_add ϋ
    rw [ό.tsum_eq] at ϐ
    have Ϙ : (2 - s : ℂ) = t := by
      dsimp [s, t]
      push_cast
      ring
    rw [Ϙ] at ϐ
    simpa only [Ū, Nat.add_comm] using ϐ.symm
  have ϗ : (1 : ℂ) - ϊ = s := by
    dsimp [s]
    push_cast
    rfl
  have ϖ : 1 + ϊ = t := rfl
  rw [ϗ, ϖ]
  rw [â ώ ύ Ϛ, ϑ]
  rw [Þ ώ ύ ϕ ϓ ϔ]
  have ϙ : (t : ℂ) ≠ 1 := by
    intro h
    have Ϗ := congrArg Complex.re h
    dsimp [t] at Ϗ
    norm_num at Ϗ
    linarith
  rw [geom_sum_eq ϙ]
  dsimp [s, t]
  push_cast
  field_simp [Ĥ ϒ.ne']
  ring
lemma õ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϓ : ύ ^ 2 = 1) (ϒ : ό ^ 2 = 1)
    (ϟ : ύ ≠ 1) (ϝ : ό ≠ 1)
    (Ϟ : ą ύ ό ≠ 1)
    {A ϋ : ℝ} (ϡ : 0 ≤ A) (ϙ : 0 < ϋ) (ϛ : ϋ ≤ 1 / 8)
    {ϊ : ℕ} (ϖ : 0 < ϊ)
    (Ϛ : ∀ m, ‖ŀ ύ ό m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    1 - (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ -
        4 * A * (3 / 4 : ℝ) ^ ϊ ≤
      (Ň ύ ό (1 - ϋ)).re := by
  let partialSum := ũ ύ ό ϊ (1 + ϋ)
  let tail := Ū (ŀ ύ ό) ϊ (1 + ϋ)
  have ώ : (1 : ℂ) ≤ partialSum :=
    ļ5 ύ ό ϓ ϒ ϖ (by linarith)
  have Ϝ : 1 ≤ partialSum.re := (Complex.le_def.mp ώ).1
  have ϔ : ‖tail‖ ≤ 4 * A * (3 / 4 : ℝ) ^ ϊ :=
    ļ2 (ŀ ύ ό) ϊ ϡ
      (by linarith) (by linarith) Ϛ
  have Ϡ : -(4 * A * (3 / 4 : ℝ) ^ ϊ) ≤ tail.re := by
    exact (neg_le_neg ϔ).trans ((abs_le.mp (Complex.abs_re_le_norm tail)).1)
  have ϑ := congrArg Complex.re
    (û ύ ό ϟ ϝ Ϟ ϊ ϙ)
  have ϐ : (((1 + ϋ : ℝ) : ℂ) ^ ϊ) =
      (((1 + ϋ) ^ ϊ : ℝ) : ℂ) := by
    norm_cast
  have Ϗ : (1 : ℂ) + ϋ = ((1 + ϋ : ℝ) : ℂ) := by
    push_cast
    rfl
  have ϗ : ((1 + (ϋ : ℂ)) ^ ϊ).re = (1 + ϋ) ^ ϊ := by
    rw [Ϗ, ϐ]
    rfl
  have Ϙ : ((1 + (ϋ : ℂ)) ^ ϊ).im = 0 := by
    rw [Ϗ, ϐ]
    rfl
  have ϕ :
      (ļ ύ ό * (((1 + ϋ : ℝ) : ℂ) ^ ϊ) / ϋ).re =
        (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ := by
    simp
    rw [ϗ, Ϙ]
    ring
  rw [Complex.sub_re, Complex.add_re, ϕ] at ϑ
  change (Ň ύ ό (1 - ϋ)).re =
      partialSum.re + tail.re -
        (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ at ϑ
  linarith
lemma Û {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (ύ : ϋ ^ 2 = 1) (ό : ϊ ^ 2 = 1)
    (ϕ : ϋ ≠ 1) (ϓ : ϊ ≠ 1)
    (ϔ : ą ϋ ϊ ≠ 1) :
    0 ≤ ļ ϋ ϊ := by
  obtain ⟨C, _hC, K, ϒ⟩ := Î
  let A : ℝ := C * ((N : ℝ) * (M : ℝ)) ^ K
  have ώ : Tendsto (λ m ↦ ŀ ϋ ϊ m)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (λ m ↦ Ĕ (ŀ ϋ ϊ m))
      (λ m ↦ ϒ ϋ ϊ ϕ ϓ ϔ m) ?_
    have ϗ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(2 / 3 : ℝ)‖ < 1 by norm_num)
    have ϑ : Tendsto (λ _ : ℕ ↦ A) atTop (𝓝 A) := tendsto_const_nhds
    have Ϗ := ϑ.mul ϗ
    simpa [A] using Ϗ
  have ϐ : Tendsto (λ m ↦ ň ϋ ϊ m)
      atTop (𝓝 (ļ ϋ ϊ)) := by
    have ϖ : (λ m ↦ ň ϋ ϊ m) =
        λ m ↦ ŀ ϋ ϊ m + ļ ϋ ϊ := by
      funext m
      exact ť ϋ ϊ ϕ ϓ ϔ m
    rw [ϖ]
    simpa using ώ.add_const (ļ ϋ ϊ)
  exact ge_of_tendsto ϐ <| Ĝ λ m ↦
    Ó ϋ ϊ ύ ό m
def ŉ (B Q : ℝ) (K : ℕ) : ℕ :=
  ⌈4 * Ă (B * Q ^ K)⌉₊ + 1

lemma Ŀ3 {B Q : ℝ} {K : ℕ}
    (ύ : 1 ≤ B) (ϐ : 1 ≤ Q) :
    4 * Ă (B * Q ^ K) < ŉ B Q K := by
  have ό : 0 ≤ B := Į ύ
  have ϋ : 1 ≤ Q ^ K := one_le_pow₀ ϐ
  have Ϗ : 1 ≤ B * Q ^ K :=
    ύ.trans (by simpa only [mul_one] using ă ϋ ό)
  have ώ : 0 ≤ 4 * Ă (B * Q ^ K) :=
    ĕ (by norm_num) (Đ Ϗ)
  unfold ŉ
  rw [Nat.cast_add, Nat.cast_one]
  have ϊ := Nat.le_ceil (4 * Ă (B * Q ^ K))
  exact ϊ.trans_lt (lt_add_one _)
lemma Ŀ2 {B Q : ℝ} {K : ℕ}
    (ύ : 1 ≤ B) (Ϗ : 1 ≤ Q) :
    (ŉ B Q K : ℝ) <
      4 * Ă (B * Q ^ K) + 2 := by
  have ό : 0 ≤ B := Į ύ
  have ϊ : 1 ≤ Q ^ K := one_le_pow₀ Ϗ
  have ώ : 1 ≤ B * Q ^ K :=
    ύ.trans (by simpa only [mul_one] using ă ϊ ό)
  have ϋ : 0 ≤ 4 * Ă (B * Q ^ K) :=
    ĕ (by norm_num) (Đ ώ)
  unfold ŉ
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one ϋ]
lemma Ŀ7 {B Q ϊ : ℝ} {K : ℕ}
    (Ϛ : 1 ≤ B) (Ϝ : 1 ≤ Q) (ώ : 0 ≤ ϊ) (ϛ : ϊ ≤ 1 / 8) :
    (1 + ϊ) ^ ŉ B Q K ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by
  let ϋ := ŉ B Q K
  let X := B * Q ^ K
  have ϝ : 0 ≤ B := Į Ϛ
  have ϐ : 0 ≤ Q := Į Ϝ
  have ϖ : 0 < Q := ĭ Ϝ
  have ϕ : 0 < X := mul_pos (ĭ Ϛ) (pow_pos ϖ K)
  have Ϗ := Ŀ2 (K := K) Ϛ Ϝ
  have Ϙ : (ϋ : ℝ) * ϊ ≤
      (4 * Ă X + 2) * ϊ :=
    Ą Ϗ.le ώ
  have ό : (ϋ : ℝ) * ϊ ≤ 4 * ϊ * Ă X + 2 := by
    calc
      (ϋ : ℝ) * ϊ ≤ (4 * Ă X + 2) * ϊ := Ϙ
      _ ≤ 4 * ϊ * Ă X + 2 := by nlinarith
  have ϔ : 1 + ϊ ≤ Real.exp ϊ := by
    simpa only [add_comm] using Real.add_one_le_exp ϊ
  have ϑ : 0 ≤ 1 + ϊ := by linarith
  have ϗ : (1 + ϊ) ^ ϋ ≤ (Real.exp ϊ) ^ ϋ := by
    exact pow_le_pow_left₀ ϑ ϔ ϋ
  calc
    (1 + ϊ) ^ ϋ ≤ (Real.exp ϊ) ^ ϋ := ϗ
    _ = Real.exp ((ϋ : ℝ) * ϊ) := by
      rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (4 * ϊ * Ă X + 2) := Real.exp_le_exp.mpr ό
    _ = Real.exp 2 * X ^ (4 * ϊ) := by
      rw [Real.exp_add, Real.rpow_def_of_pos ϕ]
      have ϙ : 4 * ϊ * Ă X = Ă X * (4 * ϊ) := by ring
      rw [ϙ]
      ring
    _ ≤ Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by
      have ϓ : B ^ (4 * ϊ) ≤ B := by
        simpa only [Real.rpow_one] using
          Č Ϛ (by nlinarith : 4 * ϊ ≤ 1)
      have ϒ : (Q ^ K) ^ (4 * ϊ) = Q ^ ((4 * K : ℝ) * ϊ) := by
        calc
          (Q ^ K) ^ (4 * ϊ) = (Q ^ (4 * ϊ)) ^ K :=
            (Real.rpow_pow_comm ϐ (4 * ϊ) K).symm
          _ = Q ^ ((4 * ϊ) * K) :=
            (Real.rpow_mul_natCast ϐ (4 * ϊ) K).symm
          _ = Q ^ ((4 * K : ℝ) * ϊ) := by
            congr 1
            ring
      dsimp [X]
      rw [Real.mul_rpow ϝ (pow_nonneg ϐ K), ϒ]
      have ύ : 0 ≤ Q ^ ((4 * K : ℝ) * ϊ) := Ď ϐ _
      calc
        Real.exp 2 * (B ^ (4 * ϊ) * Q ^ ((4 * K : ℝ) * ϊ)) ≤
            Real.exp 2 * (B * Q ^ ((4 * K : ℝ) * ϊ)) :=
          ă
            (Ą ϓ ύ) (Real.exp_nonneg 2)
        _ = Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by ring
lemma Ŀ0 {A B Q : ℝ} {K : ℕ}
    (Ϙ : 0 ≤ A) (ϗ : 1 ≤ B) (ϙ : 8 * A ≤ B) (ϖ : 1 ≤ Q) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ ŉ B Q K < 1 / 2 := by
  let ϊ := ŉ B Q K
  let X := B * Q ^ K
  have ώ : 0 < B := ĭ ϗ
  have ϒ : 0 < Q := ĭ ϖ
  have ϋ : 0 < Q ^ K := pow_pos ϒ K
  have ϑ : 0 < X := mul_pos ώ ϋ
  have ϐ : Ă (3 / 4 : ℝ) ≤ -1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (3 / 4 : ℝ) by norm_num)
    norm_num at h ⊢
    exact h
  have ϕ : 4 * Ă X < (ϊ : ℝ) := by
    exact Ŀ3 ϗ ϖ
  have ύ : 0 ≤ (ϊ : ℝ) := by positivity
  have ό : Ă (3 / 4 : ℝ) * (ϊ : ℝ) < -Ă X := by
    calc
      Ă (3 / 4 : ℝ) * (ϊ : ℝ) ≤
          (-1 / 4 : ℝ) * (ϊ : ℝ) :=
        Ą ϐ ύ
      _ < -Ă X := by nlinarith
  have ϔ : (3 / 4 : ℝ) ^ ϊ < 1 / X := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have h := Real.exp_lt_exp.mpr ό
    rw [Real.exp_neg, Real.exp_log ϑ] at h
    simpa only [inv_eq_one_div] using h
  rcases Ϙ.eq_or_lt with rfl | ϓ
  · norm_num
  · have Ϗ : 0 < 4 * A * Q ^ K := mul_pos (mul_pos (by norm_num) ϓ) ϋ
    calc
      4 * A * Q ^ K * (3 / 4 : ℝ) ^ ϊ <
          4 * A * Q ^ K * (1 / X) := mul_lt_mul_of_pos_left ϔ Ϗ
      _ = 4 * A / B := by
        dsimp [X]
        field_simp
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ ώ]
        nlinarith
lemma Ŀ5 {A B Q ϊ : ℝ} {K : ℕ}
    (ϐ : 0 ≤ A) (Ϗ : 1 ≤ B) (ύ : 8 * A ≤ B) (ώ : 1 ≤ Q)
    (ϋ : 0 ≤ ϊ) (ό : ϊ ≤ 1 / 8) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ ŉ B Q K < 1 / 2 ∧
      (1 + ϊ) ^ ŉ B Q K ≤
        Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) :=
  ⟨Ŀ0 ϐ Ϗ ύ ώ,
    Ŀ7 Ϗ ώ ϋ ό⟩
lemma à {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϑ : ύ ^ 2 = 1) (ϐ : ό ^ 2 = 1)
    (Ϝ : ύ ≠ 1) (Ϛ : ό ≠ 1)
    (ϛ : ą ύ ό ≠ 1)
    {C B Q ϊ : ℝ} {K : ℕ}
    (Ϣ : 0 < C) (ϣ : 1 ≤ B) (Ϟ : 8 * C ≤ B) (ϡ : 1 ≤ Q)
    (ϓ : 0 < ϊ) (Ϗ : ϊ ≤ 1 / 8)
    (ϙ : ∀ m, ‖ŀ ύ ό m‖ ≤
      C * Q ^ K * (2 / 3 : ℝ) ^ m)
    (Ϙ : 2 * (Real.exp 2 * B) * (ļ ύ ό).re *
      Q ^ ((4 * K : ℝ) * ϊ) < ϊ) :
    0 < (Ň ύ ό (1 - ϊ)).re := by
  let ϋ := ŉ B Q K
  have ϗ : 0 < ϋ := by
    dsimp [ϋ, ŉ]
    omega
  have ϖ := Û ύ ό ϑ ϐ Ϝ Ϛ ϛ
  have ϕ : 0 ≤ (ļ ύ ό).re :=
    (Complex.le_def.mp ϖ).1
  have ώ := Ŀ5 (K := K)
    Ϣ.le ϣ Ϟ ϡ ϓ.le Ϗ
  have ϟ : 4 * (C * Q ^ K) * (3 / 4 : ℝ) ^ ϋ < 1 / 2 := by
    simpa only [mul_assoc] using ώ.1
  have ϔ : (1 + ϊ) ^ ϋ ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := ώ.2
  have ϒ :
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ ≤
        (ļ ύ ό).re *
          (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ)) :=
    ă ϔ ϕ
  have Ϡ :
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ / ϊ < 1 / 2 := by
    calc
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ / ϊ ≤
          (ļ ύ ό).re *
            (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ)) / ϊ :=
        Ķ ϒ ϓ.le
      _ < 1 / 2 := by
        rw [div_lt_iff₀ ϓ]
        ring_nf at Ϙ ⊢
        linarith
  have ϝ := õ ύ ό ϑ ϐ
    Ϝ Ϛ ϛ (ĕ Ϣ.le (pow_nonneg (Į ϡ) K))
    ϓ Ϗ ϗ ϙ
  linarith
lemma ŀ5 :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (ύ : Ā N) (ό : Ā M),
        ύ ^ 2 = 1 → ό ^ 2 = 1 → ύ ≠ 1 → ό ≠ 1 →
          ą ύ ό ≠ 1 →
          ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
            C * ‖ļ ύ ό‖ <
              (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
              0 < (Ň ύ ό s).re := by
  obtain ⟨C0, Ϥ, K, ϝ⟩ := Î
  let B : ℝ := max 1 (8 * C0)
  have Ϩ : 1 ≤ B := le_max_left _ _
  have Ϡ : 8 * C0 ≤ B := le_max_right _ _
  have ϟ : 0 < B := ĭ Ϩ
  refine ⟨2 * (Real.exp 2 * B), mul_pos (by norm_num) (mul_pos (Real.exp_pos 2) ϟ),
    4 * K, ?_⟩
  intro N M ϥ Ϧ ϡ ύ ό Ϗ ώ ϗ ϕ ϖ s Ϣ ϙ ϛ
  let Q : ℝ := (N : ℝ) * (M : ℝ)
  let ϊ : ℝ := 1 - s
  have Ϝ : 0 < ϊ := sub_pos.mpr ϙ
  have ϒ : ϊ ≤ 1 / 8 := by
    dsimp [ϊ]
    linarith
  have ϩ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have Ϫ : (1 : ℝ) ≤ M := by exact_mod_cast Ė M
  have ϧ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [Ġ ϩ Ϫ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ N)]
  have Ϙ : 0 < Q := ĭ ϧ
  have ϣ : 0 ≤ Q := Ϙ.le
  have ϔ := Û ύ ό Ϗ ώ ϗ ϕ ϖ
  have ϋ := Complex.le_def.mp ϔ
  have ϑ : ‖ļ ύ ό‖ =
      (ļ ύ ό).re := by
    have Ϟ := Complex.abs_re_eq_norm.mpr ϋ.2.symm
    rw [Ę ϋ.1] at Ϟ
    exact Ϟ.symm
  have ϐ :
      2 * (Real.exp 2 * B) * (ļ ύ ό).re *
        Q ^ ((4 * K : ℝ) * ϊ) < ϊ := by
    have hsmall' : 2 * (Real.exp 2 * B) * (ļ ύ ό).re <
        ϊ * Q ^ (-((4 * K : ℝ) * ϊ)) := by
      simpa [Q, ϊ, ϑ] using ϛ
    have Ϛ : 0 < Q ^ ((4 * K : ℝ) * ϊ) := ċ Ϙ _
    calc
      2 * (Real.exp 2 * B) * (ļ ύ ό).re *
          Q ^ ((4 * K : ℝ) * ϊ) <
        (ϊ * Q ^ (-((4 * K : ℝ) * ϊ))) *
          Q ^ ((4 * K : ℝ) * ϊ) :=
        mul_lt_mul_of_pos_right hsmall' Ϛ
      _ = ϊ := by
        rw [Real.rpow_neg ϣ]
        field_simp
  have ϓ := à ύ ό Ϗ ώ
    ϗ ϕ ϖ Ϥ Ϩ Ϡ ϧ Ϝ ϒ
    (λ m ↦ by simpa [Q, mul_assoc] using ϝ ύ ό ϗ ϕ ϖ m) ϐ
  simpa [ϊ] using ϓ
def Á (C : ℝ) (D : ℕ) : Prop :=
  0 < C ∧
    ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
      (chi : Ā N) (psi : Ā M),
      chi ^ 2 = 1 → psi ^ 2 = 1 → chi ≠ 1 → psi ≠ 1 →
        ą chi psi ≠ 1 →
        ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
          C * ‖ļ chi psi‖ <
            (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
            0 < (Ň chi psi s).re

lemma Ľ6 :
    ∃ C : ℝ, ∃ D : ℕ, Á C D := by
  obtain ⟨C, ϋ, D, ϊ⟩ := ŀ5
  exact ⟨C, D, ϋ, ϊ⟩
lemma ì {C : ℝ} {D : ℕ}
    (ϑ : Á C D)
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1)
    (ϕ : ύ ≠ 1) (ϓ : ό ≠ 1)
    (ϔ : ą ύ ό ≠ 1)
    {s : ℝ} (Ϗ : 7 / 8 ≤ s) (ώ : s < 1)
    (ϖ : (Ň ύ ό s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * ‖ļ ύ ό‖ := by
  apply le_of_not_gt
  intro ϐ
  have ϒ := ϑ.2 ύ ό ϋ ϊ ϕ ϓ ϔ
    s Ϗ ώ ϐ
  linarith
lemma ü {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϊ : Ā M)
    (ϑ : ό ≠ 1) (ϐ : ą ό ϊ ≠ 1) :
    ‖ļ ό ϊ‖ ≤
      ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ϊ.LFunction 1‖ := by
  have ώ := æ ό ϑ
  have ύ := æ (ą ό ϊ) ϐ
  have ϒ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have Ϗ : 0 ≤ 1 + Ă N := by linarith [Đ ϒ]
  have ϋ : 0 ≤
      (ł * (1 + Ă N)) * ‖ϊ.LFunction 1‖ :=
    ĕ (ĕ ų.le Ϗ) (Ĕ _)
  rw [ļ, ē, ē]
  calc
    ‖ό.LFunction 1‖ * ‖ϊ.LFunction 1‖ *
        ‖(ą ό ϊ).LFunction 1‖ ≤
      (ł * (1 + Ă N)) *
        ‖ϊ.LFunction 1‖ *
          (ł * (1 + Ă (N.lcm M))) := by
      exact Ġ (Ą ώ (Ĕ _)) ύ
        (Ĕ _) ϋ
    _ = ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ϊ.LFunction 1‖ := by ring
lemma Ŀ4 {C : ℝ} {D : ℕ}
    (ώ : Á C D)
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1)
    (ϓ : ύ ≠ 1) (ϔ : ό ≠ 1)
    (ϒ : ą ύ ό ≠ 1)
    {s : ℝ} (ϐ : 7 / 8 ≤ s) (Ϗ : s < 1)
    (ϑ : (Ň ύ ό s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * (ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ό.LFunction 1‖) := by
  exact (ì ώ ύ ό ϋ ϊ
    ϓ ϔ ϒ ϐ Ϗ ϑ).trans
      (ă (ü ύ ό ϓ ϒ)
        ώ.1.le)
def Ŗ
    (C : ℝ) (N : ℕ) (ϊ : ℝ) : ℝ :=
  C * ł ^ 2 * (1 + Ă N) * (1 + ϊ⁻¹)
lemma Ï {C ϊ : ℝ} {N : ℕ}
    (ϐ : 0 < C) (Ϗ : 0 < N) (ό : 0 < ϊ) :
    0 < Ŗ C N ϊ := by
  have ύ : (1 : ℝ) ≤ N := by exact_mod_cast Ϗ
  have ώ : 0 < 1 + Ă N := by
    linarith [Đ ύ]
  have ϋ : 0 < 1 + ϊ⁻¹ := by
    have : 0 < ϊ⁻¹ := inv_pos.mpr ό
    linarith
  unfold Ŗ
  exact mul_pos (mul_pos (mul_pos ϐ (pow_pos ų 2)) ώ)
    ϋ
def Ř
    (C ϊ s : ℝ) (N : ℕ) : ℝ :=
  ((1 - s) / Ŗ C N (ϊ / 2)) *
    (N : ℝ) ^ (-ϊ)
lemma ļ9 {C ϊ s : ℝ} {N : ℕ}
    (Ϗ : 0 < C) (ό : 0 < ϊ) (ύ : 0 < N) (ώ : s < 1) :
    0 < Ř C ϊ s N := by
  have ϋ := Ï Ϗ ύ
    (div_pos ό zero_lt_two)
  unfold Ř
  exact mul_pos (div_pos (sub_pos.mpr ώ) ϋ)
    (ċ (by exact_mod_cast ύ) (-ϊ))
lemma ľ5 {x ϊ : ℝ}
    (ώ : 1 ≤ x) (ϋ : 0 < ϊ) :
    1 + Ă x ≤ (1 + ϊ⁻¹) * x ^ ϊ := by
  have ό : 1 ≤ x ^ ϊ := by
    simpa using ķ zero_le_one ώ ϋ.le
  have ύ := Real.log_le_rpow_div (Į ώ) ϋ
  calc
    1 + Ă x ≤ x ^ ϊ + x ^ ϊ / ϊ := add_le_add ό ύ
    _ = (1 + ϊ⁻¹) * x ^ ϊ := by
      rw [ė]
      ring
lemma Ľ5 {N M : ℕ}
    (ϑ : 0 < N) (ϒ : 0 < M) {ϊ : ℝ} (ώ : 0 < ϊ) :
    1 + Ă (N.lcm M) ≤
      (1 + ϊ⁻¹) * ((N : ℝ) * (M : ℝ)) ^ ϊ := by
  have Ϗ : 0 < N * M := Nat.mul_pos ϑ ϒ
  have ό : N.lcm M ≤ N * M :=
    Nat.le_of_dvd Ϗ (Nat.lcm_dvd_mul N M)
  have ϐ : (0 : ℝ) < N.lcm M := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero ϑ.ne' ϒ.ne')
  have ύ : (N.lcm M : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast ό
  have ϋ : (1 : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Ϗ.ne'
  calc
    1 + Ă (N.lcm M) ≤ 1 + Ă (N * M : ℕ) := by
      simpa [add_comm] using add_le_add_left (đ ϐ ύ) 1
    _ ≤ (1 + ϊ⁻¹) * (N * M : ℕ) ^ ϊ :=
      ľ5 ϋ ώ
    _ = (1 + ϊ⁻¹) * ((N : ℝ) * (M : ℝ)) ^ ϊ := by
      norm_num
lemma ľ9 {prefactor ό base ϊ ϋ ώ value : ℝ}
    (ϑ : 0 < prefactor) (ϔ : 0 < ό) (ϖ : 1 ≤ base)
    (Ϙ : ϊ + ϋ ≤ ώ)
    (ϒ : prefactor * base ^ (-ϊ) ≤
      ό * base ^ ϋ * value) :
    (prefactor / ό) * base ^ (-ώ) ≤ value := by
  have ύ : 0 < base := ĭ ϖ
  have ϐ : 0 < base ^ ϋ := ċ ύ ϋ
  have Ϗ : 0 < ό * base ^ ϋ := mul_pos ϔ ϐ
  have ϕ :
      (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) ≤ value := by
    rw [div_le_iff₀ Ϗ]
    simpa [mul_assoc, mul_comm, mul_left_comm] using ϒ
  have ϓ :
      (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) =
        (prefactor / ό) * base ^ (-(ϊ + ϋ)) := by
    rw [show -(ϊ + ϋ) = -ϊ + -ϋ by ring,
      ď ύ, Real.rpow_neg ύ.le]
    field_simp
    rw [← ď ύ]
    norm_num
  have ϗ : base ^ (-ώ) ≤ base ^ (-(ϊ + ϋ)) :=
    Č ϖ (by linarith)
  calc
    (prefactor / ό) * base ^ (-ώ) ≤
        (prefactor / ό) * base ^ (-(ϊ + ϋ)) :=
      ă ϗ (div_nonneg ϑ.le ϔ.le)
    _ = (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) :=
      ϓ.symm
    _ ≤ value := ϕ
lemma ļ7 (s : ℝ) : (riemannZeta s).im = 0 := by
  have ϊ := riemannZeta_conj (s : ℂ)
  have ϋ := congrArg Complex.im ϊ
  simp at ϋ
  linarith
lemma Ľ7 :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ s : ℝ, 1 - eta < s → s < 1 → (riemannZeta s).re < 0 := by
  have ώ : Tendsto (λ s : ℝ ↦ (s : ℂ))
      (nhdsWithin 1 (Iio 1)) (nhdsWithin 1 ({1}ᶜ : Set ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with s ϔ
      have ϑ : s ≠ 1 := ne_of_lt (Set.mem_Iio.mp ϔ)
      change (s : ℂ) ≠ 1
      exact_mod_cast ϑ
  have ό : Tendsto
      (λ s : ℝ ↦ (((s : ℂ) - 1) * riemannZeta s).re)
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_residue_one.comp ώ) using 1 <;>
        simp [Function.comp_def]
  have ϊ : ∀ᶠ s : ℝ in nhdsWithin 1 (Iio 1),
      0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    ό (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨eta, ϒ, ϐ⟩ := Metric.mem_nhdsWithin_iff.mp ϊ
  refine ⟨eta, ϒ, ?_⟩
  intro s ϓ ϋ
  have Ϗ : dist s 1 < eta := by
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr ϋ.le)]
    linarith
  have ύ : 0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    ϐ ⟨Ϗ, ϋ⟩
  have ϕ := ļ7 s
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.sub_im, Complex.ofReal_im, Complex.one_im, zero_mul,
    sub_zero] at ύ
  nlinarith
lemma Ľ2 {ϊ : ℝ}
    (Ϗ : 7 / 8 ≤ ϊ) (ώ : ϊ < 1) :
    ∃ s : ℝ, ϊ ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧ (riemannZeta s).re < 0 := by
  obtain ⟨eta, ϒ, ϐ⟩ := Ľ7
  let s := max ϊ (1 - eta / 2)
  have ό : ϊ ≤ s := le_max_left _ _
  have ύ : 7 / 8 ≤ s := Ϗ.trans ό
  have ϋ : s < 1 := by
    apply max_lt ώ
    linarith
  have ϑ : 1 - eta < s := by
    have : 1 - eta < 1 - eta / 2 := by linarith
    exact this.trans_le (le_max_right _ _)
  exact ⟨s, ό, ύ, ϋ, ϐ s ϑ ϋ⟩
lemma Œ {s : ℝ} (ϊ : 7 / 8 ≤ s)
    (ό : s ≤ 1) : (s : ℂ) ∈ Ō := by
  rw [Ō, Metric.mem_ball, Complex.dist_eq]
  have ϋ : s - 2 ≤ 0 := by linarith
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    Ĭ, Ē,
    abs_of_nonpos ϋ]
  norm_num at ϊ ⊢
  linarith
lemma ý {N : ℕ} [Ć N]
    (ό : Ā N) (ϊ : ό ^ 2 = 1)
    (k : ℕ) (s : ℝ) : (Ö ό k s).im = 0 := by
  unfold Ö H.ņ
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j Ϗ
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr ϊ j with ϋ | ύ | ώ
  · simp [ϋ]
  · rw [ύ, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
  · rw [ώ, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
lemma œ {N : ℕ} [Ć N]
    (ϋ : Ā N) (ϊ : ϋ ^ 2 = 1) (ό : ϋ ≠ 1)
    {s : ℝ} (ώ : (s : ℂ) ∈ Ō) :
    (ϋ.LFunction s).im = 0 := by
  have ύ : Summable (λ k : ℕ ↦ Ö ϋ k s) := by
    apply Summable.of_norm
    exact (Ë N).of_nonneg_of_le
      (λ k ↦ Ĕ _) λ k ↦ Ñ ϋ ό k ώ
  rw [Æ ϋ ό ώ]
  unfold ÿ H.ō
  rw [Complex.im_tsum ύ]
  convert tsum_zero with k
  exact ý ϋ ϊ k s
lemma ţ {N : ℕ} [Ć N]
    (ό : Ā N) (ϊ : ό ^ 2 = 1) (Ϗ : ό ≠ 1)
    {s : ℝ} (ύ : 7 / 8 ≤ s) (ϋ : s < 1)
    (ώ : ∀ t : ℝ, s ≤ t → t ≤ 1 → ό.LFunction t ≠ 0) :
    0 < (ό.LFunction s).re := by
  let f : ℝ → ℝ := λ t ↦ (ό.LFunction t).re
  have ϓ : Continuous f := by
    exact Complex.continuous_re.comp
      ((ό.differentiable_LFunction Ϗ).continuous.comp Complex.continuous_ofReal)
  have ϔ : 0 < f 1 := Ţ ό ϊ Ϗ
  by_contra hnot
  have ϖ := œ ό ϊ Ϗ
    (Œ ύ ϋ.le)
  have ϑ : f s ≠ 0 := by
    intro ϙ
    apply ώ s le_rfl ϋ.le
    apply Complex.ext
    · simpa [f] using ϙ
    · simpa using ϖ
  have ϒ : f s < 0 := lt_of_le_of_ne (le_of_not_gt hnot) ϑ
  have ϐ : 0 ∈ Icc (f s) (f 1) := ⟨ϒ.le, ϔ.le⟩
  obtain ⟨t, ϗ, Ϙ⟩ := intermediate_value_Icc ϋ.le ϓ.continuousOn ϐ
  have ϕ := œ ό ϊ Ϗ
    (Œ (ύ.trans ϗ.1) ϗ.2)
  apply ώ t ϗ.1 ϗ.2
  apply Complex.ext
  · simpa [f] using Ϙ
  · simpa using ϕ
lemma Ð {N : ℕ} [Ć N]
    (ώ : Ā N) [Ć ώ.conductor]
    (ύ : ώ ^ 2 = 1) (ϕ : ώ ≠ 1)
    {s : ℝ} (ϓ : 7 / 8 ≤ s) (ϒ : s < 1)
    (ϔ : ∀ t : ℝ, s ≤ t → t ≤ 1 →
      ώ.primitiveCharacter.LFunction t ≠ 0) :
    0 < (ώ.LFunction s).re := by
  have ϋ := Ű ώ ϕ
  have ϊ := Ž ώ ύ
  have Ϗ := ţ ώ.primitiveCharacter
    ϊ ϋ ϓ ϒ ϔ
  have ϑ := Ľ3 ώ ύ
    (show 0 < s by linarith)
  have ό := Complex.lt_def.mp ϑ
  have ϐ := œ ώ.primitiveCharacter
    ϊ ϋ
    (Œ ϓ ϒ.le)
  rw [ë ώ ϕ, Complex.mul_re]
  rw [ϐ]
  norm_num
  exact mul_pos Ϗ (by simpa using ό.1)
lemma ú {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (Ϗ : Ā N) (ώ : Ā M)
    (ϋ : Ϗ ^ 2 = 1) (ϊ : ώ ^ 2 = 1)
    (ϗ : Ne Ϗ 1) (ϕ : Ne ώ 1)
    (ϖ : Ne (ą Ϗ ώ) 1)
    {s : ℝ} (ύ : 7 / 8 ≤ s) (ό : s < 1) :
    (Ň Ϗ ώ s).re =
      (riemannZeta s).re * (Ϗ.LFunction s).re * (ώ.LFunction s).re *
        ((ą Ϗ ώ).LFunction s).re := by
  have ϐ := ó Ϗ ώ ϋ ϊ
  have ϑ := ļ7 s
  have ϔ := œ Ϗ ϋ ϗ
    (Œ ύ ό.le)
  have ϒ := œ ώ ϊ ϕ
    (Œ ύ ό.le)
  have ϓ := œ (ą Ϗ ώ)
    ϐ ϖ (Œ ύ ό.le)
  simp only [Ň, Ŕ, Complex.mul_re, Complex.mul_im,
    ϑ, ϔ, ϒ, ϓ, mul_zero, zero_mul, add_zero, sub_zero]
  ring
def ő (s : ℝ) : Prop :=
  ∀ (N : ℕ) [Ć N] (chi : Ā N),
    DirichletCharacter.IsPrimitive chi → chi ^ 2 = 1 → Ne chi 1 ->
      ∀ t : ℝ, s ≤ t → t ≤ 1 → Ne (chi.LFunction t) 0

lemma ő.mono {ό s : ℝ}
    (ϋ : ő ό) (h : ό ≤ s) :
    ő s := by
  intro N _ ϐ ϊ ύ Ϗ t ώ ϑ
  exact ϋ N ϐ ϊ ύ Ϗ t (h.trans ώ) ϑ
lemma á {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ό : Ā M)
    {s : ℝ} (ϊ : ϋ.LFunction s = 0) :
    (Ň ϋ ό s).re ≤ 0 := by
  simp [Ň, Ŕ, ϊ]
lemma È {M : ℕ}
    [Ć M] [Ć ((4 : ℕ).lcm M)]
    (ϋ : Ā M)
    (ό : DirichletCharacter.IsPrimitive ϋ)
    (ϊ : ϋ ^ 2 = 1) (ϗ : Ne ϋ 1)
    (ϝ : 4 < M) {s : ℝ} (ϑ : 7 / 8 ≤ s) (ϐ : s < 1)
    (Ϝ : (riemannZeta s).re < 0)
    (Ϗ : ő s) :
    (Ň ľ ϋ s).re ≤ 0 := by
  have ϛ : Ne 4 M := Ne.symm (Nat.ne_of_gt ϝ)
  have Ϙ := ŵ ľ ϋ
    ŧ ό ϛ
  have ϓ := ó ľ ϋ
    Š ϊ
  have ϔ := Ϗ 4 ľ
    ŧ Š
      ŗ
  have ϖ := ţ ľ
    Š ŗ ϑ ϐ ϔ
  have ϕ := Ϗ M ϋ ό ϊ ϗ
  have ϙ := ţ ϋ ϊ ϗ
    ϑ ϐ ϕ
  let _ : Ć (ą ľ ϋ).conductor :=
    ⟨(ą ľ ϋ).conductor_ne_zero⟩
  have ύ := Ž
    (ą ľ ϋ) ϓ
  have ϒ := Ű
    (ą ľ ϋ) Ϙ
  have ώ := Ϗ
    (ą ľ ϋ).conductor
    (ą ľ ϋ).primitiveCharacter
    (ą ľ ϋ).primitiveCharacter_isPrimitive
    ύ ϒ
  have Ϛ := Ð
    (ą ľ ϋ) ϓ Ϙ
      ϑ ϐ ώ
  rw [ú ľ ϋ
    Š ϊ ŗ ϗ Ϙ
      ϑ ϐ]
  exact (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos Ϝ ϖ) ϙ)
      Ϛ).le
def ŀ4 (ϋ : ℝ) (N : ℕ) (ϊ : Ā N)
    (s : ℝ) : Prop :=
  0 < N ∧ DirichletCharacter.IsPrimitive ϊ ∧ ϊ ^ 2 = 1 ∧ Ne ϊ 1 ∧
    ϋ ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧
      ∀ (M : ℕ) [Ć N] [Ć M] [Ć (N.lcm M)]
        (psi : Ā M), N < M ->
          DirichletCharacter.IsPrimitive psi → psi ^ 2 = 1 → Ne psi 1 ->
            (Ň ϊ psi s).re ≤ 0
lemma ŀ6 {ώ : ℝ}
    (ϔ : 7 / 8 ≤ ώ) (ϗ : ώ < 1) :
    ∃ (N : ℕ) (ϕ : Ā N) (s : ℝ),
      ŀ4 ώ N ϕ s := by
  by_cases ϊ : ő ώ
  · obtain ⟨s, ϋ, Ϗ, ό, Ϛ⟩ :=
      Ľ2 ϔ ϗ
    have ϐ := ϊ.mono ϋ
    refine ⟨4, ľ, s, ?_⟩
    refine ⟨by norm_num, ŧ,
      Š, ŗ,
      ϋ, Ϗ, ό, ?_⟩
    intro M _ _ _ ϙ ϟ ύ ϑ Ϝ
    exact È ϙ ύ
      ϑ Ϝ ϟ Ϗ ό Ϛ ϐ
  · rw [ő] at ϊ
    push Not at ϊ
    obtain ⟨N, Ϟ, ϕ, ϒ, ϓ, Ϙ, s,
      ϋ, ϛ, ϖ⟩ := ϊ
    let _ : Ć N := Ϟ
    have ό : s < 1 := by
      apply lt_of_le_of_ne ϛ
      intro ϝ
      apply ϕ.LFunction_apply_one_ne_zero Ϙ
      simpa [ϝ] using ϖ
    refine ⟨N, ϕ, s, ?_⟩
    refine ⟨Ė N, ϒ, ϓ, Ϙ,
      ϋ, ϔ.trans ϋ, ό, ?_⟩
    intro M _ _ _ ϙ _ _ _ _
    exact á ϕ ϙ ϖ
lemma Ľ4 {C ϋ : ℝ} {D N : ℕ}
    {Ϥ : Ā N} {s : ℝ}
    (ϖ : Á C D) (Ϝ : 0 < ϋ)
    (ϥ : ŀ4 (Í ϋ D) N Ϥ s) :
    ∀ (M : ℕ) [Ć M] [Ć (N.lcm M)]
      (Ϗ : Ā M), N < M ->
        DirichletCharacter.IsPrimitive Ϗ → Ϗ ^ 2 = 1 → Ne Ϗ 1 ->
          Ř C ϋ s N * (M : ℝ) ^ (-ϋ) ≤
            (Ϗ.LFunction 1).re := by
  obtain ⟨Ϩ, ϐ, ϔ, Ϭ, Ϡ,
    ϝ, ϒ, ϑ⟩ := ϥ
  let _ : Ć N := ⟨Ϩ.ne'⟩
  intro M _ _ Ϗ ϩ ώ ό Ϛ
  have ϭ : 0 < M := Ė M
  have Ϫ := ŵ Ϥ Ϗ
    ϐ ώ (Ne.symm (Nat.ne_of_gt ϩ))
  have ϟ := ϑ M Ϗ ϩ ώ ό Ϛ
  have ϣ := Ŀ4 ϖ Ϥ Ϗ ϔ ό
    Ϭ Ϛ Ϫ ϝ ϒ ϟ
  have Ϧ := ù Ϗ ό Ϛ
  rw [Ϧ] at ϣ
  have Ϙ := Ţ Ϗ ό Ϛ
  let ϊ : ℝ := ϋ / 2
  let base : ℝ := (N : ℝ) * (M : ℝ)
  let ύ : ℝ := C * ł ^ 2 * (1 + Ă N)
  have ϛ : 0 < ϊ := by
    dsimp [ϊ]
    positivity
  have ϧ : 1 ≤ base := by
    dsimp [base]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Ϩ.ne' ϭ.ne')
  have ϡ : 0 < ύ := by
    have Ϣ : (1 : ℝ) ≤ N := by exact_mod_cast Ϩ
    have ϫ : 0 < 1 + Ă N := by
      linarith [Đ Ϣ]
    dsimp [ύ]
    exact mul_pos (mul_pos ϖ.1 (pow_pos ų 2)) ϫ
  have ϙ : 1 + Ă (N.lcm M) ≤
      (1 + ϊ⁻¹) * base ^ ϊ := by
    simpa [ϊ, base] using Ľ5 Ϩ ϭ ϛ
  have Ϟ : ύ * (1 + Ă (N.lcm M)) * (Ϗ.LFunction 1).re ≤
      ύ * ((1 + ϊ⁻¹) * base ^ ϊ) * (Ϗ.LFunction 1).re :=
    Ą
      (ă ϙ ϡ.le) Ϙ.le
  have ϗ :
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
        Ŗ C N ϊ * base ^ ϊ *
          (Ϗ.LFunction 1).re := by
    calc
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
          ύ * (1 + Ă (N.lcm M)) * (Ϗ.LFunction 1).re := by
        simpa [base, ύ, mul_assoc] using ϣ
      _ ≤ ύ * ((1 + ϊ⁻¹) * base ^ ϊ) *
          (Ϗ.LFunction 1).re := Ϟ
      _ = Ŗ C N ϊ * base ^ ϊ *
          (Ϗ.LFunction 1).re := by
        dsimp [ύ]
        unfold Ŗ
        ring
  have ϓ := ľ9 (sub_pos.mpr ϒ)
    (Ï ϖ.1 Ϩ ϛ) ϧ
      (ľ3 Ϝ D Ϡ) ϗ
  have ϕ : base ^ (-ϋ) =
      (N : ℝ) ^ (-ϋ) * (M : ℝ) ^ (-ϋ) := by
    dsimp [base]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [ϕ] at ϓ
  simpa [Ř, ϊ, mul_assoc] using ϓ
lemma Ł0 :
    ∀ ϊ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (M : ℕ) [Ć M] (ϑ : Ā M), 3 ≤ M ->
        DirichletCharacter.IsPrimitive ϑ → ϑ ^ 2 = 1 → Ne ϑ 1 ->
          c * (M : ℝ) ^ (-ϊ) ≤ (ϑ.LFunction 1).re := by
  intro ϊ ύ
  obtain ⟨C, D, ϓ⟩ := Ľ6
  obtain ⟨N, Ϛ, s, ϒ⟩ := ŀ6
    (í ϊ D)
    (Ľ8 ύ D)
  have ϗ : 0 < N := ϒ.1
  have ϔ : s < 1 := ϒ.2.2.2.2.2.2.1
  let _ : Ć N := ⟨ϗ.ne'⟩
  let c := min (ş ϊ N)
    (Ř C ϊ s N)
  have ϐ : 0 < c := by
    apply lt_min
    · exact ľ6 ϊ N
    · exact ļ9 ϓ.1 ύ ϗ ϔ
  refine ⟨c, ϐ, ?_⟩
  intro M _ ϑ ϙ Ϗ ώ ϕ
  have ό : 0 ≤ (M : ℝ) ^ (-ϊ) :=
    Ď (Nat.cast_nonneg M) (-ϊ)
  by_cases ϖ : M ≤ N
  · have ϋ : c ≤ ş ϊ N := min_le_left _ _
    exact (Ą ϋ ό).trans
      (Ľ1 ϖ ϙ ϑ ώ ϕ)
  · have Ϙ : N < M := Nat.lt_of_not_ge ϖ
    let _ : Ć (N.lcm M) :=
      ⟨Nat.lcm_ne_zero ϗ.ne' (NeZero.ne M)⟩
    have ϋ : c ≤ Ř C ϊ s N :=
      min_le_right _ _
    exact (Ą ϋ ό).trans
      (Ľ4 ϓ ύ ϒ M ϑ Ϙ
        Ϗ ώ ϕ)

end S
end

section
open Filter Real Complex Metric DirichletCharacter H
open scoped Topology
namespace B

lemma Ł8 {q : ℕ} [Ć q] (χ : Ā q)
    {x M t : ℝ} (ϊ : 0 < x) (ώ : 0 < M) (ϋ : 16*M^8*x < 1)
    (ό : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ύ : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M) :
    2*M*x < ‖χ.LFunction (1+x+I*t)‖ := by
  by_contra! h
  have H := χ.norm_LFunction_product_ge_one ϊ t
  simp only [ē,norm_pow] at H
  have H' : (1:ℝ) ≤ (M/x)^3*(2*M*x)^4*M := H.trans (by gcongr)
  have e : (M/x)^3*(2*M*x)^4*M = 16*M^8*x := by field_simp; ring
  linarith [e]
lemma ł0 {q : ℕ} [Ć q] (χ : Ā q) (ϐ : χ ≠ 1)
    {x M t : ℝ} (ϋ : 0 < x) (ύ : 0 < M) (ώ : 16*M^8*x < 1)
    (Ϗ : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ϒ : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M)
    (D : ∀ z ∈ Metric.closedBall (1+x+I*t) (3*x/2), ‖deriv χ.LFunction z‖ ≤ M)
    {z : ℂ} (ϊ : z ∈ Metric.closedBall (1+x+I*t) (3*x/2)) :
    M*x/2 < ‖χ.LFunction z‖ ∧ ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 2/x := by
  let c : ℂ := 1+x+I*t
  have ϓ : c ∈ Metric.closedBall c (3*x/2) := Metric.mem_closedBall_self (by positivity)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (λ z _ ↦ (differentiable_LFunction ϐ z)) D (convex_closedBall c _) ϊ ϓ
  have ϔ : ‖c-z‖ ≤ 3*x/2 := by rw [←dist_eq_norm,dist_comm]; exact ϊ
  have ϑ := Ł8 χ ϋ ύ ώ Ϗ ϒ
  change 2*M*x < ‖χ.LFunction c‖ at ϑ
  have ό : M*x/2 < ‖χ.LFunction z‖ := by
    linarith [norm_sub_norm_le (χ.LFunction c) (χ.LFunction z), ă ϔ ύ.le]
  refine ⟨ό, ?_⟩
  rw [ī, div_le_div_iff₀ (lt_trans (by positivity) ό) ϋ]
  nlinarith [Ą (D z ϊ) ϋ.le]
lemma ŀ8 {q : ℕ} [Ć q] {u : ℝ} (ϊ : 1 < u) :
    ‖LFunctionTrivChar q u‖ ≤ ‖riemannZeta u‖ := by
  have h : (u:ℂ) ≠ 1 := by exact_mod_cast ϊ.ne'
  rw [LFunctionTrivChar_eq_mul_riemannZeta h, ē, norm_prod]
  apply į (Ĕ _)
  apply Finset.prod_le_one (λ _ _ ↦ Ĕ _)
  intro p ϋ
  have ό : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors ϋ).one_le
  have ώ : 0 ≤ (p:ℝ)^(-u) := by positivity
  have ύ := Real.rpow_le_one_of_one_le_of_nonpos ό (show -u ≤ 0 by linarith)
  have e : (1:ℂ) - (p:ℂ)^(-(u:ℂ)) = ((1-(p:ℝ)^(-u):ℝ):ℂ) := by
    push_cast; rw [Complex.ofReal_cpow (by positivity)]; simp
  rw [e, Ĭ, Ē, Ę (by linarith)]; linarith
lemma ŀ7 : ∀ᶠ u : ℝ in 𝓝[>] 1, ∀ (q : ℕ) [Ć q],
    ‖LFunctionTrivChar q u‖ ≤ 2 / (u-1) := by
  have ώ : Tendsto (λ x : ℝ ↦ (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (by
      intro x ύ; change (x:ℂ) ≠ 1; exact_mod_cast (show 1 < x from ύ).ne')
  have Ϗ := (riemannZeta_residue_one.comp ώ).norm.eventually (gt_mem_nhds (show ‖(1:ℂ)‖ < 2 by norm_num))
  filter_upwards [Ϗ, eventually_mem_nhdsWithin] with u ϋ ό
  have ϊ : 1 < u := ό
  intro q _
  apply (ŀ8 ϊ).trans
  apply (le_div_iff₀ (sub_pos.mpr ϊ)).mpr
  change ‖((u:ℂ)-1)*riemannZeta u‖ < 2 at ϋ
  rw [ē, ←ofReal_one, ←ofReal_sub, norm_real, Ē, ĸ (sub_pos.mpr ϊ)] at ϋ
  simpa [mul_comm] using ϋ.le
lemma ŀ9 : 0 ≤ C := by unfold C; positivity

lemma Ł7 {q : ℕ} [Ć q] (χ : Ā q) (ϗ : χ ≠ 1)
    {x r T L D M : ℝ} (ϒ : 0 < x) (ϰ : x ≤ 1/4) (ϓ : 0 < r) (ϱ : r ≤ 1/2)
    (_hL : 0 < L) (Ϟ : 0 < D) (ϴ : 2 ≤ M) (Ϙ : D ≤ M)
    (ϊ : ∀ t : ℝ, |t| ≤ 2*|T|+2 → Ă (Q q t) ≤ L)
    (ϋ : 3*x ≤ 1/(52*L)) (ύ : 16*M^8*x < 1)
    (ϔ : 52*C*L^2 ≤ D) (ϕ : 2*C*L+1/r ≤ M)
    (Ϩ : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ϑ : χ^2 = 1 → 2*D*(x+r) ≤ ‖χ.LFunction 1‖)
    {s : ℂ} (ϖ : |s.re-1| ≤ x/2) (ϧ : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 2/x := by
  have ϩ := (abs_nonneg _).trans ϧ
  have H {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) :=
    Ń6 χ ϗ z (a.trans (ϋ.trans (ı
      (by have := ŀ0 (N:=q) z.im; positivity) (ă (ϊ _ b) (by norm_num)))))
  have ϐ {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) : ‖deriv χ.LFunction z‖ ≤ D := by
    apply (H a b).2.trans; apply le_trans _ ϔ; gcongr; exact ĕ (by norm_num) ŀ9; exact (ŀ0 (N:=q) z.im).trans' (by norm_num); exact ϊ _ b
  have Ϯ : |s.im| ≤ 2*|T|+2 := by rw [Ę ϩ]; linarith
  have Ϫ := ϐ (by linarith : |s.re-1| ≤ 3*x) Ϯ
  by_cases ό : χ^2 = 1 ∧ |s.im| ≤ r
  · let K := {z : ℂ | |z.re-1| ≤ x ∧ |z.im| ≤ r}
    have ϭ : Convex ℝ K := by
      intro a ϝ b Ϝ u v Ϧ ϥ Ϗ
      obtain ⟨ϝ,ϳ⟩ := ϝ; obtain ⟨Ϝ,ϲ⟩ := Ϝ
      change |(u • a + v • b).re-1| ≤ x ∧ |(u • a + v • b).im| ≤ r
      simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul]
      rw [show u*a.re+v*b.re-1=u*(a.re-1)+v*(b.re-1) by linear_combination Ϗ]
      constructor <;> apply (abs_add_le ..).trans <;> rw [abs_mul, abs_mul,Ę Ϧ,Ę ϥ]
      · calc _ ≤ u*x+v*x := by gcongr
             _ = x := by linear_combination x*Ϗ
      · calc _ ≤ u*r+v*r := by gcongr
             _ = r := by linear_combination r*Ϗ
    have Ϭ : ∀ z ∈ K, ‖deriv χ.LFunction z‖ ≤ D := λ z ώ ↦ ϐ (ώ.1.trans (by linarith)) (ώ.2.trans (by linarith [abs_nonneg T]))
    have oneK : (1:ℂ) ∈ K := by change |(1:ℂ).re-1| ≤ x ∧ |(1:ℂ).im| ≤ r; simpa using And.intro ϒ.le ϓ.le
    have ϣ : s ∈ K := ⟨ϖ.trans (by linarith),ό.2⟩
    have ϯ := Convex.norm_image_sub_le_of_norm_deriv_le (λ z _ ↦ (differentiable_LFunction ϗ z)) Ϭ ϭ ϣ oneK
    have d : ‖1-s‖ ≤ x+r := by
      apply (norm_le_abs_re_add_abs_im _).trans
      simp only [sub_re,one_re,sub_im,one_im,zero_sub,abs_neg,abs_sub_comm 1 s.re]; linarith [ό.2]
    have Ϥ : D*(x+r) ≤ ‖χ.LFunction s‖ := by linarith [norm_sub_norm_le (χ.LFunction 1) (χ.LFunction s),ă d Ϟ.le,ϑ ό.1]
    have pos : 0 < ‖χ.LFunction s‖ := Ĳ (by positivity) Ϥ
    refine ⟨norm_pos_iff.mp pos, ?_⟩
    rw [ī,div_le_div_iff₀ pos ϒ]; nlinarith [Ą Ϫ ϒ.le,mul_pos Ϟ ϓ]
  · let c : ℂ := 1+x+I*s.im
    have ϟ : c.re = 1+x := by simp [c,mul_re]
    have Ϡ : c.im = s.im := by simp [c,mul_im]
    have ϫ : ∀ z ∈ closedBall c (3*x/2), ‖deriv χ.LFunction z‖ ≤ M := by
      intro z ώ; rw [mem_closedBall,dist_eq_norm] at ώ
      have a := (abs_re_le_norm (z-c)).trans ώ; have b := (abs_im_le_norm (z-c)).trans ώ
      rw [sub_re,ϟ] at a; rw [sub_im,Ϡ] at b
      apply (ϐ _ _).trans Ϙ
      · rw [abs_le] at a ⊢; constructor <;> linarith [a.1,a.2]
      · have := abs_add_le (z.im-s.im) s.im; rw [sub_add_cancel] at this; linarith [le_abs_self T]
    have ώ : s ∈ closedBall c (3*x/2) := by
      rw [mem_closedBall,dist_eq_norm]; apply (norm_le_abs_re_add_abs_im _).trans; rw [sub_re,sub_im,ϟ,Ϡ,sub_self,abs_zero,add_zero,abs_le]; rw [abs_le] at ϖ; constructor <;> linarith [ϖ.1,ϖ.2]
    have ϙ : ‖(χ^2).LFunction (1+x+2*I*s.im)‖ ≤ M := by
      by_cases Ϛ : χ^2 = 1
      · have ϛ : r < |s.im| := lt_of_not_ge (λ h ↦ ό ⟨Ϛ,h⟩)
        apply (Ń4 s.im χ ϗ ϒ (by linarith) (abs_pos.mp (ϓ.trans ϛ))).trans
        apply le_trans _ ϕ; apply add_le_add
        · exact ă (ϊ _ (by rw [abs_mul]; norm_num; linarith [le_abs_self T])) (by positivity [ŀ9])
        · exact ı ϓ ϛ.le
      · let z : ℂ := 1+x+2*I*s.im
        have ϡ : z.re = 1+x := by simp [z,mul_re,mul_im]
        have Ϣ : z.im = 2*s.im := by simp [z,mul_re,mul_im]
        have B := ϊ z.im (by rw [Ϣ,abs_mul]; norm_num; linarith [le_abs_self T])
        have V := (Ń6 (χ^2) Ϛ z (by rw [ϡ,add_sub_cancel_left,ĸ ϒ]; apply le_trans (by linarith : x ≤ 1/(52*L)); apply ı (by have := ŀ0 (N:=q) z.im; positivity); gcongr)).1
        apply V.trans; nlinarith [ă B ŀ9, ĕ ŀ9 _hL.le,one_div_pos.mpr ϓ]
    obtain ⟨a,b⟩ := ł0 χ ϗ ϒ (by linarith) ύ Ϩ ϙ ϫ ώ
    exact ⟨norm_pos_iff.mp (lt_trans (by positivity) a), b⟩
def E (t a : ℝ) := Real.exp (a*t)
lemma ł5 (t a : ℝ) : 0 < E t a := exp_pos _
lemma ń7 (t a b : ℝ) : E t (a+b) = E t a * E t b := by simp [E, add_mul,Real.exp_add]
lemma ń9 (t a : ℝ) : E t (-a) = (E t a)⁻¹ := by simp [E,Real.exp_neg]
lemma ń3 (t a : ℝ) (n : ℕ) : E t a ^ n = E t (n*a) := by simp [E,mul_assoc,Real.exp_nat_mul]
lemma ľ8 (a b K k : ℝ) (ϊ : a < b) (ό : 0 < k) :
    ∀ᶠ t : ℝ in atTop, K*E t a < k*E t b := by
  have ύ := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr ϊ))).eventually (eventually_gt_atTop (K/k))
  filter_upwards [ύ] with t ϋ
  change K/k < E t (b-a) at ϋ
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ ό).mp ϋ) (ł5 t a)
  rwa [mul_right_comm,←ń7,sub_add_cancel,mul_comm (E t b)] at h
lemma ł2 (A B : ℝ) (ϒ : 0 < A) (ϑ : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ), (q:ℝ) ≤ E t B → ∀ y : ℝ,
    |y| ≤ 2*|E t A|+2 → Ă (Q q y) ≤ E t (1/256) := by
  have ύ := (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0:ℝ)<1/256)).def (show 0 < 1/(A+B+8) by positivity)
  filter_upwards [ύ,ĳ (1:ℝ)] with t ϊ Ϗ
  have ώ : 1 ≤ E t A := Real.one_le_exp (by positivity)
  have ϐ : 1 ≤ E t B := Real.one_le_exp (by positivity)
  intro q ό y ϋ
  rw [ĸ (ł5 ..)] at ϋ
  have H : Q q y ≤ 8 * (E t A*E t B) := by unfold Q; nlinarith [Ą ό (by positivity : 0 ≤ 2+|y|),Ą ϋ (ł5 t B).le,Ą ώ (ł5 t B).le]
  have H' := đ (by unfold Q; positivity) H
  rw [← ń7, ĺ (by norm_num) (ł5 ..).ne', E,Real.log_exp] at H'
  simp only [pow_one] at ϊ
  change ‖t‖ ≤ (1/(A+B+8))*‖E t (1/256)‖ at ϊ
  rw [Ē,ĸ (by linarith),Ē,ĸ (ł5 ..),one_div_mul_eq_div] at ϊ
  have h := (le_div_iff₀ (by positivity)).mp ϊ
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
lemma ń8 (t : ℝ) : E t 0 = 1 := by simp [E]
lemma ń2 (A B : ℝ) (ϓ : 0 < A) (ϒ : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
      (q:ℝ) ≤ E t B → ∀ s : ℂ, |s.re-1| ≤ E t (-1/2) → |s.im| ≤ E t A →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ E t (1/2) := by
  have ύ : 0 < 1/(128*B) := by positivity
  obtain ⟨k,ϐ,ϑ⟩ := S.Ł0 _ ύ
  have p : Tendsto (λ t ↦ 1+E t (-1/3)) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · simpa [E] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1/3:ℝ)<0))).const_add 1
    · exact Ĝ (λ t ↦ show 1 < 1+E t (-1/3) by linarith [ł5 t (-1/3)])
  filter_upwards [p.eventually ŀ7,ł2 A B ϓ ϒ,
    ľ8 (-1/3) 0 1 (1/4) (by norm_num) (by norm_num), ľ8 (-1/32) 0 1 (1/2) (by norm_num) (by norm_num),
    ľ8 0 (1/28) 2 1 (by norm_num) (by norm_num), ľ8 (1/64) (1/28) 1 1 (by norm_num) (by norm_num),
    ľ8 (-1/3+1/256) 0 156 1 (by norm_num) (by norm_num),
    ľ8 (8*(1/28)-1/3) 0 16 1 (by norm_num) (by norm_num),
    ľ8 (2*(1/256)) (1/64) (52*C) 1 (by norm_num) (by norm_num),
    ľ8 (1/256) (1/28) (2*C) (1/2) (by norm_num) (by norm_num),
    ľ8 (1/32) (1/28) 1 (1/2) (by norm_num) (by norm_num),
    ľ8 (1/64-1/3) (-1/128) 2 (k/2) (by norm_num) (by positivity),
    ľ8 (1/64-1/32) (-1/128) 2 (k/2) (by norm_num) (by positivity),
    ľ8 (-1/2) (-1/3) 2 1 (by norm_num) (by norm_num), ľ8 (1/3) (1/2) 2 1 (by norm_num) (by norm_num)] with t hp hlog hx hr hM hDM hna hsm hd hdb1 hdb2 hs1 hs2 hw hfin
  simp only [ń8,one_mul,mul_one] at *
  intro q _ χ ϊ ϋ ό s ϔ Ϗ
  have IX (a : ℝ) : 1 / E t (-a) = E t a := by rw [ń9,one_div,inv_inv]
  obtain ⟨a,b⟩ := Ł7 χ ϊ (x:=E t (-1/3)) (r:=E t (-1/32)) (T:=E t A) (L:=E t (1/256)) (D:=E t (1/64)) (M:=E t (1/28)) (ł5 ..) hx.le (ł5 ..) hr.le (ł5 ..) (ł5 ..) hM.le hDM.le (hlog _ ό) (by
    apply (le_div_iff₀ (mul_pos (by norm_num) (ł5 ..))).mpr; rw [ń7] at hna; linarith) (by
    rw [ń3]; norm_num only [Nat.cast_ofNat]; rw [sub_eq_add_neg,ń7] at hsm; linarith) (by simpa only [ń3,Nat.cast_ofNat] using hd.le) (by
    rw [show (-1/32:ℝ) = -(1/32) by ring,IX]; linarith) (by
    have H := hp q; rw [add_sub_cancel_left] at H; push_cast at H; exact H.trans (Ķ hM.le (ł5 ..).le)) (by
    intro ώ; have h := ϑ q χ (S.î χ ϊ) ϋ ώ ϊ
    have pow := č (show 0 < (q:ℝ) by exact_mod_cast Ė q) ό (neg_nonpos.mpr ύ.le)
    have e : (E t B)^(-(1/(128*B))) = E t (-1/128) := by unfold E; rw [← Real.exp_mul]; congr 1; field_simp
    rw [e] at pow
    have z := le_trans (ă pow ϐ.le) (h.trans (re_le_norm _))
    rw [sub_eq_add_neg,ń7] at hs1 hs2
    norm_num only [neg_div] at *; nlinarith) (by linarith) Ϗ
  refine ⟨a,b.trans ?_⟩
  rw [div_eq_mul_one_div, show (-1/3:ℝ) = -(1/3) by ring, IX]; exact hfin.le
lemma ł1 (A B : ℝ) (ύ : 0 < A) (ό : 0 < B) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
      (q:ℝ) ≤ (Ă X)^B → ∀ s : ℂ, |s.re-1| ≤ 1/Real.sqrt (Ă X) → |s.im| ≤ (Ă X)^A →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.sqrt (Ă X) := by
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (ń2 A B ύ ό),eventually_gt_atTop (1:ℝ)] with X ϊ ϋ
  have e (a : ℝ) : E (Ă (Ă X)) a = (Ă X)^a := by rw [Real.rpow_def_of_pos (Ĺ ϋ),mul_comm]; rfl
  change ∀ (q : ℕ) [Ć q] (χ : Ā q), _ at ϊ
  simp only [Function.comp_apply, e] at ϊ
  rw [Real.sqrt_eq_rpow]; have en : (-1/2:ℝ) = -(1/2) := by ring
  simpa only [en,Real.rpow_neg (Ĺ ϋ).le,one_div] using ϊ

end B
end

section
open Complex Real MeasureTheory Set Filter DirichletCharacter FourierTransform
open scoped Topology
namespace P



abbrev ź (c t : ℝ) : ℂ := (c : ℂ) + I * t
abbrev κ (s : ℂ) : ℂ := (s * (s + 1))⁻¹
abbrev Ń5 {q : ℕ} (χ : Ā q) (Y : ℝ) : ℂ :=
  ∑ k ∈ Ě 1 ⌊Y⌋₊, (ā k : ℂ) * χ k * ((Y : ℂ) - k)
abbrev Ń7 {q : ℕ} [Ć q] (χ : Ā q) (s : ℂ) : ℂ := -deriv χ.LFunction s / χ.LFunction s

lemma Ń9 {c : ℝ} (ϊ : 0 < c) (t : ℝ) : ź c t ≠ 0 := λ e ↦ by
  have := congr_arg re e; simp [ź, mul_re] at this; linarith
lemma ł7 {c : ℝ} (ϊ : 0 < c) (t : ℝ) : ź c t + 1 ≠ 0 := λ e ↦ by
  have := congr_arg re e; simp [ź, mul_re] at this; linarith
lemma ń5 {c : ℝ} (ύ : 0 < c) (t : ℝ) : ‖κ (ź c t)‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  rw [κ, norm_inv, ē]
  have ό : c ^ 2 + t ^ 2 = ‖ź c t‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp [ź, mul_re, mul_im, sq]
  have ϋ : ‖ź c t‖ ≤ ‖ź c t + 1‖ := by
    rw [← sq_le_sq₀ (Ĕ _) (Ĕ _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp [ź, mul_re, mul_im]; nlinarith
  have ϊ : 0 < ‖ź c t‖ := norm_pos_iff.mpr (Ń9 ύ t)
  rw [inv_le_inv₀ (mul_pos ϊ (ϊ.trans_le ϋ)) (by positivity), ό, sq]
  exact ă ϋ ϊ.le
lemma ł8 {c : ℝ} (ϊ : 0 < c) : Integrable (λ t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) :=
  ((integrable_inv_one_add_sq.comp_div ϊ.ne').const_mul (c ^ 2)⁻¹).congr
    (Ĝ λ _ ↦ by field_simp [ϊ.ne'])
lemma Ń8 {c : ℝ} (ϊ : 1 < c) : Summable (λ n : ℕ ↦ ā n / (n : ℝ) ^ c) := by
  refine ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa)).norm).congr λ n ↦ ?_
  rcases eq_or_ne n 0 with rfl | h
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero h, ī, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  simp [norm_real, Ę (Ĉ n)]
lemma ń4 {q : ℕ} (χ : Ā q) {c : ℝ} (t : ℝ) (n : ℕ) :
    ‖LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n‖ ≤
      ā n / (n : ℝ) ^ c := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero h, ī, ē, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  simp only [ź, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero,
    norm_real, Ē, Ę (Ĉ n)]
  gcongr; exact İ (Ĉ n) (χ.norm_le_one n)

lemma ń6 {c y : ℝ} (ώ : 0 < c) (ύ : 0 < y) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ ź c t * κ (ź c t) = if 1 ≤ y then 1 - (y : ℂ)⁻¹ else 0 := by
  let h : ℝ → ℂ := λ u ↦ if 0 ≤ u then cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u) else 0
  have Ϙ : Continuous h := Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id λ _ e ↦ by simp [← e]
  have ϖ : Integrable h := by
    rw [show h = (Ici (0 : ℝ)).indicator (λ u : ℝ ↦ cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u)) by ext; simp [h, indicator, Set.mem_Ici],
      integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi (a := -(c : ℂ)) (by simpa) 0).sub
      (integrableOn_exp_mul_complex_Ioi (a := -((c : ℂ) + 1)) (by simp; linarith) 0)
  have ϐ : ∀ ξ : ℝ, 𝓕 h ξ = κ (ź c (2 * π * ξ)) := λ ξ ↦ by
    rw [Real.fourier_eq']
    have ϗ : (λ v : ℝ ↦ cexp (↑(-2 * π * inner ℝ v ξ) * I) • h v) =
        (Ici (0 : ℝ)).indicator (λ v : ℝ ↦ cexp (-ź c (2 * π * ξ) * v) - cexp (-(ź c (2 * π * ξ) + 1) * v)) := by
      ext v; by_cases Ϗ : 0 ≤ v
      · simp only [h, ź, Ϗ, ↓reduceIte, indicator_of_mem (Set.mem_Ici.mpr Ϗ), smul_eq_mul,
          RCLike.inner_apply, conj_trivial, mul_sub, ← Complex.exp_add]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [h, Ϗ]
    have ϕ : (-ź c (2 * π * ξ)).re < 0 := by simp [ź, mul_re]; linarith
    have ϔ : (-(ź c (2 * π * ξ) + 1)).re < 0 := by simp [ź, mul_re]; linarith
    rw [ϗ, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_sub (integrableOn_exp_mul_complex_Ioi ϕ 0) (integrableOn_exp_mul_complex_Ioi ϔ 0),
      integral_exp_mul_complex_Ioi ϕ 0, integral_exp_mul_complex_Ioi ϔ 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg]
    rw [div_sub_div _ _ (Ń9 ώ _) (ł7 ώ _), one_mul, mul_one,
      show ź c (2 * π * ξ) + 1 - ź c (2 * π * ξ) = 1 by ring, one_div]
  have ϒ : Integrable (𝓕 h) :=
    ((ł8 ώ).comp_mul_left' (by positivity : (2 * π) ≠ 0)).mono'
      (show Continuous (𝓕 h) by rw [show 𝓕 h = _ from funext ϐ]; exact Continuous.inv₀ (by fun_prop) λ ξ ↦ mul_ne_zero (Ń9 ώ _) (ł7 ώ _)).aestronglyMeasurable
      (Ĝ λ ξ ↦ by rw [ϐ]; exact ń5 ώ _)
  have ϊ := congr_fun (Ϙ.fourierInv_fourier_eq ϖ ϒ) (Ă y)
  rw [Real.fourierInv_eq'] at ϊ
  simp_rw [ϐ, smul_eq_mul, RCLike.inner_apply, conj_trivial] at ϊ
  have ό := Measure.integral_comp_mul_left (g := λ t : ℝ ↦ cexp (↑(Ă y * t) * I) * κ (ź c t)) (a := 2 * π)
  rw [ĸ (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at ό
  rw [show (λ ξ : ℝ ↦ cexp (↑(2 * π * (Ă y * ξ)) * I) * κ (ź c (2 * π * ξ))) =
      λ ξ : ℝ ↦ cexp (↑(Ă y * (2 * π * ξ)) * I) * κ (ź c (2 * π * ξ)) by ext ξ; rw [show 2 * π * (Ă y * ξ) = Ă y * (2 * π * ξ) by ring], ό] at ϊ
  have ϓ := congr_arg ((y : ℂ) ^ (c : ℂ) * ·) ϊ
  have ϑ : (y : ℂ) ^ (c : ℂ) * ((2 * π)⁻¹ • ∫ t : ℝ, cexp (↑(Ă y * t) * I) * κ (ź c t)) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ ź c t * κ (ź c t) := by
    rw [real_smul, ← mul_assoc, mul_comm ((y : ℂ) ^ (c : ℂ)), mul_assoc, ← integral_const_mul]
    simp only [one_div, ofReal_inv, ofReal_mul, ofReal_ofNat]
    congr 1; refine integral_congr_ae (Ĝ λ t ↦ ?_)
    dsimp only; rw [← mul_assoc]; congr 1
    rw [cpow_def_of_ne_zero (Ĥ ύ.ne'), cpow_def_of_ne_zero (Ĥ ύ.ne'),
      ← Complex.exp_add, ← ofReal_log ύ.le]; congr 1; dsimp [ź]; ring
  rw [ϑ] at ϓ; rw [ϓ]; dsimp only [h]
  by_cases ϋ : 1 ≤ y
  · simp only [ϋ, Đ ϋ, ↓reduceIte, mul_sub]
    rw [cpow_def_of_ne_zero (Ĥ ύ.ne'), ← ofReal_log ύ.le, ← Complex.exp_add, ← Complex.exp_add,
      show (Ă y : ℂ) * c + -(c : ℂ) * Ă y = 0 by ring,
      show (Ă y : ℂ) * c + -((c : ℂ) + 1) * Ă y = -(Ă y : ℂ) by ring,
      Complex.exp_zero, Complex.exp_neg, ← ofReal_exp, Real.exp_log ύ]
  · simp [ϋ, not_le.mpr (Real.log_neg ύ (not_le.mp ϋ))]
lemma Ń1 {c : ℝ} (ύ : 1 < c) (ϗ : c ≤ 2) :
    (∑' n : ℕ, ā n / (n : ℝ) ^ c) ≤ 6 / (c - 1) ^ 2 := by
  set d := (c - 1) / 2
  have ϑ : 0 < d := by positivity
  have ϐ : ∀ n : ℕ, ā n / (n : ℝ) ^ c ≤ (1 / d) * ((n : ℝ) ^ (1 + d))⁻¹ := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ϕ
    · simp; positivity
    have ϋ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ϕ)
    have ϖ : Ă (n : ℝ) ≤ (n : ℝ) ^ d / d := by
      have := Real.log_le_sub_one_of_pos (ċ ϋ d)
      rw [Real.log_rpow ϋ] at this; rw [le_div_iff₀ ϑ]; linarith
    refine (Ķ (ArithmeticFunction.vonMangoldt_le_log.trans ϖ) (by positivity)).trans_eq ?_
    rw [show (n : ℝ) ^ c = (n : ℝ) ^ d * (n : ℝ) ^ (1 + d) by rw [← ď ϋ]; congr 1; dsimp [d]; ring]
    field_simp [ϑ.ne', (ċ ϋ d).ne', (ċ ϋ (1 + d)).ne']
  have ό : Summable (λ n : ℕ ↦ ((n : ℝ) ^ (1 + d))⁻¹) := Real.summable_nat_rpow_inv.mpr (by linarith)
  have ϒ : (∑' n : ℕ, ((n : ℝ) ^ (1 + d))⁻¹) ≤ 1 + 1 / d := by
    rw [ό.tsum_eq_zero_add, show ((0 : ℕ) : ℝ) ^ (1 + d) = 0 by simp [Real.zero_rpow (by linarith : 1 + d ≠ 0)],
      inv_zero, zero_add]
    let f : ℝ → ℝ := λ x ↦ (x + 1) ^ (-(1 + d))
    have ϊ : (Ioi (0 : ℝ)).indicator f = λ x ↦ (Ioi (1 : ℝ)).indicator (λ y : ℝ ↦ y ^ (-(1 + d))) (x + 1) := by
      ext x; by_cases Ϗ : 0 < x <;> simp [f, indicator, Set.mem_Ioi, Ϗ, show 1 < x + 1 ↔ 0 < x by constructor <;> intro h <;> linarith]
    have ϓ := (show AntitoneOn f (Ici 0) from λ x Ϗ y _ hxy ↦
      č (by linarith [Set.mem_Ici.mp Ϗ]) (by linarith) (by linarith)).tsum_le_integral
        (by rw [← integrable_indicator_iff measurableSet_Ioi, ϊ]
            exact ((integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)).comp_add_right 1)
        (λ _ ϐ ↦ Ď (by linarith [Set.mem_Ioi.mp ϐ]) _)
    have ώ : ∫ x in Ioi (0 : ℝ), f x = 1 / d := by
      rw [← integral_indicator measurableSet_Ioi, ϊ, integral_add_right_eq_self,
        integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
        show -(1 + d) + 1 = -d by ring, Real.one_rpow]; field_simp [ϑ.ne']
    rw [show f 0 = 1 by simp [f], ώ] at ϓ
    rwa [show (λ n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + d))⁻¹) = λ n : ℕ ↦ f n by
      ext n; dsimp [f]; rw [Real.rpow_neg (by positivity)]; push_cast; rfl]
  have ϔ : 0 < c - 1 := sub_pos.mpr ύ
  exact ((Ń8 ύ).tsum_le_tsum ϐ (ό.mul_left _)).trans <|
    (tsum_mul_left.le.trans (ă ϒ (by positivity))).trans <| by
      rw [show 1 / d * (1 + 1 / d) = 2 * (c + 1) / (c - 1) ^ 2 by dsimp [d]; field_simp [ϔ.ne']; ring]
      gcongr; linarith
lemma Ń2 {q : ℕ} [Ć q] (χ : Ā q) {X c : ℝ} (ϛ : 1 ≤ X) (ϓ : 1 < c) :
    Ń5 χ X = (1 / (2 * π : ℂ)) * ∫ t : ℝ, Ń7 χ (ź c t) * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) := by
  have ϊ : 0 < X := ĭ ϛ
  have ϋ : 0 < c := zero_lt_one.trans ϓ
  let F : ℕ → ℝ → ℂ := λ n t ↦
    LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n * (X : ℂ) ^ (ź c t + 1) * κ (ź c t)
  have Ϙ : ∀ n, AEStronglyMeasurable (F n) volume := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ό
    · simp [F, LSeries.term]; exact aestronglyMeasurable_const
    refine Continuous.aestronglyMeasurable ?_
    dsimp [F, κ]; simp only [LSeries.term_of_ne_zero ό]
    have ϐ : Continuous (λ t : ℝ ↦ (n : ℂ) ^ ź c t) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr ό))
    have Ϝ : Continuous (λ t : ℝ ↦ (X : ℂ) ^ (ź c t + 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Ĥ ϊ.ne'))
    exact ((continuous_const.div ϐ λ _ ↦ by rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ό)]; exact Complex.exp_ne_zero _).mul Ϝ).mul
      (Continuous.inv₀ (by fun_prop) λ t ↦ mul_ne_zero (Ń9 ϋ t) (ł7 ϋ t))
  have ϙ : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ) ≠ ⊤ := by
    have ϖ : ∀ n, ∫⁻ t, ‖F n t‖ₑ ≤
        ENNReal.ofReal ((ā n / (n : ℝ) ^ c) * X ^ (c + 1)) * ∫⁻ t, ENNReal.ofReal ((c ^ 2 + t ^ 2)⁻¹) := λ n ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono λ t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity [Ĉ n]), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [F]; rw [ē, ē, ě ϊ]
      simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
      exact Ġ (Ą (ń4 χ t n) (by positivity)) (ń5 ϋ t) (Ĕ _) (by positivity)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum ϖ)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_
      ((hasFiniteIntegral_iff_ofReal (Ĝ λ _ ↦ by positivity)).mp (ł8 ϋ).hasFiniteIntegral).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ by positivity [Ĉ n]) ((Ń8 ϓ).mul_right _)]
    exact ENNReal.ofReal_ne_top
  have ϑ := (MeasureTheory.integral_tsum Ϙ ϙ).symm
  have ϕ : ∀ t : ℝ, (∑' n : ℕ, F n t) = Ń7 χ (ź c t) * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) := λ t ↦ by
    have ώ : 1 < (ź c t).re := by simp [ź, mul_re]; exact ϓ
    have ϗ : ∑' n : ℕ, LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n = Ń7 χ (ź c t) := by
      have ϐ := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ώ
      rw [Ń7, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ώ, Ċ χ ώ, ← ϐ]
      change LSeries _ _ = LSeries _ _; congr 1; funext k; simp [Pi.mul_apply, mul_comm]
    simp_rw [F, mul_assoc, tsum_mul_right, ϗ]
  simp_rw [ϕ] at ϑ
  rw [← ϑ, ← tsum_mul_left]
  have ϔ : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ t : ℝ, F n t =
      if n ∈ Ě 1 ⌊X⌋₊ then (ā n : ℂ) * χ n * ((X : ℂ) - n) else 0 := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ό
    · simp [F, LSeries.term]
    have Ϗ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ό)
    have Ϛ : (λ t : ℝ ↦ F n t) = λ t : ℝ ↦
        ((ā n : ℂ) * χ n * (X : ℂ)) * (((X / n : ℝ) : ℂ) ^ ź c t * κ (ź c t)) := by
      ext t; dsimp [F]; rw [LSeries.term_of_ne_zero ό]
      have hc' : (X : ℂ) ^ (ź c t + 1) / (n : ℂ) ^ ź c t = (X : ℂ) * ((X / n : ℝ) : ℂ) ^ ź c t := by
        rw [add_comm, cpow_add _ _ (Ĥ ϊ.ne'), cpow_one, mul_div_assoc]; congr 1
        rw [cpow_def_of_ne_zero (Ĥ ϊ.ne'), cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ό),
          cpow_def_of_ne_zero (Ĥ (div_pos ϊ Ϗ).ne'), ← Complex.exp_sub,
          ← ofReal_log ϊ.le, ← ofReal_natCast, ← ofReal_log Ϗ.le,
          ← ofReal_log (div_pos ϊ Ϗ).le, Real.log_div ϊ.ne' Ϗ.ne']; congr 1; push_cast; ring
      rw [show (ā n : ℂ) * χ n / (n : ℂ) ^ ź c t * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) =
        (ā n : ℂ) * χ n * ((X : ℂ) ^ (ź c t + 1) / (n : ℂ) ^ ź c t) * κ (ź c t) by ring, hc']; ring
    rw [Ϛ, integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * π : ℂ)), mul_assoc, ń6 ϋ (div_pos ϊ Ϗ)]
    have ύ : 1 ≤ X / n ↔ n ∈ Ě 1 ⌊X⌋₊ := by
      rw [one_le_div Ϗ, Finset.mem_Icc, Nat.le_floor_iff ϊ.le]
      exact ⟨λ h ↦ ⟨Nat.one_le_iff_ne_zero.mpr ό, h⟩, λ h ↦ h.2⟩
    by_cases ϒ : n ∈ Ě 1 ⌊X⌋₊
    · simp only [ϒ, ύ.mpr ϒ, ↓reduceIte, ofReal_div, inv_div]; push_cast; field_simp [Ĥ ϊ.ne']
    · have ϐ : ¬ 1 ≤ X / n := λ h ↦ ϒ (ύ.mp h); simp [ϒ, ϐ]
  simp_rw [ϔ]
  rw [tsum_eq_sum (s := Ě 1 ⌊X⌋₊) (λ _ h ↦ if_neg h)]
  exact (Finset.sum_congr rfl λ _ h ↦ if_pos h).symm
lemma ń1 {q : ℕ} [Ć q] (χ : Ā q) (Ϣ : χ ≠ 1)
    {Y a c T M : ℝ} (ϛ : 1 ≤ Y) (Ϫ : 1 / 2 ≤ a) (Ϗ : a ≤ c) (ϊ : 1 < c) (ϟ : c ≤ 2)
    (Ϥ : 1 ≤ T) (ϥ : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖Ń5 χ Y‖ ≤ (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T + 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
  have ύ : 0 < Y := ĭ ϛ
  have ϋ : 0 < T := ĭ Ϥ
  have ϔ : 0 < c := zero_lt_one.trans ϊ
  let g : ℂ → ℂ := λ s ↦ Ń7 χ s * (Y : ℂ) ^ (s + 1) * κ s
  rw [Ń2 χ ϛ ϊ, ē]
  refine (į (Ĕ _) (by
    rw [one_div, norm_inv, ē, Complex.norm_ofNat, norm_real, Ē, ĸ pi_pos]
    exact inv_le_one_of_one_le₀ (by linarith [pi_gt_three]))).trans ?_
  have ϓ : ∀ t : ℝ, ‖g (ź c t)‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := λ t ↦ by
    have ϒ : 1 < (ź c t).re := by simp [ź, mul_re]; exact ϊ
    have Ϧ : ‖Ń7 χ (ź c t)‖ ≤ 6 / (c - 1) ^ 2 := by
      have ϖ := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ϒ
      rw [Ń7, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ϒ, Ċ χ ϒ,
        show -deriv (LSeries λ x ↦ χ ↑x) (ź c t) / LSeries (λ x ↦ χ ↑x) (ź c t) =
          ∑' n : ℕ, LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n by
            rw [← ϖ]; change LSeries _ _ = LSeries _ _; congr 1; funext k; simp [Pi.mul_apply, mul_comm]]
      have ϑ : Summable (λ n : ℕ ↦ ‖LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n‖) :=
        (Ń8 ϊ).of_norm_bounded λ n ↦ by rw [norm_norm]; exact ń4 χ t n
      exact (norm_tsum_le_tsum_norm ϑ).trans ((ϑ.tsum_le_tsum (ń4 χ t) (Ń8 ϊ)).trans (Ń1 ϊ ϟ))
    dsimp [g]; rw [ē, ē, ě ύ]
    simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    exact Ġ (Ą Ϧ (by positivity)) (ń5 ϔ t) (Ĕ _) (by positivity)
  have ϙ : ∀ s : ℂ, 0 < s.re → χ.LFunction s ≠ 0 → DifferentiableAt ℂ g s := λ s hs hnz ↦ by
    have Ϛ := ĉ Ϣ
    change DifferentiableAt ℂ (λ z ↦ (-deriv χ.LFunction z / χ.LFunction z) * (Y : ℂ) ^ (z + 1) * (z * (z + 1))⁻¹) s
    exact (((Ϛ.deriv.differentiableAt.neg.div Ϛ.differentiableAt hnz).mul
      ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl (Ĥ ύ.ne')))).mul
      ((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).inv
        (mul_ne_zero (λ e ↦ by subst e; simp at hs) (λ e ↦ by have := congr_arg re e; simp at this; linarith))))
  have ό : Integrable (λ t : ℝ ↦ g (ź c t)) :=
    ((ł8 ϔ).const_mul _).mono'
      (continuous_iff_continuousAt.mpr λ t ↦ ContinuousAt.comp (f := ź c)
        (ϙ _ (by simp [ź, mul_re]; exact ϔ)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl Ϣ) (by simp [ź, mul_re]; exact ϊ.le))).continuousAt
        (by fun_prop)).aestronglyMeasurable (Ĝ ϓ)
  have ϗ : ∀ f : ℝ → ℂ, Integrable f → (∀ t : ℝ, ‖f t‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) →
      ‖∫ t in Ioi T, f t‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T := λ f hfi hfb ↦ by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hfi.norm.integrableOn
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ϋ).const_mul _) measurableSet_Ioi λ t ώ ↦
        (hfb t).trans (ă (by
          rw [Real.rpow_neg (ϋ.trans ώ).le, Real.rpow_two]
          exact inv_anti₀ (sq_pos_of_pos (ϋ.trans ώ)) (by nlinarith)) (by positivity))).trans_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ϋ, show -(2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring
  have ϝ : (∫ t : ℝ, g (ź c t)) =
      (∫ t in -T..T, g (ź c t)) + (∫ t in Iic (-T), g (ź c t)) + (∫ t in Ioi T, g (ź c t)) := by
    have ϖ := integral_add_compl measurableSet_Ioc ό (s := Ioc (-T) T)
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [show (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T by
        ext t; simp only [mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]; constructor <;> intro h
        · by_cases ώ : t ≤ -T; exact Or.inl ώ; exact Or.inr (lt_of_not_ge λ ϕ ↦ h ⟨lt_of_not_ge ώ, ϕ⟩)
        · rcases h with h | h <;> intro ϕ <;> linarith [ϕ.1, ϕ.2],
      setIntegral_union (disjoint_left.mpr λ _ ϖ ϕ ↦ by simp only [Set.mem_Iic, Set.mem_Ioi] at ϖ ϕ; linarith)
        measurableSet_Ioi ό.integrableOn ό.integrableOn] at ϖ
    rw [← ϖ]; ring
  have ϐ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (⟨a, -T⟩ : ℂ) (⟨c, T⟩ : ℂ)
    (λ s hs ↦ by
      simp only [mem_reProdIm, uIcc_of_le Ϗ, uIcc_of_le (show -T ≤ T by linarith)] at hs
      exact (ϙ s (by linarith [hs.1.1]) (H s hs.1.1 hs.1.2 (abs_le.mpr hs.2)).1).differentiableWithinAt)
  simp only [smul_eq_mul, show ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I = ź c t by intro; dsimp [ź]; ring,
    show ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I = ź a t by intro; dsimp [ź]; ring] at ϐ
  have Ϟ : (∫ t in -T..T, g (ź c t)) = (∫ t in -T..T, g (ź a t)) +
      I * (∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)) - I * (∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)) := by
    have ϣ := congr_arg ((-I) * ·) ϐ
    simp only [mul_zero, mul_add, mul_sub, neg_mul, ← mul_assoc, I_mul_I, neg_neg, one_mul] at ϣ
    linear_combination ϣ
  have ϧ : ‖∫ t in -T..T, g (ź a t)‖ ≤ 4 * M * Y ^ (a + 1) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * Y ^ (a + 1)) λ t ώ ↦ ?_).trans_eq
      (by rw [sub_neg_eq_add, ĸ (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at ώ
    have Ϝ := (H (ź a t) (by simp [ź, mul_re]) (by simp [ź, mul_re]; exact Ϗ)
      (by simp only [ź, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add]; exact abs_le.mpr ⟨ώ.1.le, ώ.2⟩)).2
    dsimp [g, Ń7, κ]; rw [ē, ē, norm_inv, ← ė, neg_div, norm_neg, ě ύ]
    simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    have ϡ : 1 / 2 ≤ ‖ź a t‖ := by have := abs_re_le_norm (ź a t); simp [ź, mul_re] at this; linarith [le_abs_self a]
    have Ϡ : 1 ≤ ‖ź a t + 1‖ := by have := abs_re_le_norm (ź a t + 1); simp [ź, mul_re] at this; linarith [le_abs_self (a + 1)]
    exact (div_le_div₀ (by positivity) (Ą Ϝ (Ď ύ.le _)) (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 / 2 ≤ ‖ź a t * (ź a t + 1)‖ by rw [ē]; nlinarith)).trans_eq (by ring)
  have Ϙ : ∀ sgn : ℝ, |sgn| = T → ‖∫ x in a..c, g ((x : ℂ) + (sgn : ℂ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := λ sgn hsgn ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Y ^ (c + 1) / T ^ 2) λ x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le Ϗ] at hx
      have Ϝ := (H ((x : ℂ) + (sgn : ℂ) * I) (by simp [mul_re]; exact hx.1.le) (by simp [mul_re]; exact hx.2) (by simp [mul_im, hsgn])).2
      dsimp [g, Ń7, κ]; rw [ē, ē, norm_inv, ← ė, neg_div, norm_neg, ě ύ]
      simp only [add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
      have ϡ : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I‖ := by simpa [mul_im, hsgn] using abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I)
      have Ϡ : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I + 1‖ := by simpa [mul_im, hsgn] using abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I + 1)
      exact div_le_div₀ (by positivity) (Ġ Ϝ (Č ϛ (by linarith [hx.2])) (by positivity) ϥ)
        (by positivity) (by rw [ē, sq]; exact Ġ ϡ Ϡ ϋ.le (Ĕ _))
    · rw [Ę (sub_nonneg.mpr Ϗ)]
      exact (ă (show c - a ≤ 2 by linarith) (by positivity)).trans_eq (by ring)
  change ‖∫ t : ℝ, g (ź c t)‖ ≤ _; rw [ϝ]
  have Ϩ := ϗ _ ό ϓ
  have ϩ : ‖∫ t in Iic (-T), g (ź c t)‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T := by
    rw [show ∫ t in Iic (-T), g (ź c t) = ∫ t in Ioi T, g (ź c (-t)) by
      simpa using integral_comp_neg_Iic (-T) (λ t : ℝ ↦ g (ź c (-t)))]
    exact ϗ _ ό.comp_neg λ t ↦ by simpa [neg_sq] using ϓ (-t)
  have ϑ : ‖∫ t in -T..T, g (ź c t)‖ ≤ 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
    rw [Ϟ]
    have Ϭ : ‖I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by
      rw [ē, norm_I, one_mul]; simpa using Ϙ (-T) (by rw [abs_neg, ĸ ϋ])
    have ϫ : ‖I * ∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by
      rw [ē, norm_I, one_mul]; exact Ϙ T (ĸ ϋ)
    set H := M * Y ^ (c + 1) / T ^ 2
    linarith [Ī ((∫ t in -T..T, g (ź a t)) + I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I))
        (I * ∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)),
      ĩ (∫ t in -T..T, g (ź a t)) (I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)),
      show 4 * M * Y ^ (c + 1) / T ^ 2 = 4 * H by dsimp [H]; ring,
      show 2 * M * Y ^ (c + 1) / T ^ 2 = 2 * H by dsimp [H]; ring]
  set E := (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T
  linarith [ĩ ((∫ t in -T..T, g (ź c t)) + ∫ t in Iic (-T), g (ź c t)) (∫ t in Ioi T, g (ź c t)),
    ĩ (∫ t in -T..T, g (ź c t)) (∫ t in Iic (-T), g (ź c t)),
    show (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T = 2 * E by dsimp [E]; ring]
lemma Ŀ9
    (Ϗ : ∀ A B : ℝ, 0 < A → 0 < B →
      ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
        (q : ℝ) ≤ (Ă X) ^ B → ∀ s : ℂ, |s.re - 1| ≤ 1 / Real.sqrt (Ă X) →
        |s.im| ≤ (Ă X) ^ A →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.sqrt (Ă X)) :
    ∀ B A : ℝ, 0 < B → 0 < A → ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [Ć q] (χ : Ā q), χ.IsPrimitive → χ ≠ 1 →
        (q : ℝ) ≤ (Ă n) ^ B →
        ‖∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k‖ ≤ K * n / (Ă n) ^ A := by
  intro B A Ϫ ϶; refine ⟨1000, by norm_num, ?_⟩
  have ϥ : ∀ᶠ n : ℕ in atTop, 4 ≤ Ă (n : ℝ) :=
    (Real.tendsto_log_atTop.comp ğ).eventually (eventually_ge_atTop (4 : ℝ))
  have ϕ : ∀ᶠ n : ℕ in atTop, (Ă (n : ℝ)) ^ (A + 2) ≤ n := by
    filter_upwards [ğ.eventually
      (((isLittleO_log_rpow_rpow_atTop (A + 2) zero_lt_one).def zero_lt_one).and (ĳ (1 : ℝ)))] with n hn
    simpa [Real.norm_of_nonneg (Ď (Đ hn.2) _),
      Real.norm_of_nonneg (Į hn.2), Real.rpow_one] using hn.1
  have ύ : ∀ᶠ n : ℕ in atTop, (Ă (n : ℝ)) ^ (4 * A + 13) ≤ Real.exp (Real.sqrt (Ă (n : ℝ))) := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ğ)).eventually
        ((isLittleO_rpow_exp_atTop (8 * A + 26)).def zero_lt_one), ϥ] with n hu h4
    simp only [Function.comp_apply] at hu h4
    rw [Real.norm_of_nonneg (Ď (Real.sqrt_nonneg _) _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hu
    rwa [show (Real.sqrt (Ă (n : ℝ))) ^ (8 * A + 26) = (Ă (n : ℝ)) ^ (4 * A + 13) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring] at hu
  filter_upwards [ğ.eventually (Ϗ (2 * A + 10) B (by linarith) Ϫ),
    ϥ, ϕ, ύ, eventually_ge_atTop 4] with n H hL4 ϕ ύ hn4
  intro q _ χ ϧ ϣ Ϧ
  set L := Ă (n : ℝ); set a := 1 - 1 / Real.sqrt L; set c := 1 + 1 / L
  set T := L ^ (2 * A + 10); set h := (n : ℝ) / L ^ (A + 2)
  set U := (n : ℝ) ^ 2 / L ^ (2 * A + 2); set V := (n : ℝ) / L ^ A
  have ϊ : 0 < L := by linarith
  have ϋ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ϴ : 0 ≤ U := by positivity
  have ϳ : 0 ≤ V := by positivity
  have ϛ : 2 ≤ Real.sqrt L := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have ϖ : Real.sqrt L ≤ L := by nlinarith [Real.sq_sqrt ϊ.le]
  have ϩ : 1 / 2 ≤ a := by dsimp [a]; linarith [ı (by norm_num) ϛ]
  have Ϡ : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr ϊ]
  have ϟ : c ≤ 2 := by dsimp [c]; linarith [(div_le_one ϊ).mpr (by linarith : 1 ≤ L)]
  have ϐ : 1 ≤ T := Real.one_le_rpow (by linarith) (by linarith)
  have ώ : 0 < h := by positivity
  have ϰ : 1 ≤ h := by dsimp [h]; rwa [one_le_div (by positivity)]
  have ϯ : h ≤ n := div_le_self ϋ.le (Real.one_le_rpow (by linarith) (by linarith))
  have Ϥ : ∀ Y : ℝ, (n : ℝ) ≤ Y → Y ≤ 2 * n → ‖Ń5 χ Y‖ ≤ 400 * U := λ Y hYn hY2 ↦ by
    have ϱ : 0 < Y := ϋ.trans_le hYn
    have ϵ := ń1 χ ϣ ((show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)).trans hYn) ϩ
      (by dsimp [a, c]; linarith [one_div_pos.mpr ϊ, one_div_pos.mpr (by linarith : 0 < Real.sqrt L)]) Ϡ ϟ ϐ
      (Real.sqrt_nonneg L) λ s ό ϔ Ϛ ↦
        H q χ ϣ ϧ Ϧ s (abs_le.mpr ⟨by linarith, by linarith [ı (by linarith) ϖ]⟩) Ϛ
    have ϡ : Y ^ (c + 1) ≤ 24 * (n : ℝ) ^ 2 := by
      have ό : Y ^ (c + 1) ≤ (2 : ℝ) ^ (c + 1) * (n : ℝ) ^ (c + 1) := by
        rw [← Real.mul_rpow (by norm_num) ϋ.le]; exact ķ (by positivity) hY2 (by linarith)
      have ϔ : (2 : ℝ) ^ (c + 1) ≤ 8 := (Č (by norm_num) (by linarith : c + 1 ≤ (3 : ℝ))).trans_eq (by norm_num)
      have Ϛ : (n : ℝ) ^ (c + 1) ≤ 3 * (n : ℝ) ^ 2 := by
        rw [show c + 1 = 2 + 1 / L by dsimp [c]; ring, ď ϋ, Real.rpow_two,
          Real.rpow_def_of_pos ϋ, mul_one_div_cancel ϊ.ne']
        nlinarith [Real.exp_one_lt_d9, sq_nonneg (n : ℝ)]
      exact ό.trans ((Ġ ϔ Ϛ (by positivity) (by norm_num)).trans_eq (by ring))
    have ϲ : Y ^ (a + 1) ≤ 4 * (n : ℝ) ^ 2 / Real.exp (Real.sqrt L) := by
      have ό : Y ^ (a + 1) ≤ (2 : ℝ) ^ (a + 1) * (n : ℝ) ^ (a + 1) := by
        rw [← Real.mul_rpow (by norm_num) ϋ.le]; exact ķ (by positivity) hY2 (by linarith)
      have ϔ : (2 : ℝ) ^ (a + 1) ≤ 4 := (Č (by norm_num)
        (by dsimp [a]; linarith [one_div_pos.mpr (by linarith : 0 < Real.sqrt L)] : a + 1 ≤ (2 : ℝ))).trans_eq (by norm_num)
      rw [show (n : ℝ) ^ (a + 1) = (n : ℝ) ^ 2 / Real.exp (Real.sqrt L) by
        rw [show a + 1 = 2 + -(1 / Real.sqrt L) by dsimp [a]; ring, ď ϋ, Real.rpow_two,
          Real.rpow_def_of_pos ϋ, show L * -(1 / Real.sqrt L) = -Real.sqrt L by
            field_simp [(by linarith : 0 < Real.sqrt L).ne']; linarith [Real.mul_self_sqrt ϊ.le],
          Real.exp_neg, ė]] at ό
      exact ό.trans ((Ą ϔ (by positivity)).trans_eq (by ring))
    have Ϯ : (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T ≤ 288 * U := by
      rw [show c - 1 = 1 / L by dsimp [c]; ring, one_div_pow, one_div, div_inv_eq_mul]
      have ό : L ^ (2 * A + 2) * L ^ 2 / T ≤ 1 := by
        rw [← Real.rpow_natCast L 2, ← ď ϊ, div_le_one (by positivity)]
        exact Č (by linarith) (by norm_num; linarith)
      refine ((Ķ (ă ϡ (by positivity)) (by positivity)).trans_eq ?_).trans
        ((ă ό (by positivity)).trans_eq (mul_one _))
      dsimp [U]; field_simp [(ċ ϊ (2 * A + 2)).ne', (ĭ ϐ).ne']; ring
    have ϭ : 4 * Real.sqrt L * Y ^ (a + 1) * T ≤ 16 * U := by
      have ϙ : L ^ (4 * A + 13) = L ^ (2 * A + 2) * L * L ^ (2 * A + 10) := by
        rw [show 4 * A + 13 = (2 * A + 2) + 1 + (2 * A + 10) by ring, ď ϊ, ď ϊ, Real.rpow_one]
      have ό : 4 * Real.sqrt L * Y ^ (a + 1) * T ≤ 4 * L * (4 * (n : ℝ) ^ 2 / Real.exp (Real.sqrt L)) * T := by gcongr
      refine (ό.trans_eq ?_).trans ((ă ((div_le_one (Real.exp_pos _)).mpr ύ) (by positivity)).trans_eq (mul_one _))
      dsimp [U, T]; rw [ϙ]; field_simp [(ċ ϊ (2 * A + 2)).ne', (Real.exp_pos _).ne']; ring
    have Ϭ : 4 * Real.sqrt L * Y ^ (c + 1) / T ^ 2 ≤ 48 * U := by
      have ό : L ^ (2 * A + 2) * L / T ^ 2 ≤ 1 / 2 := by
        dsimp [T]; rw [div_le_iff₀ (by positivity), ← Real.rpow_add_one ϊ.ne', ← Real.rpow_natCast _ 2, ← Real.rpow_mul ϊ.le]
        have ϸ : L ^ (2 * A + 2 + 1) * 2 ≤ L ^ (2 * A + 2 + 1 + 1) := by
          rw [Real.rpow_add_one ϊ.ne' (2 * A + 2 + 1)]; exact ă (by linarith) (Ď ϊ.le _)
        have Ϸ : L ^ (2 * A + 2 + 1 + 1) ≤ L ^ ((2 * A + 10) * (2 : ℝ)) :=
          Č (by linarith) (by linarith)
        rw [Nat.cast_ofNat]; linarith
      have ϔ : 4 * Real.sqrt L * Y ^ (c + 1) / T ^ 2 ≤ 4 * L * (24 * (n : ℝ) ^ 2) / T ^ 2 := by gcongr
      refine (ϔ.trans_eq ?_).trans ((ă ό (show 0 ≤ 96 * U by positivity)).trans_eq (by ring))
      dsimp [U]; field_simp [(ċ ϊ (2 * A + 2)).ne', (ĭ ϐ).ne']; ring
    linarith
  have Ϝ : n ≤ ⌊(n : ℝ) + h⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have Ϟ : (h : ℂ) * (∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k) =
      Ń5 χ ((n : ℝ) + h) - Ń5 χ (n : ℝ) -
      (∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)) := by
    dsimp [Ń5]; rw [Nat.floor_natCast,
      show Ě 1 ⌊(n : ℝ) + h⌋₊ = Ě 1 n ∪ Finset.Ioc n ⌊(n : ℝ) + h⌋₊ by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr λ _ a b ↦ by simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega),
      add_sub_right_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl λ _ _ ↦ by push_cast; ring
  have Ϣ : ‖∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)‖ ≤
      h * ((h + 1) * Ă ((n : ℝ) + h)) := by
    refine (norm_sum_le _ _).trans ((Ļ (g := λ _ ↦ h * Ă ((n : ℝ) + h)) λ k hk ↦ ?_).trans ?_)
    · rw [Finset.mem_Ioc] at hk
      have ϝ : (k : ℝ) ≤ n + h := (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (by positivity))
      rw [ē, ē, norm_real, Ē, Ę (Ĉ k),
        show ((((n : ℝ) + h : ℝ) : ℂ) - k) = (((n : ℝ) + h - k : ℝ) : ℂ) by push_cast; ring,
        norm_real, Ē, Ę (by linarith)]
      have ό : ā k * ‖χ k‖ ≤ Ă ((n : ℝ) + h) :=
        (İ (Ĉ k) (χ.norm_le_one k)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (đ (Nat.cast_pos.mpr (by omega)) ϝ))
      exact (Ġ ό (show (n : ℝ) + h - k ≤ h by linarith [show (n : ℝ) < k from Nat.cast_lt.mpr hk.1])
        (by linarith) (Đ (by linarith))).trans_eq (mul_comm _ _)
    · rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      have Ϩ : ((⌊(n : ℝ) + h⌋₊ - n : ℕ) : ℝ) ≤ h + 1 := by rw [Nat.cast_sub Ϝ]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ n + h)]
      exact (Ą Ϩ (ĕ ώ.le (Đ (by linarith)))).trans_eq (by ring)
  have ϑ := congr_arg norm Ϟ
  rw [ē, norm_real, Ē, ĸ ώ] at ϑ
  have ϓ : h * ‖∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k‖ ≤
      800 * U + h * ((h + 1) * Ă ((n : ℝ) + h)) := by
    linarith [Ϥ ((n : ℝ) + h) (by linarith) (by linarith), Ϥ (n : ℝ) le_rfl (by linarith),
      Ī (Ń5 χ ((n : ℝ) + h) - Ń5 χ (n : ℝ))
        (∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)),
      Ī (Ń5 χ ((n : ℝ) + h)) (Ń5 χ (n : ℝ))]
  have Ϙ : 800 * U / h = 800 * V := by
    dsimp [U, V, h]; rw [show L ^ (2 * A + 2) = L ^ A * L ^ (A + 2) by rw [← ď ϊ]; congr 1; ring]
    field_simp [ϋ.ne', (ċ ϊ A).ne', (ċ ϊ (A + 2)).ne']
  have ϫ : (h + 1) * Ă ((n : ℝ) + h) ≤ 4 * V := by
    have ό := đ (by positivity) (show (n : ℝ) + h ≤ 2 * n by linarith)
    rw [ĺ (by norm_num) ϋ.ne'] at ό
    have ϒ : Ă ((n : ℝ) + h) ≤ 2 * L := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine ((Ġ (show h + 1 ≤ 2 * h by linarith) ϒ (Đ (by linarith)) (by positivity)).trans_eq ?_).trans
      ((ă ((div_le_one ϊ).mpr (by linarith : 1 ≤ L)) (by positivity)).trans_eq (mul_one _))
    dsimp [h, V]; rw [show L ^ (A + 2) = L ^ A * L ^ 2 by rw [← Real.rpow_natCast L 2, ← ď ϊ]; push_cast; rfl]
    field_simp [(ċ ϊ A).ne', ϊ.ne']; ring
  have ϗ := (le_div_iff₀' ώ).mpr ϓ
  rw [add_div, mul_div_cancel_left₀ _ ώ.ne', Ϙ] at ϗ
  rw [show 1000 * (n : ℝ) / L ^ A = 1000 * V by dsimp [V]; ring]; linarith
end P
end

namespace V
open Filter Finset
open scoped Topology

lemma Ń0 (ϝ : ∀ B A : ℝ, 0 < B → 0 < A → ∃ K > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    ∀ (d : ℕ) [Ć d] (χ : Ā d), χ.IsPrimitive → χ ≠ 1 → (d : ℝ) ≤ Ă X ^ B →
    ‖∑ n ∈ Icc 1 X, (ā n : ℂ) * χ n‖ ≤ K * X / Ă X ^ A) :
    ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Ă x ^ B → ∀ χ : Ā d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
    ‖∑ n ∈ Icc 1 y, (ā n : ℂ) * χ n‖ ≤ C * x / Ă x ^ A := by
  intro A B Ϛ Ϣ
  obtain ⟨K, Ϩ, h⟩ := ϝ (B + 1) A (by linarith) Ϛ
  obtain ⟨T, Ϡ⟩ := eventually_atTop.mp h
  refine ⟨max 1 (K * (2 : ℝ) ^ A), ĭ (le_max_left _ _), ?_⟩
  have ϥ := ğ.eventually (Real.tendsto_sqrt_atTop.eventually (ĳ (max 3 (T : ℝ))))
  have Ϥ := ğ.eventually (Real.tendsto_log_atTop.eventually (ĳ (2 * (2 : ℝ) ^ B)))
  have ϣ := ğ.eventually ((((isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 1 / 2)).def zero_lt_one).and (ĳ (1 : ℝ))).mono λ X hX ↦ by
    simpa only [Real.norm_of_nonneg (Ď (Đ hX.2) _), Real.norm_of_nonneg (Ď (Į hX.2) _), one_mul] using hX.1)
  filter_upwards [ϥ, Ϥ, ϣ] with x ϙ ϒ ϐ
  intro d ϧ ϗ χ ϕ ϛ y Ϝ
  let _ : Ć d := ⟨by omega⟩
  rw [← Real.sqrt_eq_rpow] at ϐ
  have Ϙ : 3 ≤ Real.sqrt x := (le_max_left 3 _).trans ϙ
  have ϑ : 0 < Real.sqrt x := by linarith
  have ϊ : 0 < (x : ℝ) := Real.sqrt_pos.mp ϑ
  have ύ : 0 < Ă x := Ĳ (by positivity : 0 < 2 * (2 : ℝ) ^ B) ϒ
  have Ϗ : (y : ℝ) ≤ x := Nat.cast_le.mpr Ϝ
  by_cases ώ : (y : ℝ) ≤ Real.sqrt x
  · have ϖ : ‖∑ n ∈ Icc 1 y, (ā n : ℂ) * χ n‖ ≤ Real.sqrt x * Ă x := by
      have ϔ : (1 : ℝ) ≤ x := by nlinarith [Real.sq_sqrt ϊ.le]
      refine (norm_sum_le _ _).trans ((Ļ (g := λ _ ↦ Ă x) λ n hn ↦ ?_).trans ?_)
      · rw [ē, Ĭ, Ē, Ę (Ĉ n)]
        exact (İ (Ĉ n) (χ.norm_le_one n)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (đ (Nat.cast_pos.mpr (mem_Icc.mp hn).1) ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans Ϗ)))
      · simpa [Nat.card_Icc] using Ą ώ (Đ ϔ)
    refine ϖ.trans ?_
    calc Real.sqrt x * Ă x
        ≤ ((x : ℝ) / Ă x ^ (A + 1)) * Ă x := Ą ((le_div_iff₀ (ċ ύ _)).mpr
          ((ă ϐ (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt ϊ.le))) ύ.le
      _ = (x : ℝ) / Ă x ^ A := by rw [ď ύ, Real.rpow_one]; field_simp
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left ϊ.le (le_max_left _ _)
  · have ϓ : Real.sqrt x ≤ y := le_of_not_ge ώ
    have Ϧ : 3 ≤ (y : ℝ) := Ϙ.trans ϓ
    have ό : 0 < Ă y := Ĺ (by linarith)
    have ϋ : Ă x ≤ 2 * Ă y := by have h := đ ϑ ϓ; rw [Real.log_sqrt ϊ.le] at h; linarith
    have Ϟ : (d : ℝ) ≤ Ă y ^ (B + 1) := by
      calc (d : ℝ) ≤ Ă x ^ B := ϗ
        _ ≤ (2 * Ă y) ^ B := ķ ύ.le ϋ Ϣ.le
        _ = (2 : ℝ) ^ B * Ă y ^ B := Real.mul_rpow (by norm_num) ό.le
        _ ≤ Ă y * Ă y ^ B := Ą (by linarith) (by positivity)
        _ = Ă y ^ (B + 1) := by rw [ď ό, Real.rpow_one]; ring
    have ϡ := Ϡ y (by exact_mod_cast ((le_max_right 3 _).trans ϙ).trans ϓ) d χ ϕ ϛ Ϟ
    have ϟ : Ă x ^ A ≤ (2 : ℝ) ^ A * Ă y ^ A := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ό.le]; exact ķ ύ.le ϋ Ϛ.le
    refine ϡ.trans (le_trans (show K * y / Ă y ^ A ≤ K * (2 : ℝ) ^ A * x / Ă x ^ A from
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        calc K * y * Ă x ^ A ≤ K * y * ((2 : ℝ) ^ A * Ă y ^ A) := ă ϟ (by positivity)
          _ = (K * (2 : ℝ) ^ A * Ă y ^ A) * y := by ring
          _ ≤ (K * (2 : ℝ) ^ A * Ă y ^ A) * x := ă Ϗ (by positivity)
          _ = K * (2 : ℝ) ^ A * x * Ă y ^ A := by ring))
      (by gcongr; exact le_max_right (1 : ℝ) _))
end V

end
theorem OMA_SW5_H1.sol :
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in Filter.atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A :=
  V.Ń0 (P.Ŀ9 B.ł1)

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case1Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA_SW5_H1.sol


noncomputable section
namespace V
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
instance (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _
abbrev D := DirichletCharacter ℂ
abbrev Z := ZMod
abbrev Λ := ArithmeticFunction.vonMangoldt
abbrev μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
abbrev ζ : ArithmeticFunction ℝ := ArithmeticFunction.zeta
abbrev φ := Nat.totient
abbrev β := Nat.divisorsAntidiagonal
abbrev γ := @Nat.mem_divisorsAntidiagonal
abbrev η := @Nat.right_ne_zero_of_mem_divisorsAntidiagonal
abbrev θ := @ArithmeticFunction.mul_apply
abbrev κ := @mul_le_mul_of_nonneg_left
abbrev ν := @mul_le_mul_of_nonneg_right
abbrev σ := @mul_le_mul
abbrev τ := @mul_nonneg
abbrev ψ := @abs_of_nonneg
abbrev ω := Real.log_natCast_nonneg
abbrev Γ := @Real.log_le_log
abbrev Δ := @div_le_div_of_nonneg_right
abbrev Θ := @Finset.sum_congr
abbrev Ξ := @Finset.sum_le_sum
abbrev Φ := @Finset.sum_le_sum_of_subset_of_nonneg
abbrev Ψ := @Finset.mem_Icc
abbrev Ω := @Finset.mem_filter
abbrev υ := @Finset.mem_range
abbrev ς := @norm_sum_le
abbrev Α := @pow_le_pow_left₀
abbrev Β := Real.fourierChar
abbrev Ε := @ZMod.stdAddChar
abbrev Ζ := @ArithmeticFunction.vonMangoldt_nonneg
abbrev Η := @ArithmeticFunction.vonMangoldt_le_log
abbrev Κ := ArithmeticFunction.moebius_eq_or
abbrev Μ := @ArithmeticFunction.zeta_apply_ne
abbrev Ν := @DirichletCharacter.norm_le_one
abbrev Ο := @norm_nonneg
abbrev Ρ := @sq_nonneg
abbrev Τ := @Real.sqrt_nonneg
abbrev Υ := @Real.sqrt_le_sqrt
abbrev Χ := @Complex.normSq_eq_conj_mul_self
abbrev À := @Nat.le_div_iff_mul_le
abbrev Á := @Nat.pos_of_ne_zero
abbrev Â := @MeasureTheory.integral_indicator
abbrev Ã := @norm_mul
abbrev Ä := @Finset.mul_sum
abbrev Å := @Finset.sum_mul
abbrev Æ := @Finset.sum_nonneg
abbrev Ç := @Finset.sum_eq_zero
abbrev È := @Finset.sum_add_distrib
abbrev É := @Complex.norm_real
abbrev Ê := @Complex.ofReal_sum
abbrev Ë := @Complex.ofReal_mul
abbrev Ì := Complex.I
abbrev Í := Complex.exp
abbrev Î := @Complex.normSq_eq_norm_sq
abbrev Ï := @Complex.norm_conj
abbrev Ð := @Nat.mul_comm
abbrev Ñ := @Nat.mul_pos
abbrev Ò := @Nat.ne_of_gt
abbrev Ó := @Nat.cast_mul
abbrev Ô := @Nat.one_le_iff_ne_zero
abbrev Õ := @Nat.le_of_lt_succ
abbrev Ö := @Nat.le_mul_of_pos_right
abbrev Ø := @Nat.lt_floor_add_one
abbrev Ù := ArithmeticFunction.vonMangoldt_mul_zeta
abbrev Ú := Real.continuous_fourierChar
abbrev Û := @Circle.smul_def
abbrev Ü := @Nat.pow_log_le_self
abbrev Ý := @Real.log_nonneg
abbrev Þ := @Real.log_mul
abbrev ß := @Real.sqrt_eq_rpow
abbrev à := @Real.sq_sqrt
abbrev á := @Real.rpow_mul
abbrev â := @Finset.sum_comm
abbrev ã := @Finset.le_sup'
abbrev ä := @norm_add_le
abbrev å := @pow_nonneg
abbrev æ := @MeasureTheory.ae_of_all
abbrev ç := @Finset.sum_filter
abbrev è := @Real.log_le_sub_one_of_pos
abbrev é := @Real.mul_self_sqrt
abbrev ê := @nsmul_eq_mul
section
open Finset

lemma č
    {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (y : ℕ) :
    ∑ n ∈ Icc 1 y, ∑ pr ∈ β n,
        F pr.1 pr.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij
    (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases mem_sigma.1 hx with ⟨hn, hp⟩
    rcases γ.1 hp with ⟨a, hn0⟩
    have g : Ne x.2.1 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have h : Ne x.2.2 0 := η hp
    apply mem_sigma.2
    constructor
    · exact Ψ.2 ⟨Ô.2 g, by
        calc
          x.2.1 ≤ x.2.1 * x.2.2 :=
            Ö x.2.1 (Á h)
          _ = x.1 := a
          _ ≤ y := (Ψ.1 hn).2⟩
    · apply Ψ.2
      constructor
      · exact Ô.2 h
      · apply (À (Á g)).2
        simpa [Ð, a] using (Ψ.1 hn).2
  · intro x hx z hz f
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at f
    rcases f with ⟨rfl, rfl⟩
    have e := (γ.1
      (mem_sigma.1 hx).2).1
    have d := (γ.1
      (mem_sigma.1 hz).2).1
    have i : n = n' := e.symm.trans d
    cases i
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases mem_sigma.1 hz with ⟨hm, hk⟩
    have b : 0 < m := (Ψ.1 hm).1
    have c : 0 < k := (Ψ.1 hk).1
    have a : m * k ≤ y :=
      (by
        have := (À b).1 (Ψ.1 hk).2
        simpa [Ð] using this)
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply mem_sigma.2
      constructor
      · exact Ψ.2 ⟨Ñ b c, a⟩
      · exact γ.2 ⟨rfl,
          (Ñ b c).ne'⟩
    · rfl
  · intro x hx
    rfl

def ë (q : ℕ) : Finset (D q) := by
  classical
  exact univ.filter IsPrimitive
def ô (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    (χ : D q) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)), a n * χ (n : Z q)
def ù {q : ℕ} (a : (Z q)ˣ → ℂ)
    (χ : D q) : ℂ := by
  letI : Fintype (Z q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * χ (x : Z q)

def ð (a b : ℕ → ℂ)
    (M N Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if m * n ≤ Y then a m * b n * χ ((m * n : ℕ) : Z q) else 0
def Ė (a b : ℕ → ℂ)
    (M N X : ℕ) {q : ℕ} (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖ð a b M N Y q χ‖
def ą (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, ‖a m‖ ^ 2
def ċ (a : ℕ → ℂ) (n : ℤ) : ℂ :=
  a n.toNat
def ñ (a : ℕ → ℂ) (M q : ℕ)
    (χ : D q) : ℂ :=
  ô (ċ a) 0 M q χ
def ú (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc (0 : ℤ) (M : ℤ), ‖ċ a n‖ ^ 2
def ě (a b : ℕ → ℂ) (M N q : ℕ)
    (χ : D q) : ℂ :=
  ñ a M q χ * ñ b N q χ

lemma aj {q : ℕ} [NeZero q] (x : Z q) :
    star (Ε x) = Ε (-x) := by
  have a : 0 < ringChar (Z q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Á (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply a (φ := Ε) x)
lemma ab {q : ℕ} [NeZero q] (x y : Z q) :
    (∑ a : Z q,
        star (Ε (x * a)) * Ε (y * a)) =
      if x = y then (q : ℂ) else 0 := by
  have b (a : Z q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [aj, ← AddChar.map_add_eq_mul, b]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := Z q) (R' := ℂ) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def Ĝ {q : ℕ} [NeZero q] (f : Z q → ℂ)
    (a : Z q) : ℂ :=
  ∑ x, f x * Ε (x * a)
lemma bd {q : ℕ} [NeZero q] (f : Z q → ℂ) :
    (∑ a : Z q, star (Ĝ f a) * Ĝ f a) =
      (q : ℂ) * ∑ x, star (f x) * f x := by
  classical
  unfold Ĝ
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, x]
    rw [â]
  have b (a x y : Z q) :
      star (Ε (x * a)) * star (f x) *
          (f y * Ε (y * a)) =
        (star (f x) * f y) *
          (star (Ε (x * a)) * Ε (y * a)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ab]
  simp [mul_ite]
  rw [← Å]
  ring

lemma ay (q : ℕ) (f : D q → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ ë q, f χ ≤ ∑ χ, f χ := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := ë q) hf
lemma a1 {q : ℕ} (χ : D q)
    (x : (Z q)ˣ) :
    star (χ (x : Z q)) = χ ((x : Z q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
lemma ū {q : ℕ} [NeZero q]
    (x y : (Z q)ˣ) :
    (∑ χ : D q,
        star (χ (x : Z q)) * χ (y : Z q)) =
      if x = y then ((φ q) : ℂ) else 0 := by
  simp_rw [a1]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      x.isUnit (y : Z q))
lemma b7 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q,
        star (ù a χ) * ù a χ) =
      ((φ q) : ℂ) * ∑ x, star (a x) * a x := by
  classical
  unfold ù
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, y]
    rw [â]
  have b (χ : D q) (x y : (Z q)ˣ) :
      star (χ (x : Z q)) * star (a x) *
          (a y * χ (y : Z q)) =
        (star (a x) * a y) *
          (star (χ (x : Z q)) * χ (y : Z q)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ū]
  simp [mul_ite]
  rw [← Å]
  ring
lemma a6 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q, ‖ù a χ‖ ^ 2) =
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Î]
  push_cast
  simpa only [Χ, RCLike.star_def] using
    (b7 a)
lemma Ŭ {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    ∑ χ ∈ ë q, ‖ù a χ‖ ^ 2 ≤
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ ≤ ∑ χ : D q,
        ‖ù a χ‖ ^ 2 :=
      ay q _ (fun χ => Ρ ‖ù a χ‖)
    _ = _ := a6 a

lemma ō {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ x : Z q, star (χ x) * χ x) = ((φ q) : ℂ) := by
  calc
    _ = ∑ x : Z q, (star χ * χ) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : Z q, (1 : D q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      convert ZMod.card_units_eq_totient q
lemma ak {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      (q : ℂ) * ((φ q) : ℂ) := by
  calc
    _ = ∑ a : Z q,
        star (Ĝ (fun x => χ x) a) *
          Ĝ (fun x => χ x) a := by
      simp only [Ĝ, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : ℂ) * ∑ x : Z q, star (χ x) * χ x :=
      bd (fun x => χ x)
    _ = _ := by rw [ō]
lemma Ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive Ε c]
  simp_rw [star_mul]
  have b (a : Z q) :
      star (gaussSum χ Ε) * star (χ⁻¹ a) *
          (χ⁻¹ a * gaussSum χ Ε) =
        (star (χ⁻¹ a) * χ⁻¹ a) *
          (star (gaussSum χ Ε) * gaussSum χ Ε) := by
    ring
  simp_rw [b]
  rw [← Å]
  rw [ō (χ := χ⁻¹)]
lemma Ō {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    star (gaussSum χ Ε) * gaussSum χ Ε =
      (q : ℂ) := by
  have b : ((φ q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  apply mul_left_cancel₀ b
  calc
    ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) =
      ∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a) :=
      (Ŗ c).symm
    _ = (q : ℂ) * ((φ q) : ℂ) := ak χ
    _ = ((φ q) : ℂ) * (q : ℂ) := by ring
lemma ż {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    Complex.normSq (gaussSum χ Ε) = (q : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Χ]
  simpa only [RCLike.star_def] using Ō a
lemma ļ {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    ‖gaussSum χ Ε‖ ^ 2 = (q : ℝ) := by
  rw [← Î]
  exact ż a

lemma be {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι → ι → ℝ) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (d : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : ℝ} (c : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ B) (b : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j ≤
      B * ∑ i ∈ s, b i ^ 2 := by
  have a (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) ≤ b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have g : 2 * (b i * b j) ≤ b i ^ 2 + b j ^ 2 := by
      nlinarith [Ρ (b i - b j)]
    nlinarith [ν g (hk i hi j hj)]
  have e (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j ≤ B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Θ rfl
        intro i hi
        exact d i hi j hj
      _ ≤ B := c j hj
  have f :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) ≤
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Ä]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Ξ fun i hi => Ξ fun j hj =>
          a i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [È, Ä]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [â]
        simp_rw [Ä]
      _ ≤ (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Ξ fun i hi =>
            κ (c i hi) (Ρ (b i))
        · exact Ξ fun j hj =>
            κ (e j hj) (Ρ (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Å]
        ring
  linarith

lemma ŵ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℝ) : ℂ) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have a (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [a]
  simp_rw [map_sum, map_mul, Å, Ä]
  rw [â]
  apply Θ rfl
  intro i hi
  rw [â]
  apply Θ rfl
  intro j hj
  apply Θ rfl
  intro r hr
  ring
lemma Ŷ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ)
    (k : ι → ι → ℝ)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 ≤ k i j)
    (c : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : ℝ} (e : ∀ i ∈ si, ∑ j ∈ si, k i j ≤ B)
    (d : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ ≤ k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 ≤
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : ℂ := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have a := ŵ sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ) = G at a
  have f : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re a
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := f
    _ ≤ ‖G‖ := Complex.re_le_norm G
    _ ≤ ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact ς _ _
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Ξ fun i hi => ς _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Θ rfl
      intro i hi
      apply Θ rfl
      intro j hj
      simp only [Ã, Ï]
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Ξ fun i hi => Ξ fun j hj =>
        κ (d i hi j hj)
          (τ (Ο _) (Ο _))
    _ ≤ B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      be si k hk c e (fun i => ‖b i‖)
lemma Ű {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, g (e a) ≤ ∑ b, g b := by
  have c : univ.image e ⊆ (univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ univ.image e, g b :=
      (sum_image he.injOn).symm
    _ ≤ ∑ b, g b :=
      Φ c (by
        intro b hb d
        exact hg b)

lemma a7 {D : ℕ} (hD : 0 < D) {z : ℚ}
    (e : z.den ≤ D) (hz : Ne z 0) :
    (1 : ℝ) / (D : ℝ) ≤ |(z : ℝ)| := by
  have b : 1 ≤ z.num.natAbs :=
    Ô.2 (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hz))
  have f : (1 : ℝ) ≤ |(z.num : ℝ)| := by
    calc
      (1 : ℝ) ≤ (z.num.natAbs : ℝ) := by exact_mod_cast b
      _ = |(z.num : ℝ)| := by simp
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have a : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
  have c : (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := by
    gcongr
  calc
    (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := c
    _ ≤ |(z.num : ℝ)| / (z.den : ℝ) := by gcongr
    _ = |(z : ℝ)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos a]
lemma az {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (hx : x.den ≤ Q) (hy : y.den ≤ Q) (c : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(x : ℝ) - (y : ℝ)| := by
  let z : ℚ := x - y
  have d : Ne z 0 := sub_ne_zero.2 c
  have b : z.den ≤ x.den * y.den :=
    Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have a : z.den ≤ Q ^ 2 := by
    calc
      z.den ≤ x.den * y.den := b
      _ ≤ Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    a7 (D := Q ^ 2) (Nat.pow_pos hQ) a d
def ĩ (x y : ℚ) : ℝ :=
  min |(x : ℝ) - (y : ℝ)| (1 - |(x : ℝ) - (y : ℝ)|)
lemma b0 {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (o : 0 ≤ x) (k : x < 1) (n : 0 ≤ y) (m : y < 1)
    (e : x.den ≤ Q) (c : y.den ≤ Q) (j : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ x y := by
  have f := az hQ e c j
  have a : |x - y| < (1 : ℚ) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : ℚ := 1 - |x - y|
  have d : 0 < w := sub_pos.2 a
  have i : w.den ≤ Q ^ 2 := by
    have g : (x - y).den ≤ Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul e c
    simpa [w] using g
  have b : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(w : ℝ)| := by
    simpa only [Nat.cast_pow] using
      a7 (D := Q ^ 2) (Nat.pow_pos hQ) i d.ne'
  have h : |(w : ℝ)| = 1 - |(x : ℝ) - (y : ℝ)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast d
  rw [ĩ, le_min_iff]
  exact And.intro f (h ▸ b)

def ø {q : ℕ} (a : (Z q)ˣ) : ℚ :=
  (a.1.val : ℚ) / (q : ℚ)
lemma ł {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    Nat.Coprime a.1.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
lemma bf {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).den = q := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  have d : ((ø a).den : ℤ) = (q : ℤ) := by
    simpa [ø] using Rat.den_div_eq_of_coprime b c
  exact Int.ofNat_inj.1 d
lemma a8 {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).num = (a.1.val : ℤ) := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  simpa [ø] using Rat.num_div_eq_of_coprime b c
abbrev Ā (Q : ℕ) :=
  Sigma fun q : {q : ℕ // q ∈ Icc 1 Q} => (Z q.1)ˣ
def í {Q : ℕ} (i : Ā Q) : ℚ :=
  ø i.2
lemma Ő {Q : ℕ} (i : Ā Q) :
    (í i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  exact bf i.2
lemma ĝ {Q : ℕ} (i : Ā Q) :
    0 ≤ í i := by
  unfold í ø
  positivity
lemma Ğ {Q : ℕ} (i : Ā Q) :
    í i < 1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  unfold í ø
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
lemma ī (Q : ℕ) :
    Function.Injective (í (Q := Q)) := by
  intro x y g
  have e : 0 < x.1.1 := (Ψ.1 x.1.2).1
  have f : 0 < y.1.1 := (Ψ.1 y.1.2).1
  let _ : NeZero x.1.1 := ⟨e.ne'⟩
  let _ : NeZero y.1.1 := ⟨f.ne'⟩
  have i : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (í x).den := (Ő x).symm
      _ = (í y).den := congrArg Rat.den g
      _ = y.1.1 := Ő y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at i
          have k : q = r := Subtype.ext i
          subst r
          have h : (a.1.val : ℤ) = (b.1.val : ℤ) := by
            calc
              (a.1.val : ℤ) = (ø a).num := (a8 a).symm
              _ = (ø b).num := congrArg Rat.num g
              _ = (b.1.val : ℤ) := a8 b
          have d : a.1.val = b.1.val := Int.ofNat_inj.1 h
          have c : a.val = b.val := ZMod.val_injective q.1 d
          have j : a = b := Units.ext c
          subst b
          rfl
lemma ű {Q : ℕ} (hQ : 0 < Q)
    {x y : Ā Q} (b : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ (í x) (í y) := by
  apply b0 hQ
  · exact ĝ x
  · exact Ğ x
  · exact ĝ y
  · exact Ğ y
  · rw [Ő]
    exact (Ψ.1 x.1.2).2
  · rw [Ő]
    exact (Ψ.1 y.1.2).2
  · intro a
    exact b (ī Q a)

def ì (x : ℝ) : ℂ :=
  circleMap 0 1 (2 * π * x)
@[simp]
lemma ŷ (x : ℝ) : ‖ì x‖ = 1 := by
  simp [ì]
@[simp]
lemma bp : ì 0 = 1 := by
  simp [ì, circleMap_zero]
lemma ē (x y : ℝ) :
    ì (x + y) = ì x * ì y := by
  simpa [ì, mul_add] using
    (circleMap_zero_mul 1 1 (2 * π * x) (2 * π * y)).symm
lemma š (n : ℕ) (x : ℝ) :
    ì ((n : ℝ) * x) = ì x ^ n := by
  rw [ì, ì, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
lemma bq : ì 1 = 1 := by
  simp [ì, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
lemma b8 (n : ℕ) : ì (n : ℝ) = 1 := by
  calc
    ì (n : ℝ) = ì ((n : ℝ) * 1) := by simp
    _ = ì 1 ^ n := š n 1
    _ = 1 := by simp
@[simp]
lemma į (x : ℝ) :
    conj (ì x) = ì (-x) := by
  rw [ì, ì, conj_circleMap_zero]
  congr 2
  ring
def ò (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range N, ì ((j : ℝ) * x)
lemma bo (N : ℕ) (x : ℝ) :
    conj (ò N x) = ò N (-x) := by
  simp [ò, į]
lemma bg (N : ℕ) (x : ℝ) :
    ò N (1 - x) = conj (ò N x) := by
  rw [ò, ò]
  simp_rw [map_sum]
  apply Θ rfl
  intro j hj
  calc
    ì ((j : ℝ) * (1 - x)) =
        ì ((j : ℝ) + (-((j : ℝ) * x))) := by
      congr 1
      ring
    _ = ì (j : ℝ) * ì (-((j : ℝ) * x)) :=
      ē _ _
    _ = 1 * conj (ì ((j : ℝ) * x)) := by
      rw [b8, į]
    _ = conj (ì ((j : ℝ) * x)) := one_mul _
@[simp]
lemma Ž (N : ℕ) (x : ℝ) :
    ‖ò N (-x)‖ = ‖ò N x‖ := by
  rw [← bo]
  exact Ï _
@[simp]
lemma al (N : ℕ) (x : ℝ) :
    ‖ò N (1 - x)‖ = ‖ò N x‖ := by
  rw [bg]
  exact Ï _
@[simp]
lemma ž (N : ℕ) (x : ℝ) :
    ‖ò N |x|‖ = ‖ò N x‖ := by
  by_cases a : 0 ≤ x
  · rw [ψ a]
  · rw [abs_of_neg (lt_of_not_ge a), Ž]
def þ (x : ℝ) : ℝ := min |x| (1 - |x|)
lemma b9 {x : ℝ} (b : Ne x 0) (a : |x| < 1) :
    0 < þ x := by
  rw [þ, lt_min_iff]
  exact And.intro (abs_pos.2 b) (sub_pos.2 a)
def ā (N : ℕ) (x : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ‖ò N x‖ ^ 2
@[simp]
lemma af (N : ℕ) (x : ℝ) :
    ā N (-x) = ā N x := by
  unfold ā
  rw [Ž]
lemma b1 (N : ℕ) (x : ℝ) :
    0 ≤ ā N x := by
  unfold ā
  positivity
@[simp]
lemma br (x : ℝ) : ā 0 x = 0 := by
  simp [ā]
lemma bh (N : ℕ) (x : ℝ) :
    ‖ò N x‖ ≤ N := by
  calc
    ‖ò N x‖ ≤ ∑ j ∈ range N, ‖ì ((j : ℝ) * x)‖ :=
      ς _ _
    _ = N := by simp
lemma am (N : ℕ) (x : ℝ) :
    ā N x ≤ 2 * N := by
  by_cases a : N = 0
  · simp [a]
  have c : (0 : ℝ) < N := by exact_mod_cast Á a
  have b : ‖ò N x‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    exact Α (Ο _) (bh N x) 2
  calc
    ā N x ≤ (2 / (N : ℝ)) * (N : ℝ) ^ 2 := by
      exact κ b (by positivity)
    _ = 2 * N := by field_simp
lemma bi (N : ℕ) (x : ℝ) :
    ò N x = ∑ j ∈ range N, ì x ^ j := by
  apply Θ rfl
  intro j hj
  exact š j x
lemma au (N : ℕ) (x : ℝ) :
    ò N x * (ì x - 1) = ì x ^ N - 1 := by
  rw [bi]
  exact geom_sum_mul (ì x) N
lemma ś {x : ℝ}
    (f : 0 ≤ x) (hx : x ≤ 1 / 2) :
    4 * x ≤ ‖ì x - 1‖ := by
  have a : 0 ≤ π * x := τ pi_pos.le f
  have b : |π * x| ≤ π / 2 := by
    rw [ψ a]
    nlinarith [pi_pos]
  have c := Real.mul_abs_le_abs_sin b
  rw [ψ a] at c
  rw [ì, circleMap_zero]
  norm_num
  have d : (2 : ℂ) * π * x * Ì =
      Ì * ((2 * π * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [d, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * π * x) / 2 = π * x by ring]
  rw [norm_eq_abs, abs_mul, ψ (by norm_num : (0 : ℝ) ≤ 2)]
  have e : 2 / π * (π * x) = 2 * x := by
    field_simp [pi_ne_zero]
  nlinarith [pi_pos]
lemma Ŧ {N : ℕ} {x : ℝ}
    (d : 0 < x) (hx : x ≤ 1 / 2) :
    ‖ò N x‖ ≤ 1 / (2 * x) := by
  have e := ś d.le hx
  have a := congrArg norm (au N x)
  rw [Ã] at a
  have b : ‖ì x ^ N - 1‖ ≤ 2 := by
    calc
      ‖ì x ^ N - 1‖ ≤
          ‖ì x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [ŷ]
  have c : ‖ò N x‖ * ‖ì x - 1‖ ≤ 2 := by
    rw [a]
    exact b
  have g : ‖ò N x‖ * (4 * x) ≤ 2 := by
    calc
      ‖ò N x‖ * (4 * x) ≤
          ‖ò N x‖ * ‖ì x - 1‖ :=
        κ e (Ο _)
      _ ≤ 2 := c
  have f : ‖ò N x‖ * (2 * x) ≤ 1 := by
    nlinarith [Ο (ò N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) d)).2 f
lemma Ĵ {N : ℕ} {x : ℝ}
    (f : Ne x 0) (e : |x| < 1) :
    ‖ò N x‖ ≤ 1 / (2 * þ x) := by
  have d : 0 < |x| := abs_pos.2 f
  by_cases a : |x| ≤ 1 / 2
  · have b : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ ≤ 1 / (2 * |x|) := Ŧ d a
      _ = 1 / (2 * þ x) := by rw [þ, b]
  · have a' : 1 - |x| ≤ 1 / 2 := by linarith
    have c : 0 < 1 - |x| := sub_pos.2 e
    have b : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ = ‖ò N (1 - |x|)‖ := (al N |x|).symm
      _ ≤ 1 / (2 * (1 - |x|)) := Ŧ c a'
      _ = 1 / (2 * þ x) := by rw [þ, b]
lemma Ŝ {N : ℕ} (hN : 0 < N)
    {x : ℝ} (d : Ne x 0) (c : |x| < 1) :
    ā N x ≤ 1 / (2 * (N : ℝ) * þ x ^ 2) := by
  have a := b9 d c
  have b := Ĵ (N := N) d c
  have e : ‖ò N x‖ ^ 2 ≤ (1 / (2 * þ x)) ^ 2 :=
    Α (Ο _) b 2
  unfold ā
  calc
    2 / (N : ℝ) * ‖ò N x‖ ^ 2 ≤
        2 / (N : ℝ) * (1 / (2 * þ x)) ^ 2 := by
      exact κ e (by positivity)
    _ = 1 / (2 * (N : ℝ) * þ x ^ 2) := by
      field_simp [Ò hN, ne_of_gt a]
lemma Ţ (x y : ℚ) :
    þ ((x : ℝ) - (y : ℝ)) = ĩ x y := rfl
lemma ag {N : ℕ} (hN : 0 < N)
    {x y : ℚ} (e : 0 ≤ x) (b : x < 1)
    (d : 0 ≤ y) (c : y < 1) (h : Ne x y) :
    ā N ((x : ℝ) - (y : ℝ)) ≤
      1 / (2 * (N : ℝ) * ĩ x y ^ 2) := by
  have e' : (0 : ℝ) ≤ x := by exact_mod_cast e
  have b' : (x : ℝ) < 1 := by exact_mod_cast b
  have d' : (0 : ℝ) ≤ y := by exact_mod_cast d
  have c' : (y : ℝ) < 1 := by exact_mod_cast c
  have a : Ne (x : ℝ) (y : ℝ) := by exact_mod_cast h
  have g : Ne ((x : ℝ) - (y : ℝ)) 0 := sub_ne_zero.2 a
  have f : |(x : ℝ) - (y : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [Ţ] using
    Ŝ hN g f

def õ (Q : ℕ) : Finset (Ā Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    let : Fintype (Z q.1)ˣ := Fintype.ofFinite _
    exact univ
@[simp]
lemma bj {Q : ℕ} (x : Ā Q) : x ∈ õ Q := by
  rcases x with ⟨q, a⟩; simp [õ]

lemma bk {α : Type*} [DecidableEq α] {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset α) (d f : α → ℝ)
    (hd : ∀ y ∈ S, 0 ≤ d y)
    (t : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ |d y - d z|)
    (w : ∀ y ∈ S, f y ≤ 2 * N)
    (x : ∀ y ∈ S, 0 < d y → f y ≤ 1 / (2 * N * (d y) ^ 2)) :
    ∑ y ∈ S, f y ≤ 2 * N + 3 / δ := by
  let a (y : α) : ℕ := ⌊d y / δ⌋₊
  have p : Set.InjOn a S := by
    intro y hy z hz e
    by_contra hne
    have ø := Nat.floor_le (div_nonneg (hd y hy) hδ.le)
    have ö := Ø (d y / δ)
    have ù := Nat.floor_le (div_nonneg (hd z hz) hδ.le)
    have ú := Ø (d z / δ)
    have î : |d y / δ - d z / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith [show (a y : ℝ) = (a z : ℝ) by exact_mod_cast e]
    have q : δ / δ ≤ |d y - d z| / δ := Δ (t y hy z hz hne) hδ.le
    rw [div_self hδ.ne', ← abs_of_pos hδ, ← abs_div, sub_div] at q
    linarith
  let m : ℕ := ⌊1 / ((N : ℝ) * δ)⌋₊ + 1
  let M : ℕ := (S.image a).sup id + 1
  let g (k : ℕ) : ℝ := if k < m then 2 * N else 1 / (2 * N * ((k : ℝ) * δ) ^ 2)
  have í : (0 : ℝ) < N := by exact_mod_cast hN
  have ë : ∀ y ∈ S, f y ≤ g (a y) := by
    intro y hy
    dsimp [g]
    split_ifs with o
    · exact w y hy
    · have n : 1 ≤ a y := by omega
      have v : (a y : ℝ) * δ ≤ d y := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (hd y hy) hδ.le))
      have c : 0 < (a y : ℝ) * δ := by positivity
      exact (x y hy (c.trans_le v)).trans (by gcongr)
  have ì : ∑ y ∈ S, f y ≤ ∑ k ∈ range (max m M), g k := by
    calc ∑ y ∈ S, f y ≤ ∑ y ∈ S, g (a y) := Ξ ë
      _ = ∑ k ∈ S.image a, g k := (sum_image fun y hy z hz h => p hy hz h).symm
      _ ≤ ∑ k ∈ range (max m M), g k := by
        refine Φ (fun k hk => υ.2 ?_) (fun k _ _ => by dsimp [g]; split_ifs <;> positivity)
        have ð : k ≤ (S.image a).sup id := le_sup (f := id) hk
        omega
  have u : ∑ k ∈ range (max m M), g k = (∑ k ∈ range m, g k) + ∑ k ∈ Ico m (max m M), g k := by
    rw [← sum_range_add_sum_Ico _ (le_max_left m M)]
  have ò : ∑ k ∈ range m, g k ≤ 2 * N + 2 / δ := by
    have e : ∑ k ∈ range m, g k = (m : ℝ) * (2 * N) := by
      calc _ = ∑ _k ∈ range m, (2 * (N : ℝ)) := Θ rfl fun k hk => by simp [g, υ.1 hk]
        _ = _ := by simp
    rw [e]
    have s : ((m - 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) * δ) := Nat.floor_le (by positivity)
    have ï' : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; ring
    rw [ï', add_mul, one_mul]
    have : ((m - 1 : ℕ) : ℝ) * (2 * N) ≤ 2 / δ := by
      calc _ ≤ (1 / ((N : ℝ) * δ)) * (2 * N) := ν s (by positivity)
        _ = 2 / δ := by field_simp
    linarith
  have j : ∀ b, m ≤ b → ∑ k ∈ Ico m b, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (m : ℝ) - 1 / (b : ℝ) := by
    intro b hb; induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; push_cast; ring
  have ô : ∑ k ∈ Ico m (max m M), g k ≤ 1 / δ := by
    calc ∑ k ∈ Ico m (max m M), g k
        ≤ ∑ k ∈ Ico m (max m M), (1 / ((N : ℝ) * δ ^ 2)) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Ξ fun k hk => ?_
          have ó : m ≤ k := (mem_Ico.1 hk).1
          have n : 1 ≤ k := by omega
          have ñ : (1 : ℝ) ≤ k := by exact_mod_cast n
          have õ : (0 : ℝ) < k := by linarith
          dsimp [g]; rw [if_neg (by omega)]
          have r : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
            rw [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          calc 1 / (2 * (N : ℝ) * ((k : ℝ) * δ) ^ 2) = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (2 * (k : ℝ) ^ 2)) := by field_simp
            _ ≤ _ := κ r (by positivity)
      _ = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ) - 1 / ((max m M : ℕ) : ℝ)) := by
          rw [← Ä, j _ (le_max_left m M)]
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ)) :=
          κ (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * ((N : ℝ) * δ) := by
          refine κ ?_ (by positivity)
          have o : 1 / ((N : ℝ) * δ) < (m : ℝ) := by
            have := Ø (1 / ((N : ℝ) * δ)); dsimp [m]; push_cast; linarith
          have i : (0 : ℝ) < m := by positivity
          rw [div_le_iff₀ i]; have := (div_lt_iff₀ (show (0 : ℝ) < (N : ℝ) * δ by positivity)).1 o; linarith
      _ = 1 / δ := by field_simp
  linarith [show 2 / δ + 1 / δ = 3 / δ by ring]

lemma bl {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N) (x : Ā Q) :
    ∑ y ∈ õ Q, ā N ((í x : ℝ) - (í y : ℝ)) ≤
      18 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
  let f (y : Ā Q) : ℝ := ā N ((í x : ℝ) - (í y : ℝ))
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have j : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < δ := by positivity
  have a : ∀ (S : Finset (Ā Q)) (s c : ℝ), (s = 1 ∨ s = -1) →
      (∀ y ∈ S, y ≠ x ∧ þ ((í x : ℝ) - (í y : ℝ)) = s * (í y : ℝ) + c) →
      ∑ y ∈ S, f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 := by
    intro S s c hs hS
    have g := bk hN hδ S (fun y => s * (í y : ℝ) + c) f
      (fun y hy => by rw [← (hS y hy).2]; exact le_min (abs_nonneg _) (by
        have o : (0 : ℝ) ≤ í x := by exact_mod_cast ĝ x
        have n : (í x : ℝ) < 1 := by exact_mod_cast Ğ x
        have r : (0 : ℝ) ≤ í y := by exact_mod_cast ĝ y
        have q : (í y : ℝ) < 1 := by exact_mod_cast Ğ y
        rw [sub_nonneg, abs_le]; constructor <;> linarith))
      (fun y hy z hz e => by
        have i : |s * (í y : ℝ) + c - (s * (í z : ℝ) + c)| = |(í y : ℝ) - (í z : ℝ)| := by
          rcases hs with rfl | rfl
          · simp
          · rw [show (-1 : ℝ) * (í y : ℝ) + c - ((-1 : ℝ) * (í z : ℝ) + c) =
              -((í y : ℝ) - (í z : ℝ)) by ring, abs_neg]
        rw [i]
        exact (ű hQ e).trans (min_le_left _ _))
      (fun y _ => am N _)
      (fun y hy _ => by
        rw [← (hS y hy).2, Ţ]
        exact ag hN (ĝ x) (Ğ x)
          (ĝ y) (Ğ y) (fun h => (hS y hy).1 (ī Q h).symm))
    simpa [δ] using g
  let E := (õ Q).erase x
  have m := (sum_filter_add_sum_filter_not E (fun y => (í x : ℝ) < (í y : ℝ)) f).symm
  have t := (sum_filter_add_sum_filter_not (E.filter fun y => (í x : ℝ) < (í y : ℝ))
    (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2) f).symm
  have p := (sum_filter_add_sum_filter_not (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ))
    (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2) f).symm
  have i : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (-(í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_left (by linarith)]; ring
  have w : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (1 + (í x : ℝ)) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  have v : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (í x : ℝ) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_left (by linarith)]; ring
  have u : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (1 - (í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_right (by linarith)]; ring
  have k : f x ≤ 2 * N := by simpa [f] using am N 0
  have b := sum_erase_add (õ Q) f (bj x)
  change (∑ y ∈ E, f y) + f x = ∑ y ∈ õ Q, f y at b
  linarith [show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity]

def Ą {ι : Type*} (L : ℕ) (x : ι → ℝ)
    (r : Fin L × Fin L) (i : ι) : ℂ :=
  ì ((r.1 : ℕ) * x i) * ì (-((r.2 : ℕ) * x i))
lemma ba {ι : Type*} (L : ℕ) (x : ι → ℝ) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (Ą L x r i) * Ą L x r j =
      ò L (x j - x i) * conj (ò L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Ą, map_mul, į]
  simp only [neg_neg]
  have b (u v : Fin L) :
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := by
    calc
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì (-((u : ℕ) * x i) + (v : ℕ) * x i) *
          ì ((u : ℕ) * x j + (-((v : ℕ) * x j))) := by
            rw [ē, ē]
      _ = ì
          ((-((u : ℕ) * x i) + (v : ℕ) * x i) +
            ((u : ℕ) * x j + (-((v : ℕ) * x j)))) :=
        (ē _ _).symm
      _ = ì
          ((u : ℕ) * (x j - x i) + (-((v : ℕ) * (x j - x i)))) := by
        congr 1
        ring
      _ = ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := ē _ _
  simp_rw [b]
  simp_rw [← Ä]
  rw [← Å]
  have a : (∑ u : Fin L, ì ((u : ℕ) * (x j - x i))) =
      ò L (x j - x i) := by
    rw [ò]
    exact (sum_range (fun u => ì ((u : ℝ) * (x j - x i)))).symm
  have c : (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
      conj (ò L (x j - x i)) := by
    calc
      (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
          ∑ v : Fin L, conj (ì ((v : ℕ) * (x j - x i))) := by
        apply Θ rfl
        intro v hv
        rw [į]
      _ = conj (∑ v : Fin L, ì ((v : ℕ) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (ò L (x j - x i)) := by rw [a]
  rw [a, c]
lemma ah {ι : Type*} {N : ℕ} (hN : 0 < N)
    (x : ι → ℝ) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (Ą (2 * N) x r i) *
          Ą (2 * N) x r j‖ =
      (N : ℝ) * ā (2 * N) (x j - x i) := by
  rw [ba, Ã, Ï]
  unfold ā
  have a : Ne (N : ℝ) 0 := by exact_mod_cast Ò hN
  push_cast
  field_simp [a]
lemma a9 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ r ∈ (univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ õ Q,
          Ą (2 * N)
            (fun y => (í y : ℝ)) r i * b i‖ ^ 2 ≤
      ((N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2)) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  let a : Ā Q → ℝ := fun y => (í y : ℝ)
  let k : Ā Q → Ā Q → ℝ := fun i j =>
    (N : ℝ) * ā (2 * N) (a j - a i)
  apply Ŷ
    (univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (õ Q) (Ą (2 * N) a) b k
  · intro i hi j hj
    dsimp [k]
    exact τ (Nat.cast_nonneg N) (b1 _ _)
  · intro i hi j hj
    dsimp [k, a]
    congr 1
    rw [show (í j : ℝ) - (í i : ℝ) =
      -((í i : ℝ) - (í j : ℝ)) by ring, af]
  · intro i hi
    have c := bl hQ
      (Ñ (by norm_num : 0 < 2) hN) i
    dsimp [k, a]
    calc
      ∑ j ∈ õ Q, (N : ℝ) *
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) =
        (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) := by
            rw [Ä]
      _ = (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í i : ℝ) - (í j : ℝ)) := by
        congr 1
        apply Θ rfl
        intro j hj
        rw [show (í j : ℝ) - (í i : ℝ) =
          -((í i : ℝ) - (í j : ℝ)) by ring, af]
      _ ≤ (N : ℝ) *
          (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2)) := by
        gcongr
      _ = (N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2) := by ring
  · intro i hi j hj
    simpa using (ah hN a i j).le
def Č {Q : ℕ} (b : Ā Q → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ õ Q,
    ì ((n : ℝ) * (í i : ℝ)) * b i
def ė (N : ℕ) :
    Fin N × Fin N → Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
lemma ŝ (N : ℕ) :
    Function.Injective (ė N) := by
  intro p q b
  have a : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) b
  have c : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) b
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact a
lemma Ų {Q N : ℕ}
    (b : Ā Q → ℂ) (p : Fin N × Fin N) :
    ∑ i ∈ õ Q,
        Ą (2 * N) (fun y => (í y : ℝ))
          (ė N p) i * b i =
      Č b p.1.1 := by
  apply Θ rfl
  intro i hi
  dsimp [Ą, ė, Č]
  congr 1
  rw [← ē]
  congr 1
  push_cast
  ring
lemma Ş {Q N : ℕ}
    (b : Ā Q → ℂ) :
    (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ õ Q,
          Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) → ℝ := fun r =>
    ‖∑ i ∈ õ Q,
      Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2
  have a := ŝ N
  have c := Ű (ė N) a g
    (fun r => Ρ _)
  have d : ∑ p : Fin N × Fin N, g (ė N p) =
      (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, Ų]
    simp only [sum_const, card_univ, Fintype.card_fin, ê]
    rw [Ä]
  rw [← d]
  exact c
lemma bm {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  have c := Ş (N := N) b
  have a := a9 hQ hN b
  have h : (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      (N : ℝ) *
        (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          ∑ i ∈ õ Q, ‖b i‖ ^ 2) := by
    exact c.trans (by simpa [mul_assoc] using a)
  have d : (0 : ℝ) < N := by exact_mod_cast hN
  have f : ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left d).1 h
  apply f.trans
  have g : 0 ≤ ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by positivity
  have e : 18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
    push_cast
    nlinarith [Ρ (Q : ℝ)]
  exact ν e g
def Ă {Q : ℕ} (a : ℕ → ℂ) (N : ℕ)
    (i : Ā Q) : ℂ :=
  ∑ n ∈ range N,
    a n * ì ((n : ℝ) * (í i : ℝ))
lemma an {Q N : ℕ} (a : ℕ → ℂ) :
    (((∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 : ℝ) : ℝ) :
        ℂ) =
      ∑ n ∈ range N, a n *
        Č (Q := Q)
          (fun i : Ā Q => conj (Ă (Q := Q) a N i)) n := by
  have b (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [b, Ă, Ä]
  rw [â]
  simp_rw [Č, Ä]
  apply Θ rfl
  intro n hn
  apply Θ rfl
  intro i hi
  ring
lemma b2 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (a : ℕ → ℂ) :
    ∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : Ā Q → ℂ := fun i => Ă a N i
  let E : ℝ := ∑ i ∈ õ Q, ‖S i‖ ^ 2
  let c : ℝ := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : Ā Q → ℂ := fun i => conj (S i)
  let T : ℕ → ℂ := fun n => Č b n
  let B : ℝ := 36 * ((N : ℝ) + (Q : ℝ) ^ 2)
  have e : 0 ≤ E := by dsimp [E]; positivity
  have k := an (Q := Q) (N := N) a
  change (E : ℂ) = ∑ n ∈ range N, a n * T n at k
  have h : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : ℂ)‖ := by simp [ψ e]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm k
  have o : E ≤ ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := h
      _ ≤ ∑ n ∈ range N, ‖a n * T n‖ := ς _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Θ rfl
        intro n hn
        rw [Ã]
  have r : E ^ 2 ≤ (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    Α e o 2
  have s := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have p : E ^ 2 ≤ c * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact r.trans (by simpa [c] using s)
  have d := bm hQ hN b
  have j : ∑ n ∈ range N, ‖T n‖ ^ 2 ≤ B * E := by
    rw [sum_range]
    simpa [T, B, b, E] using d
  have f : 0 ≤ c := by dsimp [c]; positivity
  have t : E ^ 2 ≤ c * (B * E) :=
    p.trans (κ j f)
  by_cases m : E = 0
  · change E ≤ B * c
    rw [m]
    dsimp [B, c]
    positivity
  · have g : 0 < E := lt_of_le_of_ne e (Ne.symm m)
    have q : E ≤ c * B := by
      apply (mul_le_mul_iff_of_pos_right g).1
      nlinarith [t]
    change E ≤ B * c
    nlinarith

lemma ŧ {q : ℕ} [NeZero q]
    (n : ℤ) (u : (Z q)ˣ) :
    ì ((n : ℝ) * (ø u : ℝ)) =
      Ε ((n : Z q) * (u : Z q)) := by
  rw [show (n : Z q) * (u : Z q) =
    (n * u.1.val : ℤ) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [ì, circleMap_zero]
  unfold ø
  push_cast
  field_simp [NeZero.ne q]
lemma a2 {q : ℕ} [NeZero q]
    (χ : D q) (f : Z q → ℂ) :
    ∑ u : (Z q)ˣ, χ (u : Z q) * f u =
      ∑ x : Z q, χ x * f x := by
  classical
  let s : Finset (Z q) := univ.filter IsUnit
  have c : (∑ u : (Z q)ˣ, χ (u : Z q) * f u) =
      ∑ x ∈ s, χ x * f x := by
    apply sum_bij (s := (univ : Finset (Z q)ˣ))
      (t := s) (fun u hu => (u : Z q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv e
      exact Units.ext e
    · intro x hx
      have a : IsUnit x := by simpa [s] using hx
      exact ⟨a.unit, Finset.mem_univ _, a.unit_spec⟩
    · intro u hu
      rfl
  rw [c]
  apply sum_subset (filter_subset _ _)
  intro x g d
  have b : ¬IsUnit x := by simpa [s] using d
  rw [MulChar.map_nonunit χ b, zero_mul]
def î (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    [NeZero q] (u : (Z q)ˣ) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)),
    a n * Ε ((n : Z q) * (u : Z q))
lemma ĵ {q : ℕ} [NeZero q]
    {χ : D q} (d : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    gaussSum χ⁻¹ Ε * ô a M N q χ =
      ù (î a M N q) χ⁻¹ := by
  classical
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact d
  have c (n : ℤ) :
      ∑ u : (Z q)ˣ,
          χ⁻¹ (u : Z q) *
            Ε ((n : Z q) * (u : Z q)) =
        χ (n : Z q) * gaussSum χ⁻¹ Ε := by
    calc
      _ = ∑ x : Z q,
          χ⁻¹ x * Ε ((n : Z q) * x) :=
        a2 χ⁻¹ _
      _ = gaussSum χ⁻¹ (Ε.mulShift (n : Z q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive Ε b (n : Z q))
  unfold ô ù î
  rw [Ä]
  simp_rw [Å]
  rw [â]
  apply Θ rfl
  intro n hn
  calc
    gaussSum χ⁻¹ Ε * (a n * χ (n : Z q)) =
        a n * (χ (n : Z q) * gaussSum χ⁻¹ Ε) := by ring
    _ = a n * ∑ u : (Z q)ˣ,
        χ⁻¹ (u : Z q) * Ε ((n : Z q) * (u : Z q)) := by
      rw [c n]
    _ = ∑ u : (Z q)ˣ,
        a n * (χ⁻¹ (u : Z q) *
          Ε ((n : Z q) * (u : Z q))) := by
      rw [Ä]
    _ = ∑ u : (Z q)ˣ,
        a n * Ε ((n : Z q) * (u : Z q)) *
          χ⁻¹ (u : Z q) := by
      apply Θ rfl
      intro u hu
      ring
lemma ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
      ‖ù (î a M N q) χ⁻¹‖ ^ 2 := by
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact c
  calc
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
        ‖gaussSum χ⁻¹ Ε‖ ^ 2 *
          ‖ô a M N q χ‖ ^ 2 := by
      rw [ļ b]
    _ = ‖gaussSum χ⁻¹ Ε * ô a M N q χ‖ ^ 2 := by
      rw [Ã]
      ring
    _ = _ := by
      rw [ĵ c a M N]
lemma bb (q : ℕ) (f : D q → ℝ) :
    ∑ χ ∈ ë q, f χ⁻¹ =
      ∑ χ ∈ ë q, f χ := by
  classical
  apply sum_bij (s := ë q) (t := ë q)
    (fun χ hchi => χ⁻¹)
  · intro χ hchi
    have a : IsPrimitive χ := by
      simpa [ë] using hchi
    have b : IsPrimitive χ⁻¹ := by
      rw [isPrimitive_def, conductor_inv]
      exact a
    simpa [ë] using b
  · intro χ hchi c d heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro c d
    refine ⟨c⁻¹, ?_, ?_⟩
    · have a : IsPrimitive c := by
        simpa [ë] using d
      have b : IsPrimitive c⁻¹ := by
        rw [isPrimitive_def, conductor_inv]
        exact a
      simpa [ë] using b
    · simp
  · intro χ hchi
    rfl
lemma ĺ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  classical
  let b : (Z q)ˣ → ℂ := î a M N q
  let S : ℝ := ∑ χ ∈ ë q,
    ‖ô a M N q χ‖ ^ 2
  let E : ℝ := ∑ u : (Z q)ˣ, ‖b u‖ ^ 2
  have e : (q : ℝ) * S =
      ∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Ä]
    apply Θ rfl
    intro χ hchi
    have c : IsPrimitive χ := by
      simpa [ë] using hchi
    exact ŗ c a M N
  have h :
      (∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2) =
        ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 := by
    exact bb q (fun χ => ‖ù b χ‖ ^ 2)
  have d :
      ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 ≤
        (φ q : ℝ) * E := by
    simpa [E] using Ŭ b
  have f : (q : ℝ) * S ≤ (φ q : ℝ) * E := by
    rw [e, h]
    exact d
  have g : 0 < (φ q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  change ((q : ℝ) / (φ q : ℝ)) * S ≤ E
  calc
    ((q : ℝ) / (φ q : ℝ)) * S =
        ((q : ℝ) * S) / (φ q : ℝ) := by ring
    _ ≤ ((φ q : ℝ) * E) / (φ q : ℝ) := by
      exact (div_le_div_iff_of_pos_right g).2 f
    _ = E := by field_simp
lemma Ŏ {R : Type*} [AddCommMonoid R]
    (f : ℤ → R) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Ioc M (M + (N : ℤ)), f n =
      ∑ k ∈ range N, f (M + (k : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have a : M ≤ M + (N : ℤ) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one a]
      rw [sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
def ÿ (a : ℤ → ℂ) (M : ℤ) (k : ℕ) : ℂ :=
  a (M + (k : ℤ) + 1)
lemma Ī
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    î a M N q u =
      ì (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) *
        Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [î, Ŏ]
  unfold Ă ÿ í
  rw [Ä]
  apply Θ rfl
  intro k hk
  rw [← ŧ (M + (k : ℤ) + 1) u]
  rw [show (((M + (k : ℤ) + 1 : ℤ) : ℝ) * (ø u : ℝ)) =
      (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) +
        ((k : ℝ) * (ø u : ℝ)) by
    push_cast
    ring]
  rw [ē]
  ring
lemma Ē
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î a M N q u‖ =
      ‖Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [Ī hq a M N u]
  rw [Ã, ŷ, one_mul]
lemma Ũ {Q : ℕ} (f : Ā Q → ℝ) :
    ∑ i ∈ õ Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (Z q.1)ˣ, f ⟨q, u⟩ := by
  unfold õ
  rw [sum_sigma]
def đ (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2
lemma ŏ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    đ a M N q =
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  simp [đ, NeZero.ne q]
lemma Ļ
    (Q : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, đ a M N q =
      ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 := by
  rw [Ũ]
  rw [← Finset.sum_attach (Icc 1 Q) (đ a M N)]
  apply Θ rfl
  intro q b
  let _ : NeZero q.1 := ⟨Ò (Ψ.1 q.2).1⟩
  rw [ŏ]
  apply Θ rfl
  intro u hu
  rw [Ē q.2 a M N u]
lemma ai (M : ℤ) (N Q : ℕ) (a : ℤ → ℂ)
    (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  by_cases b : N = 0
  · subst N
    simp [ô]
  have e : 0 < N := Á b
  have d : 0 < Q := Nat.zero_lt_of_lt hQ
  have c :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
          ∑ χ ∈ ë q,
            ‖ô a M N q χ‖ ^ 2) ≤
        ∑ q ∈ Icc 1 Q, đ a M N q := by
    apply Ξ
    intro q hq
    let _ : NeZero q := ⟨Ò (Ψ.1 hq).1⟩
    rw [ŏ]
    exact ĺ a M N
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, đ a M N q := c
    _ = ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 :=
      Ļ Q a M N
    _ ≤ 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ k ∈ range N, ‖ÿ a M k‖ ^ 2 :=
      b2 d e (ÿ a M)
    _ = 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
      rw [Ŏ (fun n => ‖a n‖ ^ 2) M N]
      rfl

lemma ų (M N Q : ℕ) (a b : ℕ → ℂ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        ‖ě a b M N q χ‖ ≤
      √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N) := by
  let S := (Icc 1 Q).sigma ë
  let w (i : Σ q : ℕ, D q) : ℝ := √((i.1 : ℝ) / (φ i.1))
  have d : ∀ (L : ℕ) (c : ℕ → ℂ),
      ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 ≤
        36 * ((L : ℝ) + (Q : ℝ) ^ 2) * ú c L := fun L c => by
    have f : ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖ñ c L q χ‖ ^ 2 := by
      rw [sum_sigma]; refine Θ rfl fun q _ => ?_
      rw [Ä]; refine Θ rfl fun χ _ => ?_
      dsimp [w]; rw [mul_pow, à (by positivity)]
    rw [f]; simpa [ñ, ú] using
      ai 0 L Q (ċ c) hQ
  have g : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      ‖ě a b M N q χ‖ =
      ∑ i ∈ S, (w i * ‖ñ a M i.1 i.2‖) * (w i * ‖ñ b N i.1 i.2‖) := by
    rw [sum_sigma]; refine Θ rfl fun q _ => ?_
    rw [Ä]; refine Θ rfl fun χ _ => ?_
    change ((q : ℝ) / (φ q)) * ‖ñ a M q χ * ñ b N q χ‖ = _
    rw [Ã]; dsimp [w]
    have e : √((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q)) = (q : ℝ) / (φ q) := é (by positivity)
    calc ((q : ℝ) / (φ q)) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖)
        = (√((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q))) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖) := by rw [e]
      _ = _ := by ring
  rw [g]
  exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans (σ (Υ (d M a)) (Υ (d N b)) (Τ _) (Τ _))
end
section
open Set
def ï (a b : ℝ) : ℝ → ℂ :=
  (Icc a b).indicator fun _ => 1
lemma Ģ (a b : ℝ) : Integrable (ï a b) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma av (a b : ℝ) (c : a ≤ b) :
    ∫ x : ℝ, ï a b x = (b - a : ℂ) := by
  rw [ï, Â measurableSet_Icc]
  simp [c]
lemma ņ (a b ξ : ℝ) (c : a ≤ b) :
    𝓕 (ï a b) ξ =
      ∫ x in a..b, Í ((-2 * π * Ì * (ξ : ℂ)) * x) := by
  rw [Real.fourier_eq]
  simp only [ï, Û, Real.fourierChar_apply]
  rw [intervalIntegral.integral_of_le c, ← integral_Icc_eq_integral_Ioc,
    ← Â measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases d : x ∈ Icc a b
  · simp only [indicator_of_mem d, smul_eq_mul, mul_one]
    congr 1
    push_cast
    simp
    ring
  · simp [d]
lemma a3 (a b ξ : ℝ) (c : a ≤ b) (d : Ne ξ 0) :
    𝓕 (ï a b) ξ =
      (Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)) /
        (-2 * π * Ì * (ξ : ℂ)) := by
  rw [ņ a b ξ c]
  have e : Ne (-2 * π * Ì * (ξ : ℂ)) 0 := by
    norm_num [d, pi_ne_zero]
  simpa using
    (integral_exp_mul_complex (a := a) (b := b) e)
lemma ę (a b ξ : ℝ) (e : a ≤ b)
    (f : Ne ξ 0) :
    ‖𝓕 (ï a b) ξ‖ ≤ 1 / (π * |ξ|) := by
  rw [a3 a b ξ e f, norm_div]
  have c :
      ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ ≤ 2 := by
    calc
      _ ≤ ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b)‖ +
          ‖Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ :=
        norm_sub_le _ _
      _ = 2 := by
        simp [Complex.norm_exp]
        norm_num
  have d :
      ‖-2 * π * Ì * (ξ : ℂ)‖ = 2 * π * |ξ| := by
    simp [ψ pi_pos.le, norm_eq_abs]
  rw [d]
  calc
    _ ≤ 2 / (2 * π * |ξ|) :=
      Δ c (by positivity)
    _ = 1 / (π * |ξ|) := by
      field_simp
lemma Ĕ (a b ξ : ℝ) (c : a ≤ b) :
    ‖𝓕 (ï a b) ξ‖ ≤ b - a := by
  calc
    ‖𝓕 (ï a b) ξ‖ ≤ ∫ x : ℝ, ‖ï a b x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        Β volume (innerₗ ℝ) (ï a b) ξ
    _ = b - a := by
      simp only [ï, norm_indicator_eq_indicator_norm, norm_one]
      rw [Â measurableSet_Icc]
      simp [c]

def ă (ε L : ℝ) : ℝ → ℂ :=
  (ε : ℂ)⁻¹ •
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε))
lemma Ŕ (ε L : ℝ) : Integrable (ă ε L) := by
  have h := (Ģ 0 ε).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ)
    (Ģ (-2 * ε) (L + ε))
  change Integrable (fun x : ℝ => (ε : ℂ)⁻¹ *
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε)) x)
  exact h.const_mul ((ε : ℂ)⁻¹)
lemma Ń (ε L ξ : ℝ) :
    𝓕 (ă ε L) ξ =
      (ε : ℂ)⁻¹ * 𝓕 (ï 0 ε) ξ *
        𝓕 (ï (-2 * ε) (L + ε)) ξ := by
  rw [ă]
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      ((ε : ℂ)⁻¹ •
        (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
          ï (-2 * ε) (L + ε))) ξ = _
  rw [VectorFourier.fourierIntegral_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have a := Real.fourier_mul_convolution_eq
    (Ģ 0 ε)
    (Ģ (-2 * ε) (L + ε)) ξ
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
        ï (-2 * ε) (L + ε)) ξ = _ at a
  rw [a]
  ring
lemma ő (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) :
    ‖𝓕 (ă ε L) ξ‖ ≤ L + 3 * ε := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d : ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤ L + 3 * ε := by
    convert Ĕ (-2 * ε) (L + ε) ξ b using 1
    ring
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (L + 3 * ε) := by gcongr
    _ = L + 3 * ε := by field_simp [a.ne']
lemma ş (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (f : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d := ę
    (-2 * ε) (L + ε) ξ b f
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (π * |ξ|) := by field_simp [a.ne']
lemma Œ (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (b : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤
      1 / (ε * π ^ 2 * |ξ| ^ 2) := by
  have c : -2 * ε ≤ L + ε := by linarith
  have f := ę 0 ε ξ a.le b
  have e := ę
    (-2 * ε) (L + ε) ξ c b
  have d : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, d]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * (1 / (π * |ξ|)) *
        (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (ε * π ^ 2 * |ξ| ^ 2) := by
      field_simp [a.ne', pi_ne_zero, abs_ne_zero.2 b]
def Ď (A : ℝ) : ℝ → ℝ :=
  (Icc 0 A⁻¹).indicator fun _ => A
def ď (A ε : ℝ) : ℝ → ℝ :=
  (Ioc A⁻¹ ε⁻¹).indicator fun x => x⁻¹
def Ę (ε : ℝ) : ℝ → ℝ :=
  (Ioi ε⁻¹).indicator fun x => ε⁻¹ * x ^ (-2 : ℝ)
def ü (A ε : ℝ) : ℝ → ℝ :=
  Ď A + ď A ε + Ę ε
def Ĉ (A ε : ℝ) (x : ℝ) : ℝ :=
  ü A ε |x|
lemma Ŋ (A : ℝ) : Integrable (Ď A) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma ŋ (A ε : ℝ) (hA : 0 < A) :
    Integrable (ď A ε) := by
  have a : ContinuousOn (fun x : ℝ => x⁻¹) (Icc A⁻¹ ε⁻¹) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt ((inv_pos.2 hA).trans_le hx.1)
  exact IntegrableOn.integrable_indicator
    (a.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
lemma ŕ (ε : ℝ) (c : 0 < ε) :
    Integrable (Ę ε) := by
  have b := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
    (inv_pos.2 c)
  exact IntegrableOn.integrable_indicator (b.const_mul ε⁻¹) measurableSet_Ioi
lemma œ (A ε : ℝ)
    (hA : 0 < A) (a : 0 < ε) :
    Integrable (ü A ε) := by
  exact ((Ŋ A).add (ŋ A ε hA)).add
    (ŕ ε a)
lemma ac (A : ℝ) (hA : 0 < A) :
    ∫ x : ℝ, Ď A x = 1 := by
  rw [Ď, Â measurableSet_Icc]
  simp only [integral_const, Measure.real, smul_eq_mul]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.toReal_ofReal (inv_nonneg.2 hA.le)]
  field_simp [hA.ne']
lemma ad (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, ď A ε x = Real.log (A / ε) := by
  have b : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hA a).2 c
  rw [ď, Â measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le b]
  rw [integral_inv_of_pos (inv_pos.2 hA) (inv_pos.2 a)]
  congr 1
  field_simp [hA.ne', a.ne']
lemma ao (ε : ℝ) (b : 0 < ε) :
    ∫ x : ℝ, Ę ε x = 1 := by
  rw [Ę, Â measurableSet_Ioi]
  rw [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (inv_pos.2 b)]
  norm_num [Real.rpow_neg_one, b.ne']
lemma Ř (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (b : ε ≤ A) :
    ∫ x : ℝ, ü A ε x = 2 + Real.log (A / ε) := by
  have d := Ŋ A
  have c := ŋ A ε hA
  have e := ŕ ε a
  change ∫ x : ℝ, (Ď A x + ď A ε x) +
    Ę ε x = _
  calc
    _ = (∫ x : ℝ, Ď A x + ď A ε x) +
        ∫ x : ℝ, Ę ε x := integral_add (d.add c) e
    _ = ((∫ x : ℝ, Ď A x) +
          ∫ x : ℝ, ď A ε x) +
        ∫ x : ℝ, Ę ε x := by rw [integral_add d c]
    _ = 2 + Real.log (A / ε) := by
      rw [ac A hA,
        ad A ε hA a b,
        ao ε a]
      ring
lemma Ĺ (A ε x : ℝ)
    (hA : 0 < A) (g : 0 < ε) (hx : x < 0) :
    ü A ε x = 0 := by
  have f : 0 < A⁻¹ := inv_pos.2 hA
  have e : 0 < ε⁻¹ := inv_pos.2 g
  have b : x ∉ Icc (0 : ℝ) A⁻¹ := fun a =>
    (not_le_of_gt hx) a.1
  have c : x ∉ Ioc A⁻¹ ε⁻¹ := fun a =>
    (not_lt_of_ge f.le) (a.1.trans hx)
  have d : x ∉ Ioi ε⁻¹ := fun a =>
    (not_lt_of_ge e.le) (a.trans hx)
  simp [ü, Ď, ď,
    Ę, b, c, d]
lemma Ľ (A ε : ℝ) (hA : 0 < A)
    (d : 0 < ε) : Integrable (Ĉ A ε) := by
  have b := œ A ε hA d
  have a : IntegrableOn (Ĉ A ε) (Ioi (0 : ℝ)) := by
    refine b.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [Ĉ, abs_of_pos (Set.mem_Ioi.1 hx)]
  change IntegrableOn (fun x : ℝ => ü A ε |x|)
    (Ioi (0 : ℝ)) at a
  have c : IntegrableOn (Ĉ A ε) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def, Ĉ, abs_neg, neg_preimage,
      neg_Iic, neg_zero] using
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi a)
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact c.union a
lemma a4 (A ε : ℝ) (hA : 0 < A)
    (b : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, Ĉ A ε x =
      4 + 2 * Real.log (A / ε) := by
  change ∫ x : ℝ, ü A ε |x| = _
  rw [integral_comp_abs]
  have a :
      ∫ x : ℝ in Ioi 0, ü A ε x =
        ∫ x : ℝ, ü A ε x := by
    rw [← Â measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hxzero
    by_cases d : x ∈ Ioi (0 : ℝ)
    · simp [d]
    · simp only [Set.indicator_apply, if_neg d]
      exact (Ĺ A ε x hA b
        (lt_of_le_of_ne (not_lt.1 d) hxzero)).symm
  rw [a, Ř A ε hA b c]
  ring
lemma ae {A ε : ℝ} (hA : 0 ≤ A) (a : 0 ≤ ε) (ξ : ℝ) :
    0 ≤ Ĉ A ε ξ := by
  unfold Ĉ ü Ď ď Ę
  have c : 0 ≤ (Icc (0 : ℝ) A⁻¹).indicator (fun _ => A) |ξ| := indicator_nonneg (fun _ _ => hA) _
  have d : 0 ≤ (Ioc A⁻¹ ε⁻¹).indicator (fun x => x⁻¹) |ξ| := indicator_nonneg (fun x hx => inv_nonneg.2 ((inv_nonneg.2 hA).trans hx.1.le)) _
  have b : 0 ≤ (Ioi ε⁻¹).indicator (fun x => ε⁻¹ * x ^ (-2 : ℝ)) |ξ| := indicator_nonneg (fun x hx => τ (inv_nonneg.2 a) (rpow_nonneg ((inv_nonneg.2 a).trans hx.le) _)) _
  simp only [Pi.add_apply]; linarith

lemma ĕ {A ε L : ℝ} (a : 0 < ε) (hL : 0 ≤ L)
    (p : L + 3 * ε ≤ A) (ξ : ℝ) :
    ‖𝓕 (ă ε L) ξ‖ ≤ Ĉ A ε ξ := by
  have n : 0 < A := by linarith
  have j : ε ≤ A := by linarith
  have m : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ n a).2 j
  unfold Ĉ ü Ď ď Ę
  by_cases c : |ξ| ≤ A⁻¹
  · have b : |ξ| ∈ Icc (0 : ℝ) A⁻¹ := ⟨abs_nonneg ξ, c⟩
    have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge c h.1
    have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge (c.trans m) h
    simp only [Pi.add_apply, indicator_of_mem b, indicator_of_notMem e, indicator_of_notMem d, add_zero]
    exact (ő ε L ξ a hL).trans p
  · push Not at c
    have f : ξ ≠ 0 := abs_pos.1 ((inv_pos.2 n).trans c)
    by_cases i : |ξ| ≤ ε⁻¹
    · have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have b : |ξ| ∈ Ioc A⁻¹ ε⁻¹ := ⟨c, i⟩
      have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge i h
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_mem b, indicator_of_notMem d, zero_add, add_zero]
      have o : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := ş ε L ξ a hL f
        _ ≤ 1 / (1 * |ξ|) := one_div_le_one_div_of_le (by positivity) (ν o (abs_nonneg ξ))
        _ = |ξ|⁻¹ := by simp
    · push Not at i
      have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge h.2 i
      have b : |ξ| ∈ Ioi ε⁻¹ := i
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_notMem e, indicator_of_mem b, zero_add]
      have k : (1 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (ε * π ^ 2 * |ξ| ^ 2) := Œ ε L ξ a hL f
        _ ≤ 1 / (ε * 1 * |ξ| ^ 2) := one_div_le_one_div_of_le (by positivity)
            (ν (κ k a.le) (Ρ _))
        _ = ε⁻¹ * |ξ| ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (abs_nonneg ξ), rpow_natCast]
            field_simp [a.ne', abs_ne_zero.2 f]

lemma Į (ε L : ℝ) (a : 0 < ε) (hL : 0 ≤ L) :
    Integrable (𝓕 (ă ε L)) :=
  (Ľ (L + 3 * ε) ε (by linarith) a).mono'
    (VectorFourier.fourierIntegral_continuous Ú (innerSL ℝ).continuous₂
      (Ŕ ε L)).aestronglyMeasurable
    (æ volume fun ξ => ĕ a hL le_rfl ξ)

lemma ů (ε L x : ℝ) (a : 0 < ε) (e : -ε ≤ x) (f : x ≤ L + ε) :
    ă ε L x = 1 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = ï 0 ε := by
    funext t; by_cases b : t ∈ Icc (0 : ℝ) ε
    · have d : x - t ∈ Icc (-2 * ε) (L + ε) := ⟨by linarith [b.2], by linarith [b.1]⟩
      simp only [ï, Set.indicator_apply, if_pos b, if_pos d, one_mul]
    · simp only [ï, Set.indicator_apply, if_neg b, zero_mul]
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 1
  rw [c, av 0 ε a.le]; norm_num [a.ne']

lemma Ň (ε L x : ℝ) (hx : L + 2 * ε < x) :
    ă ε L x = 0 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0 := by
    funext t; by_cases a : t ∈ Icc (0 : ℝ) ε
    · have b : x - t ∉ Icc (-2 * ε) (L + ε) := fun h => by linarith [a.2, h.2]
      simp only [ï, Set.indicator_apply, if_pos a, if_neg b, mul_zero]; rfl
    · simp only [ï, Set.indicator_apply, if_neg a, zero_mul]; rfl
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0
  rw [c]; simp

lemma Ķ (ε L x : ℝ) (b : 0 < ε) (hL : 0 ≤ L)
    (a : ContinuousAt (ă ε L) x) :
    ă ε L x = ∫ ξ : ℝ, Β (ξ * x) • 𝓕 (ă ε L) ξ := by
  have h := (Ŕ ε L).fourierInv_fourier_eq (Į ε L b hL) a
  rw [Real.fourierInv_eq] at h; simpa [mul_comm] using h.symm
end

section
open Finset

lemma Ě (a : ℕ → ℂ) (N q : ℕ) (χ : D q) :
    ñ a N q χ = ∑ n ∈ Icc 1 N, a n * χ (n : Z q) := by
  unfold ñ ô ċ
  simp only [zero_add]
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro n hn; have e := (mem_Ioc.1 hn).1
    have d : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← d]; simp

lemma û (a : ℕ → ℂ) (N : ℕ) :
    ú a N = ą a N := by
  unfold ú ą ċ
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

lemma Ÿ (X M N : ℕ) (hX : 2 ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    16 + 4 * Real.log ((X : ℝ) + 1) ≤ 40 * Real.log ((X * M * N : ℕ) : ℝ) := by
  have e : X ≤ X * M * N := by simpa [mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_left X hM) hN
  have f : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have g : (X : ℝ) ≤ ((X * M * N : ℕ) : ℝ) := by exact_mod_cast e
  have a : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
  have d : (1 / 2 : ℝ) ≤ Real.log ((X * M * N : ℕ) : ℝ) :=
    a.trans (Γ (by norm_num) (by linarith))
  have c : (X : ℝ) + 1 ≤ ((X * M * N : ℕ) : ℝ) ^ 2 := by nlinarith
  have b : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log ((X * M * N : ℕ) : ℝ) := by
    have := Γ (by positivity) c
    simpa [log_pow] using this
  linarith

lemma ğ (X M N Q : ℕ) (a b : ℕ → ℂ)
    (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė a b M N X χ ≤
      (16 + 4 * Real.log ((X : ℝ) + 1)) *
        (√(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
          √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)) := by
  let ε : ℝ := (Real.log ((X + 1 : ℕ) : ℝ) - Real.log X) / 4
  let A : ℝ := Real.log X + 3 * ε
  have ď : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have f : 0 < ε := by
    dsimp [ε]; have := log_lt_log (by positivity) (show (X : ℝ) < ((X + 1 : ℕ) : ℝ) by push_cast; linarith); linarith
  have ö : 0 < A := by dsimp [A]; linarith [ω X]
  have ò : ε ≤ A := by dsimp [A]; linarith [ω X]
  let t (ξ : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ := Β (ξ * Real.log n) • c n
  let P q (χ : D q) (ξ : ℝ) : ℂ := ě (t ξ a) (t ξ b) M N q χ
  let Mf : ℝ → ℝ := Ĉ A ε
  have s : ∀ ξ c L, ú (t ξ c) L = ú c L := fun ξ c L => by
    rw [û, û]
    unfold ą; exact Θ rfl fun n _ => by simp [t]
  have h : ∀ ξ q (χ : D q),
      P q χ ξ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * Real.log ((m * n : ℕ) : ℝ)) •
        (a m * b n * χ ((m * n : ℕ) : Z q)) := by
    intro ξ q χ; dsimp [P]; unfold ě
    rw [Ě, Ě, sum_mul_sum]
    refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
    have Ć : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := (Ψ.1 hm).1; omega)
    have Ā : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (Ψ.1 hn).1; omega)
    have ā : Β (ξ * Real.log ((m * n : ℕ) : ℝ)) =
        Β (ξ * Real.log m) * Β (ξ * Real.log n) := by
      rw [Ó, Þ Ć.ne' Ā.ne', mul_add, AddChar.map_add_eq_mul]
    rw [ā]; simp only [t, Û, Circle.coe_mul, Ó, map_mul]; ring
  have i : ∀ q (χ : D q), Continuous (P q χ) := fun q χ => by
    have Ă : P q χ = fun ξ => ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        ((Β (ξ * Real.log ((m * n : ℕ) : ℝ)) : ℂ) * (a m * b n * χ ((m * n : ℕ) : Z q))) := by
      funext ξ; rw [h]; exact Θ rfl fun _ _ => Θ rfl fun _ _ => rfl
    rw [Ă]; refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
    exact (Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).mul continuous_const
  have g : Integrable Mf := Ľ A ε ö f
  have e : ∀ ξ, 0 ≤ Mf ξ := ae ö.le f.le
  have d : ∀ q (χ : D q), Integrable fun ξ => Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    let B : ℝ := ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ‖a m * b n * χ ((m * n : ℕ) : Z q)‖
    refine (g.mul_const B).mono'
      (g.aestronglyMeasurable.mul (i q χ).norm.aestronglyMeasurable)
      (æ volume fun ξ => ?_)
    rw [norm_of_nonneg (τ (e ξ) (Ο _))]
    refine κ ?_ (e ξ)
    rw [h]; exact (ς _ _).trans (Ξ fun m _ => (ς _ _).trans (Ξ fun n _ => by simp))
  have w : ∀ q (χ : D q),
      Ė a b M N X χ ≤ ∫ ξ, Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    refine sup'_le _ _ fun Y hY => ?_
    have Ą : Y ≤ X := Õ (υ.1 hY)
    rcases Y with _ | Y
    · have č : ð a b M N 0 q χ = 0 := by
        unfold ð; refine Ç fun m hm => Ç fun n hn => ?_
        have := (Ψ.1 hm).1; have := (Ψ.1 hn).1; have := Ñ (by omega : 0 < m) (by omega : 0 < n); simp [show ¬ m * n ≤ 0 by omega]
      rw [č, norm_zero]; exact integral_nonneg fun ξ => τ (e ξ) (Ο _)
    · set Y' := Y + 1
      let F := 𝓕 (ă ε (Real.log Y'))
      have Ď : 4 * ε ≤ Real.log ((Y' + 1 : ℕ) : ℝ) - Real.log Y' := by
        have õ : (0 : ℝ) < Y' := by exact_mod_cast (show 1 ≤ Y' by omega)
        have ù : (0 : ℝ) < X := by linarith
        have ì : Real.log ((X + 1 : ℕ) : ℝ) - Real.log X = Real.log (1 + 1 / (X : ℝ)) := by
          rw [← log_div (by positivity) ù.ne']; congr 1; push_cast; field_simp
        have ÿ : Real.log ((Y' + 1 : ℕ) : ℝ) - Real.log Y' = Real.log (1 + 1 / (Y' : ℝ)) := by
          rw [← log_div (by positivity) õ.ne']; congr 1; push_cast; field_simp
        have Č : (1 : ℝ) + 1 / (X : ℝ) ≤ 1 + 1 / (Y' : ℝ) := by gcongr
        dsimp [ε]; rw [show 4 * ((Real.log ((X + 1 : ℕ) : ℝ) - Real.log X) / 4) = Real.log ((X + 1 : ℕ) : ℝ) - Real.log X by ring, ì, ÿ]
        exact Γ (by positivity) Č
      have ø : ∀ k : ℕ, 1 ≤ k → (if k ≤ Y' then (1 : ℂ) else 0) = ∫ ξ, Β (ξ * Real.log k) • F ξ := fun k þ => by
        have ċ : 0 ≤ Real.log k := ω k
        by_cases í : k ≤ Y'
        · rw [if_pos í]
          have Ċ : Real.log k ≤ Real.log Y' := Γ (by exact_mod_cast þ) (by exact_mod_cast í)
          have p : ContinuousAt (ă ε (Real.log Y')) (Real.log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) (Real.log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun y hy =>
                ů ε (Real.log Y') y f hy.1.le hy.2.le)
          rw [← ů ε (Real.log Y') (Real.log k) f (by linarith) (by linarith)]
          exact Ķ ε (Real.log Y') (Real.log k) f (ω Y') p
        · rw [if_neg í]
          have ï : Real.log Y' + 2 * ε < Real.log k := by
            have := Γ (by positivity) (by exact_mod_cast (show Y' + 1 ≤ k by omega) : ((Y' + 1 : ℕ) : ℝ) ≤ k); linarith
          have p : ContinuousAt (ă ε (Real.log Y')) (Real.log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) (Real.log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ï) fun y hy => Ň ε (Real.log Y') y hy)
          rw [← Ň ε (Real.log Y') (Real.log k) ï]
          exact Ķ ε (Real.log Y') (Real.log k) f (ω Y') p
      have j : Integrable F := Į ε (Real.log Y') f (ω Y')
      have o : ∀ m n : ℕ, Integrable fun ξ =>
          Β (ξ * Real.log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := fun m n => by
        have ì : Integrable fun ξ => Β (ξ * Real.log ((m * n : ℕ) : ℝ)) • F ξ :=
          j.norm.mono'
            ((Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).aestronglyMeasurable.mul j.aestronglyMeasurable)
            (æ volume fun ξ => by simp)
        exact ì.mul_const _
      have ü : ð a b M N Y' q χ = ∫ ξ, F ξ * P q χ ξ := by
        unfold ð
        calc _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ∫ ξ, Β (ξ * Real.log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := by
              refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
              rw [integral_mul_const, ← ø (m * n) (Ñ (Ψ.1 hm).1 (Ψ.1 hn).1)]; split_ifs <;> simp
          _ = ∑ m ∈ Icc 1 M, ∫ ξ, ∑ n ∈ Icc 1 N, Β (ξ * Real.log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              Θ rfl fun m _ => (integral_finsetSum _ fun n _ => o m n).symm
          _ = ∫ ξ, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * Real.log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              (integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => o m n).symm
          _ = _ := integral_congr_ae (æ volume fun ξ => by
              dsimp only; symm; rw [h, Ä]
              refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; simp only [Û]; ring)
      have ô : Real.log Y' + 3 * ε ≤ A := by
        dsimp [A]; linarith [Γ (show (0 : ℝ) < Y' by exact_mod_cast (show 1 ≤ Y' by omega)) (show (Y' : ℝ) ≤ X by exact_mod_cast Ą)]
      have î : ∀ ξ, ‖F ξ * P q χ ξ‖ ≤ Mf ξ * ‖P q χ ξ‖ := fun ξ => by
        rw [Ã]; exact ν (ĕ f (ω Y') ô ξ) (Ο _)
      have v : Integrable fun ξ => ‖F ξ * P q χ ξ‖ :=
        (d q χ).mono' ((j.aestronglyMeasurable.mul (i q χ).aestronglyMeasurable).norm)
          (æ volume fun ξ => by rw [norm_of_nonneg (Ο _)]; exact î ξ)
      rw [ü]
      exact (norm_integral_le_integral_norm _).trans (integral_mono v (d q χ) î)
  let K : ℝ := √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
      √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)
  have r : (fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖) =
      fun ξ => ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) := by
    funext ξ; rw [Ä]; refine Θ rfl fun q _ => ?_
    rw [← mul_assoc, mul_comm (Mf ξ), mul_assoc, Ä]
  have x : Integrable fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by
    rw [r]; exact integrable_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _
  have u : ∫ ξ, Mf ξ ≤ 16 + 4 * Real.log ((X : ℝ) + 1) := by
    dsimp [Mf]; rw [a4 A ε ö f ò]
    have ý : 1 / ((X : ℝ) + 1) ≤ Real.log ((X + 1 : ℕ) : ℝ) - Real.log X := by
      have ì := è (show (0 : ℝ) < (X : ℝ) / ((X : ℝ) + 1) by positivity)
      rw [log_div (by positivity) (by positivity)] at ì
      have ÿ : (X : ℝ) / ((X : ℝ) + 1) - 1 = -(1 / ((X : ℝ) + 1)) := by field_simp; ring
      push_cast; linarith
    have z : 1 / (4 * ((X : ℝ) + 1)) ≤ ε := by
      have : 1 / (4 * ((X : ℝ) + 1)) = (1 / ((X : ℝ) + 1)) / 4 := by field_simp
      dsimp [ε]; linarith
    have ó : A ≤ 2 * ((X : ℝ) + 1) := by
      have đ : Real.log X ≤ (X : ℝ) - 1 := è (by positivity)
      have Đ : Real.log ((X + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
        have := è (show (0 : ℝ) < ((X + 1 : ℕ) : ℝ) by positivity)
        have : ((X + 1 : ℕ) : ℝ) - 1 = (X : ℝ) := by push_cast; ring
        linarith
      dsimp [A, ε]; linarith [ω X]
    have ñ : A / ε ≤ 8 * ((X : ℝ) + 1) ^ 2 :=
      (div_le_div₀ (by positivity) ó (by positivity) z).trans (by field_simp; ring_nf; rfl)
    have ć : Real.log 8 ≤ 6 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
      have := è (show (0 : ℝ) < 2 by norm_num); push_cast; linarith
    have ĉ : Real.log (A / ε) ≤ 6 + 2 * Real.log ((X : ℝ) + 1) := by
      calc Real.log (A / ε) ≤ Real.log (8 * ((X : ℝ) + 1) ^ 2) := Γ (by positivity) ñ
        _ = Real.log 8 + 2 * Real.log ((X : ℝ) + 1) := by rw [Þ (by norm_num) (by positivity), log_pow]; ring
        _ ≤ _ := by linarith
    linarith
  calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ∫ ξ, Mf ξ * ‖P q χ ξ‖ :=
        Ξ fun q _ => κ (Ξ fun χ _ => w q χ) (by positivity)
    _ = ∑ q ∈ Icc 1 Q, ∫ ξ, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        Θ rfl fun q _ => by rw [← integral_finsetSum _ fun χ _ => d q χ, ← integral_const_mul]
    _ = ∫ ξ, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        (integral_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _).symm
    _ = ∫ ξ, Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by rw [← r]
    _ ≤ ∫ ξ, Mf ξ * K := integral_mono x (g.mul_const K) fun ξ =>
        κ (by simpa only [K, P, s] using ų M N Q (t ξ a) (t ξ b) hQ) (e ξ)
    _ = (∫ ξ, Mf ξ) * K := integral_mul_const K _
    _ ≤ (16 + 4 * Real.log ((X : ℝ) + 1)) * K := ν u (by dsimp [K]; positivity)
def a5 {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (b : ℕ) : ArithmeticFunction R :=
  ⟨fun n => if n ≤ b then a n else 0, by simp⟩
@[simp]
def Đ (u : ℕ) : ArithmeticFunction ℝ :=
  a5 Λ u
def ň (v : ℕ) : ArithmeticFunction ℝ :=
  a5 μ v
def ģ (v : ℕ) : ArithmeticFunction ℝ :=
  ň v * ArithmeticFunction.log
def Ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  Đ u * ň v * ζ
def ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.log - Đ u * ζ) *
    (μ - ň v)
def Ċ (a : ArithmeticFunction ℝ)
    (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc 1 y, (a n : ℂ) * f n
def ř (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ Λ y f
def ľ (v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ģ v) y f
def Ł (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Ĥ u v) y f
def Ĭ (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ĥ u v) y f
def Ź (u y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Đ u) y f

lemma ap (u v : ℕ) :
    Λ =
      ģ v - Ĥ u v + ĥ u v + Đ u := by
  have a :
      ζ *
          μ = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  calc
    Λ =
        ArithmeticFunction.log *
          μ :=
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
    _ = ģ v - Ĥ u v + ĥ u v + Đ u := by
      calc
        ArithmeticFunction.log *
            μ =
          ģ v - Ĥ u v + ĥ u v + Đ u +
            Đ u *
              (ζ *
                μ - 1) := by
            unfold ģ Ĥ ĥ
            ring
        _ = _ := by rw [a]; simp
lemma b3 (v n : ℕ) :
    ģ v n =
      ∑ pr ∈ β n,
        (if pr.1 ≤ v then
          (μ pr.1)
        else 0) * Real.log pr.2 := by
  unfold ģ
  rw [θ]
  apply Θ rfl
  intro pr a
  simp [ň, a5, ArithmeticFunction.log_apply]
lemma b4 (u v n : ℕ) :
    Ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then Λ fc.1 else 0) *
            (if fc.2 ≤ v then
              (μ fc.2)
            else 0)) *
          (ζ pr.2) := by
  unfold Ĥ
  rw [θ]
  apply Θ rfl
  intro pr b
  apply congrArg (fun value : ℝ =>
    value * (ζ pr.2))
  rw [θ]
  apply Θ rfl
  intro fc a
  simp [Đ, ň, a5]
lemma ź (u : ℕ) :
    ArithmeticFunction.log - Đ u * ζ =
      (Λ - Đ u) * ζ := by
  rw [← Ù]
  ring
lemma b5 (u v n : ℕ) :
    ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2)) *
          (if pr.2 ≤ v then 0 else
            (μ pr.2)) := by
  rw [ĥ, ź]
  rw [θ]
  apply Θ rfl
  intro pr f
  have c :
      ((Λ - Đ u) *
          ζ) pr.1 =
        ∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2) := by
    rw [θ]
    apply Θ rfl
    intro fc e
    have d :
        (Λ - Đ u) fc.1 =
          if fc.1 ≤ u then 0 else Λ fc.1 := by
      change Λ fc.1 -
        (if fc.1 ≤ u then Λ fc.1 else 0) = _
      by_cases a : fc.1 ≤ u <;> simp [a]
    rw [d]
  have b :
      (μ - ň v) pr.2 =
        if pr.2 ≤ v then 0 else
          (μ pr.2) := by
    change (μ pr.2) -
      (if pr.2 ≤ v then
        (μ pr.2) else 0) = _
    by_cases a : pr.2 ≤ v <;> simp [a]
  rw [c, b]

lemma b6 {X u M N Q A B : ℝ} (hX : 0 ≤ X) (hu : 0 < u) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 ≤ Q) (g : M * N ≤ X) (c : u ≤ 2 * M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (e : 4 * M ^ 2 * N * Q ^ 2 ≤ 4 * A ^ 2) (h : X * Q / √u ≤ B) :
    √(((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N)) ≤ 2 * X + 2 * B + 2 * A + 2 * (√X * Q ^ 2) := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have j : 4 * M ^ 2 * N ^ 2 ≤ 4 * X ^ 2 := by nlinarith [τ hM hN]
  have k : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * B ^ 2 := by
    have b : M * N ^ 2 * u ≤ 2 * X ^ 2 := by
      have := κ c (show 0 ≤ M * N ^ 2 by positivity)
      nlinarith [τ hM hN]
    have a := (le_div_iff₀ hu).2 b
    have f : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * (X * Q / √u) ^ 2 := by
      rw [div_pow, mul_pow, à hu.le]
      calc 2 * M * N ^ 2 * Q ^ 2 = 2 * (M * N ^ 2) * Q ^ 2 := by ring
        _ ≤ 2 * (2 * X ^ 2 / u) * Q ^ 2 := ν (κ a (by norm_num)) (Ρ _)
        _ = 4 * (X ^ 2 * Q ^ 2 / u) := by ring
    nlinarith [show 0 ≤ X * Q / √u by positivity]
  have i : 2 * M * N * Q ^ 4 ≤ 4 * (√X * Q ^ 2) ^ 2 := by
    rw [mul_pow, à hX]; nlinarith [å hQ 4]
  have d : ((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N) =
      4 * M ^ 2 * N ^ 2 + 4 * M ^ 2 * N * Q ^ 2 + 2 * M * N ^ 2 * Q ^ 2 + 2 * M * N * Q ^ 4 := by ring
  rw [d]; nlinarith [show 0 ≤ √X * Q ^ 2 by positivity]

lemma ţ (a b : ℕ → ℂ) (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q)
    (P : ℕ → Prop) [DecidablePred P] (ú : a 1 = 0)
    (ha : ∀ m, 1 ≤ m → ‖a m‖ ≤ Real.log m) (hb : ∀ n, 1 ≤ n → n ≤ X → ‖b n‖ ≤ 1)
    (ì : ∀ k ≤ Nat.log 2 X, ¬ P k →
      ∀ m, 2 ^ k < m → m ≤ 2 * 2 ^ k → ∀ n, 1 ≤ n → n ≤ X / 2 ^ k → a m * b n = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (z : ∀ k ≤ Nat.log 2 X, P k →
      √((((2 * (2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * (2 * (2 ^ k : ℕ) : ℝ)) *
        ((((X / 2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((X / 2 ^ k : ℕ) : ℝ))) ≤ C) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      11520 * Real.log X ^ 3 * C := by
  let K := (range (Nat.log 2 X + 1)).filter P
  let c (k m : ℕ) : ℂ := if 2 ^ k < m ∧ m ≤ 2 * 2 ^ k then a m else 0
  have v : ∀ Y ≤ X, ∀ q (χ : D q),
      ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ K, ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
    intro Y hYX q χ
    have ô : ∀ m ∈ Icc 1 Y, a m = ∑ k ∈ range (Nat.log 2 X + 1), c k m := by
      intro m hm
      have ā := (Ψ.1 hm).1; have Ă : m ≤ X := (Ψ.1 hm).2.trans hYX
      by_cases t : m = 1
      · subst t; rw [ú]; symm; refine Ç fun k _ => ?_
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); simp [c]
      · set r := Nat.log 2 (m - 1)
        have g : 2 ^ r < m := by have := Ü 2 (show m - 1 ≠ 0 by omega); dsimp [r]; omega
        have ù : m ≤ 2 * 2 ^ r := by have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m - 1); rw [pow_succ'] at this; dsimp [r]; omega
        rw [sum_eq_single r]
        · simp [c, g, ù]
        · intro k _ hk; simp only [c, ite_eq_right_iff]; intro ⟨t', ò'⟩; exfalso; apply hk
          exact (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.2 ⟨by omega, by rw [pow_succ']; omega⟩).symm
        · intro h; exact absurd (υ.2 (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))) h
    have t : ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ range (Nat.log 2 X + 1),
          ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) := by
      calc _ = ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), (∑ k ∈ range (Nat.log 2 X + 1), c k m) * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m hm => Θ rfl fun n _ => by rw [← ô m hm]
        _ = ∑ m ∈ Icc 1 Y, ∑ k ∈ range (Nat.log 2 X + 1), ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m _ => by simp_rw [Å]; exact â
        _ = _ := â
    rw [t]
    have ò : ∀ k ∈ range (Nat.log 2 X + 1),
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) =
          ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
      intro k _; unfold ð
      rw [sum_sigma', sum_sigma']
      refine sum_bij_ne_zero (fun x _ _ => x) ?_ (fun _ _ _ _ _ _ h => h) ?_ ?_
      · rintro ⟨m, n⟩ hx hne; simp only [mem_sigma, Ψ] at hx ⊢
        have g : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k := by by_contra hc; simp [c, hc] at hne
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        have ó : n ≤ X / 2 ^ k := (À (by positivity)).2 (by
          calc n * 2 ^ k ≤ n * m := Nat.mul_le_mul_left n g.1.le
            _ = m * n := Ð n m
            _ ≤ X := d.trans hYX)
        exact ⟨⟨hx.1.1, g.2⟩, ⟨hx.2.1, ó⟩⟩
      · rintro ⟨m, n⟩ hy hne; simp only [mem_sigma, Ψ] at hy
        have d : m * n ≤ Y := by by_contra hc; simp [hc] at hne
        refine ⟨⟨m, n⟩, mem_sigma.2 ⟨Ψ.2 ⟨hy.1.1, (Ö m (by omega : 0 < n)).trans d⟩,
          Ψ.2 ⟨hy.2.1, (À (by omega : 0 < m)).2 (by simpa [Ð] using d)⟩⟩,
          by simpa [d] using hne, rfl⟩
      · rintro ⟨m, n⟩ hx _; simp only [mem_sigma, Ψ] at hx
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        simp [d]
    rw [Θ rfl ò]; symm
    refine sum_subset (filter_subset _ _) fun k hk ï => ?_
    unfold ð
    refine Ç fun m _ => Ç fun n hn => ?_
    by_cases e : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k
    · simp [c, e, ì k (Nat.lt_succ_iff.1 (υ.1 hk)) (fun hp => ï (Ω.2 ⟨hk, hp⟩)) m e.1 e.2 n (Ψ.1 hn).1 (Ψ.1 hn).2]
    · simp [c, e]
  have i : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      ∑ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ := by
    calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ∑ k ∈ K, Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ :=
          Ξ fun q _ => κ (Ξ fun χ _ =>
            sup'_le _ _ fun Y hY => by
              rw [v Y (Õ (υ.1 hY)) q χ]
              exact (ς _ _).trans (Ξ fun k _ =>
                ã (f := fun y => ‖ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) y q χ‖) hY)) (by positivity)
      _ = _ := by simp_rw [â (s := ë _), Ä]; exact â
  have ö : 0 ≤ Real.log X := ω X
  have p : ∀ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ ≤ 2880 * Real.log X ^ 2 * C := by
    intro k hk
    have o : k ≤ Nat.log 2 X := Nat.lt_succ_iff.1 (υ.1 (Ω.1 hk).1)
    let M : ℕ := 2 * 2 ^ k; let N : ℕ := X / 2 ^ k
    have j := ğ X M N Q (c k) b hX hQ
    rw [û, û] at j
    have õ : ą (c k) M ≤ (M : ℝ) * Real.log M ^ 2 := by
      calc ∑ m ∈ Icc 1 M, ‖c k m‖ ^ 2 ≤ ∑ _m ∈ Icc 1 M, Real.log M ^ 2 := Ξ fun m hm => by
            have ø : ‖c k m‖ ≤ Real.log M := by
              by_cases î : 2 ^ k < m ∧ m ≤ M
              · dsimp [c]; rw [if_pos î]
                exact (ha m (Ψ.1 hm).1).trans (Γ (by exact_mod_cast (Ψ.1 hm).1) (by exact_mod_cast î.2))
              · rw [show c k m = 0 by simp [c, M, î], norm_zero]; exact ω _
            exact Α (Ο _) ø 2
        _ = _ := by simp
    have ñ : ą b N ≤ N := by
      calc ∑ n ∈ Icc 1 N, ‖b n‖ ^ 2 ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := Ξ fun n hn => by
            have := hb n (Ψ.1 hn).1 ((Ψ.1 hn).2.trans (Nat.div_le_self X _))
            nlinarith [Ο (b n)]
        _ = _ := by simp
    have ý : 16 + 4 * Real.log ((X : ℝ) + 1) ≤ 40 * Real.log X := by
      simpa using Ÿ X 1 1 hX (by norm_num) (by norm_num)
    have ü : Real.log M ≤ 2 * Real.log X := by
      have í : 2 ^ k ≤ X := (Nat.pow_le_pow_right (by omega) o).trans (Ü 2 (by omega))
      dsimp [M]; rw [Ó, Nat.cast_ofNat, Þ (by norm_num) (by positivity)]
      linarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX),
        Γ (by positivity) (show ((2 ^ k : ℕ) : ℝ) ≤ X by exact_mod_cast í)]
    have u : √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ą (c k) M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ą b N) ≤ 36 * Real.log M * C := by
      calc _ ≤ √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * Real.log M ^ 2)) *
              √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) :=
            σ (Υ (κ õ (by positivity)))
              (Υ (κ ñ (by positivity))) (Τ _) (Τ _)
        _ = 36 * Real.log M * √((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) := by
            rw [← sqrt_mul (by positivity),
              show 36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * Real.log M ^ 2) * (36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) =
                (36 * Real.log M) ^ 2 * ((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) by ring,
              sqrt_mul (Ρ _), sqrt_sq (by have := ω M; positivity)]
        _ ≤ 36 * Real.log M * C := by
            refine κ ?_ (by have := ω M; positivity)
            simpa [M, N, Ó, Nat.cast_ofNat] using z k o (Ω.1 hk).2
    calc _ ≤ (16 + 4 * Real.log ((X : ℝ) + 1)) * (36 * Real.log M * C) :=
          j.trans (κ u (by have := Ý (show (1 : ℝ) ≤ X + 1 by linarith [show (2 : ℝ) ≤ X by exact_mod_cast hX]); positivity))
      _ ≤ (40 * Real.log X) * (36 * (2 * Real.log X) * C) := by gcongr
      _ = 2880 * Real.log X ^ 2 * C := by ring
  have w : (K.card : ℝ) ≤ 4 * Real.log X := by
    have þ : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
      simpa [log_pow] using Γ (by positivity) (show ((2 : ℝ) ^ Nat.log 2 X) ≤ X by exact_mod_cast Ü 2 (by omega))
    have ÿ : (1 / 2 : ℝ) ≤ Real.log 2 := by have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    have Ā : (K.card : ℝ) ≤ Nat.log 2 X + 1 := by exact_mod_cast (card_filter_le _ _).trans (by simp)
    nlinarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX)]
  calc _ ≤ ∑ _k ∈ K, (2880 * Real.log X ^ 2 * C) := i.trans (Ξ p)
    _ = (K.card : ℝ) * (2880 * Real.log X ^ 2 * C) := by simp
    _ ≤ (4 * Real.log X) * (2880 * Real.log X ^ 2 * C) := ν w (by positivity)
    _ = 11520 * Real.log X ^ 3 * C := by ring

def Ć (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖Ĭ u v Y (fun n => χ (n : Z q))‖
def ń (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u v X q χ
def Ġ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2)
lemma Ť (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ń u u X Q ≤ 11520 * Real.log X ^ 3 * Ġ X u Q := by
  let a (m : ℕ) : ℂ := ((∑ p ∈ β m,
    (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 : ℝ) : ℂ)
  let b (n : ℕ) : ℂ := if n ≤ u then 0 else ((μ n : ℝ) : ℂ)
  have s : ∀ Y q (χ : D q),
      Ĭ u u Y (fun n => χ (n : Z q)) =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold Ĭ Ċ
    simp_rw [b5, Ê, Ë, Å]
    rw [← č (fun m n => a m * b n * χ ((m * n : ℕ) : Z q)) Y]
    refine Θ rfl fun k _ => Θ rfl fun p hp => ?_
    rw [(γ.1 hp).1]; dsimp [a, b]; by_cases h : p.2 ≤ u <;> simp [h]
  have d : ń u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ń Ć; simp_rw [s]
  rw [d]
  have e : ∀ m ≤ u, a m = 0 := fun m hm => by
    dsimp [a]; rw [Complex.ofReal_eq_zero]; refine Ç fun p hp => ?_
    have : p.1 ≤ u := ((Ö p.1 (Á (η hp))).trans_eq (γ.1 hp).1).trans hm
    simp [this]
  refine ţ a b X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ u < X / 2 ^ k)
    (e 1 hu) ?_ ?_ ?_ (Ġ X u Q) (by unfold Ġ; positivity) ?_
  · intro m _
    have v : 0 ≤ ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 :=
      Æ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
    have r : ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 ≤ Real.log m := by
      calc _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 :=
            Ξ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
        _ = (Λ * ζ) m := (θ (f := Λ) (g := ζ) (n := m)).symm
        _ = Real.log m := by rw [Ù]; rfl
    simpa only [a, É, norm_eq_abs, ψ v] using r
  · intro n _ _; dsimp [b]; by_cases h : n ≤ u
    · simp [h]
    · rw [if_neg h]; rcases Κ n with h0 | h0 | h0 <;> simp [h0]
  · intro k _ x m _ z n _ y
    by_cases w : u < 2 * 2 ^ k
    · simp [b, show n ≤ u by omega]
    · simp [e m (by omega)]
  · intro k _ ⟨w, h2⟩
    have t : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have c : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have j : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((X : ℝ) * Q / √u) ^ 2 := by
      have o : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * u ≤ (X : ℝ) ^ 2 := by
        calc _ ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) :=
              κ (by exact_mod_cast h2.le) (by positivity)
          _ = (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) ^ 2 := by ring
          _ ≤ (X : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) by positivity]
      have i := (le_div_iff₀ c).2 o
      rw [div_pow, mul_pow, à c.le]
      calc 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 =
            4 * (((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ)) * (Q : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((X : ℝ) ^ 2 / u) * (Q : ℝ) ^ 2 := ν (κ i (by norm_num)) (Ρ _)
        _ = 4 * ((X : ℝ) ^ 2 * (Q : ℝ) ^ 2 / u) := by ring
    have ì := b6 (by positivity) c (by positivity) (by positivity) (by positivity)
      t (by exact_mod_cast w.le) (by positivity) (by positivity) j le_rfl
    unfold Ġ; linarith

def ö (_ : ℤ) : ℂ := 1
lemma ĭ
    {q : ℕ} [NeZero q] (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î ö M N q u‖ =
      ‖ò N (ø u : ℝ)‖ := by
  have a : q ∈ Icc 1 q :=
    Ψ.2 ⟨NeZero.pos q, le_rfl⟩
  rw [Ē a
    ö M N u]
  simp [Ă, ÿ,
    ö, ò, í]
lemma ax {q : ℕ} [NeZero q] (hq : 1 < q) (u : (Z q)ˣ) :
    0 < u.1.val := by
  have a := ł u
  have c : Ne u.1.val 0 := by
    intro b
    have : q = 1 := by simpa [b] using a
    omega
  exact Á c
lemma ŭ (N : ℕ) {q : ℕ} [NeZero q]
    (hq : 1 < q) (u : (Z q)ˣ) :
    ‖ò N (ø u : ℝ)‖ ≤
      ((q : ℝ) / 2) *
        (((u.1.val : ℝ))⁻¹ + ((q - u.1.val : ℕ) : ℝ)⁻¹) := by
  have e : 0 < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have g : 0 < u.1.val := ax hq u
  have i : 0 < (u.1.val : ℝ) := by exact_mod_cast g
  have c : u.1.val < q := ZMod.val_lt u.val
  have n : u.1.val ≤ q := c.le
  have h : 0 < q - u.1.val := Nat.sub_pos_of_lt c
  have j : 0 < ((q - u.1.val : ℕ) : ℝ) := by exact_mod_cast h
  have d : (ø u : ℝ) = (u.1.val : ℝ) / (q : ℝ) := by
    unfold ø
    push_cast
    rfl
  have b : 0 < (ø u : ℝ) := by rw [d]; positivity
  have m : (ø u : ℝ) < 1 := by
    rw [d, div_lt_one e]
    exact_mod_cast c
  have o := Ĵ (N := N)
    b.ne' (by rw [abs_of_pos b]; exact m)
  apply o.trans
  rw [þ, abs_of_pos b]
  by_cases k : (ø u : ℝ) ≤ 1 - (ø u : ℝ)
  · rw [min_eq_left k, d]
    have a : 1 / (2 * ((u.1.val : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * (u.1.val : ℝ)⁻¹ := by
      field_simp [e.ne', i.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_right (inv_nonneg.2 j.le)) (by positivity)
  · rw [min_eq_right (le_of_not_ge k), d]
    have f : 1 - (u.1.val : ℝ) / (q : ℝ) =
        ((q - u.1.val : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub n]
      field_simp [e.ne']
    rw [f]
    have a : 1 / (2 * (((q - u.1.val : ℕ) : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * ((q - u.1.val : ℕ) : ℝ)⁻¹ := by
      field_simp [e.ne', j.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_left (inv_nonneg.2 i.le)) (by positivity)
def ĉ (q a : ℕ) : ℝ :=
  ((q : ℝ) / 2) * (((a : ℝ))⁻¹ + ((q - a : ℕ) : ℝ)⁻¹)
def ũ (q : ℕ) : Finset ℕ :=
  univ.image fun u : (Z q)ˣ => u.1.val
lemma aq {q : ℕ} [NeZero q] (hq : 1 < q) :
    ũ q ⊆ Ico 1 q := by
  intro a ha
  rw [ũ] at ha
  rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
  exact mem_Ico.2 ⟨ax hq u, ZMod.val_lt u.val⟩
lemma Ś {q : ℕ} [NeZero q] :
    ∑ u : (Z q)ˣ, ĉ q u.1.val =
      ∑ a ∈ ũ q, ĉ q a := by
  rw [ũ]
  symm
  apply sum_image
  intro u hu v hv b
  apply Units.ext
  exact ZMod.val_injective q b
lemma Ů (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ Ico 1 q, ĉ q a =
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  have d :
      (∑ a ∈ Ico 1 q, ((q - a : ℕ) : ℝ)⁻¹) =
        ∑ a ∈ Ico 1 q, (a : ℝ)⁻¹ := by
    simpa using
      (Finset.sum_Ico_reflect (fun a : ℕ => (a : ℝ)⁻¹) 1
        (m := q) (n := q) (by omega))
  have c : Ico 1 q = Icc 1 (q - 1) := by
    ext a
    simp only [mem_Ico, Ψ]
    omega
  have b :
      (∑ a ∈ Ico 1 q, (a : ℝ)⁻¹) =
        (harmonic (q - 1) : ℝ) := by
    rw [c, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold ĉ
  rw [← Ä]
  rw [È]
  rw [d, b]
  ring
lemma ť (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  calc
    (∑ u : (Z q)ˣ,
        ‖î ö M N q u‖) =
        ∑ u : (Z q)ˣ, ‖ò N (ø u : ℝ)‖ := by
      apply Θ rfl
      intro u hu
      exact ĭ M N u
    _ ≤ ∑ u : (Z q)ˣ, ĉ q u.1.val := by
      apply Ξ
      intro u hu
      exact ŭ N hq u
    _ = ∑ a ∈ ũ q, ĉ q a :=
      Ś
    _ ≤ ∑ a ∈ Ico 1 q, ĉ q a := by
      apply Φ (aq hq)
      intro a c b
      unfold ĉ
      positivity
    _ = (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      Ů q hq.le
lemma Ż (q : ℕ) (hq : 1 < q) :
    (harmonic (q - 1) : ℝ) ≤ 2 * Real.log (2 * (q : ℝ)) := by
  have g : 1 ≤ q := hq.le
  have b : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have c : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast b
  have d : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.sub_le q 1
  have f : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
    Γ c d
  have i : 0 ≤ Real.log (q : ℝ) := Ý (by exact_mod_cast g)
  have e : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have a : Real.log (2 * (q : ℝ)) =
      Real.log 2 + Real.log (q : ℝ) := by
    rw [Þ (by norm_num : Ne (2 : ℝ) 0)]
    exact_mod_cast (Ò (lt_trans Nat.zero_lt_one hq))
  calc
    (harmonic (q - 1) : ℝ) ≤ 1 + Real.log ((q - 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (q - 1)
    _ ≤ 2 * Real.log (2 * (q : ℝ)) := by
      rw [a]
      linarith
lemma aa (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  calc
    _ ≤ (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      ť M N hq
    _ ≤ (q : ℝ) * (2 * Real.log (2 * (q : ℝ))) := by
      exact κ (Ż q hq) (by positivity)
    _ = 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by ring
lemma Ņ (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : D q) :
    ‖ù
        (î ö M N q) χ‖ ≤
      2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  unfold ù
  calc
    ‖∑ u : (Z q)ˣ,
        î ö M N q u *
          χ (u : Z q)‖ ≤
        ∑ u : (Z q)ˣ,
          ‖î ö M N q u *
            χ (u : Z q)‖ := ς _ _
    _ = ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ := by
      apply Θ rfl
      intro u hu
      rw [Ã, DirichletCharacter.unit_norm_eq_one, mul_one]
    _ ≤ _ := aa M N hq
lemma bn {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : D q}
    (g : IsPrimitive χ) (M : ℤ) (N : ℕ) :
    ‖ô ö M N q χ‖ ≤
      2 * √ (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  have d : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact g
  have b : 0 ≤ (q : ℝ) := by positivity
  have c : 0 < √ (q : ℝ) := sqrt_pos.2 (by
    exact_mod_cast (lt_trans Nat.zero_lt_one hq))
  have f : ‖gaussSum χ⁻¹ Ε‖ = √ (q : ℝ) := by
    have i := ļ d
    nlinarith [à b, Ο (gaussSum χ⁻¹ Ε),
      Τ (q : ℝ)]
  have a := congrArg norm
    (ĵ g ö M N)
  rw [Ã, f] at a
  have h := Ņ M N hq χ⁻¹
  have e :
      √ (q : ℝ) *
          ‖ô ö M N q χ‖ ≤
        √ (q : ℝ) *
          (2 * √ (q : ℝ) * Real.log (2 * (q : ℝ))) := by
    calc
      _ = ‖ù
          (î ö M N q) χ⁻¹‖ := a
      _ ≤ 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := h
      _ = √ (q : ℝ) *
          (2 * √ (q : ℝ) * Real.log (2 * (q : ℝ))) := by
        let L : ℝ := Real.log (2 * (q : ℝ))
        change 2 * (q : ℝ) * L =
          √ (q : ℝ) * (2 * √ (q : ℝ) * L)
        calc
          2 * (q : ℝ) * L =
              2 * (√ (q : ℝ) * √ (q : ℝ)) * L := by
            rw [é b]
          _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left c).1 e

lemma a0 {q : ℕ} (hq : 1 < q) {χ : D q}
    (a : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : Z q)‖ ≤ 2 * √q * Real.log (2 * q) := by
  have : NeZero q := ⟨by omega⟩
  have h := bn hq a 0 N
  have b : ô ö 0 N q χ = ∑ n ∈ Icc 1 N, χ (n : Z q) := by
    change ñ (fun _ => (1 : ℂ)) N q χ = _
    simpa using Ě (fun _ => (1 : ℂ)) N q χ
  rwa [b] at h

lemma ar {q : ℕ} (hq : 1 < q) {χ : D q}
    (e : χ.IsPrimitive) {L X : ℕ} (o : L ≤ X) :
    ‖∑ n ∈ Icc 1 L, (Real.log n : ℂ) * χ (n : Z q)‖ ≤
      4 * √q * Real.log (2 * q) * Real.log ((X + 1 : ℕ) : ℝ) := by
  let S (k : ℕ) : ℂ := ∑ n ∈ Icc 1 k, χ (n : Z q)
  let PV : ℝ := 2 * √q * Real.log (2 * q)
  have i : 0 ≤ PV := by
    have : (1 : ℝ) ≤ 2 * q := by exact_mod_cast (show 1 ≤ 2 * q by omega)
    dsimp [PV]; have := Ý this; positivity
  have g : ∀ k : ℕ, ‖S k‖ ≤ PV := fun k => a0 hq e k
  have a : ∀ k : ℕ, ∑ n ∈ Icc 1 k, (Real.log n : ℂ) * χ (n : Z q) =
      (Real.log k : ℂ) * S k - ∑ j ∈ Icc 1 (k - 1), ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * S j := by
    intro k; induction k with
    | zero => simp [S]
    | succ k ih =>
      rcases k with _ | k
      · simp [S]
      · rw [sum_Icc_succ_top (by omega), ih]
        have f : χ ((k + 1 + 1 : ℕ) : Z q) = S (k + 2) - S (k + 1) := by
          dsimp [S]; rw [sum_Icc_succ_top (by omega)]; ring
        rw [f, show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega,
          sum_Icc_succ_top (by omega), show k + 1 - 1 + 1 = k + 1 by omega]
        push_cast; ring
  have c : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Icc 1 (k - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) = Real.log k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega, sum_Icc_succ_top (by omega),
          ih (by omega), show k + 1 - 1 + 1 = k + 1 by omega]; ring
  rcases L with _ | L
  · simp only [show Icc 1 0 = ∅ by decide, sum_empty, norm_zero]
    exact τ (by dsimp [PV] at i; linarith) (ω (X + 1))
  · rw [a (L + 1)]
    have b : Real.log ((L + 1 : ℕ) : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
      Γ (by positivity) (by exact_mod_cast (show L + 1 ≤ X + 1 by omega))
    have p : ‖(Real.log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ ≤ Real.log ((L + 1 : ℕ) : ℝ) * PV := by
      rw [Ã, É, norm_eq_abs, ψ (ω _)]
      exact κ (g _) (ω _)
    have r : ‖∑ j ∈ Icc 1 L, ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * S j‖ ≤ Real.log ((L + 1 : ℕ) : ℝ) * PV := by
      calc _ ≤ ∑ j ∈ Icc 1 L, ‖((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * S j‖ := ς _ _
        _ ≤ ∑ j ∈ Icc 1 L, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) * PV := by
          refine Ξ fun j hj => ?_
          have d : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log j := by
            have m : 0 < j := by have := (Ψ.1 hj).1; omega
            have := Γ (show (0 : ℝ) < j by exact_mod_cast m) (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ j)
            linarith
          rw [Ã, É, norm_eq_abs, ψ d]
          exact κ (g j) d
        _ = (∑ j ∈ Icc 1 L, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j)) * PV := (Å ..).symm
        _ = Real.log ((L + 1 : ℕ) : ℝ) * PV := by
          have h := c (L + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h; rw [h]
    calc _ ≤ ‖(Real.log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ + ‖∑ j ∈ Icc 1 L, ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * S j‖ := norm_sub_le _ _
      _ ≤ 2 * PV * Real.log ((L + 1 : ℕ) : ℝ) := by linarith
      _ ≤ 2 * PV * Real.log ((X + 1 : ℕ) : ℝ) := κ b (by positivity)
      _ = 4 * √q * Real.log (2 * q) * Real.log ((X + 1 : ℕ) : ℝ) := by dsimp [PV]; ring

def ó (u v m : ℕ) : ℝ :=
  ∑ p ∈ β m,
    (if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)

lemma Ħ (u v m : ℕ) :
    |ó u v m| ≤ Real.log m := by
  calc |ó u v m|
      ≤ ∑ p ∈ β m, |(if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 := by
        refine Ξ fun p hp => ?_
        have a : |if p.1 ≤ u then Λ p.1 else 0| ≤ Λ p.1 := by
          by_cases h : p.1 ≤ u <;> simp [h, ψ Ζ]
        have b : |if p.2 ≤ v then μ p.2 else 0| ≤ 1 := by
          by_cases h : p.2 ≤ v
          · rw [if_pos h]; rcases Κ p.2 with h0 | a' | b'
            · simp [h0]
            · simp [a']
            · simp [b']
          · simp [h]
        have c : ζ p.2 = 1 := by
          simp [Μ (η hp)]
        rw [abs_mul, c, mul_one]
        exact (σ a b (abs_nonneg _) Ζ).trans (by simp)
    _ = (Λ * ζ) m :=
        (θ (f := Λ) (g := ζ) (n := m)).symm
    _ = Real.log m := by rw [Ù]; rfl

def ć (u v Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ (Icc 1 Y).filter (fun m => u < m), ∑ n ∈ Icc 1 (Y / m),
    (ó u v m : ℂ) * χ ((m * n : ℕ) : Z q)

def ý (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ć u v Y q χ‖
def ķ (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u v X q χ
def ħ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2)

lemma Š (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ķ u u X Q ≤ 11520 * Real.log X ^ 3 * ħ X u Q := by
  let a (m : ℕ) : ℂ := if u < m then (ó u u m : ℂ) else 0
  have i : ∀ Y q (χ : D q),
      ć u u Y q χ =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold ć; rw [ç]
    exact Θ rfl fun m _ => by by_cases h : u < m <;> simp [a, h]
  have c : ķ u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ķ ý; simp_rw [i]
  rw [c]
  refine ţ a (fun _ => 1) X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ 2 ^ k < u * u)
    (by simp [a]; omega) ?_ (fun _ _ _ => by simp) ?_ (ħ X u Q)
    (by unfold ħ; positivity) ?_
  · intro m _; dsimp [a]; by_cases h : u < m
    · rw [if_pos h, É, norm_eq_abs]; exact Ħ u u m
    · simp [h, ω]
  · intro k _ o m t s n _ _
    by_cases b : u < 2 * 2 ^ k
    · have r : ó u u m = 0 := by
        unfold ó; refine Ç fun p hp => ?_
        by_cases d : p.1 ≤ u ∧ p.2 ≤ u
        · exfalso; have := (γ.1 hp).1; have := Nat.mul_le_mul d.1 d.2; omega
        · by_cases b' : p.1 ≤ u <;> by_cases j' : p.2 ≤ u <;> simp_all
      simp [a, r]
    · simp [a, show ¬ u < m by omega]
  · intro k _ ⟨b, j⟩
    have e : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have f : ((2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast (show 2 ^ k ≤ u ^ 2 by simpa [pow_two] using j.le)
    have g : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((u : ℝ) * √X * Q) ^ 2 := by
      have b' : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 * X := by
        calc _ = ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) := by ring
          _ ≤ (u : ℝ) ^ 2 * X := σ f e (by positivity) (Ρ _)
      rw [mul_pow, mul_pow, à (by positivity)]
      nlinarith [ν b' (Ρ (Q : ℝ))]
    exact b6 (by positivity) (by exact_mod_cast (show 0 < u by omega)) (by positivity) (by positivity) (by positivity)
      e (by exact_mod_cast b.le) (by positivity) (by positivity) g le_rfl

def ġ (X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ř Y (fun n => χ (n : Z q))‖

def bc (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

def Ĩ (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

lemma aw (Q : ℕ) (g : ∀ q, D q → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q, g q χ ≤ C) :
    ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) ^ 2 * C := by
  have a : ∀ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) * C := by
    intro q hq
    have b : 0 < q := by have := (Ψ.1 hq).1; omega
    have : NeZero q := ⟨by omega⟩
    have c : (ë q).card ≤ (φ q) := by
      simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using
        card_le_univ (ë q)
    have d : (0 : ℝ) < (φ q) := by exact_mod_cast Nat.totient_pos.2 b
    calc _ ≤ ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, C :=
          κ (Ξ fun χ hchi => hg q hq χ hchi) (by positivity)
      _ = ((q : ℝ) / (φ q)) * ((ë q).card * C) := by simp
      _ ≤ ((q : ℝ) / (φ q)) * ((φ q) * C) := by gcongr
      _ = (q : ℝ) * C := by field_simp
      _ ≤ (Q : ℝ) * C := ν (by exact_mod_cast (Ψ.1 hq).2) hC
  calc _ ≤ ∑ _q ∈ Icc 2 Q, (Q : ℝ) * C := Ξ a
    _ = ((Icc 2 Q).card : ℝ) * ((Q : ℝ) * C) := by simp
    _ ≤ (Q : ℝ) * ((Q : ℝ) * C) := ν (by exact_mod_cast (by simp : (Icc 2 Q).card ≤ Q)) (by positivity)
    _ = (Q : ℝ) ^ 2 * C := by ring

lemma Ŵ (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ)) +
      (2 * (u : ℝ) * Real.log u * (Q : ℝ) ^ 2 * √Q * Real.log (2 * Q) +
        11520 * Real.log X ^ 3 * ħ X u Q) +
      (11520 * Real.log X ^ 3 * Ġ X u Q) +
      ((u : ℝ) * (Q : ℝ) ^ 2 * Real.log ((u + 1 : ℕ) : ℝ)) := by
  let B1 : ℝ := 4 * (u : ℝ) * √Q * Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ)
  let B2 : ℝ := 2 * (u : ℝ) * Real.log u * √Q * Real.log (2 * Q)
  let B4 : ℝ := (u : ℝ) * Real.log ((u + 1 : ℕ) : ℝ)
  have x : 0 ≤ Real.log (2 * (Q : ℝ)) := Ý (by exact_mod_cast (show 1 ≤ 2 * Q by omega))
  have ô : 0 ≤ B1 + B2 + B4 := by
    dsimp [B1, B2, B4]; have := ω (X + 1); have := ω u; have := ω (u + 1); positivity
  have í : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q,
      ġ X q χ ≤
        (B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ := by
    intro q hq χ hchi
    have s : 1 < q := by have := (Ψ.1 hq).1; omega
    have r : q ≤ Q := (Ψ.1 hq).2
    have c : χ.IsPrimitive := (Ω.1 hchi).2
    let g (n : ℕ) : ℂ := χ (n : Z q)
    have v : 2 * √q * Real.log (2 * q) ≤ 2 * √Q * Real.log (2 * Q) := by
      have := Υ (show (q : ℝ) ≤ Q by exact_mod_cast r)
      have := Γ (by positivity) (show 2 * (q : ℝ) ≤ 2 * Q by exact_mod_cast Nat.mul_le_mul_left 2 r)
      have := Ý (show (1 : ℝ) ≤ 2 * q by exact_mod_cast (show 1 ≤ 2 * q by omega))
      gcongr
    refine sup'_le _ _ fun Y hY => ?_
    have ð : Y ≤ X := Õ (υ.1 hY)
    let Fc := (Icc 1 Y).filter (fun m => m ≤ u)
    have a : (Fc.card : ℝ) ≤ u := by
      exact_mod_cast ((card_le_card fun m b => Ψ.2 ⟨(Ψ.1 (Ω.1 b).1).1, (Ω.1 b).2⟩).trans (by simp : (Icc 1 u).card ≤ u))
    have z : ř Y g = ľ u Y g - Ł u u Y g + Ĭ u u Y g + Ź u Y g := by
      unfold ř ľ Ł Ĭ Ź Ċ
      simp_rw [← sum_sub_distrib, ← È]
      refine Θ rfl fun n _ => ?_
      have h : Λ n = ģ u n - Ĥ u u n + ĥ u u n + Đ u n := by
        simpa [sub_eq_add_neg] using congrFun (congrArg DFunLike.coe (ap u u)) n
      rw [h]; push_cast; ring
    have ú : ‖ľ u Y g‖ ≤ B1 := by
      have i : ľ u Y g = ∑ m ∈ Fc, (μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (Real.log n : ℂ) * g n := by
        unfold ľ Ċ; simp_rw [b3, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (Real.log p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (Real.log p.2 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by rw [(γ.1 hp).1]
        rw [d, č (fun m n => ((if m ≤ u then μ m else 0 : ℝ) : ℂ) * (Real.log n : ℂ) * g (m * n)) Y,
          ç]
        refine Θ rfl fun m _ => ?_
        by_cases b : m ≤ u
        · simp only [b, ↓reduceIte, Ä]; refine Θ rfl fun n _ => ?_; dsimp only [g]; rw [Ó, map_mul]; ring
        · simp [b]
      rw [i]
      calc _ ≤ ∑ m ∈ Fc, ‖(μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (Real.log n : ℂ) * g n‖ := ς _ _
        _ ≤ ∑ _m ∈ Fc, (4 * √Q * Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ)) := Ξ fun m _ => by
          rw [Ã, Ã]
          have ì : ‖(μ m : ℂ)‖ ≤ 1 := by rcases Κ m with h0 | h0 | h0 <;> simp [h0]
          have o : ‖∑ n ∈ Icc 1 (Y / m), (Real.log n : ℂ) * g n‖ ≤ 4 * √Q * Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ) := by
            have := ar s c ((Nat.div_le_self Y m).trans ð)
            have := ω (X + 1)
            calc _ ≤ 2 * (2 * √q * Real.log (2 * q)) * Real.log ((X + 1 : ℕ) : ℝ) := by dsimp only [g]; linarith
              _ ≤ 2 * (2 * √Q * Real.log (2 * Q)) * Real.log ((X + 1 : ℕ) : ℝ) := by gcongr
              _ = _ := by ring
          have ñ : ‖(μ m : ℂ)‖ * ‖g m‖ ≤ 1 :=
            (σ ì (Ν χ _) (Ο _) zero_le_one).trans (by norm_num)
          exact (σ ñ o (Ο _) zero_le_one).trans (by linarith)
        _ ≤ B1 := by
          simp only [sum_const, ê]
          exact (ν a (by have := ω (X + 1); positivity)).trans_eq (by dsimp [B1]; ring)
    have ù : ‖Ł u u Y g‖ ≤ B2 + ý u u X q χ := by
      have i : Ł u u Y g = (∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n) + ć u u Y q χ := by
        unfold Ł Ċ; simp_rw [b4, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal,
            ((∑ f ∈ p.1.divisorsAntidiagonal, (if f.1 ≤ u then Λ f.1 else 0) * (if f.2 ≤ u then μ f.2 else 0) : ℝ) : ℂ) *
              (ζ p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, (ó u u p.1 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by
            have õ : ζ p.2 = 1 := by simp [Μ (η hp)]
            rw [(γ.1 hp).1, õ]; simp [ó]
        rw [d, č (fun m n => (ó u u m : ℂ) * g (m * n)) Y,
          ← sum_filter_add_sum_filter_not (Icc 1 Y) (fun m => m ≤ u)]
        congr 1
        · refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; dsimp [g]; rw [Ó, map_mul]; ring
        · unfold ć; congr 1; ext m; simp only [Ω, not_le]
      rw [i]
      have î : ‖∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ ≤ B2 := by
        calc _ ≤ ∑ m ∈ Fc, ‖(ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ := ς _ _
          _ ≤ ∑ _m ∈ Fc, (Real.log u * (2 * √Q * Real.log (2 * Q))) := Ξ fun m b => by
            rw [Ã, Ã]
            have ö : ‖(ó u u m : ℂ)‖ ≤ Real.log u := by
              rw [É, norm_eq_abs]
              exact (Ħ u u m).trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 b).1).1) (by exact_mod_cast (Ω.1 b).2))
            have w : ‖∑ n ∈ Icc 1 (Y / m), g n‖ ≤ 2 * √Q * Real.log (2 * Q) := (a0 s c (Y / m)).trans v
            exact (σ (σ ö (Ν χ _) (Ο _) (ω u)) w (Ο _) (by have := ω u; positivity)).trans_eq (by ring)
          _ ≤ B2 := by
            simp only [sum_const, ê]
            exact (ν a (by have := ω u; positivity)).trans_eq (by dsimp [B2]; ring)
      exact (ä _ _).trans (add_le_add î (ã (f := fun y => ‖ć u u y q χ‖) hY))
    have ø : ‖Ĭ u u Y g‖ ≤ Ć u u X q χ :=
      ã (f := fun y => ‖Ĭ u u y g‖) hY
    have ü : ‖Ź u Y g‖ ≤ B4 := by
      unfold Ź Ċ
      calc _ ≤ ∑ n ∈ Icc 1 Y, ‖(Đ u n : ℂ) * g n‖ := ς _ _
        _ = ∑ n ∈ Fc, ‖(Λ n : ℂ) * g n‖ := by
          rw [ç]; refine Θ rfl fun n _ => ?_
          change ‖((if n ≤ u then Λ n else 0 : ℝ) : ℂ) * _‖ = _; by_cases h : n ≤ u <;> simp [h]
        _ ≤ ∑ _n ∈ Fc, Real.log ((u + 1 : ℕ) : ℝ) := Ξ fun n hn => by
          rw [Ã, É, norm_eq_abs, ψ Ζ]
          have d : Λ n ≤ Real.log ((u + 1 : ℕ) : ℝ) :=
            Η.trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 hn).1).1) (by exact_mod_cast Nat.le_succ_of_le (Ω.1 hn).2))
          exact (σ d (Ν χ _) (Ο _) (ω _)).trans (by simp)
        _ ≤ B4 := by simp only [sum_const, ê]; exact ν a (ω _)
    rw [z]
    have := ä (ľ u Y g - Ł u u Y g + Ĭ u u Y g) (Ź u Y g)
    have := ä (ľ u Y g - Ł u u Y g) (Ĭ u u Y g)
    have := norm_sub_le (ľ u Y g) (Ł u u Y g)
    linarith
  have ò := aw Q (fun _ _ => B1 + B2 + B4) (B1 + B2 + B4) ô (fun _ _ _ _ => le_refl _)
  have e : Icc 2 Q ⊆ Icc 1 Q := fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩
  have t : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ ≤ ķ u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖ć u u y q χ‖) (υ.2 (Nat.succ_pos X))))
  have j : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ ≤ ń u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖Ĭ u u y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X))))
  have ï : Ĩ X Q ≤
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, (B1 + B2 + B4)) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ) := by
    unfold Ĩ
    calc _ ≤ ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ((B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ) :=
          Ξ fun q hq => κ (Ξ fun χ hchi => í q hq χ hchi) (by positivity)
      _ = _ := by simp only [È, mul_add]
  have þ := t.trans (Š u X Q hu hX hQ)
  have û := j.trans (Ť u X Q hu hX hQ)
  have ÿ : (Q : ℝ) ^ 2 * (B1 + B2 + B4) =
      4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ) +
      2 * (u : ℝ) * Real.log u * (Q : ℝ) ^ 2 * √Q * Real.log (2 * Q) +
      (u : ℝ) * (Q : ℝ) ^ 2 * Real.log ((u + 1 : ℕ) : ℝ) := by dsimp [B1, B2, B4]; ring
  linarith

set_option maxHeartbeats 800000 in
lemma Ū (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (400000 * Real.log ((X : ℝ) * Q) ^ 3) *
        ((X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2) := by
  let L : ℝ := Real.log ((X : ℝ) * Q)
  let S : ℝ := (X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2
  have Ā : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have o : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have a : (0 : ℝ) < X := by linarith
  have j : (0 : ℝ) < Q := by linarith
  have i : 0 ≤ S := by dsimp [S]; positivity
  have ö : (1 / 2 : ℝ) ≤ L := by
    have ú : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    exact ú.trans (Γ (by norm_num) (by nlinarith))
  have m : 0 ≤ L := by linarith
  have k : Real.log X ≤ L := Γ a (by nlinarith)
  have p : Real.log (2 * Q) ≤ L := Γ (by positivity) (by nlinarith)
  have e : Real.log ((X + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have ù : Real.log 2 ≤ L := Γ (by norm_num) (by nlinarith)
    calc Real.log ((X + 1 : ℕ) : ℝ) ≤ Real.log (2 * X) := Γ (by positivity) (by push_cast; linarith)
      _ = Real.log 2 + Real.log X := Þ (by norm_num) a.ne'
      _ ≤ 2 * L := by linarith
  have d : √X = (X : ℝ) ^ (1 / 2 : ℝ) := ß X
  have t : (X : ℝ) ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity, show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have b : √X * (Q : ℝ) ^ 2 ≤ S := by rw [d]; dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity]
  have c : (X : ℝ) ^ (5 / 6 : ℝ) * Q ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have ì : L ^ 2 ≤ 2 * L ^ 3 := by nlinarith [Ρ L]
  by_cases ă : X ≤ Q ^ 2
  · have ę : (X : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast ă
    have s := ğ X 1 X Q (fun _ => 1) (fun n => (Λ n : ℂ)) hX hQ
    rw [û, û] at s
    have ø : ą (fun _ => (1 : ℂ)) 1 = 1 := by simp [ą]
    have ó : ą (fun n => (Λ n : ℂ)) X ≤ X * Real.log X ^ 2 := by
      calc ∑ n ∈ Icc 1 X, ‖(Λ n : ℂ)‖ ^ 2 ≤ ∑ _n ∈ Icc 1 X, Real.log X ^ 2 := Ξ fun n hn => by
            have ú : ‖(Λ n : ℂ)‖ ≤ Real.log X := by
              rw [É, norm_eq_abs, ψ Ζ]
              exact Η.trans (Γ (by exact_mod_cast (Ψ.1 hn).1) (by exact_mod_cast (Ψ.1 hn).2))
            nlinarith [Ο (Λ n : ℂ)]
        _ = _ := by simp
    have Č : ∑ q' ∈ Icc 1 Q, ((q' : ℝ) / q'.totient) * ∑ χ ∈ ë q',
        Ė (fun _ => 1) (fun n => (Λ n : ℂ)) 1 X X χ = bc X Q :=
      Θ rfl fun q' _ => congrArg _ (Θ rfl fun χ _ =>
        sup'_congr (H := by simp) rfl fun Y hY => congrArg norm (by
          have Ě := Õ (υ.1 hY)
          simp only [ð, ř, one_mul, Icc_self, sum_singleton]
          rw [← ç]; congr 1; ext n; simp only [Ω, Ψ]; omega))
    rw [Č, ø, Nat.cast_one, mul_one] at s
    have ú : √(36 * (1 + (Q : ℝ) ^ 2)) ≤ 9 * Q := sqrt_le_iff.2 ⟨by positivity, by nlinarith [Ρ ((Q : ℝ) - 1)]⟩
    have ù : √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 9 * Q * √X * Real.log X := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ 36 * (2 * (Q : ℝ) ^ 2) * ((X : ℝ) * Real.log X ^ 2) := σ (by linarith) ó (by unfold ą; positivity) (by positivity)
        _ ≤ 81 * (Q : ℝ) ^ 2 * X * Real.log X ^ 2 := by nlinarith [τ (Ρ (Q : ℝ)) (τ a.le (Ρ (Real.log X)))]
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, à a.le]; ring
    have Ĉ : 16 + 4 * Real.log ((X : ℝ) + 1) ≤ 40 * L := by have : Real.log ((X : ℝ) + 1) ≤ 2 * L := (by simpa [Nat.cast_add, Nat.cast_one] using e); linarith
    have ü : √(36 * (1 + (Q : ℝ) ^ 2)) * √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 81 * S * L := by
      calc _ ≤ (9 * Q) * (9 * Q * √X * Real.log X) := σ ú ù (Τ _) (by positivity)
        _ = 81 * (√X * (Q : ℝ) ^ 2) * Real.log X := by ring
        _ ≤ _ := by nlinarith [σ b k (ω X) i]
    have ď : Ĩ X Q ≤ bc X Q :=
      Φ (fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩)
        (fun q _ _ => τ (by positivity) (Æ fun χ _ =>
          (Ο _).trans (ã (f := fun y => ‖ř y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X)))))
    calc Ĩ X Q ≤ (40 * L) * (81 * S * L) := ď.trans (s.trans (σ Ĉ ü (by positivity) (by positivity)))
      _ = 3240 * S * L ^ 2 := by ring
      _ ≤ 3240 * S * (2 * L ^ 3) := κ ì (by positivity)
      _ ≤ _ := by nlinarith [τ i (å m 3)]
  have g : ∀ r : ℝ, 1 ≤ r → r ≤ X →
      r * (Q : ℝ) ^ 2 * √Q ≤ S → (X : ℝ) * Q / √r ≤ 2 * S → r * √X * Q ≤ S →
      Ĩ X Q ≤ (400000 * L ^ 3) * S := by
    intro r ô Ċ ċ Ď ĉ
    let u : ℕ := Nat.ceil r
    have ā : 0 < r := by linarith only [ô]
    have w : r ≤ u := Nat.le_ceil r
    have ï : (u : ℝ) ≤ 2 * r := by have := Nat.ceil_lt_add_one ā.le; linarith only [this, ô]
    have Ē : 1 ≤ u := Ô.2 fun h => by have : (u : ℝ) = 0 := (by simp [h]); linarith only [this, ô, w]
    have ÿ : u ≤ X := Nat.ceil_le.2 Ċ
    have Ă : (u : ℝ) * (Q : ℝ) ^ 2 * √Q ≤ 2 * S :=
      (ν (ν ï (Ρ _)) (Τ _)).trans (by linarith only [ċ])
    have č : (X : ℝ) * Q / √u ≤ 2 * S :=
      (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 ā) (Υ w)).trans Ď
    have Ę : (u : ℝ) * √X * Q ≤ 2 * S :=
      (ν (ν ï (Τ _)) j.le).trans (by linarith only [ĉ])
    have ñ := Ŵ u X Q Ē hX hQ
    dsimp [ħ, Ġ] at ñ
    have ý : Real.log u ≤ L := (Γ (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast ÿ)).trans k
    have z : Real.log ((u + 1 : ℕ) : ℝ) ≤ 2 * L := (Γ (by positivity) (by exact_mod_cast Nat.add_le_add_right ÿ 1)).trans e
    have õ : (u : ℝ) * (Q : ℝ) ^ 2 ≤ 2 * S :=
      le_trans (by simpa using κ (by simpa using Υ o : (1 : ℝ) ≤ √Q) (by positivity : (0 : ℝ) ≤ (u : ℝ) * (Q : ℝ) ^ 2)) Ă
    have v : S * L ^ 2 ≤ 2 * (S * L ^ 3) := by have := κ ì i; linarith only [this]
    have þ : S * L ≤ 4 * (S * L ^ 3) := by have := κ (show L ≤ 4 * L ^ 3 by nlinarith only [ö, Ρ L]) i; linarith only [this]
    have ù : (u : ℝ) * (Q : ℝ) ^ 2 * √Q * Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ) ≤ 8 * (S * L ^ 3) := by
      have ć : Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
        have := σ p e (ω (X + 1)) m; linarith only [this, show L * (2 * L) = 2 * L ^ 2 by ring]
      have î := σ Ă ć (τ (Ý (by linarith only [o])) (ω (X + 1))) (by positivity)
      linarith only [î, show (u : ℝ) * (Q : ℝ) ^ 2 * √Q * Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ) = ((u : ℝ) * (Q : ℝ) ^ 2 * √Q) * (Real.log (2 * Q) * Real.log ((X + 1 : ℕ) : ℝ)) by ring, v]
    have ē : (u : ℝ) * Real.log u * (Q : ℝ) ^ 2 * √Q * Real.log (2 * Q) ≤ 4 * (S * L ^ 3) := by
      have ć : Real.log u * Real.log (2 * Q) ≤ L ^ 2 := by simpa [sq] using σ ý p (Ý (by linarith only [o])) m
      have î := σ Ă ć (τ (ω u) (Ý (by linarith only [o]))) (by positivity)
      linarith only [î, show (u : ℝ) * Real.log u * (Q : ℝ) ^ 2 * √Q * Real.log (2 * Q) = (u : ℝ) * (Q : ℝ) ^ 2 * √Q * (Real.log u * Real.log (2 * Q)) by ring, v]
    have Đ : Real.log X ^ 3 ≤ L ^ 3 := Α (ω X) k 3
    have ė : (u : ℝ) * (Q : ℝ) ^ 2 * Real.log ((u + 1 : ℕ) : ℝ) ≤ 16 * (S * L ^ 3) := by
      have î := σ õ z (ω (u + 1)) (by positivity); linarith only [î, þ]
    have ø := σ Đ (show 2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, Ę, b]) (by positivity) (å m 3)
    have ó := σ Đ (show 2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, b]) (by positivity) (å m 3)
    linarith only [ñ, ù, ē, ė, ø, ó, show 0 ≤ S * L ^ 3 by positivity]
  have ò : (Q : ℝ) ^ 2 ≤ X := by exact_mod_cast (show Q ^ 2 ≤ X by omega)
  by_cases Ą : Q ^ 3 ≤ X
  · have Ć : (Q : ℝ) ^ 3 ≤ X := by exact_mod_cast Ą
    let r : ℝ := (X : ℝ) ^ (1 / 3 : ℝ)
    have đ : (Q : ℝ) ≤ r := by
      have : (Q : ℝ) ^ (3 : ℝ) ≤ X := by simpa [rpow_natCast] using Ć
      calc (Q : ℝ) = ((Q : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← á j.le]; norm_num
        _ ≤ r := rpow_le_rpow (by positivity) this (by norm_num)
    refine g r (one_le_rpow (by linarith only [Ā]) (by norm_num))
      ((rpow_le_rpow_of_exponent_le (by linarith only [Ā]) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one X)) ?_ ?_ ?_
    · calc r * (Q : ℝ) ^ 2 * √Q ≤ r * (Q : ℝ) ^ 2 * √r := κ (Υ đ) (by positivity)
        _ = (r * √r) * (Q : ℝ) ^ 2 := by ring
        _ = √X * (Q : ℝ) ^ 2 := by rw [d, ß]; dsimp [r]; rw [← á a.le, ← rpow_add a]; norm_num
        _ ≤ S := b
    · calc (X : ℝ) * Q / √r = ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 6 : ℝ)) * Q := by
            rw [ß]; dsimp [r]; rw [← á a.le, rpow_one]; norm_num; ring
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [← rpow_sub a]; norm_num
        _ ≤ 2 * S := by linarith only [c, i]
    · calc r * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [d]; dsimp [r]; rw [← rpow_add a]; norm_num
        _ ≤ S := c
  · have í : (X : ℝ) ≤ (Q : ℝ) ^ (3 : ℝ) := by simpa [rpow_natCast] using (show (X : ℝ) ≤ (Q : ℝ) ^ 3 by exact_mod_cast (show X ≤ Q ^ 3 by omega))
    have ĕ : (X : ℝ) ^ (1 / 6 : ℝ) ≤ √Q := by
      rw [ß]; exact (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    have Ĕ : (X : ℝ) ^ (2 / 3 : ℝ) ≤ (Q : ℝ) ^ 2 :=
      (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    refine g ((X : ℝ) / (Q : ℝ) ^ 2) ((one_le_div (by positivity)).2 ò) (div_le_self a.le (by nlinarith only [o])) ?_ ?_ ?_
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * (Q : ℝ) ^ 2 * √Q = (X : ℝ) * √Q := by field_simp
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) * √Q := by rw [← rpow_add a]; norm_num
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * √Q * √Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [mul_assoc, é j.le]
        _ ≤ S := c
    · calc (X : ℝ) * Q / √((X : ℝ) / (Q : ℝ) ^ 2) = (X : ℝ) * Q / (√X / Q) := by rw [sqrt_div a.le, sqrt_sq j.le]
        _ = √X * (Q : ℝ) ^ 2 := by have : √X ≠ 0 := (sqrt_pos.2 a).ne'; field_simp; rw [à a.le]
        _ ≤ 2 * S := by linarith only [b, i]
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ) / Q := by
            rw [d, ← rpow_add a, show (5 / 6 + 2 / 3 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one a.ne']; field_simp
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * (Q : ℝ) ^ 2 / Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by field_simp
        _ ≤ S := c
end
end V

open scoped Classical in
theorem OMA_LS8_H2.sol :
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2) := by
  refine ⟨400000, by norm_num, fun x k hx hk => ?_⟩
  refine le_trans ?_ (V.Ū x k hx hk)
  dsimp only
  have h1 : ∀ χ : DirichletCharacter ℂ 1, χ = 1 := fun χ => by ext a; simp [Subsingleton.elim a 1]
  rw [← Finset.insert_Icc_succ_left_eq_Icc hk, Finset.sum_insert (by simp)]
  unfold V.Ĩ
  change _ + ∑ d ∈ Finset.Icc 2 k, _ ≤ _
  refine (add_le_add ?_ (Finset.sum_le_sum fun d _ => ?_)).trans (by rw [zero_add])
  · exact le_of_eq (mul_eq_zero_of_right _ (div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun χ hχ => absurd (h1 χ) (by simp only [Finset.mem_erase] at hχ; exact hχ.1)))))
  · rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun χ hχ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_of_mem_erase hχ)).2⟩)
      fun χ _ _ => (norm_nonneg _).trans (Finset.le_sup' (f := fun y => ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖) (Finset.mem_range.2 (Nat.succ_pos x)))) (by positivity)

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case2Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA_LS8_H2.sol


theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_case2Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.main Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case1Proof Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case2Proof

end
end OMACombCase2


theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_case1Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.main OMACombCase1.Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_case2Proof

end OMACombCase1


namespace OMACombCase2


-- Step ...R1.H3.R1.H1.R1.H2: from von Mangoldt weighted sums to sums over primes by partial
-- summation. With the weights w(1) = w(2) = 1/log 2 and w(n) = 1/log n for n >= 2, which are
-- nonnegative and nonincreasing, Abel summation bounds the sum of w(n) f(n) Lambda(n) over
-- 1 <= n <= x by M w(1) = M/log 2 when every partial sum of f Lambda is at most M in absolute
-- value. On primes w(p) f(p) Lambda(p) = f(p); the other terms have absolute value at most
-- Lambda(n)/log 2, and the sum of Lambda(n) over the non-primes up to x is psi(x) - theta(x).

namespace OMAStepE687Abel

open Finset ArithmeticFunction

/-- The partial summation identity, kept as an inequality along the induction: the error of
replacing the weighted sum by `w t` times the plain partial sum is at most `M (w 1 - w t)`. -/
theorem abel_aux (a w : ℕ → ℝ) (M : ℝ) (x : ℕ)
    (hw : ∀ n, 1 ≤ n → n < x → w (n + 1) ≤ w n)
    (hA : ∀ t ≤ x, |∑ n ∈ Icc 1 t, a n| ≤ M) :
    ∀ t, t + 1 ≤ x →
      |∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n|
        ≤ M * (w 1 - w (t + 1)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have hmono : w (t + 1 + 1) ≤ w (t + 1) := hw (t + 1) (by omega) (by omega)
    have hAt := hA (t + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1 + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1 + 1)]
    have key : (∑ n ∈ Icc 1 (t + 1), w n * a n + w (t + 1 + 1) * a (t + 1 + 1)) -
        w (t + 1 + 1) * (∑ n ∈ Icc 1 (t + 1), a n + a (t + 1 + 1)) =
        (∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n) +
        (w (t + 1) - w (t + 1 + 1)) * ∑ n ∈ Icc 1 (t + 1), a n := by ring
    rw [key]
    have h2 : |(w (t + 1) - w (t + 1 + 1)) * ∑ n ∈ Icc 1 (t + 1), a n|
        ≤ (w (t + 1) - w (t + 1 + 1)) * M := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hAt (by linarith)
    calc _ ≤ |∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n| +
          |(w (t + 1) - w (t + 1 + 1)) * ∑ n ∈ Icc 1 (t + 1), a n| := abs_add_le _ _
      _ ≤ M * (w 1 - w (t + 1)) + (w (t + 1) - w (t + 1 + 1)) * M := add_le_add h1 h2
      _ = M * (w 1 - w (t + 1 + 1)) := by ring

/-- Abel's inequality: nonnegative nonincreasing weights and partial sums bounded by `M`. -/
theorem abel_bound (a w : ℕ → ℝ) (M : ℝ) (x : ℕ) (hx : 1 ≤ x)
    (hw : ∀ n, 1 ≤ n → n < x → w (n + 1) ≤ w n) (hwx : 0 ≤ w x)
    (hA : ∀ t ≤ x, |∑ n ∈ Icc 1 t, a n| ≤ M) :
    |∑ n ∈ Icc 1 x, w n * a n| ≤ M * w 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 1 := ⟨x - 1, by omega⟩
  have h1 := abel_aux a w M (t + 1) hw hA t le_rfl
  have h3 : |w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n| ≤ w (t + 1) * M := by
    rw [abs_mul, abs_of_nonneg hwx]
    exact mul_le_mul_of_nonneg_left (hA (t + 1) le_rfl) hwx
  calc |∑ n ∈ Icc 1 (t + 1), w n * a n|
      = |(∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n) +
          w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ M * (w 1 - w (t + 1)) + w (t + 1) * M := add_le_add h1 h3
    _ = M * w 1 := by ring

/-- The weights: `1/log 2` at `1`, `1/log n` from `2` on. -/
noncomputable def wt (n : ℕ) : ℝ := if n = 1 then 1 / Real.log 2 else 1 / Real.log n

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  split_ifs
  · exact div_nonneg zero_le_one log_two_pos.le
  · exact div_nonneg zero_le_one (Real.log_natCast_nonneg n)

theorem wt_le (n : ℕ) : wt n ≤ 1 / Real.log 2 := by
  unfold wt
  split_ifs with h
  · exact le_rfl
  · rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · simp only [Nat.cast_zero, Real.log_zero, div_zero]
        exact div_nonneg zero_le_one log_two_pos.le
      · exact absurd rfl h
    · apply one_div_le_one_div_of_le log_two_pos
      exact Real.log_le_log (by norm_num) (by exact_mod_cast h2)

theorem wt_anti (n : ℕ) (hn : 1 ≤ n) : wt (n + 1) ≤ wt n := by
  unfold wt
  rw [if_neg (by omega)]
  split_ifs with h
  · subst h
    norm_num
  · have hn2 : 2 ≤ n := by omega
    apply one_div_le_one_div_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    exact Real.log_le_log (by positivity) (by push_cast; linarith)

theorem psi_sub_theta (x : ℕ) :
    Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), Λ n := by
  have hI : Icc 1 x = Ioc 0 x := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.psi, Nat.floor_natCast,
    Nat.primesLE_eq_filter_Ioc_zero, hI,
    ← Finset.sum_filter_add_sum_filter_not (Ioc 0 x) Nat.Prime (fun n => Λ n)]
  have hp : ∑ n ∈ (Ioc 0 x).filter Nat.Prime, Λ n =
      ∑ p ∈ (Ioc 0 x).filter Nat.Prime, Real.log p :=
    Finset.sum_congr rfl fun p hp => vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
  rw [hp]
  ring

theorem main (x : ℕ) (f : ℕ → ℝ) (M : ℝ) (hx : 2 ≤ x)
    (hf : ∀ n ≤ x, |f n| ≤ 1)
    (hM : ∀ t ≤ x, |∑ n ∈ Icc 1 t, f n * (Λ n : ℝ)| ≤ M) :
    |∑ p ∈ Nat.primesLE x, f p| ≤
      (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 := by
  have habel := abel_bound (fun n => f n * (Λ n : ℝ)) wt M x (by omega)
    (fun n hn _ => wt_anti n hn) (wt_nonneg x) hM
  have hw1 : wt 1 = 1 / Real.log 2 := by simp [wt]
  rw [hw1] at habel
  have hsplit := Finset.sum_filter_add_sum_filter_not (Icc 1 x) Nat.Prime
    (fun n => wt n * (f n * (Λ n : ℝ)))
  have hprimes : ∑ n ∈ (Icc 1 x).filter Nat.Prime, wt n * (f n * (Λ n : ℝ)) =
      ∑ p ∈ Nat.primesLE x, f p := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : p ≠ 1 := hpp.one_lt.ne'
    have hlogp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    simp only [wt, if_neg hp1, vonMangoldt_apply_prime hpp]
    field_simp
  have hnon : |∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), wt n * (f n * (Λ n : ℝ))| ≤
      (Chebyshev.psi x - Chebyshev.theta x) / Real.log 2 := by
    rw [psi_sub_theta, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hnx : n ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hL : 0 ≤ (Λ n : ℝ) := vonMangoldt_nonneg
    rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg n), abs_of_nonneg hL]
    calc wt n * (|f n| * Λ n) ≤ (1 / Real.log 2) * (1 * Λ n) := by
          apply mul_le_mul (wt_le n) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (hf n hnx) hL
      _ = Λ n / Real.log 2 := by ring
  rw [hprimes] at hsplit
  have heq : ∑ p ∈ Nat.primesLE x, f p =
      ∑ n ∈ Icc 1 x, wt n * (f n * (Λ n : ℝ)) -
        ∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), wt n * (f n * (Λ n : ℝ)) := by
    rw [← hsplit]
    ring
  rw [heq]
  calc _ ≤ |∑ n ∈ Icc 1 x, wt n * (f n * (Λ n : ℝ))| +
        |∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), wt n * (f n * (Λ n : ℝ))| :=
        abs_sub _ _
    _ ≤ M * (1 / Real.log 2) + (Chebyshev.psi x - Chebyshev.theta x) / Real.log 2 :=
        add_le_add habel hnon
    _ = (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 := by ring

end OMAStepE687Abel

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_case2Proof :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 :=
  fun x f M hx hf hM => OMAStepE687Abel.main x f M hx hf hM

end OMACombCase2


theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.main OMACombCase1.Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_case1Proof OMACombCase2.Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_case2Proof
