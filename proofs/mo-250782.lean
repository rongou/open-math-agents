import OMAStatements.S_mo_250782
import Mathlib

-- Problem: mo-250782
-- Upstream: https://mathoverflow.net/questions/250782
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_250782
open OMA.S_mo_250782
open scoped BigOperators

theorem fold_sum (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem fin_sum {m : Nat} (f : Fin m → Int) : finSumInt f = ∑ i, f i := by
  rw [finSumInt, fold_sum, zero_add, ← List.sum_toFinset f (List.nodup_finRange m),
    List.toFinset_finRange]

abbrev PS := PowerSeries Int
open PowerSeries (coeff C X)

noncomputable def cut (n : Nat) (p : PS) : ChowClass n := fun k => coeff k.val p

def liftC {n : Nat} (a : ChowClass n) : PS :=
  PowerSeries.mk fun k => if h : k < n+1 then a ⟨k,h⟩ else 0

theorem cut_lift {n : Nat} (a : ChowClass n) : cut n (liftC a) = a := by
  funext i
  simp only [cut, liftC, PowerSeries.coeff_mk, dif_pos i.isLt]

theorem cut_zero (n : Nat) : cut n 0 = chowZero n := by
  funext k; simp [cut, chowZero]

theorem cut_one (n : Nat) : cut n 1 = chowOne n := by
  funext k; simp [cut, chowOne, PowerSeries.coeff_one]

theorem cut_X (n : Nat) : cut n X = chowH n := by
  funext k; simp [cut, chowH, PowerSeries.coeff_X]

theorem cut_add (n : Nat) (p q : PS) : cut n (p+q) = chowAdd (cut n p) (cut n q) := by
  funext k; simp [cut, chowAdd]

theorem cut_sub (n : Nat) (p q : PS) : cut n (p-q) = chowSub (cut n p) (cut n q) := by
  funext k; simp [cut, chowSub]

theorem cut_smul (n : Nat) (d : Int) (p : PS) :
    cut n (C d * p) = chowSmul d (cut n p) := by
  funext k; exact PowerSeries.coeff_C_mul k.val p d

theorem cut_mul (n : Nat) (p q : PS) : cut n (p*q) = chowMul (cut n p) (cut n q) := by
  funext k
  simp only [cut, chowMul, fin_sum, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i p * coeff j q)]
  exact (Fin.sum_univ_eq_sum_range (fun i => coeff i p * coeff (k.val-i) q) (k.val+1)).symm

theorem cut_pow (n : Nat) (p : PS) (j : Nat) : cut n (p^j) = chowPow (cut n p) j := by
  induction j with
  | zero => simp [chowPow, cut_one]
  | succ j ih => rw [pow_succ', cut_mul, ih, chowPow]

theorem cut_fin_sum {m n : Nat} (f : Fin m → PS) :
    cut n (∑ i, f i) = fun k => finSumInt (fun i => cut n (f i) k) := by
  funext k; simp [cut, fin_sum]

noncomputable def lin (d : Int) : PS := 1 + C d * X
def invL (d : Int) : PS := PowerSeries.mk fun k => (-d)^k
noncomputable def u (d : Int) : PS := X * invL d

theorem lin_inv (d : Int) : lin d * invL d = 1 := by
  apply PowerSeries.ext
  intro k
  rw [lin, add_mul, one_mul, mul_assoc]
  cases k with
  | zero => simp [invL, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, invL, PowerSeries.coeff_mk, pow_succ]
    ring

theorem cut_lin (n : Nat) (d : Int) :
    cut n (lin d) = chowAdd (chowOne n) (chowSmul d (chowH n)) := by
  rw [lin, cut_add, cut_one, cut_smul, cut_X]

theorem cut_inv (n : Nat) (d : Int) : cut n (invL d) = chowLinearInv n d := by
  have hneg : chowSub (chowOne n) (chowAdd (chowOne n) (chowSmul d (chowH n))) =
      cut n (C (-d) * X) := by
    rw [cut_smul, cut_X]
    funext k
    simp only [chowSub, chowOne, chowAdd, chowSmul, chowH]
    ring
  funext k
  simp only [cut, invL, PowerSeries.coeff_mk, chowLinearInv, chowUnitInv, hneg, ← cut_pow,
    cut, fin_sum, mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b hb hbk
    have hv : k.val ≠ b.val := fun h => hbk (Fin.ext h.symm)
    simp [hv]
  · simp

theorem cut_u (n : Nat) (d : Int) :
    cut n (u d) = chowMul (chowH n) (chowLinearInv n d) := by
  simp [u, cut_mul, cut_X, cut_inv]

theorem u_subst (d : Int) : PowerSeries.HasSubst (u d) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  simp [u]

theorem coeff_u_pow_vanish (d : Int) (k j : Nat) (h : k < j) :
    coeff k (u d ^ j) = 0 := by
  rw [u, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

theorem cut_twist (n : Nat) (d : Int) (p : PS) :
    cut n (PowerSeries.subst (u d) p) = chowTwist n d (cut n p) := by
  funext k
  simp only [cut, PowerSeries.coeff_subst' (u_subst d), chowTwist, ← cut_u, ← cut_pow,
    cut, fin_sum, smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
  · exact (Fin.sum_univ_eq_sum_range (fun j => coeff j p * coeff k.val (u d ^ j)) (n+1)).symm
  · intro j hj
    by_contra hn
    have hnj : ¬ j < n+1 := by simpa using hn
    apply hj
    show coeff j p * coeff k.val (u d ^ j) = 0
    rw [coeff_u_pow_vanish d k.val j (by omega), mul_zero]

theorem lin_zero : lin 0 = 1 := by simp [lin]

theorem u_zero : u 0 = X := by
  have h := lin_inv 0
  rw [lin_zero, one_mul] at h
  simp [u,h]

theorem subst_lin (d e : Int) :
    PowerSeries.subst (u e) (lin d) = 1 + C d * u e := by
  rw [lin, PowerSeries.subst_add (u_subst e), PowerSeries.subst_mul (u_subst e),
    PowerSeries.subst_X (u_subst e), PowerSeries.subst_C, ← PowerSeries.coe_substAlgHom (u_subst e), map_one]
  rfl

theorem subst_lin_inv (d e : Int) :
    PowerSeries.subst (u e) (lin d) * PowerSeries.subst (u e) (invL d) = 1 := by
  rw [← PowerSeries.subst_mul (u_subst e), lin_inv, ← PowerSeries.coe_substAlgHom (u_subst e), map_one]

theorem lin_u (d e : Int) : lin e * (1 + C d * u e) = lin (d+e) := by
  have h := lin_inv e
  calc
    _ = lin e + C d * X * (lin e * invL e) := by rw [u]; ring
    _ = lin (d+e) := by rw [h]; simp [lin]; ring

theorem u_comp (d e : Int) :
    PowerSeries.subst (u e) (u d) = u (d+e) := by
  have h := subst_lin_inv d e
  rw [subst_lin] at h
  have h' := lin_inv e
  have h'' := lin_inv (d+e)
  have heq : lin (d+e) * (invL e * PowerSeries.subst (u e) (invL d)) = 1 := by
    rw [← lin_u d e]
    calc
      _ = (lin e * invL e) * ((1 + C d * u e) * PowerSeries.subst (u e) (invL d)) := by ring
      _ = 1 := by rw [h,h',mul_one]
  have heq' : invL e * PowerSeries.subst (u e) (invL d) = invL (d+e) := by
    calc
      _ = invL (d+e) * (lin (d+e) * (invL e * PowerSeries.subst (u e) (invL d))) := by
        rw [← mul_assoc, mul_comm (invL (d+e)), h'', one_mul]
      _ = _ := by rw [heq, mul_one]
  change PowerSeries.subst (u e) (X * invL d) = u (d+e)
  rw [PowerSeries.subst_mul (u_subst e), PowerSeries.subst_X (u_subst e)]
  change (X * invL e) * PowerSeries.subst (u e) (invL d) = X * invL (d+e)
  rw [mul_assoc, heq']

noncomputable def sHyp (d : Int) : PS := C d * X * invL d

theorem cut_hyp (n : Nat) (d : Int) :
    cut n (sHyp d) = segreHypersurface n d := by
  rw [sHyp, cut_mul, cut_smul, cut_X, cut_inv, segreHypersurface]

theorem hyp_eq (d : Int) : sHyp d = 1 - invL d := by
  have h := lin_inv d
  rw [lin, add_mul, one_mul] at h
  unfold sHyp
  linear_combination h

theorem hyp_res (d e : Int) :
    sHyp (d+e) = sHyp d + invL d * PowerSeries.subst (u d) (sHyp e) := by
  have h := subst_lin_inv e d
  rw [subst_lin] at h
  have h' := lin_inv d
  have h'' := lin_inv (d+e)
  have hlin : lin (d+e) * (invL d * PowerSeries.subst (u d) (invL e)) = 1 := by
    rw [add_comm d e, ← lin_u e d]
    calc
      _ = (lin d * invL d) * ((1 + C e * u d) * PowerSeries.subst (u d) (invL e)) := by ring
      _ = 1 := by rw [h,h',mul_one]
  have heq : invL d * PowerSeries.subst (u d) (invL e) = invL (d+e) := by
    calc
      _ = invL (d+e) * (lin (d+e) * (invL d * PowerSeries.subst (u d) (invL e))) := by
        rw [← mul_assoc, mul_comm (invL (d+e)), h'', one_mul]
      _ = _ := by rw [hlin, mul_one]
  rw [hyp_eq, hyp_eq, hyp_eq, PowerSeries.subst_sub (u_subst d)]
  have hone : PowerSeries.subst (u d) (1 : PS) = 1 := by
    rw [← PowerSeries.coe_substAlgHom (u_subst d), map_one]
  rw [hone]
  linear_combination heq

end OMA.Aux_mo_250782

namespace OMA.Aux_mo_250782
open OMA.S_mo_250782
open scoped BigOperators
open PowerSeries (coeff C X)

theorem cut_surj (n : Nat) : Function.Surjective (cut n) :=
  fun a => ⟨liftC a, cut_lift a⟩

theorem cmul_comm {n : Nat} (a b : ChowClass n) : chowMul a b = chowMul b a := by
  obtain ⟨p,rfl⟩ := cut_surj n a
  obtain ⟨q,rfl⟩ := cut_surj n b
  rw [← cut_mul, ← cut_mul, mul_comm]

theorem cmul_assoc {n : Nat} (a b c : ChowClass n) :
    chowMul (chowMul a b) c = chowMul a (chowMul b c) := by
  obtain ⟨p,rfl⟩ := cut_surj n a
  obtain ⟨q,rfl⟩ := cut_surj n b
  obtain ⟨r,rfl⟩ := cut_surj n c
  simp only [← cut_mul, mul_assoc]

theorem cmul_one {n : Nat} (a : ChowClass n) : chowMul (chowOne n) a = a := by
  obtain ⟨p,rfl⟩ := cut_surj n a
  rw [← cut_one, ← cut_mul, one_mul]

theorem chow_lininv {n : Nat} (d : Int) :
    chowMul (chowAdd (chowOne n) (chowSmul d (chowH n))) (chowLinearInv n d) = chowOne n := by
  rw [← cut_lin, ← cut_inv, ← cut_mul, lin_inv, cut_one]

theorem twist_zero {n : Nat} (a : ChowClass n) : chowTwist n 0 a = a := by
  obtain ⟨p,rfl⟩ := cut_surj n a
  rw [← cut_twist, u_zero, PowerSeries.X_subst]

theorem twist_comp {n : Nat} (a : ChowClass n) (d e : Int) :
    chowTwist n e (chowTwist n d a) = chowTwist n (d+e) a := by
  obtain ⟨p,rfl⟩ := cut_surj n a
  rw [← cut_twist, ← cut_twist, ← cut_twist,
    PowerSeries.subst_comp_subst_apply (u_subst d) (u_subst e), u_comp]

theorem twist_mul {n : Nat} (a b : ChowClass n) (d : Int) :
    chowTwist n d (chowMul a b) = chowMul (chowTwist n d a) (chowTwist n d b) := by
  obtain ⟨p,rfl⟩ := cut_surj n a
  obtain ⟨q,rfl⟩ := cut_surj n b
  simp only [← cut_mul, ← cut_twist, PowerSeries.subst_mul (u_subst d)]

theorem chow_res (n : Nat) (d e : Int) :
    segreHypersurface n (d+e) = aluffiResidual n d (segreHypersurface n e) := by
  simp only [aluffiResidual, ← cut_hyp, ← cut_inv, ← cut_twist, ← cut_mul, ← cut_add, hyp_res]

noncomputable def sList (ds : List Int) : PS := (ds.map sHyp).prod

theorem cut_list (n : Nat) (ds : List Int) : cut n (sList ds) = segreCompleteInt n ds := by
  induction ds with
  | nil => exact cut_one n
  | cons d ds ih =>
    change cut n (sHyp d * sList ds) = chowMul (segreHypersurface n d) (segreCompleteInt n ds)
    rw [cut_mul, cut_hyp, ih]

theorem sList_append (ds1 ds2 : List Int) : sList (ds1++ds2) = sList ds1 * sList ds2 := by
  simp [sList]

theorem cut_tan (n : Nat) : cut n ((1+X : PS)^(n+1)) = chowTangent n := by
  rw [cut_pow, cut_add, cut_one, cut_X, chowTangent]

theorem chow_append (n : Nat) (ds1 ds2 : List Int) :
    segreCompleteInt n (ds1++ds2) = chowMul (segreCompleteInt n ds1) (segreCompleteInt n ds2) ∧
      chowMul (fultonClass (segreCompleteInt n ds1)) (fultonClass (segreCompleteInt n ds2)) =
        chowMul (chowTangent n) (fultonClass (segreCompleteInt n (ds1++ds2))) := by
  constructor
  · simp only [← cut_list, sList_append, cut_mul]
  · simp only [fultonClass, ← cut_list, ← cut_tan, ← cut_mul, sList_append]
    congr 1
    ring

theorem hyp_coeff_zero (d : Int) : coeff 0 (sHyp d) = 0 := by
  rw [hyp_eq]
  simp [invL]

theorem hyp_coeff_one (d : Int) : coeff 1 (sHyp d) = d := by
  rw [hyp_eq]
  simp [invL, PowerSeries.coeff_one]

theorem hyp_coeff_two (d : Int) : coeff 2 (sHyp d) = -(d*d) := by
  rw [hyp_eq]
  simp [invL, PowerSeries.coeff_one, pow_two]

theorem hyp_prod_two (d e : Int) : coeff 2 (sHyp d * sHyp e) = d*e := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (sHyp d) * coeff j (sHyp e))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [hyp_coeff_zero, hyp_coeff_one]

theorem hypersurface_fail (n : Nat) (hn : 2 ≤ n) (d e : Int) (hd : d ≠ 0) (he : e ≠ 0) :
    segreHypersurface n (d + e) ⟨2, Nat.lt_succ_of_le hn⟩ -
      naiveIE (segreHypersurface n d) (segreHypersurface n e) (segreCompleteInt n [d,e])
        ⟨2, Nat.lt_succ_of_le hn⟩ = -(d*e) ∧
      segreHypersurface n (d+e) ≠ naiveIE (segreHypersurface n d) (segreHypersurface n e)
        (segreCompleteInt n [d,e]) := by
  have hs : sList [d,e] = sHyp d * sHyp e := by simp [sList]
  have h : segreHypersurface n (d + e) ⟨2, Nat.lt_succ_of_le hn⟩ -
      naiveIE (segreHypersurface n d) (segreHypersurface n e) (segreCompleteInt n [d,e])
        ⟨2, Nat.lt_succ_of_le hn⟩ = -(d*e) := by
    simp only [naiveIE, ← cut_hyp, ← cut_list, hs, ← cut_add, ← cut_sub, cut, map_sub, map_add,
      hyp_coeff_two, hyp_prod_two]
    ring
  refine ⟨h, ?_⟩
  intro heq
  rw [heq, sub_self] at h
  exact (neg_ne_zero.mpr (mul_ne_zero hd he)) h.symm

end OMA.Aux_mo_250782

namespace OMA.Aux_mo_250782
open OMA.S_mo_250782
open scoped BigOperators
open PowerSeries (coeff C X)

def eView {n : Nat} (a : BlChowClass n) : ChowClass n :=
  Fin.cases (a.hPart 0) a.ePart

theorem ev_zero {n : Nat} (a : BlChowClass n) : eView a 0 = a.hPart 0 := rfl

theorem ev_succ {n : Nat} (a : BlChowClass n) (j : Fin n) :
    eView a j.succ = a.ePart j := rfl

theorem ev_val_zero {n : Nat} (a : BlChowClass n) (i : Fin (n+1)) (h : i.val = 0) :
    eView a i = a.hPart 0 := by
  have : i = 0 := Fin.ext h
  rw [this, ev_zero]

theorem ev_val_pos {n : Nat} (a : BlChowClass n) (i : Fin (n+1)) (h : 0 < i.val) :
    eView a i = a.ePart ⟨i.val-1, by omega⟩ := by
  have he : i = (⟨i.val-1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
  exact (congrArg (eView a) he).trans (ev_succ a _)

theorem ev_mul {n : Nat} (a b : BlChowClass n) :
    eView (blMul a b) = chowMul (eView a) (eView b) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp only [ev_succ, blMul, chowMul, fin_sum, Fin.val_succ]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h₁ : eView a ⟨(0 : Fin (j.val+1+1)).val, by simp⟩ *
        eView b ⟨j.val+1-(0 : Fin (j.val+1+1)).val, by simp⟩ =
        a.hPart 0 * b.ePart j := by
      rw [ev_val_zero _ _ rfl, ev_val_pos _ _ (by simp)]
      congr
    have h₂ : eView a ⟨(Fin.last j.val).succ.val, by simp⟩ *
        eView b ⟨j.val+1-(Fin.last j.val).succ.val, by simp⟩ =
        a.ePart j * b.hPart 0 := by
      rw [ev_val_pos _ _ (by simp), ev_val_zero _ _ (by simp)]
      congr
    rw [h₁, h₂]
    change a.hPart 0 * b.ePart j + a.ePart j * b.hPart 0 + _ =
      a.hPart 0 * b.ePart j + (_ + a.ePart j * b.hPart 0)
    rw [add_assoc, add_comm (a.ePart j * b.hPart 0)]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [ev_val_pos _ _ (by simp), ev_val_pos _ _ (by simp)]
    congr 2
    apply Fin.ext
    simp; omega

theorem ev_one (n : Nat) : eView (blOne n) = chowOne n := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp [ev_succ, blOne, chowOne]

theorem ev_E (n : Nat) : eView (blE n) = chowH n := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp [ev_succ, blE, chowH]

theorem ev_smul {n : Nat} (m : Int) (a : BlChowClass n) :
    eView (blSmul m a) = chowSmul m (eView a) := by
  funext k; refine Fin.cases ?_ (fun j => ?_) k <;> rfl

theorem ev_add {n : Nat} (a b : BlChowClass n) :
    eView (blAdd a b) = chowAdd (eView a) (eView b) := by
  funext k; refine Fin.cases ?_ (fun j => ?_) k <;> rfl

theorem ev_sub {n : Nat} (a b : BlChowClass n) :
    eView (blSub a b) = chowSub (eView a) (eView b) := by
  funext k; refine Fin.cases ?_ (fun j => ?_) k <;> rfl

theorem ev_pow {n : Nat} (a : BlChowClass n) (j : Nat) :
    eView (blPow a j) = chowPow (eView a) j := by
  induction j with
  | zero => rw [blPow, chowPow, ev_one]
  | succ j ih => rw [blPow, chowPow, ev_mul, ih]

theorem ev_unit_inv {n : Nat} (a : BlChowClass n) :
    eView (blUnitInv a) = chowUnitInv (eView a) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [ev_zero, blUnitInv, chowUnitInv]
    congr 1
    funext i
    rw [← ev_zero (blPow _ _), ev_pow, ev_sub, ev_one]
  · simp only [ev_succ, blUnitInv, chowUnitInv]
    congr 1
    funext i
    rw [← ev_succ (blPow _ _) j, ev_pow, ev_sub, ev_one]

theorem ev_lin_inv (n : Nat) (m : Int) :
    eView (blLinearEInv n m) = chowLinearInv n m := by
  rw [blLinearEInv, ev_unit_inv, ev_add, ev_one, ev_smul, ev_E, chowLinearInv]

theorem bl_twist_zero (n : Nat) (m : Int) :
    blTwistE n m (blZero n) = blZero n := by
  simp [blTwistE, blZero, chowZero, blSmul, chowSmul, fin_sum]
  rfl

theorem bl_mul_zero {n : Nat} (a : BlChowClass n) :
    blMul a (blZero n) = blZero n := by
  simp [blMul, blZero, chowZero, fin_sum]
  funext k
  simp [chowMul, chowZero, fin_sum]

theorem bl_add_zero {n : Nat} (a : BlChowClass n) :
    blAdd a (blZero n) = a := by
  cases a
  simp [blAdd, blZero]
  funext k
  simp [chowAdd, chowZero]

def bHyp (n : Nat) (m : Int) : BlChowClass n :=
  blMul (blSmul m (blE n)) (blLinearEInv n m)

theorem bHyp_h (n : Nat) (m : Int) : (bHyp n m).hPart = chowZero n := by
  funext k
  simp [bHyp, blMul, blSmul, blE, chowMul, chowSmul, chowZero, fin_sum]

theorem bHyp_e (n : Nat) (m : Int) : eView (bHyp n m) = segreHypersurface n m := by
  rw [bHyp, ev_mul, ev_smul, ev_E, ev_lin_inv, segreHypersurface]

theorem sList_replicate (n : Nat) : sList (List.replicate n 1) = sHyp 1 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change sHyp 1 * sList (List.replicate n 1) = sHyp 1 ^ (n+1)
    rw [ih, pow_succ']

theorem point_coeff (n : Nat) (k : Fin (n+1)) :
    segreCompleteInt n (List.replicate n 1) k = if k.val = n then 1 else 0 := by
  rw [← cut_list, sList_replicate]
  have hh : sHyp 1 = X * invL 1 := by simp [sHyp]
  simp only [cut, hh, mul_pow, PowerSeries.coeff_X_pow_mul']
  by_cases h : k.val = n
  · rw [h, if_pos (le_refl n), if_pos rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    simp [invL]
  · rw [if_neg h, if_neg (by omega)]

theorem bHyp_last (n : Nat) :
    (bHyp (n+1) 1).ePart ⟨n, Nat.lt_succ_self n⟩ = (-1 : Int)^n := by
  rw [← ev_succ, bHyp_e, ← cut_hyp]
  change coeff (n+1) (sHyp 1) = _
  have hh : sHyp 1 = X * invL 1 := by simp [sHyp]
  rw [hh, PowerSeries.coeff_succ_X_mul, invL, PowerSeries.coeff_mk]

theorem point_invariance (n : Nat) (hn : 1 ≤ n) :
    blResidualSegre n 1 (blZero n) = segreCompleteInt n (List.replicate n 1) := by
  rw [blResidualSegre, bl_twist_zero, bl_mul_zero, bl_add_zero, ← bHyp]
  cases n with
  | zero => omega
  | succ n =>
    funext k
    rw [point_coeff]
    simp only [blPushforward, bHyp_h, chowZero]
    by_cases h : k.val = n+1
    · rw [if_pos h, if_pos h, bHyp_last, zero_add, ← mul_pow]
      norm_num
    · rw [if_neg h, if_neg h]

end OMA.Aux_mo_250782

namespace OMA.Aux_mo_250782
open OMA.S_mo_250782

theorem skew_ineq : chowAdd (segreCompleteInt 3 [1,1]) (segreCompleteInt 3 [1,1]) ≠
    segreCompleteInt 3 [1,2] := by
  intro heq
  exact (by decide +kernel : chowAdd (segreCompleteInt 3 [1,1]) (segreCompleteInt 3 [1,1])
    ⟨3, Nat.lt_succ_self 3⟩ ≠ segreCompleteInt 3 [1,2] ⟨3, Nat.lt_succ_self 3⟩)
    (congrFun heq ⟨3, Nat.lt_succ_self 3⟩)

theorem skew_ex :
    (let sL := segreCompleteInt 3 [1,1]
     let sSkew := chowAdd sL sL
     let sInt := segreCompleteInt 3 [1,2]
     sSkew ≠ sInt ∧
     ¬ ∃ F : ChowClass 3 → ChowClass 3 → ChowClass 3, F sL sL = sSkew ∧ F sL sL = sInt) := by
  refine ⟨skew_ineq, ?_⟩
  rintro ⟨F,h1,h2⟩
  exact skew_ineq (h1.symm.trans h2)

theorem two_line_blowup :
    blResidualSegre 2 2 (blSmul 2 (strictLineSegre 2)) = segreHypersurface 2 2 := by
  funext i
  fin_cases i <;> decide +kernel

theorem two_line_ex :
    (let sL1 := segreHypersurface 2 1
     let sPt := segreCompleteInt 2 [1,1]
     let sUnion := segreHypersurface 2 2
     sUnion ≠ naiveIE sL1 sL1 sPt ∧
     sUnion ⟨2, Nat.lt_succ_self 2⟩ = -4 ∧
     naiveIE sL1 sL1 sPt ⟨2, Nat.lt_succ_self 2⟩ = -3 ∧
     blResidualSegre 2 2 (blSmul 2 (strictLineSegre 2)) = sUnion) := by
  dsimp only
  refine ⟨?_, ?_, ?_, two_line_blowup⟩
  · intro h
    exact (by decide +kernel : segreHypersurface 2 2 ⟨2, Nat.lt_succ_self 2⟩ ≠
      naiveIE (segreHypersurface 2 1) (segreHypersurface 2 1)
        (segreCompleteInt 2 [1,1]) ⟨2, Nat.lt_succ_self 2⟩) (congrFun h ⟨2, Nat.lt_succ_self 2⟩)
  · decide +kernel
  · decide +kernel

theorem three_line_ex :
    (let sCoplanar := segreCompleteInt 3 [1,3]
     let sNonCoplanar := blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3))
     sCoplanar ≠ sNonCoplanar ∧
     sCoplanar ⟨2, Nat.lt_succ_of_le (Nat.le_succ 2)⟩ = 3 ∧ sCoplanar ⟨3, Nat.lt_succ_self 3⟩ = -12 ∧
     sNonCoplanar ⟨2, Nat.lt_succ_of_le (Nat.le_succ 2)⟩ = 3 ∧ sNonCoplanar ⟨3, Nat.lt_succ_self 3⟩ = -10 ∧
     virtualEuler sCoplanar = 0 ∧ virtualEuler sNonCoplanar = 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact (by decide +kernel : segreCompleteInt 3 [1,3] ⟨3, Nat.lt_succ_self 3⟩ ≠
      blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) ⟨3, Nat.lt_succ_self 3⟩)
      (congrFun h ⟨3, Nat.lt_succ_self 3⟩)
  all_goals decide +kernel

theorem csm_ex :
    (let sL2 := segreHypersurface 2 1
     let sPt2 := segreCompleteInt 2 [1,1]
     let csm2 := naiveIE (fultonClass sL2) (fultonClass sL2) (fultonClass sPt2)
     let cF2 := fultonClass (segreHypersurface 2 2)
     csm2 ⟨2, Nat.lt_succ_self 2⟩ = 3 ∧
     cF2 ⟨2, Nat.lt_succ_self 2⟩ = 2 ∧
     chowSub csm2 cF2 = sPt2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · funext i
    fin_cases i <;> decide +kernel

end OMA.Aux_mo_250782

theorem OMA.solution : type_of% @OMA.S_mo_250782.main := by
  open OMA.S_mo_250782 OMA.Aux_mo_250782 in
  refine ⟨?_, skew_ex, two_line_ex, hypersurface_fail, three_line_ex, chow_res,
    chow_append, point_invariance, csm_ex⟩
  intro n a b c d d1 d2
  exact ⟨cmul_comm a b, cmul_assoc a b c, cmul_one a, chow_lininv d, twist_zero a,
    twist_comp a d1 d2, twist_mul a b d⟩
