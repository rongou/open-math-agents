import OMAStatements.S_mo_412573
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

-- Credit: @bigdegenenergy
namespace OMA.R_mo_412573_R1

open OMA.S_mo_412573
open PowerSeries
open scoped BigOperators

/-- The coefficientwise composition agrees with Mathlib substitution at a pointed series. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] (f g : Nat → R), g 0 = 0 →
    PowerSeries.mk (fpsComp f g) = (PowerSeries.mk f).subst (PowerSeries.mk g)

/-- The total weight of a fixed-length, fixed-rank forest is a Cauchy power coefficient. -/
def H2 : Prop :=
  ∀ (R α : Type) [CommRing R] (e : Nat → List α) (w : α → R) (k s : Nat),
    listSum ((forestEnum e k s).map (fun ts => (ts.map w).prod)) =
      fpsPow (fun i => listSum ((e i).map w)) k s

section Coefficients
variable {R : Type} [CommRing R]

private lemma range_sum (f : Nat → R) (n : Nat) :
    finRangeSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [finRangeSum]
  | succ n ih => rw [finRangeSum, Finset.sum_range_succ, ih]

private lemma range_congr {f g : Nat → R} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : finRangeSum n f = finRangeSum n g := by
  simp only [range_sum]
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

private lemma mk_mul' (f g : Nat → R) : mk (fpsMul f g) = mk f * mk g := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [fpsMul, range_sum]

private lemma mk_one' : mk (fpsOne : Nat → R) = 1 := by
  ext n
  cases n <;> simp [fpsOne]

private lemma mk_X' : mk (fpsX : Nat → R) = X := by
  ext n
  cases n with
  | zero => simp [fpsX]
  | succ n => cases n <;> simp [fpsX, coeff_X]

private lemma mk_shift (f : Nat → R) : mk (fpsShift f) = X * mk f := by
  ext n
  cases n with
  | zero => simp [fpsShift, coeff_zero_eq_constantCoeff]
  | succ n => simp [fpsShift]

private lemma mk_pow' (f : Nat → R) (k : Nat) : mk (fpsPow f k) = mk f ^ k := by
  induction k with
  | zero => simp [fpsPow, mk_one']
  | succ k ih => simp only [fpsPow, mk_mul', ih, pow_succ]

private lemma mk_inj' {f g : Nat → R} (h : mk f = mk g) : f = g := by
  funext n
  simpa using congrArg (coeff n) h

private lemma pow_shift (f : Nat → R) (k n : Nat) :
    fpsPow (fpsShift f) k (n + k) = fpsPow f k n := by
  have h := congrArg (coeff (n + k)) (mk_pow' (fpsShift f) k)
  rw [mk_shift, mul_pow, mul_comm (X ^ k), coeff_mul_X_pow'] at h
  rw [← mk_pow'] at h
  simpa using h

private lemma pow_shift_lt (f : Nat → R) {k n : Nat} (h : n < k) :
    fpsPow (fpsShift f) k n = 0 := by
  have h' := congrArg (coeff n) (mk_pow' (fpsShift f) k)
  rw [coeff_mk, mk_shift, mul_pow, mul_comm (X ^ k), coeff_mul_X_pow'] at h'
  simpa [show ¬ k ≤ n by omega] using h'

private lemma shift_comp_zero (f g : Nat → R) : fpsComp f (fpsShift g) 0 = f 0 := by
  simp [fpsComp, finRangeSum, fpsPow, fpsOne]

private lemma shift_comp_succ (f g : Nat → R) (n : Nat) :
    fpsComp f (fpsShift g) (n + 1) =
      finRangeSum (n + 1) (fun j => f (j + 1) * fpsPow g (j + 1) (n - j)) := by
  rw [fpsComp, range_sum, range_sum, Finset.sum_range_succ']
  rw [show fpsPow (fpsShift g) 0 (n + 1) = 0 by rfl, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  have hj' := Finset.mem_range.mp hj
  conv_lhs => rw [show n + 1 = (n - j) + (j + 1) by omega, pow_shift]

private lemma composition_bridge : H1 := by
  intro R _ f g hg
  have he : g = fpsShift (fun i => g (i + 1)) := by
    funext i
    cases i <;> simp [fpsShift, hg]
  ext n
  rw [coeff_mk, coeff_subst' (HasSubst.of_constantCoeff_zero' (by simpa using hg)),
    fpsComp, range_sum, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp only [← mk_pow', coeff_mk, smul_eq_mul]
  · intro k hk
    by_contra hn
    have hz : fpsPow g k n = 0 := by
      rw [he]
      exact pow_shift_lt _ (by simpa using hn)
    exact hk (by simp [← mk_pow', hz])

end Coefficients

section Forests
variable {R α β : Type} [CommRing R]

private lemma list_sum (l : List R) : listSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

private lemma list_range_sum (f : Nat → R) (n : Nat) :
    listSum ((List.range n).map f) = finRangeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [list_sum, List.range_succ, finRangeSum, ← ih]

private lemma sum_flat (l : List α) (f : α → List β) (w : β → R) :
    listSum ((l.flatMap f).map w) = listSum (l.map fun x => listSum ((f x).map w)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, list_sum, List.sum_append, List.sum_cons] at ih ⊢
    rw [ih]

private lemma sum_scale (l : List α) (w : α → R) (r : R) :
    listSum (l.map fun x => r * w x) = r * listSum (l.map w) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, mul_add]

private lemma sum_weight_congr (l : List α) {w v : α → R}
    (h : ∀ x ∈ l, w x = v x) : listSum (l.map w) = listSum (l.map v) := by
  rw [List.map_congr_left h]

private lemma forest_convolution : H2 := by
  intro R α _ e w k
  induction k with
  | zero => intro s; cases s <;> simp [forestEnum, listSum, fpsPow, fpsOne]
  | succ k ih =>
    intro s
    rw [forestEnum, sum_flat, list_range_sum, fpsPow, mk_inj' ((mk_mul' _ _).trans
      ((mul_comm _ _).trans (mk_mul' _ _).symm)), fpsMul]
    apply range_congr
    intro i _
    rw [sum_flat]
    rw [mul_comm, ← sum_scale]
    apply sum_weight_congr
    intro x _
    rw [List.map_map]
    change listSum ((forestEnum e k (s - i)).map (fun ts => w x * (ts.map w).prod)) = _
    rw [sum_scale, ih, mul_comm]

private lemma forest_length (e : Nat → List α) (k s : Nat) :
    ∀ ts ∈ forestEnum e k s, ts.length = k := by
  induction k generalizing s with
  | zero => cases s <;> simp [forestEnum]
  | succ k ih =>
    intro ts ht
    rw [forestEnum, List.mem_flatMap] at ht
    obtain ⟨i, _, h⟩ := ht
    rw [List.mem_flatMap] at h
    obtain ⟨t, _, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨xs, hm, rfl⟩ := h
    simp [ih _ _ hm]

private lemma forest_trim (e : Nat → List α) (k s n : Nat) (h : s ≤ n) :
    forestEnum (fun i => if i ≤ n then e i else []) k s = forestEnum e k s := by
  induction k generalizing s with
  | zero => cases s <;> rfl
  | succ k ih =>
    simp only [forestEnum]
    apply List.flatMap_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [if_pos (by omega : i ≤ n), ih (s-i) (by omega)]

private lemma plane_weight_prod (c : Nat → R) (ts : List PlaneTree) :
    planeTreeWeight.planeForestWeight c ts = (ts.map (planeTreeWeight c)).prod := by
  induction ts with
  | nil => simp [planeTreeWeight.planeForestWeight]
  | cons t ts ih => simp [planeTreeWeight.planeForestWeight, ih]

private lemma full_weight_prod (m : Nat → R) (ts : List FullTree) :
    fullTreeWeight.fullForestWeight m ts = (ts.map (fullTreeWeight m)).prod := by
  induction ts with
  | nil => simp [fullTreeWeight.fullForestWeight]
  | cons t ts ih => simp [fullTreeWeight.fullForestWeight, ih]

private lemma moment_zero (c : Nat → R) : freeMomentPoly c 0 = c 0 := by
  simp [freeMomentPoly, planeTreesOfSize, planeTreeWeight, planeTreeWeight.planeForestWeight, listSum]

private lemma inverse_zero (m : Nat → R) : compInvShiftPoly m 0 = 1 := by
  simp [compInvShiftPoly, fullTreesOfRank, fullTreeWeight, listSum]

private lemma moment_rec (h : H2) (c : Nat → R) (n : Nat) :
    freeMomentPoly c (n + 1) = fpsComp c (fpsShift (freeMomentPoly c)) (n + 1) := by
  rw [freeMomentPoly, planeTreesOfSize, sum_flat, list_range_sum, shift_comp_succ]
  apply range_congr
  intro j _
  rw [forest_trim _ _ _ _ (by omega), List.map_map]
  calc
    _ = listSum ((forestEnum planeTreesOfSize (j + 1) (n - j)).map
        fun ts => c (j + 1) * (ts.map (planeTreeWeight c)).prod) := by
      apply sum_weight_congr
      intro ts ht
      simp [Function.comp_apply, planeTreeWeight, plane_weight_prod, forest_length _ _ _ _ ht]
    _ = _ := by rw [sum_scale, h]; rfl

private lemma inverse_rec (h : H2) (m : Nat → R) (n : Nat) :
    compInvShiftPoly m (n + 1) =
      finRangeSum (n + 1) (fun j => (-m (j + 1)) * fpsPow (compInvShiftPoly m) (j + 2) (n - j)) := by
  rw [compInvShiftPoly, fullTreesOfRank, sum_flat, list_range_sum]
  apply range_congr
  intro j _
  rw [forest_trim _ _ _ _ (by omega), List.map_map]
  calc
    _ = listSum ((forestEnum fullTreesOfRank (j + 2) (n - j)).map
        fun ts => (-m (j + 1)) * (ts.map (fullTreeWeight m)).prod) := by
      apply sum_weight_congr
      intro ts ht
      simp [Function.comp_apply, fullTreeWeight, full_weight_prod, forest_length _ _ _ _ ht]
    _ = _ := by rw [sum_scale, h]; rfl

private lemma cumulant_rec (h : H2) (m : Nat → R) (hm : m 0 = 1) :
    freeCumulantPoly m = fpsComp m (fpsShift (compInvShiftPoly m)) := by
  funext n
  cases n with
  | zero => simpa [shift_comp_zero, freeCumulantPoly] using hm.symm
  | succ n =>
    rw [freeCumulantPoly, shift_comp_succ]
    apply range_congr
    intro j _
    congr 1
    have hw : fullTreeWeight.fullForestWeight m =
        (fun ts => (ts.map (fullTreeWeight m)).prod) := funext (full_weight_prod m)
    rw [hw, h]
    rfl

end Forests

section Algebra
variable {R : Type} [CommRing R]

private lemma pointed_shift (m : Nat → R) : HasSubst (mk (fpsShift m)) :=
  HasSubst.of_constantCoeff_zero' (by simp [mk_shift])

private lemma normalized_inverse {P : PowerSeries R} (hp : P.constantCoeff = 0)
    (hp1 : coeff 1 P = 1) : ∃ Q : PowerSeries R, Q.constantCoeff = 0 ∧ coeff 1 Q = 1 ∧
      Q.subst P = X ∧ P.subst Q = X := by
  have hu : IsUnit (coeff 1 P) := hp1 ▸ isUnit_one
  refine ⟨P.substInvOfIsUnit hu, constantCoeff_substInvOfIsUnit P hu, ?_,
    subst_substInvOfIsUnit_left P hp hu, subst_substInvOfIsUnit_right P hp hu⟩
  have hu' : hu.unit = (1 : Rˣ) := Units.ext (hu.unit_spec.trans hp1)
  simp [coeff_one_substInvOfIsUnit, hu']

private lemma shift_inverse (m : Nat → R) (hm : m 0 = 1) :
    ∃ Q : PowerSeries R, Q.constantCoeff = 0 ∧ coeff 1 Q = 1 ∧
      Q.subst (mk (fpsShift m)) = X ∧ (mk (fpsShift m)).subst Q = X :=
  normalized_inverse (by simp [mk_shift]) (by simp [fpsShift, hm])

private lemma subst_cancel {P Q : PowerSeries R} (hp : HasSubst P) (hq : HasSubst Q)
    (he : P.subst Q = X) : Function.Injective (fun F : PowerSeries R => F.subst P) := by
  intro F G h
  have h' := congrArg (fun S : PowerSeries R => S.subst Q) h
  simpa only [subst_comp_subst_apply hp hq, he, X_subst] using h'

private lemma inverse_match {P Q O : PowerSeries R} (hp : HasSubst P) (ho : HasSubst O)
    (hq : Q.subst P = X) (h : P.subst O = X) : Q = O := by
  have he : PowerSeries.subst O (Q.subst P) = Q := by
    simp only [subst_comp_subst_apply hp ho, h, X_subst]
  have he' : PowerSeries.subst O (Q.subst P) = O := by
    rw [hq]
    exact subst_X ho
  exact he.symm.trans he'

private lemma mk_coeff' (F : PowerSeries R) : mk (fun n => coeff n F) = F := by
  ext n
  exact coeff_mk n _

private lemma transport {P Q C O : PowerSeries R} (hp : HasSubst P) (hq : HasSubst Q)
    (hpq : P.subst Q = X) (hop : O.subst P = X) :
    P = X * C.subst P ↔ O * C = X := by
  have h : (O * C).subst P = X * C.subst P := by rw [subst_mul hp, hop]
  have hx : (X : PowerSeries R).subst P = P := subst_X hp
  exact ⟨fun e => subst_cancel hp hq hpq (h.trans (e.symm.trans hx.symm)),
    fun e => hx.symm.trans ((congrArg (fun S : PowerSeries R => S.subst P) e).symm.trans h)⟩

private lemma mk_equation (h : H1) (m c : Nat → R) :
    fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) ↔
      mk (fpsShift m) = X * (mk c).subst (mk (fpsShift m)) := by
  have he := h R c (fpsShift m) rfl
  constructor
  · intro e
    simpa only [mk_mul', mk_X', he] using congrArg mk e
  · intro e
    apply mk_inj'
    simpa only [mk_mul', mk_X', he] using e

private lemma functional_equiv (h : H1) (m c : Nat → R) (hm : m 0 = 1) :
    (fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m))) ↔
      ∃ o : Nat → R, o 0 = 0 ∧ o 1 = 1 ∧
        fpsComp o (fpsShift m) = fpsX ∧ fpsMul o c = fpsX := by
  obtain ⟨Q, hq0, hq1, hqp, hpq⟩ := shift_inverse m hm
  have hq := HasSubst.of_constantCoeff_zero' hq0
  have hp := pointed_shift m
  rw [mk_equation h]
  constructor
  · intro e
    refine ⟨fun n => coeff n Q, ?_, hq1, ?_, ?_⟩
    · simpa only [coeff_zero_eq_constantCoeff] using hq0
    · apply mk_inj'
      simpa only [h R _ (fpsShift m) rfl, mk_X', mk_coeff'] using hqp
    · apply mk_inj'
      simpa only [mk_mul', mk_X', mk_coeff'] using (transport hp hq hpq hqp).mp e
  · rintro ⟨o, _, _, hop, hoc⟩
    have hop' : (mk o).subst (mk (fpsShift m)) = X := by
      simpa only [h R o (fpsShift m) rfl, mk_X'] using congrArg mk hop
    apply (transport hp hq hpq hop').mpr
    simpa only [mk_mul', mk_X'] using congrArg mk hoc

private lemma moment_solution (h1 : H1) (h2 : H2) (c : Nat → R) :
    fpsShift (freeMomentPoly c) = fpsMul fpsX (fpsComp c (fpsShift (freeMomentPoly c))) := by
  have h : freeMomentPoly c = fpsComp c (fpsShift (freeMomentPoly c)) := by
    funext n
    cases n with
    | zero => rw [moment_zero, shift_comp_zero]
    | succ n => exact moment_rec h2 c n
  apply (mk_equation h1 _ _).mpr
  rw [← h1 R c (fpsShift (freeMomentPoly c)) rfl, ← h, mk_shift]

private lemma moment_unique (h1 : H1) (m m' c : Nat → R)
    (hm : m 0 = 1) (hm' : m' 0 = 1) (hc : c 0 = 1)
    (he : fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)))
    (he' : fpsShift m' = fpsMul fpsX (fpsComp c (fpsShift m'))) : m = m' := by
  obtain ⟨Q, hq0, _, hqp, hpq⟩ := shift_inverse m hm
  obtain ⟨Q', hq0', _, hqp', hpq'⟩ := shift_inverse m' hm'
  have hq := HasSubst.of_constantCoeff_zero' hq0
  have hq' := HasSubst.of_constantCoeff_zero' hq0'
  have e := (transport (pointed_shift m) hq hpq hqp).mp ((mk_equation h1 _ _).mp he)
  have e' := (transport (pointed_shift m') hq' hpq' hqp').mp ((mk_equation h1 _ _).mp he')
  have hu : IsUnit (mk c) := isUnit_iff_constantCoeff.mpr (by simp [hc])
  have eq : Q = Q' := hu.mul_right_cancel (e.trans e'.symm)
  subst Q'
  have ep : mk (fpsShift m) = mk (fpsShift m') :=
    subst_cancel hq (pointed_shift m) hqp (hpq.trans hpq'.symm)
  exact mk_inj' (X_mul_inj.mp (by simpa only [mk_shift] using ep))

private lemma cumulant_unique (h1 : H1) (m c c' : Nat → R) (hm : m 0 = 1)
    (he : fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)))
    (he' : fpsShift m = fpsMul fpsX (fpsComp c' (fpsShift m))) : c = c' := by
  obtain ⟨Q, hq0, _, _, hpq⟩ := shift_inverse m hm
  apply mk_inj'
  apply subst_cancel (pointed_shift m) (HasSubst.of_constantCoeff_zero' hq0) hpq
  exact X_mul_inj.mp (((mk_equation h1 _ _).mp he).symm.trans ((mk_equation h1 _ _).mp he'))

private lemma pow_one' (f : Nat → R) : fpsPow f 1 = f :=
  mk_inj' (by rw [mk_pow', pow_one])

private lemma range_first (f : Nat → R) (n : Nat) :
    finRangeSum (n + 1) f = finRangeSum n (fun j => f (j + 1)) + f 0 := by
  simp only [range_sum, Finset.sum_range_succ']

private lemma range_neg (f : Nat → R) (n : Nat) :
    finRangeSum n (fun j => -f j) = -finRangeSum n f := by
  simp only [range_sum, Finset.sum_neg_distrib]

private lemma inverse_right (h : H2) (m : Nat → R) (hm : m 0 = 1) :
    fpsComp (fpsShift m) (fpsShift (compInvShiftPoly m)) = fpsX := by
  funext n
  cases n with
  | zero => rw [shift_comp_zero]; rfl
  | succ n =>
    cases n with
    | zero => simp [shift_comp_succ, finRangeSum, fpsShift, hm, pow_one', inverse_zero, fpsX]
    | succ n =>
      rw [shift_comp_succ, range_first]
      simp only [fpsShift, hm, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.zero_add, pow_one']
      change finRangeSum (n + 1) (fun j => m (j + 1) *
        fpsPow (compInvShiftPoly m) (j + 2) (n - j)) + compInvShiftPoly m (n + 1) = 0
      rw [inverse_rec h]
      simp only [neg_mul, range_neg, add_neg_cancel]

private lemma inverse_models (h1 : H1) (h2 : H2) (m : Nat → R) (hm : m 0 = 1) :
    fpsComp (fpsShift (compInvShiftPoly m)) (fpsShift m) = fpsX ∧
      fpsMul (fpsShift (compInvShiftPoly m)) (freeCumulantPoly m) = fpsX ∧
      fpsShift m = fpsMul fpsX (fpsComp (freeCumulantPoly m) (fpsShift m)) := by
  let O := mk (fpsShift (compInvShiftPoly m))
  let P := mk (fpsShift m)
  have ho : HasSubst O := pointed_shift _
  have hp : HasSubst P := pointed_shift _
  have hpo : P.subst O = X := by
    simpa only [h1 R (fpsShift m) (fpsShift (compInvShiftPoly m)) rfl, mk_X']
      using congrArg mk (inverse_right h2 m hm)
  obtain ⟨Q, _, _, hqp, _⟩ := shift_inverse m hm
  have hop : O.subst P = X := inverse_match hp ho hqp hpo ▸ hqp
  have hc : mk (freeCumulantPoly m) = (mk m).subst O := by
    rw [cumulant_rec h2 m hm, h1 R m (fpsShift (compInvShiftPoly m)) rfl]
  have hprod : O * mk (freeCumulantPoly m) = X := by
    calc
      _ = ((X : PowerSeries R).subst O) * (mk m).subst O := by
        rw [hc, (show (X : PowerSeries R).subst O = O from subst_X ho)]
      _ = ((X : PowerSeries R) * mk m).subst O := (subst_mul ho _ _).symm
      _ = X := by rw [← mk_shift]; exact hpo
  refine ⟨mk_inj' ?_, mk_inj' ?_, (mk_equation h1 _ _).mpr ((transport hp ho hpo hop).mpr hprod)⟩
  · simpa only [h1 R (fpsShift (compInvShiftPoly m)) (fpsShift m) rfl, mk_X'] using hop
  · simpa only [mk_mul', mk_X'] using hprod

end Algebra

section Specializations
variable {R : Type} [CommRing R]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma moment_small (c : Nat → R) (hc : c 0 = 1) :
    freeMomentPoly c 1 = c 1 ∧
    freeMomentPoly c 2 = c 2 + c 1 * c 1 ∧
    freeMomentPoly c 3 = c 3 + 3 * c 2 * c 1 + c 1 * c 1 * c 1 ∧
    freeMomentPoly c 4 = c 4 + 2 * c 2 * c 2 + 4 * c 3 * c 1 +
      6 * c 2 * c 1 * c 1 + c 1 * c 1 * c 1 * c 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [freeMomentPoly, planeTreesOfSize, forestEnum, List.range_succ, planeTreeWeight,
      planeTreeWeight.planeForestWeight, listSum, hc] <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma inverse_small (m : Nat → R) :
    compInvShiftPoly m 1 = -m 1 ∧
    compInvShiftPoly m 2 = 2 * m 1 * m 1 - m 2 ∧
    compInvShiftPoly m 3 = -5 * m 1 * m 1 * m 1 + 5 * m 1 * m 2 - m 3 ∧
    compInvShiftPoly m 4 = 14 * m 1 * m 1 * m 1 * m 1 - 21 * m 1 * m 1 * m 2 +
      6 * m 1 * m 3 + 3 * m 2 * m 2 - m 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [compInvShiftPoly, fullTreesOfRank, forestEnum, List.range_succ, fullTreeWeight,
      fullTreeWeight.fullForestWeight, listSum] <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma cumulant_small (m : Nat → R) :
    freeCumulantPoly m 1 = m 1 ∧
    freeCumulantPoly m 2 = m 2 - m 1 * m 1 ∧
    freeCumulantPoly m 3 = m 3 - 3 * m 1 * m 2 + 2 * m 1 * m 1 * m 1 ∧
    freeCumulantPoly m 4 = m 4 - 4 * m 1 * m 3 - 2 * m 2 * m 2 + 10 * m 1 * m 1 * m 2 -
      5 * m 1 * m 1 * m 1 * m 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [freeCumulantPoly, finRangeSum, fullTreesOfRank, forestEnum, List.range_succ,
      fullTreeWeight, fullTreeWeight.fullForestWeight, listSum] <;> ring

private lemma plane_weight_one (t : PlaneTree) : planeTreeWeight (fun _ => (1 : R)) t = 1 := by
  cases t with
  | node ts =>
    rw [planeTreeWeight, one_mul, plane_weight_prod]
    apply List.prod_eq_one
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact plane_weight_one x
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem hx
  simp_wf
  omega

private lemma list_sum_ones {α : Type} (l : List α) :
    listSum (l.map (fun _ => (1 : R))) = (l.length : R) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, List.length_cons, Nat.cast_succ, ih, add_comm]

private lemma catalan_count (n : Nat) :
    freeMomentPoly (fun _ => (1 : R)) n = ((planeTreesOfSize n).length : R) := by
  unfold freeMomentPoly
  rw [show planeTreeWeight (fun _ => (1 : R)) = fun _ => 1 from funext plane_weight_one]
  exact list_sum_ones _

private lemma geometric : (1 - X) * mk (fun _ => (1 : R)) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => simp

private lemma catalan_inverse (h1 : H1) (h2 : H2) :
    mk (compInvShiftPoly (freeMomentPoly (fun _ => (1 : R)))) = 1 - X := by
  let c : Nat → R := fun _ => 1
  let m := freeMomentPoly c
  have hm : m 0 = 1 := moment_zero c
  obtain ⟨Q, hq0, _, hqp, hpq⟩ := shift_inverse m hm
  have e := (transport (pointed_shift m) (HasSubst.of_constantCoeff_zero' hq0) hpq hqp).mp
    ((mk_equation h1 m c).mp (moment_solution h1 h2 c))
  have hpo : (mk (fpsShift m)).subst (mk (fpsShift (compInvShiftPoly m))) = X := by
    simpa only [h1 R (fpsShift m) (fpsShift (compInvShiftPoly m)) rfl, mk_X'] using
      congrArg mk (inverse_right h2 m hm)
  have eq : Q = mk (fpsShift (compInvShiftPoly m)) :=
    inverse_match (pointed_shift m) (pointed_shift _) hqp hpo
  have hu : IsUnit (mk c) := isUnit_iff_constantCoeff.mpr (by simp [c])
  apply X_mul_inj.mp
  rw [← mk_shift, ← eq]
  apply hu.mul_right_cancel
  rw [e, mul_assoc, geometric, mul_one]

end Specializations

theorem main : H1 → H2 → type_of% @OMA.S_mo_412573.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ m c hm _
    exact functional_equiv h1 m c hm
  · intro R _ c hc
    have h0 := (moment_zero c).trans hc
    have he := moment_solution h1 h2 c
    exact ⟨h0, he, fun m hm e => moment_unique h1 m _ c hm h0 hc e he⟩
  · intro R _ m hm
    obtain ⟨hi, hprod, hf⟩ := inverse_models h1 h2 m hm
    exact ⟨inverse_zero m, rfl, hi, hprod, hf, fun c _ e => cumulant_unique h1 m c _ hm e hf⟩
  · intro R _ c m hc _
    exact ⟨moment_small c hc, inverse_small m, cumulant_small m⟩
  · intro R _
    have ha : mk (compInvShiftPoly (freeMomentPoly (fun _ => (1 : R)))) = 1 - X :=
      catalan_inverse h1 h2
    refine ⟨catalan_count, ?_, ?_⟩
    · simpa [map_sub, coeff_X] using congrArg (coeff 1) ha
    · intro n hn
      have h1n : n ≠ 1 := by omega
      have h0n : n ≠ 0 := by omega
      simpa [map_sub, coeff_X, h1n, h0n] using congrArg (coeff n) ha

end OMA.R_mo_412573_R1
