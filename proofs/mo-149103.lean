import OMAStatements.S_mo_149103
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-
Crux (associativity of the truncated convolution):
∀ (K : Type) (z o : K) (add : K → K → K) (neg : K → K) (mul : K → K → K),
  IsCommRing K z o add neg mul →
  ∀ (n : Nat) (f g h : JetRing K n),
    jetMul z add mul (jetMul z add mul f g) h =
      jetMul z add mul f (jetMul z add mul g h).
-/

namespace OMA
open S_mo_149103
open scoped BigOperators

private abbrev explicitRing {R : Type} {z o : R} {a : R → R → R}
    {ng : R → R} {p : R → R → R} (h : IsCommRing R z o a ng p) : CommRing R :=
  letI : Zero R := ⟨z⟩
  letI : One R := ⟨o⟩
  letI : Add R := ⟨a⟩
  letI : Neg R := ⟨ng⟩
  letI : Mul R := ⟨p⟩
  CommRing.ofMinimalAxioms h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

private theorem finSum_eq {R : Type} [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    finSum 0 (· + ·) n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

private noncomputable def takeSeries {R : Type} [CommRing R] (n : Nat) (a : PowerSeries R) :
    JetRing R n := fun i => PowerSeries.coeff i.val a

private def liftSeries {R : Type} [CommRing R] {n : Nat} (a : JetRing R n) :
    PowerSeries R := PowerSeries.mk fun i => if h : i < n then a ⟨i, h⟩ else 0

private theorem take_lift {R : Type} [CommRing R] {n : Nat} (a : JetRing R n) :
    takeSeries n (liftSeries a) = a := by
  funext i
  simp [takeSeries, liftSeries, i.isLt]

private theorem take_surj {R : Type} [CommRing R] (n : Nat) :
    Function.Surjective (takeSeries (R := R) n) :=
  fun a => ⟨liftSeries a, take_lift a⟩

private theorem take_mul {R : Type} [CommRing R] (n : Nat) (a b : PowerSeries R) :
    takeSeries n (a * b) = jetMul 0 (· + ·) (· * ·) (takeSeries n a) (takeSeries n b) := by
  funext i
  simp only [jetMul, finSum_eq, takeSeries, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => PowerSeries.coeff j a * PowerSeries.coeff k b),
    ← Fin.sum_univ_eq_sum_range]

private theorem take_one {R : Type} [CommRing R] (n : Nat) :
    takeSeries n (1 : PowerSeries R) = jetOne 0 1 n := by
  funext i
  exact PowerSeries.coeff_one i.val

private theorem take_add {R : Type} [CommRing R] (n : Nat) (a b : PowerSeries R) :
    takeSeries n (a + b) = jetAdd (· + ·) (takeSeries n a) (takeSeries n b) := by
  funext i
  exact map_add (PowerSeries.coeff i.val) a b

private theorem jetRingSpec {R : Type} [CommRing R] (n : Nat) :
    IsCommRing (JetRing R n) (jetZero 0 n) (jetOne 0 1 n)
      (jetAdd (· + ·)) (jetNeg (- ·)) (jetMul 0 (· + ·) (· * ·)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; funext i; exact add_assoc _ _ _
  · intro a b; funext i; exact add_comm _ _
  · intro a; funext i; exact zero_add _
  · intro a; funext i; exact neg_add_cancel _
  · intro a b c
    obtain ⟨a, rfl⟩ := take_surj n a
    obtain ⟨b, rfl⟩ := take_surj n b
    obtain ⟨c, rfl⟩ := take_surj n c
    simp only [← take_mul, mul_assoc]
  · intro a b
    obtain ⟨a, rfl⟩ := take_surj n a
    obtain ⟨b, rfl⟩ := take_surj n b
    simp only [← take_mul, mul_comm]
  · intro a
    obtain ⟨a, rfl⟩ := take_surj n a
    simp only [← take_one, ← take_mul, one_mul]
  · intro a b c
    obtain ⟨a, rfl⟩ := take_surj n a
    obtain ⟨b, rfl⟩ := take_surj n b
    obtain ⟨c, rfl⟩ := take_surj n c
    simp only [← take_add, ← take_mul, mul_add]

private instance jetRing {R : Type} [CommRing R] (n : Nat) : CommRing (JetRing R n) :=
  explicitRing (jetRingSpec n)

private noncomputable def takeHom {R : Type} [CommRing R] (n : Nat) :
    PowerSeries R →+* JetRing R n where
  toFun := takeSeries n
  map_zero' := by
    funext i
    exact map_zero (PowerSeries.coeff i.val)
  map_one' := take_one n
  map_add' := take_add n
  map_mul' := take_mul n

private def evalHom {R : Type} [CommRing R] (n : Nat) : JetRing R (n + 1) →+* R where
  toFun := jetEval0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    change jetEval0 (jetMul 0 (· + ·) (· * ·) f g) = jetEval0 f * jetEval0 g
    simp [jetEval0, jetMul, finSum]

private theorem take_C {R : Type} [CommRing R] (n : Nat) (a : R) :
    takeHom (n + 1) (PowerSeries.C a) = jetConst 0 n a := by
  funext i
  exact PowerSeries.coeff_C i.val a

private noncomputable def constHom {R : Type} [CommRing R] (n : Nat) : R →+* JetRing R (n + 1) where
  toFun := jetConst 0 n
  map_zero' := by rw [← take_C, map_zero, map_zero]
  map_one' := by rw [← take_C, map_one, map_one]
  map_add' a b := by simp only [← take_C, map_add]
  map_mul' a b := by simp only [← take_C, map_mul]

private def truncHom {R : Type} [CommRing R] (n : Nat) :
    JetRing R (n + 1) →+* JetRing R n where
  toFun := jetTrunc
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem homSpec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom 0 1 (· + ·) (· * ·) 0 1 (· + ·) (· * ·) f :=
  ⟨f.map_zero, f.map_one, f.map_add, f.map_mul⟩

private theorem jetUnit {R : Type} [CommRing R] (n : Nat) (f : JetRing R (n + 1)) :
    IsUnit f ↔ IsUnit (evalHom n f) := by
  refine ⟨(evalHom n).isUnit_map, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := take_surj (n + 1) f
  change takeHom (n + 1) a = f at ha
  have he : evalHom n (takeHom (R := R) (n + 1) a) = PowerSeries.constantCoeff a :=
    PowerSeries.coeff_zero_eq_constantCoeff_apply a
  have hu : IsUnit a := PowerSeries.isUnit_iff_constantCoeff.mpr (by rwa [← he, ha])
  have ht := (takeHom (n + 1)).isUnit_map hu
  rwa [ha] at ht

section Matrices

variable {R S : Type} [CommRing R] [CommRing S]

private abbrev mm (M N : Mat2 R) : Mat2 R := matMul (· + ·) (· * ·) M N
private abbrev ma (M N : Mat2 R) : Mat2 R := matAdd (· + ·) M N
private abbrev mi (M : Mat2 R) : Mat2 R := matInv (- ·) M
private abbrev md (M : Mat2 R) : R := matDet (· + ·) (- ·) (· * ·) M
private abbrev mo : Mat2 R := matOne 0 1
private abbrev sl (M : Mat2 R) : Prop := md M = 1

private theorem mat_ext {M N : Mat2 R} (ha : M.1 = N.1) (hb : M.2.1 = N.2.1)
    (hc : M.2.2.1 = N.2.2.1) (hd : M.2.2.2 = N.2.2.2) : M = N :=
  Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

private theorem mm_assoc (M N P : Mat2 R) : mm (mm M N) P = mm M (mm N P) := by
  apply mat_ext <;> simp only [mm, matMul] <;> ring

private theorem mm_one (M : Mat2 R) : mm M mo = M := by
  apply mat_ext <;> simp [mm, mo, matMul, matOne]

private theorem one_mm (M : Mat2 R) : mm mo M = M := by
  apply mat_ext <;> simp [mm, mo, matMul, matOne]

private theorem md_mul (M N : Mat2 R) : md (mm M N) = md M * md N := by
  simp only [md, mm, matDet, matMul]
  ring

private theorem md_inv (M : Mat2 R) : md (mi M) = md M := by
  simp only [md, mi, matDet, matInv]
  ring

private theorem sl_mul {M N : Mat2 R} (hM : sl M) (hN : sl N) :
    sl (mm M N) := by
  change md (mm M N) = 1
  rw [md_mul, hM, hN, one_mul]

private theorem sl_inv {M : Mat2 R} (hM : sl M) : sl (mi M) := by
  change md (mi M) = 1
  rwa [md_inv]

private theorem inv_mm {M : Mat2 R} (h : sl M) : mm (mi M) M = mo := by
  have he : mm (mi M) M = ((md M, 0, 0, md M) : Mat2 R) := by
    apply mat_ext <;> simp only [mm, mi, md, matMul, matInv, matDet] <;> ring
  rw [he, h]
  rfl

private theorem mm_inv {M : Mat2 R} (h : sl M) : mm M (mi M) = mo := by
  have he : mm M (mi M) = ((md M, 0, 0, md M) : Mat2 R) := by
    apply mat_ext <;> simp only [mm, mi, md, matMul, matInv, matDet] <;> ring
  rw [he, h]
  rfl

private theorem map_mm (f : R →+* S) (M N : Mat2 R) :
    matMap f (mm M N) = mm (matMap f M) (matMap f N) := by
  simp [mm, matMul, matMap] <;> rfl

private theorem map_mi (f : R →+* S) (M : Mat2 R) :
    matMap f (mi M) = mi (matMap f M) := by
  simp [mi, matInv, matMap] <;> rfl

private theorem map_md (f : R →+* S) (M : Mat2 R) :
    f (md M) = md (matMap f M) := by
  simp [md, matDet, matMap]

private theorem map_sl (f : R →+* S) {M : Mat2 R} (hM : sl M) :
    sl (matMap f M) := by
  change md (matMap f M) = 1
  rw [← map_md, hM, map_one]

private theorem eval_const (n : Nat) (M : Mat2 R) :
    matMap (evalHom n) (matMap (constHom n) M) = M := by
  apply mat_ext <;> rfl

private theorem split_sl (n : Nat) (M : Mat2 (JetRing R (n + 1))) (hM : sl M) :
    ∃ g : Mat2 R, ∃ u : Mat2 (JetRing R (n + 1)),
      sl g ∧ sl u ∧ matMap (evalHom n) u = mo ∧ M = mm (matMap (constHom n) g) u ∧
      (∀ g' u', sl g' → sl u' → matMap (evalHom n) u' = mo →
        M = mm (matMap (constHom n) g') u' → g' = g ∧ u' = u) := by
  let g := matMap (evalHom n) M
  let G := matMap (constHom n) g
  let u := mm (mi G) M
  have hg : sl g := map_sl (evalHom n) hM
  have hG : sl G := map_sl (constHom n) hg
  refine ⟨g, u, hg, sl_mul (sl_inv hG) hM, ?_, ?_, ?_⟩
  · change matMap (evalHom n) (mm (mi (matMap (constHom n) g)) M) = mo
    rw [map_mm, map_mi, eval_const]
    exact inv_mm hg
  · change M = mm G (mm (mi G) M)
    rw [← mm_assoc, mm_inv hG, one_mm]
  · intro g' u' _ _ hu' hsplit
    have he := congrArg (matMap (evalHom (R := R) n)) hsplit
    rw [map_mm, eval_const, hu', mm_one] at he
    change g = g' at he
    subst g'
    refine ⟨rfl, ?_⟩
    change u' = mm (mi G) M
    rw [hsplit, ← mm_assoc, inv_mm hG, one_mm]

private theorem conj_sl (n : Nat) (M u : Mat2 (JetRing R (n + 1)))
    (hM : sl M) (hu : sl u) (he : matMap (evalHom n) u = mo) :
    sl (mm (mm M u) (mi M)) ∧ matMap (evalHom n) (mm (mm M u) (mi M)) = mo := by
  refine ⟨sl_mul (sl_mul hM hu) (sl_inv hM), ?_⟩
  rw [map_mm, map_mm, map_mi, he, mm_one]
  exact mm_inv (map_sl (evalHom n) hM)

private abbrev ep (a : R) : Mat2 R := elemPos 0 1 a
private abbrev en (a : R) : Mat2 R := elemNeg 0 1 a
private abbrev elem (M : Mat2 R) : Prop := InElemSL2 0 1 (· + ·) (· * ·) M

private theorem elem_mul {M N : Mat2 R} (hM : elem M) (hN : elem N) :
    elem (mm M N) := by
  induction hM with
  | one => rw [one_mm]; exact hN
  | mulPos r A _ ih =>
    rw [mm_assoc]
    exact InElemSL2.mulPos r _ ih
  | mulNeg r A _ ih =>
    rw [mm_assoc]
    exact InElemSL2.mulNeg r _ ih

private theorem elem_upper (a : R) : elem (ep a) := by
  have h : elem (mm (ep a) mo) := InElemSL2.mulPos a _ InElemSL2.one
  rwa [mm_one] at h

private theorem elem_diag (a s : R) (h : a * s = 1) :
    elem ((a, 0, 0, s) : Mat2 R) := by
  let W := mm (ep (a + -1)) (mm (en 1) (mm (ep (s + -1)) (mm (en (-a)) mo)))
  have hW : elem W :=
    InElemSL2.mulPos _ _ (InElemSL2.mulNeg _ _
      (InElemSL2.mulPos _ _ (InElemSL2.mulNeg _ _ InElemSL2.one)))
  have he : W = ((a, 0, 0, s) : Mat2 R) := by
    apply mat_ext <;> simp only [W, mm, mo, ep, en, matMul, matOne, elemPos, elemNeg]
    · linear_combination -a * h
    · linear_combination h
    · linear_combination -h
    · ring
  rwa [he] at hW

private theorem elem_of_pivot (M : Mat2 R) (hM : sl M) (hu : IsUnit M.1) : elem M := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨s, hs⟩ : ∃ s, a * s = 1 := hu.exists_right_inv
  change a * d + -(b * c) = 1 at hM
  have he : mm (en (c * s)) (mm ((a, 0, 0, s) : Mat2 R) (ep (s * b))) =
      ((a, b, c, d) : Mat2 R) := by
    apply mat_ext <;> simp only [mm, ep, en, matMul, elemPos, elemNeg]
    · ring
    · linear_combination b * hs
    · linear_combination c * hs
    · linear_combination (c * b * s + d) * hs - s * hM
  rw [← he]
  exact InElemSL2.mulNeg _ _ (elem_mul (elem_diag a s hs) (elem_upper (s * b)))

private theorem elemPos_sl (a : R) : sl (ep a) := by
  change md (ep a) = 1
  simp [md, ep, matDet, elemPos]

private theorem undo_upper (a : R) (M : Mat2 R) (h : elem (mm (ep a) M)) :
    elem M := by
  have he : mm (ep (-a)) (ep a) = (mo : Mat2 R) := by
    apply mat_ext <;> simp [mm, ep, mo, matMul, elemPos, matOne]
  have hh : elem (mm (ep (-a)) (mm (ep a) M)) := InElemSL2.mulPos _ _ h
  rwa [← mm_assoc, he, one_mm] at hh

private theorem jet_elem (hF : IsField R 0 1 (· + ·) (- ·) (· * ·))
    (n : Nat) (M : Mat2 (JetRing R (n + 1))) (hM : sl M) : elem M := by
  let e : JetRing R (n + 1) →+* R := evalHom n
  rcases hF.2.2 (e M.1) with ha | ha
  · have hdet := map_sl e hM
    have hc : e M.2.2.1 ≠ 0 := by
      intro hc
      change e M.1 * e M.2.2.2 + -(e M.2.1 * e M.2.2.1) = 1 at hdet
      simp [ha, hc] at hdet
      exact hF.2.1 hdet.symm
    have huc : IsUnit (e M.2.2.1) :=
      isUnit_iff_exists_inv.mpr ((hF.2.2 _).resolve_left hc)
    let N := mm (ep (1 : JetRing R (n + 1))) M
    have hp : e N.1 = e M.2.2.1 := by
      change e (1 * M.1 + 1 * M.2.2.1) = e M.2.2.1
      simp [ha]
    exact undo_upper 1 M (elem_of_pivot N (sl_mul (elemPos_sl 1) hM)
      ((jetUnit n N.1).mpr (hp ▸ huc)))
  · exact elem_of_pivot M hM ((jetUnit n M.1).mpr (isUnit_iff_exists_inv.mpr ha))

private noncomputable def xTop (m : Nat) : JetRing R (m + 1) :=
  takeHom (m + 1) (PowerSeries.X ^ m)

private theorem xTop_sq (m : Nat) (hm : 1 ≤ m) :
    (xTop (R := R) m) * xTop m = 0 := by
  unfold xTop
  rw [← map_mul, ← pow_add]
  funext i
  change PowerSeries.coeff i.val (PowerSeries.X ^ (m + m)) = (0 : R)
  rw [PowerSeries.coeff_X_pow, if_neg (show i.val ≠ m + m by omega)]

private theorem term_as_mul (m : Nat) (a : R) :
    jetTerm 0 m a = xTop m * constHom m a := by
  change _ = takeHom (m + 1) (PowerSeries.X ^ m) * jetConst 0 m a
  rw [← take_C, ← map_mul, mul_comm (PowerSeries.X ^ m) (PowerSeries.C a)]
  funext i
  change (if i.val = m then a else 0) =
    PowerSeries.coeff i.val (PowerSeries.C a * PowerSeries.X ^ m)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split <;> simp_all

private abbrev sm (r : R) (M : Mat2 R) : Mat2 R :=
  (r * M.1, r * M.2.1, r * M.2.2.1, r * M.2.2.2)

private abbrev js (m : Nat) (X : Mat2 R) : Mat2 (JetRing R (m + 1)) :=
  jetShift 0 1 (· + ·) m X

private theorem shift_exp (m : Nat) (X : Mat2 R) :
    js m X = ma mo (sm (xTop m) (matMap (constHom m) X)) := by
  apply mat_ext <;>
    simp only [js, jetShift, ma, mo, sm, matMap, matOne, matAdd, term_as_mul, zero_add] <;> rfl

private theorem md_near (t : R) (ht : t * t = 0) (X : Mat2 R) :
    md (ma mo (sm t X)) = 1 + t * matTrace (· + ·) X := by
  simp only [md, ma, mo, sm, matDet, matAdd, matOne, matTrace]
  linear_combination (X.1 * X.2.2.2 - X.2.1 * X.2.2.1) * ht

private theorem trace_shift (m : Nat) (hm : 1 ≤ m) (X : Mat2 R) :
    sl (js m X) ↔ matTrace (· + ·) X = 0 := by
  let tr := matTrace (· + ·) X
  have htr : matTrace (· + ·) (matMap (constHom m) X) = constHom m tr :=
    ((constHom m).map_add X.1 X.2.2.2).symm
  change md (js m X) = 1 ↔ tr = 0
  rw [shift_exp, md_near _ (xTop_sq m hm), htr, ← term_as_mul]
  constructor
  · intro h
    have hz : jetTerm 0 m tr = 0 := add_left_cancel (by simpa only [add_zero] using h)
    have hl := congrArg (fun f : JetRing R (m + 1) => f (Fin.last m)) hz
    change (if m = m then tr else 0) = 0 at hl
    simpa using hl
  · intro h
    rw [h]
    have hz : jetTerm (0 : R) m 0 = 0 := by
      funext i
      change (if i.val = m then 0 else 0) = 0
      simp
    rw [hz, add_zero]

private theorem map_ma (f : R →+* S) (X Y : Mat2 R) :
    matMap f (ma X Y) = ma (matMap f X) (matMap f Y) := by
  apply mat_ext <;> simp [ma, matAdd, matMap]

private theorem mm_near (t : R) (ht : t * t = 0) (X Y : Mat2 R) :
    mm (ma mo (sm t X)) (ma mo (sm t Y)) = ma mo (sm t (ma X Y)) := by
  apply mat_ext <;> simp only [mm, ma, mo, sm, matMul, matAdd, matOne]
  · linear_combination (X.1 * Y.1 + X.2.1 * Y.2.2.1) * ht
  · linear_combination (X.1 * Y.2.1 + X.2.1 * Y.2.2.2) * ht
  · linear_combination (X.2.2.1 * Y.1 + X.2.2.2 * Y.2.2.1) * ht
  · linear_combination (X.2.2.1 * Y.2.1 + X.2.2.2 * Y.2.2.2) * ht

private theorem mul_shift (m : Nat) (hm : 1 ≤ m) (X Y : Mat2 R) :
    mm (js m X) (js m Y) = js m (ma X Y) := by
  simp only [shift_exp, mm_near _ (xTop_sq m hm), map_ma]

private theorem trunc_term (m : Nat) (a : R) : truncHom m (jetTerm 0 m a) = 0 := by
  funext i
  exact if_neg (Nat.ne_of_lt i.isLt)

private theorem trunc_shift (m : Nat) (X : Mat2 R) :
    matMap (truncHom m) (js m X) = mo := by
  apply mat_ext
  · change truncHom m ((1 : JetRing R (m + 1)) + jetTerm 0 m X.1) = 1
    rw [map_add, map_one, trunc_term, add_zero]
  · exact trunc_term m X.2.1
  · exact trunc_term m X.2.2.1
  · change truncHom m ((1 : JetRing R (m + 1)) + jetTerm 0 m X.2.2.2) = 1
    rw [map_add, map_one, trunc_term, add_zero]

private def topMatrix (m : Nat) (M : Mat2 (JetRing R (m + 1))) : Mat2 R :=
  (M.1 (Fin.last m), M.2.1 (Fin.last m), M.2.2.1 (Fin.last m), M.2.2.2 (Fin.last m))

private theorem top_shift (m : Nat) (hm : 1 ≤ m) (X : Mat2 R) :
    topMatrix m (js m X) = X := by
  have hn : m ≠ 0 := by omega
  apply mat_ext <;> simp [topMatrix, js, jetShift, jetAdd, jetOne, jetTerm, hn]

private theorem jet_ext (m : Nat) {a b : JetRing R (m + 1)}
    (ht : truncHom m a = truncHom m b) (hl : a (Fin.last m) = b (Fin.last m)) : a = b := by
  funext i
  exact Fin.lastCases hl (fun j => congrArg (fun f : JetRing R m => f j) ht) i

private theorem layer_ext (m : Nat) {M N : Mat2 (JetRing R (m + 1))}
    (ht : matMap (truncHom m) M = matMap (truncHom m) N)
    (hl : topMatrix m M = topMatrix m N) : M = N := by
  apply mat_ext
  · exact jet_ext m (congrArg (fun A => A.1) ht) (congrArg (fun A => A.1) hl)
  · exact jet_ext m (congrArg (fun A => A.2.1) ht) (congrArg (fun A => A.2.1) hl)
  · exact jet_ext m (congrArg (fun A => A.2.2.1) ht) (congrArg (fun A => A.2.2.1) hl)
  · exact jet_ext m (congrArg (fun A => A.2.2.2) ht) (congrArg (fun A => A.2.2.2) hl)

private theorem kernel_shift (m : Nat) (hm : 1 ≤ m) (M : Mat2 (JetRing R (m + 1)))
    (hM : sl M) (ht : matMap (truncHom m) M = mo) :
    ∃ X : Mat2 R, matTrace (· + ·) X = 0 ∧ M = js m X ∧
      ∀ Y : Mat2 R, M = js m Y → Y = X := by
  let X := topMatrix m M
  have hX : M = js m X :=
    layer_ext m (ht.trans (trunc_shift m X).symm) (top_shift m hm X).symm
  refine ⟨X, (trace_shift m hm X).mp (hX ▸ hM), hX, ?_⟩
  intro Y hY
  exact (top_shift m hm Y).symm.trans (congrArg (topMatrix m) hY).symm

private theorem mm_ma (A B C : Mat2 R) : mm A (ma B C) = ma (mm A B) (mm A C) := by
  apply mat_ext <;> simp only [mm, ma, matMul, matAdd] <;> ring

private theorem ma_mm (A B C : Mat2 R) : mm (ma A B) C = ma (mm A C) (mm B C) := by
  apply mat_ext <;> simp only [mm, ma, matMul, matAdd] <;> ring

private theorem mm_sm (t : R) (A B : Mat2 R) : mm A (sm t B) = sm t (mm A B) := by
  apply mat_ext <;> simp only [mm, sm, matMul] <;> ring

private theorem sm_mm (t : R) (A B : Mat2 R) : mm (sm t A) B = sm t (mm A B) := by
  apply mat_ext <;> simp only [mm, sm, matMul] <;> ring

private theorem conj_shift (m : Nat) (g X : Mat2 R) (hg : sl g) :
    mm (mm (matMap (constHom m) g) (js m X)) (matMap (constHom m) (mi g)) =
      js m (mm (mm g X) (mi g)) := by
  have hG := map_sl (constHom m) hg
  simp only [shift_exp, map_mm, map_mi, mm_ma, ma_mm, mm_one, mm_inv hG, mm_sm, sm_mm]

private theorem hopf_product (n : Nat) (M N : Mat2 (JetRing R n)) (i : Fin n) :
    hopfComulA 0 (· + ·) (· * ·) M N i = coordA (mm M N) i ∧
    hopfComulB 0 (· + ·) (· * ·) M N i = coordB (mm M N) i ∧
    hopfComulC 0 (· + ·) (· * ·) M N i = coordC (mm M N) i ∧
    hopfComulD 0 (· + ·) (· * ·) M N i = coordD (mm M N) i := by
  have hadd (a b : JetRing R n) : (a + b) i = a i + b i := rfl
  have hmul (a b : JetRing R n) : (a * b) i = jetMul 0 (· + ·) (· * ·) a b i := rfl
  simp only [hopfComulA, hopfComulB, hopfComulC, hopfComulD, coordA, coordB, coordC, coordD,
    matMul, hadd, hmul, jetMul, finSum_eq, Finset.sum_add_distrib, and_self]

end Matrices

end OMA

open OMA OMA.S_mo_149103

theorem OMA.solution : type_of% @OMA.S_mo_149103.main := by
  intro K z o add neg mul h
  letI := explicitRing h
  refine ⟨⟨jetRingSpec, ?_, ?_⟩, ⟨split_sl, conj_sl, jet_elem⟩, ?_, ?_⟩
  · intro n
    exact ⟨homSpec (evalHom n), homSpec (constHom n), fun _ => rfl, homSpec (truncHom n)⟩
  · intro n f
    exact isUnit_iff_exists_inv.symm.trans ((jetUnit n f).trans isUnit_iff_exists_inv)
  · intro m hm
    exact ⟨trace_shift m hm, mul_shift m hm, kernel_shift m hm, conj_shift m⟩
  · intro n M N i hM
    refine ⟨hopf_product n M N i, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    have hh := hopf_product n (mi M) M i
    rw [inv_mm hM] at hh
    exact hh
