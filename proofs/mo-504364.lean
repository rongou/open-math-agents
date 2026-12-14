import OMAStatements.S_mo_504364
import Mathlib

open OMA.S_mo_504364
open scoped BigOperators

namespace OMA.P_mo_504364

lemma zeq (x y : ZPhi) (h : x.re = y.re) (h' : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

lemma sf2 (f : Fin 2 → ZPhi) : sumFin f = ZPhi.add (ZPhi.add ZPhi.zero (f 0)) (f 1) := rfl
lemma sf3 (f : Fin 3 → ZPhi) : sumFin f = ZPhi.add (ZPhi.add (ZPhi.add ZPhi.zero (f 0)) (f 1)) (f 2) := rfl
lemma sf4 (f : Fin 4 → ZPhi) : sumFin f = ZPhi.add (ZPhi.add (ZPhi.add (ZPhi.add ZPhi.zero (f 0)) (f 1)) (f 2)) (f 3) := rfl
lemma sf5 (f : Fin 5 → ZPhi) : sumFin f = ZPhi.add (ZPhi.add (ZPhi.add (ZPhi.add (ZPhi.add ZPhi.zero (f 0)) (f 1)) (f 2)) (f 3)) (f 4) := rfl

def traceZ (z : ZPhi) : Int := 2 * z.re + z.im

lemma traceSum {n : Nat} (f : Fin n → ZPhi) : traceZ (sumFin f) = ∑ i, traceZ (f i) := by
  induction n with
  | zero => simp [sumFin, traceZ, ZPhi.zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sumFin]
    have h := ih (fun i => f i.castSucc)
    simp only [traceZ, ZPhi.add] at *
    omega

def q (z : ZPhi) : Int := traceZ (ZPhi.mul z z)

lemma q_nonneg (z : ZPhi) : 0 ≤ q z := by
  unfold q traceZ ZPhi.mul
  nlinarith [sq_nonneg (2*z.re+z.im), sq_nonneg z.im]

lemma q_zero (z : ZPhi) (h : q z = 0) : z = ZPhi.zero := by
  change 2 * (z.re * z.re + z.im * z.im) + (z.re * z.im + z.im * z.re + z.im * z.im) = 0 at h
  have hi : z.im * z.im = 0 := by
    nlinarith [sq_nonneg (2*z.re+z.im), sq_nonneg z.im]
  have hi' : z.im = 0 := (mul_eq_zero.mp hi).elim id id
  rw [hi'] at h
  have hr : z.re * z.re = 0 := by nlinarith
  exact zeq _ _ ((mul_eq_zero.mp hr).elim id id) hi'

lemma traceIP {n : Nat} (w : Fin n → Nat) (f : Fin n → ZPhi) :
    traceZ (scaledIP w f f) = ∑ i, (w i : Int) * q (f i) := by
  rw [scaledIP, traceSum]
  apply Finset.sum_congr rfl
  intro i _
  simp [traceZ, q, ZPhi.mul, ZPhi.smulNat]
  ring

lemma green : GreenIsometryExtendsInduction := by
  intro m n idx H G Ind g hi hr hn hg hd θ ht
  have he := (hg θ θ).trans (hn θ ht).symm
  have hs := congrArg traceZ he
  rw [traceIP, traceIP] at hs
  have hsum : ∑ i : Fin n, (G.classSize i : Int) * (q (g θ i) - q (Ind θ i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]
  have eqsing (i : Fin n) (h : G.isPReg i = false) : g θ i = Ind θ i := by
    have e := hd θ ht i h
    apply zeq <;> have er := congrArg ZPhi.re e <;> have ei := congrArg ZPhi.im e <;>
      simp [cfSub, ZPhi.sub, ZPhi.zero] at er ei <;> omega
  have hnon (i : Fin n) : 0 ≤ (G.classSize i : Int) * (q (g θ i) - q (Ind θ i)) := by
    cases h : G.isPReg i
    · rw [eqsing i h, sub_self, mul_zero]
    · rw [hr θ ht i h]
      have hq : q ZPhi.zero = 0 := rfl
      rw [hq, sub_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (q_nonneg _)
  funext i
  cases h : G.isPReg i
  · exact eqsing i h
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnon i)).mp hsum i (Finset.mem_univ i)
    rw [hr θ ht i h]
    rw [hr θ ht i h] at hz
    have hp : (0 : Int) < G.classSize i := by exact_mod_cast G.classSize_pos i
    have hq : q ZPhi.zero = 0 := rfl
    rw [hq, sub_zero] at hz
    exact q_zero _ ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hp))

set_option maxHeartbeats 4000000 in
lemma tables : CharacterTableLaws := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro α β
    apply zeq <;> simp [scaledIP, sf3, sf5, a5ClassSize, s3ClassSize, indS3, resS3,
      ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero] <;> ring
  · intro α β
    apply zeq <;> simp [scaledIP, sf4, sf5, a5ClassSize, d10ClassSize, indD10, resD10,
      ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero] <;> ring

def g3 (a : Fin 3 → ZPhi) : Fin 5 → ZPhi := ![a 0, ZPhi.zero, ZPhi.zero, a 1, a 2]
def g5 (a : Fin 4 → ZPhi) : Fin 5 → ZPhi := ![a 0, ZPhi.neg (a 3), ZPhi.neg (a 2), ZPhi.neg (a 1), ZPhi.zero]

set_option maxHeartbeats 8000000 in
lemma positive : A5_P3_PositiveIsometry := by
  refine ⟨g3, ![0,3,4], ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g; funext i; fin_cases i <;> rfl
  · intro a f; funext i; fin_cases i <;> simp [g3, cfSmul, ZPhi.mul, ZPhi.zero]
  · intro α β
    apply zeq <;> simp [scaledIP, evalA5, evalS3, evalChar, sf3, sf5, g3, a5ClassSize, s3ClassSize,
      a5Char, s3Char, ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.phi, ZPhi.phiBar] <;> ring
  · intro i; funext x; fin_cases i <;> fin_cases x <;> decide
  · intro θ h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have e0 := congrArg ZPhi.re h0
    have e1 := congrArg ZPhi.re h1
    have e2 := congrArg ZPhi.im h0
    have e3 := congrArg ZPhi.im h1
    simp [evalS3, evalChar, sf3, s3Char, ZPhi.mul, ZPhi.add, ZPhi.zero, ZPhi.one, ZPhi.ofInt] at e0 e1 e2 e3
    funext x; fin_cases x <;> apply zeq <;>
      simp [evalA5, evalS3, evalChar, sf3, sf5, g3, a5Char, s3Char, indS3,
        ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.phi, ZPhi.phiBar] <;> omega
  · intro i; fin_cases i
    · refine ⟨natLinComb ![0,1,0,0] a5PIM3, ⟨_,rfl⟩, ?_, ?_⟩
      · intro x h; fin_cases x <;> first | contradiction | decide
      · funext x; fin_cases x <;> decide
    · refine ⟨natLinComb ![0,0,1,1] a5PIM3, ⟨_,rfl⟩, ?_, ?_⟩
      · intro x h; fin_cases x <;> first | contradiction | decide
      · funext x; fin_cases x <;> decide
    · refine ⟨natLinComb ![0,1,1,1] a5PIM3, ⟨_,rfl⟩, ?_, ?_⟩
      · intro x h; fin_cases x <;> first | contradiction | decide
      · funext x; fin_cases x <;> decide
  · intro i; fin_cases i
    · refine ⟨natLinComb ![0,0] s3PIM3, ⟨_,rfl⟩, ?_, ?_⟩
      · intro x h; fin_cases x <;> first | contradiction | decide
      · funext x; fin_cases x <;> decide
    · refine ⟨natLinComb ![1,0] s3PIM3, ⟨_,rfl⟩, ?_, ?_⟩
      · intro x h; fin_cases x <;> first | contradiction | decide
      · funext x; fin_cases x <;> decide
    · refine ⟨natLinComb ![1,0] s3PIM3, ⟨_,rfl⟩, ?_, ?_⟩
      · intro x h; fin_cases x <;> first | contradiction | decide
      · funext x; fin_cases x <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> simp only [ZPhi.dvdInt] <;> decide

set_option maxHeartbeats 8000000 in
lemma signed : A5_P5_SignedPerfectIsometry := by
  refine ⟨g5, ![1,-1,-1,-1], ![0,3,2,1], ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g; funext i; fin_cases i <;> apply zeq <;> simp [g5, cfAdd, ZPhi.add, ZPhi.neg, ZPhi.zero] <;> ring
  · intro a f; funext i; fin_cases i <;> apply zeq <;> simp [g5, cfSmul, ZPhi.mul, ZPhi.neg, ZPhi.zero] <;> ring
  · intro i; fin_cases i <;> decide
  · intro α β
    apply zeq <;> simp [scaledIP, evalA5, evalD10, evalChar, sf4, sf5, g5, a5ClassSize, d10ClassSize,
      a5Char, d10Char, ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.phi, ZPhi.phiBar, ZPhi.neg, ZPhi.sub] <;> ring
  · intro i; funext x; fin_cases i <;> fin_cases x <;> decide
  · intro θ h
    have e0 := congrArg ZPhi.re (h 0 (by decide))
    have e1 := congrArg ZPhi.re (h 1 (by decide))
    have e2 := congrArg ZPhi.im (h 0 (by decide))
    have e3 := congrArg ZPhi.im (h 1 (by decide))
    simp [evalD10, evalChar, sf4, d10Char, ZPhi.mul, ZPhi.add, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.sub, ZPhi.phi, ZPhi.phiBar] at e0 e1 e2 e3
    funext x; fin_cases x <;> apply zeq <;>
      simp [evalA5, evalD10, evalChar, sf4, sf5, g5, a5Char, d10Char, indD10,
        ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.phi, ZPhi.phiBar, ZPhi.neg, ZPhi.sub] <;> omega
  · intro x y; fin_cases x <;> fin_cases y <;> simp only [ZPhi.dvdInt] <;> decide

set_option maxHeartbeats 8000000 in
lemma genuine_unit (f : Fin 5 → ZPhi) (h : IsGenuineA5Char f)
    (hn : scaledIP a5ClassSize f f = ZPhi.ofNat 60) : ∃ i, f = a5Char i := by
  obtain ⟨m,rfl⟩ := h
  have he := congrArg ZPhi.re hn
  simp [scaledIP, natLinComb, sf5, a5ClassSize, a5Char, ZPhi.add, ZPhi.mul, ZPhi.smulNat,
    ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.ofNat, ZPhi.phi, ZPhi.phiBar] at he
  have hsq : (m 0 : Int)^2 + (m 1 : Int)^2 + (m 2 : Int)^2 + (m 3 : Int)^2 + (m 4 : Int)^2 = 1 := by
    ring_nf at he ⊢
    linarith
  have bb (v : Nat) (hv : (v : Int)^2 ≤ 1) : v ≤ 1 := by
    by_contra! h
    have hi : (2 : Int) ≤ v := by exact_mod_cast h
    nlinarith
  have bound (i : Fin 5) : m i ≤ 1 := by
    apply bb
    fin_cases i
    · change (m 0 : Int)^2 ≤ 1; nlinarith [sq_nonneg (m 0 : Int), sq_nonneg (m 1 : Int), sq_nonneg (m 2 : Int), sq_nonneg (m 3 : Int), sq_nonneg (m 4 : Int)]
    · change (m 1 : Int)^2 ≤ 1; nlinarith [sq_nonneg (m 0 : Int), sq_nonneg (m 1 : Int), sq_nonneg (m 2 : Int), sq_nonneg (m 3 : Int), sq_nonneg (m 4 : Int)]
    · change (m 2 : Int)^2 ≤ 1; nlinarith [sq_nonneg (m 0 : Int), sq_nonneg (m 1 : Int), sq_nonneg (m 2 : Int), sq_nonneg (m 3 : Int), sq_nonneg (m 4 : Int)]
    · change (m 3 : Int)^2 ≤ 1; nlinarith [sq_nonneg (m 0 : Int), sq_nonneg (m 1 : Int), sq_nonneg (m 2 : Int), sq_nonneg (m 3 : Int), sq_nonneg (m 4 : Int)]
    · change (m 4 : Int)^2 ≤ 1; nlinarith [sq_nonneg (m 0 : Int), sq_nonneg (m 1 : Int), sq_nonneg (m 2 : Int), sq_nonneg (m 3 : Int), sq_nonneg (m 4 : Int)]
  have hc0 := bound 0
  have hc1 := bound 1
  have hc2 := bound 2
  have hc3 := bound 3
  have hc4 := bound 4
  refine ⟨if m 0 = 1 then 0 else if m 1 = 1 then 1 else if m 2 = 1 then 2 else if m 3 = 1 then 3 else 4, ?_⟩
  interval_cases h0 : m 0 <;> interval_cases h1 : m 1 <;> interval_cases h2 : m 2 <;>
    interval_cases h3 : m 3 <;> interval_cases h4 : m 4 <;>
    norm_num [h0,h1,h2,h3,h4] at hsq <;>
    funext x <;> fin_cases x <;>
    norm_num [natLinComb,sf5,h0,h1,h2,h3,h4,a5Char,ZPhi.smulNat,ZPhi.add,ZPhi.zero,ZPhi.one,ZPhi.ofInt,ZPhi.phi,ZPhi.phiBar]

lemma evalAdd (a b : Fin 5 → ZPhi) : evalA5 (cfAdd a b) = cfAdd (evalA5 a) (evalA5 b) := by
  funext x; apply zeq <;> simp [evalA5,evalChar,sf5,cfAdd,ZPhi.add,ZPhi.mul,ZPhi.zero] <;> ring

lemma evalNeg (a : Fin 5 → ZPhi) : evalA5 (cfSmul (ZPhi.ofInt (-1)) a) =
    cfSmul (ZPhi.ofInt (-1)) (evalA5 a) := by
  funext x; apply zeq <;> simp [evalA5,evalChar,sf5,cfSmul,ZPhi.add,ZPhi.mul,ZPhi.zero,ZPhi.ofInt] <;> ring

set_option maxHeartbeats 8000000 in
lemma noPositive : A5_P5_NoPositiveIsometry := by
  rintro ⟨g, ⟨ga,gs⟩,gi,gp,ge⟩
  have hh (i : Fin 4) : ∃ j, evalA5 (g (stdBasis i)) = a5Char j := by
    apply genuine_unit _ (gp i)
    rw [gi]
    fin_cases i <;> decide
  obtain ⟨j0,h0⟩ := hh 0
  obtain ⟨j1,h1⟩ := hh 1
  obtain ⟨j2,h2⟩ := hh 2
  obtain ⟨j3,h3⟩ := hh 3
  have e23 := gi (stdBasis 2) (stdBasis 3)
  rw [h2,h3] at e23
  have ez : ZPhi.smulNat 6 (scaledIP d10ClassSize (evalD10 (stdBasis 2)) (evalD10 (stdBasis 3))) = ZPhi.zero := by decide
  rw [ez] at e23
  have er := ge (cfAdd (stdBasis 2) (cfSmul (ZPhi.ofInt (-1)) (stdBasis 3))) (by
    intro x hx; fin_cases x <;> first | contradiction | decide)
  rw [ga,gs,evalAdd,evalNeg,h2,h3] at er
  have ed := ge (cfAdd (cfAdd (stdBasis 0) (stdBasis 1)) (cfSmul (ZPhi.ofInt (-1)) (stdBasis 2))) (by
    intro x hx; fin_cases x <;> first | contradiction | decide)
  rw [ga,ga,gs,evalAdd,evalAdd,evalNeg,h0,h1,h2] at ed
  have ee := congrFun er 0
  have ef := congrFun ed 0
  have hbad : ∀ a b c d : Fin 5,
      scaledIP a5ClassSize (a5Char c) (a5Char d) = ZPhi.zero →
      (cfAdd (a5Char c) (cfSmul (ZPhi.ofInt (-1)) (a5Char d))) 0 =
        indD10 (evalD10 (cfAdd (stdBasis 2) (cfSmul (ZPhi.ofInt (-1)) (stdBasis 3)))) 0 →
      (cfAdd (cfAdd (a5Char a) (a5Char b)) (cfSmul (ZPhi.ofInt (-1)) (a5Char c))) 0 =
        indD10 (evalD10 (cfAdd (cfAdd (stdBasis 0) (stdBasis 1)) (cfSmul (ZPhi.ofInt (-1)) (stdBasis 2)))) 0 → False := by
    decide +kernel
  exact hbad j0 j1 j2 j3 e23 ee ef

end OMA.P_mo_504364

open OMA.P_mo_504364

theorem OMA.solution : type_of% @OMA.S_mo_504364.main := by
  exact ⟨tables,green,positive,signed,noPositive⟩
