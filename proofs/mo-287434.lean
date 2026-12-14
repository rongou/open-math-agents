import OMAStatements.S_mo_287434
import Mathlib

-- Problem: mo-287434
-- Upstream: https://mathoverflow.net/questions/287434
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_287434

open OMA.S_mo_287434

theorem classify {R : Type} [Field R] (a b : R) (J : Mat2C R)
    (h2 : (2 : R) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsPolarizedComplexStructure a b J) :
    J = Mat2C.posI ∨ J = Mat2C.negI ∨ Cpx.add J.a11 J.a22 = Cpx.zero := by
  obtain ⟨⟨x,u⟩,⟨y,v⟩,⟨z,w⟩,⟨t,s⟩⟩ := J
  obtain ⟨hJ,hx,ht,hy,hv⟩ := h
  change a*x = -a*x at hx
  change b*t = -b*t at ht
  have hx0 : x = 0 := by
    apply (mul_eq_zero.mp (show (2:R)*a*x = 0 by linear_combination hx)).resolve_left
    exact mul_ne_zero h2 ha
  have ht0 : t = 0 := by
    apply (mul_eq_zero.mp (show (2:R)*b*t = 0 by linear_combination ht)).resolve_left
    exact mul_ne_zero h2 hb
  subst x
  subst t
  by_cases htr : u+s = 0
  · right; right
    simp [Cpx.add, Cpx.zero, htr]
  · have h1 := congrArg (fun M : Mat2C R => M.a12.re) hJ
    have h2' := congrArg (fun M : Mat2C R => M.a12.im) hJ
    have h3 := congrArg (fun M : Mat2C R => M.a21.re) hJ
    have h4 := congrArg (fun M : Mat2C R => M.a21.im) hJ
    simp [Mat2C.mul, Mat2C.negId, Cpx.add, Cpx.mul, Cpx.zero] at h1 h2' h3 h4
    have hv0 : v = 0 := (mul_eq_zero.mp (show (u+s)*v = 0 by linear_combination -h1)).resolve_left htr
    have hy0 : y = 0 := (mul_eq_zero.mp (show (u+s)*y = 0 by linear_combination h2')).resolve_left htr
    have hw0 : w = 0 := (mul_eq_zero.mp (show (u+s)*w = 0 by linear_combination -h3)).resolve_left htr
    have hz0 : z = 0 := (mul_eq_zero.mp (show (u+s)*z = 0 by linear_combination h4)).resolve_left htr
    subst v; subst y; subst w; subst z
    have hu := congrArg (fun M : Mat2C R => M.a11.re) hJ
    have hs := congrArg (fun M : Mat2C R => M.a22.re) hJ
    simp [Mat2C.mul, Mat2C.negId, Cpx.add, Cpx.mul, Cpx.neg, Cpx.one] at hu hs
    have hu' : u = 1 ∨ u = -1 := by
      have hprod : (u-1)*(u+1) = 0 := by linear_combination hu
      rcases mul_eq_zero.mp hprod with h | h
      · left; linear_combination h
      · right; linear_combination h
    have hs' : s = 1 ∨ s = -1 := by
      have hprod : (s-1)*(s+1) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hprod with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hu' with rfl|rfl <;> rcases hs' with rfl|rfl
    · left; rfl
    · exfalso; apply htr; ring
    · exfalso; apply htr; ring
    · right; left; simp [Mat2C.negI, Cpx.neg, Cpx.I, Cpx.zero]


theorem emb_ne {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R)
    {a : F} (ha : a ≠ 0) : ι.toFun a ≠ 0 := by
  intro h
  have h' := ι.map_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, ι.map_one, h, zero_mul] at h'
  exact one_ne_zero h'

theorem quat {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R)
    (a b : F) (J : Mat2C R) (ha : a ≠ 0) (hb : b ≠ 0) (h2R : (2 : R) ≠ 0)
    (h : IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J)
    (htr : Cpx.add J.a11 J.a22 = Cpx.zero) :
      InRatEnd ι J idMat4 ∧
      InRatEnd ι J iKMat4 ∧
      InRatEnd ι J (tQuatMat4 a b) ∧
      InRatEnd ι J (mulMat4 iKMat4 (tQuatMat4 a b)) ∧
      (∀ i j : Fin 4, mulMat4 (tQuatMat4 a b) iKMat4 i j = -mulMat4 iKMat4 (tQuatMat4 a b) i j) ∧
      (∀ i j : Fin 4, mulMat4 (tQuatMat4 a b) (tQuatMat4 a b) i j = -(a * b) * idMat4 i j) ∧
      IsLinIndep4 idMat4 iKMat4 (tQuatMat4 a b) (mulMat4 iKMat4 (tQuatMat4 a b)) := by
  obtain ⟨hJ,hx,ht,hy,hv⟩ := h
  have him := congrArg Cpx.im htr
  change J.a11.im + J.a22.im = 0 at him
  have hx0 : J.a11.re = 0 :=
    (mul_eq_zero.mp (show (2:R)*ι.toFun a*J.a11.re = 0 by linear_combination hx)).resolve_left
      (mul_ne_zero h2R (emb_ne ι ha))
  have ht0 : J.a22.re = 0 :=
    (mul_eq_zero.mp (show (2:R)*ι.toFun b*J.a22.re = 0 by linear_combination ht)).resolve_left
      (mul_ne_zero h2R (emb_ne ι hb))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold InRatEnd
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, mapMat4, idMat4, fromMat2C, Fin.ext_iff, ι.map_zero, ι.map_one]
  · unfold InRatEnd
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, mapMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero,
        ι.map_zero, ι.map_one, ι.map_neg]
  · unfold InRatEnd
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, mapMat4, tQuatMat4, fromMat2C, ι.map_zero, ι.map_neg, hx0, ht0] <;>
      first
      | linear_combination hy
      | linear_combination -hy
      | linear_combination hv
      | linear_combination -hv
      | linear_combination ι.toFun a * him
      | linear_combination -(ι.toFun a) * him
      | linear_combination ι.toFun b * him
  · unfold InRatEnd
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, mapMat4, iKMat4, tQuatMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero,
        ι.map_zero, ι.map_one, ι.map_neg, hx0, ht0] <;>
      first
      | linear_combination hy
      | linear_combination -hy
      | linear_combination hv
      | linear_combination -hv
      | linear_combination ι.toFun a * him
      | linear_combination -(ι.toFun a) * him
      | linear_combination ι.toFun b * him
      | linear_combination -(ι.toFun b) * him
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, iKMat4, tQuatMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, tQuatMat4, idMat4, Fin.ext_iff] <;> ring
  · intro c0 c1 c2 c3 hc
    have h0 := congrFun (congrFun hc 0) 0
    have h1 := congrFun (congrFun hc 1) 0
    have h2 := congrFun (congrFun hc 2) 0
    have h3 := congrFun (congrFun hc 3) 0
    simp [linComb4, idMat4, iKMat4, mulMat4, tQuatMat4, fromMat2C, Mat2C.posI,
      Cpx.I, Cpx.zero] at h0 h1 h2 h3
    exact ⟨h0,h1,h2.resolve_right ha,h3.resolve_right ha⟩


def pMat {F : Type} [Field F] : Mat4 F :=
  fromMat2C ⟨Cpx.one, Cpx.zero, Cpx.zero, Cpx.zero⟩

def qMat {F : Type} [Field F] : Mat4 F :=
  fromMat2C ⟨Cpx.zero, Cpx.one, Cpx.zero, Cpx.zero⟩

theorem scalar_case {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R)
    (J : Mat2C R) (hJ : J = Mat2C.posI ∨ J = Mat2C.negI) :
      (∃ M0 M1 M2 M3 : Mat4 F,
        InRatEnd ι J M0 ∧ InRatEnd ι J M1 ∧ InRatEnd ι J M2 ∧ InRatEnd ι J M3 ∧
        IsLinIndep4 M0 M1 M2 M3) ∧
      (∃ M N : Mat4 F,
        InRatEnd ι J M ∧ InRatEnd ι J N ∧ mulMat4 M N ≠ mulMat4 N M) := by
  have hP : InRatEnd ι J pMat := by
    rcases hJ with rfl | rfl <;>
      unfold InRatEnd <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, mapMat4, pMat, fromMat2C, Mat2C.posI, Mat2C.negI, Cpx.neg,
        Cpx.one, Cpx.I, Cpx.zero, ι.map_zero, ι.map_one, ι.map_neg]
  have hQ : InRatEnd ι J qMat := by
    rcases hJ with rfl | rfl <;>
      unfold InRatEnd <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, mapMat4, qMat, fromMat2C, Mat2C.posI, Mat2C.negI, Cpx.neg,
        Cpx.one, Cpx.I, Cpx.zero, ι.map_zero, ι.map_one, ι.map_neg]
  have hId : InRatEnd ι J idMat4 := by
    unfold InRatEnd
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, mapMat4, idMat4, fromMat2C, Fin.ext_iff, ι.map_zero, ι.map_one]
  have hI : InRatEnd ι J iKMat4 := by
    rcases hJ with rfl | rfl <;>
      unfold InRatEnd <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [mulMat4, mapMat4, iKMat4, fromMat2C, Mat2C.posI, Mat2C.negI, Cpx.neg,
        Cpx.I, Cpx.zero, ι.map_zero, ι.map_one, ι.map_neg]
  refine ⟨⟨idMat4,iKMat4,pMat,qMat,hId,hI,hP,hQ,?_⟩, ⟨pMat,qMat,hP,hQ,?_⟩⟩
  · intro c0 c1 c2 c3 hc
    have h0 := congrFun (congrFun hc 2) 2
    have h1 := congrFun (congrFun hc 1) 0
    have h2 := congrFun (congrFun hc 0) 0
    have h3 := congrFun (congrFun hc 0) 2
    norm_num [linComb4, idMat4, iKMat4, pMat, qMat, fromMat2C, Mat2C.posI,
      Cpx.I, Cpx.one, Cpx.zero, Fin.ext_iff] at h0 h1 h2 h3
    exact ⟨h0,h1,by simpa [h0] using h2,h3⟩
  · intro he
    have h := congrFun (congrFun he 0) 2
    norm_num [mulMat4, pMat, qMat, fromMat2C, Cpx.one, Cpx.zero] at h

theorem elliptic {F : Type} [Field F] (M : Mat2 F) :
    (mulMat2 M iKMat2 = mulMat2 iKMat2 M ↔ ∃ z : Cpx F, M = fromCpx z) ∧
      (∀ N : Mat2 F, mulMat2 M iKMat2 = mulMat2 iKMat2 M ->
        mulMat2 N iKMat2 = mulMat2 iKMat2 N -> mulMat2 M N = mulMat2 N M) := by
  have iff_aux (P : Mat2 F) :
      mulMat2 P iKMat2 = mulMat2 iKMat2 P ↔ ∃ z : Cpx F, P = fromCpx z := by
    constructor
    · intro h
      have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 1) 0
      simp [mulMat2, iKMat2] at h0 h1
      refine ⟨⟨P 0 0, P 1 0⟩, ?_⟩
      funext i j
      fin_cases i <;> fin_cases j <;> simp [fromCpx, h0, h1]
    · rintro ⟨z,rfl⟩
      funext i j
      fin_cases i <;> fin_cases j <;> simp [mulMat2, iKMat2, fromCpx]
  refine ⟨iff_aux M,?_⟩
  intro N hM hN
  obtain ⟨z,rfl⟩ := (iff_aux M).mp hM
  obtain ⟨w,rfl⟩ := (iff_aux N).mp hN
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mulMat2, fromCpx] <;> ring

end OMA.Aux_mo_287434

open OMA.S_mo_287434 OMA.Aux_mo_287434 in
theorem OMA.solution : type_of% @OMA.S_mo_287434.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R _ a b J h2 ha hb h
    exact classify a b J h2 ha hb h
  · intro F R _ _ ι a b J _ h2 ha hb h htr
    exact quat ι a b J ha hb h2 h htr
  · intro F R _ _ ι a b J h2F h2R ha hb h
    rcases classify (ι.toFun a) (ι.toFun b) J h2R (emb_ne ι ha) (emb_ne ι hb) h with hp|hn|ht
    · exact scalar_case ι J (Or.inl hp)
    · exact scalar_case ι J (Or.inr hn)
    · obtain ⟨h0,h1,h2,h3,haq,_,hind⟩ := quat ι a b J ha hb h2R h ht
      refine ⟨⟨idMat4,iKMat4,tQuatMat4 a b,mulMat4 iKMat4 (tQuatMat4 a b),h0,h1,h2,h3,hind⟩,
        ⟨tQuatMat4 a b,iKMat4,h2,h1,?_⟩⟩
      intro he
      have hv := congrFun (congrFun he 3) 0
      norm_num [mulMat4, tQuatMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero] at hv
      exact (mul_ne_zero h2F ha) (by linear_combination -hv)
  · intro F _ M
    exact elliptic M
