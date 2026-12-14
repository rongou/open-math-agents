import OMAStatements.S_mo_503509
import Mathlib

-- Problem: mo-503509
-- Upstream: https://mathoverflow.net/questions/503509
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_503509
open OMA.S_mo_503509

theorem perm_ext {n : Nat} {p q : Perm n} (h : p.toFun = q.toFun) : p = q := by
  have h2 : p.invFun = q.invFun := by
    funext i
    have hp := p.left_inv (q.invFun i)
    rw [h, q.right_inv] at hp
    exact hp
  cases p; cases q
  cases h; cases h2
  rfl

theorem lt_len {n : Nat} {y w : Perm n} (h : bruhatLt y w = true) :
    invLen y < invLen w := by
  simpa [bruhatLt] using (Bool.and_eq_true_iff.mp h).2

theorem low {n : Nat} {P : Perm n → Perm n → Poly} (h : IsKLFamily n P)
    {y w : Perm n} (hy : bruhatLt y w = true) {k : Nat}
    (hk : 2*k < invLen w - invLen y) : P y w k = -klRhs n P y w k := by
  have hz := h.deg_bound y w hy (invLen w - invLen y - k) (by omega)
  have hb := h.bar_inv y w hy k
  simp [polySub, polyRev, show k ≤ invLen w - invLen y by omega, hz] at hb
  omega

theorem unique {n : Nat} {P Q : Perm n → Perm n → Poly}
    (hp : IsKLFamily n P) (hq : IsKLFamily n Q) (y w : Perm n)
    (hy : bruhatLt y w = true) (k : Nat) : P y w k = Q y w k := by
  generalize hd : invLen w - invLen y = d
  induction d using Nat.strong_induction_on generalizing y w k with
  | h d ih =>
    by_cases hk : d ≤ 2*k
    · rw [hp.deg_bound y w hy k (by omega), hq.deg_bound y w hy k (by omega)]
    · rw [low hp hy (by omega), low hq hy (by omega)]
      congr 1
      unfold klRhs
      congr 1
      apply List.map_congr_left
      intro z _
      by_cases hz : (bruhatLt y z && (@ite _ (z = w) (Perm.decEq n z w) true (bruhatLt z w))) = true
      · simp only [if_pos hz]
        have hz1 := lt_len (Bool.and_eq_true_iff.mp hz).1
        have heq : P z w = Q z w := by
          funext j
          by_cases he : z = w
          · subst z
            rw [hp.diag, hq.diag]
          · have hzw : bruhatLt z w = true := by
              simpa [he] using (Bool.and_eq_true_iff.mp hz).2
            have hl := lt_len hzw
            exact ih (invLen w - invLen z) (by omega) z w hzw j rfl
        rw [heq]
      · simp only [if_neg hz]

end OMA.Aux_mo_503509

namespace OMA.Aux_mo_503509
open OMA.S_mo_503509

def p3 (y w : Perm 3) : Poly := fun k =>
  if bruhatLe y w && decide (k = 0) then 1 else 0

def singular (y w : Perm 4) : Prop :=
  ((y = perm1324 ∧ w = perm3412) ∨
   (y = perm2143 ∧ w = perm4231) ∨
   (y = perm1234 ∧ w = perm3412) ∨
   (y = perm1243 ∧ w = perm4231) ∨
   (y = perm2134 ∧ w = perm4231) ∨
   (y = perm1234 ∧ w = perm4231))

instance (n : Nat) : DecidableEq (Perm n) := Perm.decEq n

instance (y w : Perm 4) : Decidable (singular y w) := by
  unfold singular
  infer_instance

def p4 (y w : Perm 4) : Poly := fun k =>
  if bruhatLe y w && (decide (k = 0) || decide (k = 1 ∧ singular y w)) then 1 else 0

theorem testCover3 : ∀ (f : Fin 3 → Fin 3), Function.Injective f →
    (allPerms 3).any (fun p => decide (p.toFun = f)) = true := by decide

theorem testCover4 : ∀ (f : Fin 4 → Fin 4), Function.Injective f →
    (allPerms 4).any (fun p => decide (p.toFun = f)) = true := by decide +kernel

end OMA.Aux_mo_503509

namespace OMA.Aux_mo_503509
open OMA.S_mo_503509

def pAt (n i : Nat) : Perm n := (allPerms n)[i]?.getD (Perm.id n)


end OMA.Aux_mo_503509

namespace OMA.Aux_mo_503509
open OMA.S_mo_503509

theorem pAt_cover {n m : Nat} (h : (allPerms n).length = m)
    (hc : ∀ (f : Fin n → Fin n), Function.Injective f →
      (allPerms n).any (fun p => decide (p.toFun = f)) = true)
    (p : Perm n) : ∃ i : Fin m, pAt n i.val = p := by
  have hi : Function.Injective p.toFun := by
    intro a b hab
    simpa only [p.left_inv] using congrArg p.invFun hab
  obtain ⟨q, hq, he⟩ := List.any_eq_true.mp (hc p.toFun hi)
  have hqp : q = p := perm_ext (of_decide_eq_true he)
  subst q
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hq
  refine ⟨⟨i, by omega⟩, ?_⟩
  simp [pAt, List.getElem?_eq_getElem hi, he]

theorem cover3 (p : Perm 3) : ∃ i : Fin 6, pAt 3 i.val = p :=
  pAt_cover (by decide) testCover3 p

theorem cover4 (p : Perm 4) : ∃ i : Fin 24, pAt 4 i.val = p :=
  pAt_cover (by decide) testCover4 p

theorem p3_tail (y w : Perm 3) (k : Nat) (hk : 1 < k) : p3 y w k = 0 := by
  simp [p3, show k ≠ 0 by omega]

theorem p4_tail (y w : Perm 4) (k : Nat) (hk : 1 < k) : p4 y w k = 0 := by
  simp [p4, show k ≠ 0 by omega, show k ≠ 1 by omega]

theorem R_tail {n : Nat} (fuel : Nat) (y w : Perm n) (k : Nat) (hk : fuel < k) :
    klRAux fuel y w k = 0 := by
  induction fuel generalizing y w k with
  | zero =>
    simp only [klRAux]
    split <;> simp [polyZero, polyOne, show k ≠ 0 by omega]
  | succ f ih =>
    by_cases hb : bruhatLe y w = true
    · by_cases he : y = w
      · subst y
        simp [klRAux, hb, polyOne, show k ≠ 0 by omega]
      · simp only [klRAux, hb, Bool.not_true, Bool.false_eq_true, if_false, if_neg he]
        cases hd : firstDescentAux w n with
        | none => simp [polyZero]
        | some idx =>
          rcases idx with ⟨i, hi⟩
          dsimp only
          split
          · apply ih
            omega
          · cases k with
            | zero => omega
            | succ k =>
              simp only [polyAdd, polyShift1, polyMulQSub1]
              rw [ih _ _ k (by omega), ih _ _ k (by omega), ih _ _ (k+1) (by omega)]
              rfl
    · have hbf : bruhatLe y w = false := Bool.eq_false_of_not_eq_true hb
      simp [klRAux, hbf, polyZero]

theorem sum_eq_sum (l : List Int) : listIntSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listIntSum, ih]

theorem mul_tail {f g : Poly} {B k : Nat} (hf : ∀ j, B < j → f j = 0)
    (hg : ∀ j, 1 < j → g j = 0) (hk : B+1 < k) : polyMul f g k = 0 := by
  unfold polyMul
  rw [sum_eq_sum]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  by_cases hj : B < j
  · simp [hf j hj]
  · simp [hg (k-j) (by omega)]

theorem rhs_tail {n B : Nat} {P : Perm n → Perm n → Poly}
    (hb : ∀ z ∈ allPerms n, invLen z ≤ B)
    (hp : ∀ y w k, 1 < k → P y w k = 0)
    (y w : Perm n) (k : Nat) (hk : B+1 < k) :
    klRhs n P y w k = 0 := by
  unfold klRhs
  rw [sum_eq_sum]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hx
  by_cases he : (bruhatLt y z && (@ite _ (z = w) (Perm.decEq n z w) true (bruhatLt z w))) = true
  · simp only [if_pos he]
    apply mul_tail (B := B) _ (hp z w) hk
    intro j hj
    exact R_tail _ _ _ _ (by have := hb z hzm; omega)
  · simp only [if_neg he]

theorem bounds3 (w : Perm 3) : invLen w ≤ 3 := by
  obtain ⟨i, rfl⟩ := cover3 w
  exact (show ∀ i : Fin 6, invLen (pAt 3 i.val) ≤ 3 by decide) i

theorem bounds4 (w : Perm 4) : invLen w ≤ 6 := by
  obtain ⟨i, rfl⟩ := cover4 w
  exact (show ∀ i : Fin 24, invLen (pAt 4 i.val) ≤ 6 by decide +kernel) i

def CheckPair {n : Nat} (P : Perm n → Perm n → Poly) (B : Nat) (y w : Perm n) : Prop :=
  (y = w → ∀ k : Fin 2, P y w k.val = polyOne k.val) ∧
  (bruhatLt y w = true → (∀ k : Fin 2, invLen w - invLen y ≤ 2*k.val → P y w k.val = 0) ∧
    ∀ k : Fin (B+2), polySub (polyRev (invLen w - invLen y) (P y w)) (P y w) k.val =
      klRhs n P y w k.val)

instance {n : Nat} (P : Perm n → Perm n → Poly) (B : Nat) (y w : Perm n) :
    Decidable (CheckPair P B y w) := by unfold CheckPair; infer_instance

theorem family_of_checks {n B : Nat} (P : Perm n → Perm n → Poly)
    (hB : 1 ≤ B)
    (hb : ∀ w : Perm n, invLen w ≤ B)
    (hp : ∀ y w k, 1 < k → P y w k = 0)
    (hz : ∀ y w, bruhatLe y w = false → ∀ k, P y w k = 0)
    (hc : ∀ y w, CheckPair P B y w) : IsKLFamily n P := by
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro w k
    by_cases hk : k < 2
    · exact (hc w w).1 rfl ⟨k, hk⟩
    · simp [hp w w k (by omega), polyOne, show k ≠ 0 by omega]
  · intro y w h k hk
    by_cases h2 : k < 2
    · exact ((hc y w).2 h).1 ⟨k,h2⟩ hk
    · exact hp y w k (by omega)
  · intro y w h k
    by_cases h2 : k < B+2
    · exact ((hc y w).2 h).2 ⟨k,h2⟩
    · rw [rhs_tail (fun z _ => hb z) hp y w k (by omega)]
      have := hb w
      simp [polySub, polyRev, show ¬ k ≤ invLen w - invLen y by omega, hp y w k (by omega)]

theorem check3 : ∀ i j : Fin 6, CheckPair p3 3 (pAt 3 i.val) (pAt 3 j.val) := by decide +kernel

theorem check4_23 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 23) (pAt 4 j.val) := by decide +kernel

theorem check4_0 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 0) (pAt 4 j.val) := by decide +kernel

theorem check4_1 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 1) (pAt 4 j.val) := by decide +kernel

theorem check4_2 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 2) (pAt 4 j.val) := by decide +kernel

theorem check4_3 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 3) (pAt 4 j.val) := by decide +kernel

theorem check4_4 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 4) (pAt 4 j.val) := by decide +kernel

theorem check4_5 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 5) (pAt 4 j.val) := by decide +kernel

theorem check4_6 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 6) (pAt 4 j.val) := by decide +kernel

theorem check4_7 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 7) (pAt 4 j.val) := by decide +kernel

theorem check4_8 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 8) (pAt 4 j.val) := by decide +kernel

theorem check4_9 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 9) (pAt 4 j.val) := by decide +kernel

theorem check4_10 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 10) (pAt 4 j.val) := by decide +kernel

theorem check4_11 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 11) (pAt 4 j.val) := by decide +kernel

theorem check4_12 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 12) (pAt 4 j.val) := by decide +kernel

theorem check4_13 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 13) (pAt 4 j.val) := by decide +kernel

theorem check4_14 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 14) (pAt 4 j.val) := by decide +kernel

theorem check4_15 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 15) (pAt 4 j.val) := by decide +kernel

theorem check4_16 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 16) (pAt 4 j.val) := by decide +kernel

theorem check4_17 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 17) (pAt 4 j.val) := by decide +kernel

theorem check4_18 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 18) (pAt 4 j.val) := by decide +kernel

theorem check4_19 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 19) (pAt 4 j.val) := by decide +kernel

theorem check4_20 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 20) (pAt 4 j.val) := by decide +kernel

theorem check4_21 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 21) (pAt 4 j.val) := by decide +kernel

theorem check4_22 : ∀ j : Fin 24, CheckPair p4 6 (pAt 4 22) (pAt 4 j.val) := by decide +kernel

theorem check4 (i j : Fin 24) : CheckPair p4 6 (pAt 4 i.val) (pAt 4 j.val) := by
  fin_cases i
  · exact check4_0 j
  · exact check4_1 j
  · exact check4_2 j
  · exact check4_3 j
  · exact check4_4 j
  · exact check4_5 j
  · exact check4_6 j
  · exact check4_7 j
  · exact check4_8 j
  · exact check4_9 j
  · exact check4_10 j
  · exact check4_11 j
  · exact check4_12 j
  · exact check4_13 j
  · exact check4_14 j
  · exact check4_15 j
  · exact check4_16 j
  · exact check4_17 j
  · exact check4_18 j
  · exact check4_19 j
  · exact check4_20 j
  · exact check4_21 j
  · exact check4_22 j
  · exact check4_23 j

end OMA.Aux_mo_503509

namespace OMA.Aux_mo_503509
open OMA.S_mo_503509

theorem p3_family : IsKLFamily 3 p3 :=
  family_of_checks p3 (B := 3) (by decide) bounds3 p3_tail
    (by intro y w h k; simp [p3, h])
    (by
      intro y w
      obtain ⟨i, rfl⟩ := cover3 y
      obtain ⟨j, rfl⟩ := cover3 w
      exact check3 i j)

theorem p4_family : IsKLFamily 4 p4 :=
  family_of_checks p4 (B := 6) (by decide) bounds4 p4_tail
    (by intro y w h k; simp [p4, h])
    (by
      intro y w
      obtain ⟨i, rfl⟩ := cover4 y
      obtain ⟨j, rfl⟩ := cover4 w
      exact check4 i j)

theorem p3_values (y w : Perm 3) (h : bruhatLe y w = true) :
    p3 y w 0 = 1 ∧ ∀ i : Nat, 0 < i → p3 y w i = 0 := by
  constructor
  · simp [p3, h]
  · intro i hi
    simp [p3, show i ≠ 0 by omega]

theorem p4_const (y w : Perm 4) (h : bruhatLe y w = true) :
    p4 y w 0 = 1 := by simp [p4, h]

theorem p4_nonzero (y w : Perm 4) (h : bruhatLe y w = true)
    (i : Nat) (hi : 0 < i) : p4 y w i ≠ 0 ↔ i = 1 ∧ singular y w := by
  simp [p4, h, show i ≠ 0 by omega]

instance (w : Perm 4) : Decidable (avoids3412and4231 w) := by
  unfold avoids3412and4231
  infer_instance

theorem avoids_check : ∀ j : Fin 24, avoids3412and4231 (pAt 4 j.val) ↔
    pAt 4 j.val ≠ perm3412 ∧ pAt 4 j.val ≠ perm4231 := by decide +kernel

theorem avoids_iff (w : Perm 4) :
    avoids3412and4231 w ↔ w ≠ perm3412 ∧ w ≠ perm4231 := by
  obtain ⟨j, rfl⟩ := cover4 w
  exact avoids_check j

theorem smooth_iff (w : Perm 4) :
    (∀ y : Perm 4, bruhatLe y w = true → ∀ i : Nat, 0 < i → p4 y w i = 0) ↔
      avoids3412and4231 w := by
  rw [avoids_iff]
  constructor
  · intro h
    constructor
    · intro hw
      subst w
      have hz := h perm1234 (by decide) 1 (by decide)
      exact (show p4 perm1234 perm3412 1 ≠ 0 by decide) hz
    · intro hw
      subst w
      have hz := h perm1234 (by decide) 1 (by decide)
      exact (show p4 perm1234 perm4231 1 ≠ 0 by decide) hz
  · rintro ⟨h1, h2⟩ y hy i hi
    by_contra hz
    have hs := (p4_nonzero y w hy i hi).mp hz
    simpa [singular, h1, h2] using hs.2

end OMA.Aux_mo_503509

open OMA.S_mo_503509 OMA.Aux_mo_503509 in
theorem OMA.solution : type_of% @OMA.S_mo_503509.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n P Q hp hq y w hy k
    exact unique hp hq y w hy k
  · intro n P hp y w hy
    refine ⟨fun k hk => low hp hy hk, ?_⟩
    intro hd i hi
    exact hp.deg_bound y w hy i (by omega)
  · exact ⟨p3, p3_family, p3_values⟩
  · refine ⟨p4, p4_family, smooth_iff, ?_, p4_const⟩
    intro y w hy i hi
    have hl : bruhatLe y w = true := (Bool.and_eq_true_iff.mp hy).1
    exact p4_nonzero y w hl i hi
  · intro P hp
    have hlt : bruhatLt perm1234 perm4231 = true := by decide
    refine ⟨hlt, by decide, ?_, ?_⟩
    · rw [unique hp p4_family _ _ hlt]
      decide
    · rw [unique hp p4_family _ _ hlt]
      decide
