import OMAStatements.S_mo_44555
import Mathlib

open OMA.S_mo_44555
open Finset

namespace OMA.P_mo_44555

lemma sn (f : Nat → Int) (n : Nat) :
    sumNat f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, sum_range_succ]

lemma pw (a : Int) (n : Nat) : powInt a n = a ^ n := by
  induction n with
  | zero => simp [powInt]
  | succ n ih => rw [powInt, ih, pow_succ']

lemma ev (n : Nat) (p : Poly2) (c d : Int) :
    evalBound n p c d = ∑ i ∈ range n, ∑ j ∈ range n, p i j * c^i * d^j := by
  simp only [evalBound, sn, pw]

lemma monoB {n m : Nat} {p : Poly2} (hp : Bounded n p) (hn : n ≤ m) :
    Bounded m p := by
  intro i j hij
  apply hp
  omega

lemma bx {n : Nat} {p : Poly2} (hp : Bounded n p) : Bounded (n+1) (mulX p) := by
  intro i j hij
  cases i with
  | zero => rfl
  | succ i => exact hp i j (by omega)

lemma byy {n : Nat} {p : Poly2} (hp : Bounded n p) : Bounded (n+1) (mulY p) := by
  intro i j hij
  cases j with
  | zero => rfl
  | succ j => exact hp i j (by omega)

lemma bn {n : Nat} {p : Poly2} (hp : Bounded n p) : Bounded n (pNeg p) := by
  intro i j hij
  simp [pNeg, hp i j hij]

lemma ba {n : Nat} {p q : Poly2} (hp : Bounded n p) (hq : Bounded n q) :
    Bounded n (pAdd p q) := by
  intro i j hij
  simp [pAdd, hp i j hij, hq i j hij]

lemma bc (a : Int) : Bounded 1 (pConst a) := by
  intro i j hij
  cases i <;> cases j <;> simp_all [pConst]

lemma extendE {n m : Nat} {p : Poly2} (hp : Bounded n p) (hn : n ≤ m) (c d : Int) :
    evalBound m p c d = evalBound n p c d := by
  rw [ev, ev]
  have hs : range n ⊆ range m := by
    intro k hk
    simp only [mem_range] at *
    omega
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range m, p i j * c^i * d^j := by
      symm
      apply sum_subset hs
      intro x hx hx'
      have hx'' : n ≤ x := by simpa using hx'
      simp [hp x _ (Or.inl hx'')]
  _ = _ := by
      apply sum_congr rfl
      intro i hi
      symm
      apply sum_subset hs
      intro j hj hj'
      have hj'' : n ≤ j := by simpa using hj'
      simp [hp i j (Or.inr hj'')]

lemma idealE {n : Nat} {p : Poly2} (hp : Bounded n p) (c d : Int) :
    inPointIdeal c d p ↔ evalBound n p c d = 0 := by
  constructor
  · rintro ⟨m, hm, he⟩
    rw [← extendE hp (Nat.le_max_left n m) c d, extendE hm (Nat.le_max_right n m) c d, he]
  · intro he
    exact ⟨n, hp, he⟩

lemma ex {n : Nat} {p : Poly2} (hp : Bounded n p) (c d : Int) :
    evalBound (n+1) (mulX p) c d = c * evalBound n p c d := by
  rw [ev, ev, sum_range_succ', mul_sum]
  simp only [mulX, zero_mul, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro i hi
  rw [sum_range_succ, mul_sum]
  simp only [mulX, hp i n (Or.inr le_rfl), zero_mul, add_zero, pow_succ]
  apply sum_congr rfl
  intro j hj
  ring

lemma ey {n : Nat} {p : Poly2} (hp : Bounded n p) (c d : Int) :
    evalBound (n+1) (mulY p) c d = d * evalBound n p c d := by
  rw [ev, ev, sum_range_succ, mul_sum]
  have hz : (∑ j ∈ range (n+1), mulY p n j * c^n * d^j) = 0 := by
    apply sum_eq_zero
    intro j hj
    cases j <;> simp [mulY, hp n _ (Or.inl le_rfl)]
  rw [hz, add_zero]
  apply sum_congr rfl
  intro i hi
  rw [sum_range_succ', mul_sum]
  simp only [mulY, zero_mul, add_zero, pow_succ]
  apply sum_congr rfl
  intro j hj
  ring

lemma en (n : Nat) (p : Poly2) (c d : Int) :
    evalBound n (pNeg p) c d = -evalBound n p c d := by
  simp [ev, pNeg, neg_mul, sum_neg_distrib]

lemma originEval (n : Nat) (p : Poly2) : evalBound (n+1) p 0 0 = p 0 0 := by
  rw [ev, sum_range_succ']
  simp [pow_succ, sum_range_succ']

lemma origin (p : Poly2) : inPointIdeal 0 0 p ↔ FinSupp2 p ∧ p 0 0 = 0 := by
  constructor
  · rintro ⟨n, hn, he⟩
    refine ⟨⟨n, hn⟩, ?_⟩
    rw [← originEval n p, extendE hn (by omega) 0 0, he]
  · rintro ⟨⟨n, hn⟩, hz⟩
    exact ⟨n+1, monoB hn (by omega), (originEval n p).trans hz⟩

lemma inj (f : Poly2) (h : koszulD1 f = (pZero, pZero)) : f = pZero := by
  funext i j
  exact congrFun (congrFun (congrArg Prod.snd h) (i+1)) j

lemma cycle (f : Poly2) : koszulD0 (koszulD1 f) = pZero := by
  funext i j
  cases i <;> cases j <;> simp [koszulD0, koszulD1, pAdd, pNeg, pZero, mulX, mulY]

lemma kernel (g h : Poly2) (hh : FinSupp2 h) (hz : koszulD0 (g,h) = pZero) :
    ∃ f : Poly2, FinSupp2 f ∧ koszulD1 f = (g,h) := by
  obtain ⟨n, hn⟩ := hh
  have hc (i j : Nat) : mulX g i j + mulY h i j = 0 :=
    congrFun (congrFun hz i) j
  refine ⟨fun i j => h (i+1) j, ⟨n, ?_⟩, ?_⟩
  · intro i j hij
    exact hn (i+1) j (by omega)
  · apply Prod.ext
    · funext i j
      cases j with
      | zero => simpa [koszulD1, pNeg, mulY, mulX] using (hc (i+1) 0).symm
      | succ j =>
        have hv := hc (i+1) (j+1)
        simp [mulX,mulY] at hv
        simp only [koszulD1,pNeg,mulY]
        omega
    · funext i j
      cases i with
      | zero => simpa [koszulD1,mulX,mulY] using (hc 0 (j+1)).symm
      | succ i => rfl

lemma image0 (p : Poly2) : inPointIdeal 0 0 p ↔
    ∃ g h : Poly2, FinSupp2 g ∧ FinSupp2 h ∧ koszulD0 (g,h) = p := by
  rw [origin]
  constructor
  · rintro ⟨⟨n, hn⟩, hz⟩
    refine ⟨fun i j => p (i+1) j, fun i j => if i = 0 then p 0 (j+1) else 0,
      ⟨n, ?_⟩, ⟨n, ?_⟩, ?_⟩
    · intro i j hij
      exact hn (i+1) j (by omega)
    · intro i j hij
      change (if i = 0 then p 0 (j+1) else 0) = 0
      split <;> rename_i hi
      · subst i
        exact hn 0 (j+1) (by omega)
      · rfl
    · funext i j
      cases i <;> cases j <;> simp [koszulD0,pAdd,mulX,mulY,hz]
  · rintro ⟨g,h,⟨n,hn⟩,⟨m,hm⟩,rfl⟩
    refine ⟨⟨max n m + 1, ba (bx (monoB hn (Nat.le_max_left _ _)))
      (byy (monoB hm (Nat.le_max_right _ _)))⟩, rfl⟩

lemma shiftIdeal (c d : Int) (f : Poly2) (hf : inPointIdeal c d f) :
    inPointIdeal c d (koszulD1 f).1 ∧ inPointIdeal c d (koszulD1 f).2 := by
  obtain ⟨n, hn, he⟩ := hf
  exact ⟨⟨n+1, bn (byy hn), by simp [koszulD1,en, ey hn,he]⟩,
    ⟨n+1, bx hn, by simp [koszulD1,ex hn,he]⟩⟩

lemma offOrigin (c d : Int) (hne : (c,d) ≠ (0,0)) (g h : Poly2)
    (hg : inPointIdeal c d g) (hh : inPointIdeal c d h) (hz : koszulD0 (g,h) = pZero) :
    ∃ f : Poly2, inPointIdeal c d f ∧ koszulD1 f = (g,h) := by
  obtain ⟨f,⟨n,hn⟩,heq⟩ := kernel g h (by obtain ⟨m, hm, _⟩ := hh; exact ⟨m,hm⟩) hz
  have eg : (koszulD1 f).1 = g := congrArg Prod.fst heq
  have eh : (koszulD1 f).2 = h := congrArg Prod.snd heq
  subst g
  subst h
  have hx := (idealE (bx hn) c d).mp hh
  have hy := (idealE (bn (byy hn)) c d).mp hg
  change evalBound (n+1) (mulX f) c d = 0 at hx
  change evalBound (n+1) (pNeg (mulY f)) c d = 0 at hy
  rw [ex hn] at hx
  rw [en, ey hn] at hy
  refine ⟨f, ⟨n,hn,?_⟩, rfl⟩
  rcases mul_eq_zero.mp hx with hc | he
  · have hd : d ≠ 0 := by intro hd; exact hne (by simp [hc,hd])
    exact (mul_eq_zero.mp (neg_eq_zero.mp hy)).resolve_left hd
  · exact he

lemma tauEq : koszulD1 (pConst (-1)) = tauGen := by
  apply Prod.ext <;> funext i j <;> cases i <;> cases j <;>
    simp [koszulD1,tauGen,pNeg,mulX,mulY,pConst]
  all_goals rename_i n; cases n <;> rfl

lemma killX : ∃ f : Poly2, inPointIdeal 0 0 f ∧
    koszulD1 f = (mulX tauGen.1, mulX tauGen.2) := by
  refine ⟨mulX (pConst (-1)), (origin _).mpr ⟨⟨2,bx (bc _)⟩,rfl⟩, ?_⟩
  rw [← tauEq]
  apply Prod.ext <;> funext i j <;> cases i <;> cases j <;>
    simp [koszulD1,pNeg,mulX,mulY]

lemma killY : ∃ f : Poly2, inPointIdeal 0 0 f ∧
    koszulD1 f = (mulY tauGen.1, mulY tauGen.2) := by
  refine ⟨mulY (pConst (-1)), (origin _).mpr ⟨⟨2,byy (bc _)⟩,rfl⟩, ?_⟩
  rw [← tauEq]
  apply Prod.ext <;> funext i j <;> cases i <;> cases j <;>
    simp [koszulD1,pNeg,mulX,mulY]

lemma split0 (g h : Poly2) (hg : inPointIdeal 0 0 g) (hh : inPointIdeal 0 0 h)
    (hz : koszulD0 (g,h) = pZero) :
    ∃ (c : Int) (f0 : Poly2), inPointIdeal 0 0 f0 ∧
      g = pAdd (pSmul c tauGen.1) (koszulD1 f0).1 ∧
      h = pAdd (pSmul c tauGen.2) (koszulD1 f0).2 := by
  obtain ⟨f,⟨n,hn⟩,heq⟩ := kernel g h ((origin _).mp hh).1 hz
  have eg : (koszulD1 f).1 = g := congrArg Prod.fst heq
  have eh : (koszulD1 f).2 = h := congrArg Prod.snd heq
  subst g
  subst h
  refine ⟨-f 0 0, pAdd f (pConst (-f 0 0)), (origin _).mpr ⟨
    ⟨n+1, ba (monoB hn (by omega)) (monoB (bc _) (by omega))⟩,
    by simp [pAdd,pConst]⟩, ?_, ?_⟩
  · funext i j
    cases j with
    | zero => simp [koszulD1,pAdd,pSmul,tauGen,pNeg,mulY]
    | succ j =>
      cases i <;> cases j <;> simp [koszulD1,pAdd,pSmul,tauGen,pNeg,mulY,pConst] <;> ring
  · funext i j
    cases i with
    | zero => simp [koszulD1,pAdd,pSmul,tauGen,pNeg,mulX]
    | succ i =>
      cases i <;> cases j <;> simp [koszulD1,pAdd,pSmul,tauGen,pNeg,mulX,pConst] <;> ring

end OMA.P_mo_44555

open OMA.P_mo_44555

theorem OMA.solution : type_of% @OMA.S_mo_44555.main := by
  refine ⟨⟨?_, inj, cycle, ?_, image0⟩, fun c d => ⟨shiftIdeal c d, fun f _ => inj f⟩,
    offOrigin, ?_, ?_, ?_, ?_, killX, killY, split0, ?_⟩
  · rintro f ⟨n,hn⟩
    exact ⟨⟨n+1,bn (byy hn)⟩,⟨n+1,bx hn⟩⟩
  · intro g h hg hh
    exact ⟨kernel g h hh, by rintro ⟨f,hf,he⟩; rw [← he]; exact cycle f⟩
  · exact (origin _).mpr ⟨⟨2,byy (bc _)⟩,rfl⟩
  · exact (origin _).mpr ⟨⟨2,bn (bx (bc _))⟩,rfl⟩
  · rw [← tauEq]
    exact cycle _
  · rintro ⟨f,hf,he⟩
    have hv := congrFun (congrFun (congrArg Prod.snd he) 1) 0
    have h0 := ((origin _).mp hf).2
    simp [koszulD1,tauGen,pNeg,mulX,pConst,h0] at hv
  · intro c1 c2 f1 f2 h1 h2 he _
    have hv := congrFun (congrFun he 0) 1
    have hz1 := ((origin _).mp h1).2
    have hz2 := ((origin _).mp h2).2
    simpa [pAdd,pSmul,tauGen,koszulD1,mulY,pConst,pNeg,hz1,hz2] using hv
