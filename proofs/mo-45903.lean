import OMAStatements.S_mo_45903
import Mathlib

open OMA.S_mo_45903
open Finset

namespace OMA.P_mo_45903

lemma sumN (n : Nat) (f : Fin n → Nat) : sumFinNat n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => rw [sumFinNat, ih, Fin.sum_univ_castSucc]; rfl

lemma sumI (n : Nat) (f : Fin n → Int) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]; rfl

lemma prodI (n : Nat) (f : Fin n → Int) : prodFinInt n f = ∏ i, f i := by
  induction n with
  | zero => simp [prodFinInt]
  | succ n ih => rw [prodFinInt, ih, Fin.prod_univ_castSucc]; rfl

lemma skewL (n : Nat) (a b c : Fin n → Nat) :
    skewExp n (fun i => a i + b i) c = skewExp n a c + skewExp n b c := by
  simp only [skewExp, sumN, add_mul, ← sum_add_distrib]
  congr 1; ext i; congr 1; ext j; split <;> simp_all

lemma skewR (n : Nat) (a b c : Fin n → Nat) :
    skewExp n a (fun i => b i + c i) = skewExp n a b + skewExp n a c := by
  simp only [skewExp, sumN, mul_add, ← sum_add_distrib]
  congr 1; ext i; congr 1; ext j; split <;> simp_all

lemma signPow (n : Nat) (a b : Fin n → Nat) :
    skewSign n a b = (-1 : Int) ^ skewExp n a b := by
  simp [skewSign, neg_one_pow_eq_ite, Nat.even_iff]

lemma skewZ (n : Nat) (a b : Fin n → Nat) :
    (skewExp n a b : ZMod 2) =
      ∑ i, ∑ j, if j.val < i.val then (a i : ZMod 2) * b j else 0 := by
  simp [skewExp, sumN, Nat.cast_sum, Nat.cast_ite]

lemma skewPair (n : Nat) (a b : Fin n → Nat) :
    (skewExp n a b : ZMod 2) + (skewExp n b a : ZMod 2) =
      ∑ j, ((∑ i, (a i : ZMod 2)) - a j) * b j := by
  rw [skewZ, skewZ, sum_comm (s := univ) (t := univ), ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← sum_add_distrib]
  calc
    _ = ∑ i, (if i = j then 0 else (a i : ZMod 2)) * b j := by
      apply sum_congr rfl
      intro i hi
      rcases lt_trichotomy i.val j.val with h | h | h
      · have hne : i ≠ j := by intro h'; subst i; omega
        simp [h, show ¬ j.val < i.val by omega, hne, mul_comm]
      · have he : i = j := Fin.ext h
        subst i
        simp
      · have hne : i ≠ j := by intro h'; subst i; omega
        simp [h, show ¬ i.val < j.val by omega, hne]
    _ = _ := by
      rw [← sum_mul]
      congr 1
      calc
        _ = ∑ i, ((a i : ZMod 2) - if i = j then (a j : ZMod 2) else 0) := by
          apply sum_congr rfl
          intro i hi
          split <;> simp_all
        _ = _ := by rw [sum_sub_distrib]; simp

lemma signEq (n : Nat) (a b : Fin n → Nat) :
    skewSign n a b = skewSign n b a ↔
      (skewExp n a b : ZMod 2) + (skewExp n b a : ZMod 2) = 0 := by
  rw [← (show ∀ x y : ZMod 2, x = y ↔ x + y = 0 by decide), ZMod.natCast_eq_natCast_iff']
  unfold skewSign
  have ha : skewExp n a b % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : skewExp n b a % 2 < 2 := Nat.mod_lt _ (by decide)
  split <;> split <;> simp_all <;> omega

lemma central (n : Nat) (e : Fin n → Nat) :
    IsCentralMonomial n e ↔ ∀ j, (∑ i, (e i : ZMod 2)) = (e j : ZMod 2) := by
  simp only [IsCentralMonomial, signEq, skewPair]
  constructor
  · intro h j
    have hj := h (basisExp n j)
    simp only [basisExp, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one,
      mul_zero, sum_ite_eq', mem_univ, if_true] at hj
    exact sub_eq_zero.mp hj
  · intro h b
    apply sum_eq_zero
    intro j hj
    rw [sub_eq_zero.mpr (h j), zero_mul]

lemma par (x k : Nat) : (x : ZMod 2) = (k : ZMod 2) ↔ x % 2 = k % 2 :=
  ZMod.natCast_eq_natCast_iff' _ _ _

lemma powI (x : Int) (k : Nat) : intPow x k = x ^ k := by
  induction k with
  | zero => simp [intPow]
  | succ k ih => rw [intPow, pow_succ, ih]

lemma monomDeriv (n : Nat) (e : Fin n → Nat) (j : Fin n) (a : Fin n → Int) :
    a j * evalDerivMonom n e j a = (e j : Int) * evalMonom n e a := by
  by_cases h : e j = 0
  · simp [evalDerivMonom, h]
  simp only [evalDerivMonom, h, if_false, evalMonom, prodI, powI]
  have hp : a j * (∏ i, a i ^ (if i = j then e i - 1 else e i)) = ∏ i, a i ^ e i := by
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j)]
    simp only [if_true]
    have he : e j = e j - 1 + 1 := by omega
    have hh : a j * a j ^ (e j - 1) = a j ^ e j := by
      conv_rhs => rw [he, pow_succ, mul_comm]
    rw [← mul_assoc, hh]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [ne_of_mem_erase hi]
  linear_combination (e j : Int) * hp

lemma euler (n d : Nat) (P : HomPoly n) (a : Fin n → Int) (h : IsHomogeneous n d P) :
    sumFinInt n (fun i => a i * evalDerivPoly n P i a) = Int.ofNat d * evalPoly n P a := by
  induction P with
  | nil => simp [sumI, evalDerivPoly, evalPoly]
  | cons p P ih =>
    obtain ⟨c,e⟩ := p
    have hd := h (c,e) (by simp)
    have ht : IsHomogeneous n d P := fun t ht => h t (by simp [ht])
    simp only [sumI, evalDerivPoly, evalPoly, mul_add, sum_add_distrib] at *
    rw [ih ht]
    simp_rw [show ∀ i, a i * (c * evalDerivMonom n e i a) =
      c * ((e i : Int) * evalMonom n e a) by intro i; rw [mul_left_comm, monomDeriv]]
    rw [← mul_sum, ← sum_mul, ← Nat.cast_sum, ← sumN, hd]
    change c * ((d : Int) * evalMonom n e a) + (d : Int) * evalPoly n P a =
      (d : Int) * (c * evalMonom n e a) + (d : Int) * evalPoly n P a
    ring

end OMA.P_mo_45903

open OMA.P_mo_45903

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_45903.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro n a b c
    simp only [signPow, skewL, skewR, ← pow_add]
    congr 1
    omega
  · intro n e hn
    rw [central]
    have hn' : (n : ZMod 2) = 0 := (par n 0).2 hn
    constructor
    · intro h j
      have hz : (∑ i, (e i : ZMod 2)) = 0 := by
        calc
          _ = ∑ _ : Fin n, (∑ i, (e i : ZMod 2)) := sum_congr rfl (fun i _ => (h i).symm)
          _ = 0 := by simp [nsmul_eq_mul, hn']
      exact (par (e j) 0).1 ((h j).symm.trans hz)
    · intro h j
      have hz : ∀ i, (e i : ZMod 2) = 0 := fun i => (par (e i) 0).2 (h i)
      simp [hz]
  · intro n e hn
    rw [central]
    have hn' : (n : ZMod 2) = 1 := (par n 1).2 hn
    constructor
    · intro h
      have hh : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hh (∑ i, (e i : ZMod 2)) with hz | hz
      · exact Or.inl (fun i => (par (e i) 0).1 ((h i).symm.trans hz))
      · exact Or.inr (fun i => (par (e i) 1).1 ((h i).symm.trans hz))
    · rintro (h | h) j
      · have hz : ∀ i, (e i : ZMod 2) = 0 := fun i => (par (e i) 0).2 (h i)
        simp [hz]
      · have hz : ∀ i, (e i : ZMod 2) = 1 := fun i => (par (e i) 1).2 (h i)
        simp [hz, hn', nsmul_eq_mul]
  · intro n hn
    rw [central]
    have hn' : (n : ZMod 2) = 1 := (par n 1).2 hn
    simp [allOnesExp, hn', nsmul_eq_mul]
  · intro s a2 p q
    unfold fiberToMat2 fiberMul mat2Mul
    congr 1 <;> ring
  · intro s a2 hs ha p q h
    have h0 := congrArg Mat2.a h
    have h1 := congrArg Mat2.d h
    have h2 := congrArg Mat2.b h
    have h3 := congrArg Mat2.c h
    simp [fiberToMat2] at h0 h1 h2 h3
    have hc0 : p.c0 = q.c0 := by linarith
    have hc1 : s * (p.c1 - q.c1) = 0 := by linarith
    have hd3 : 2 * ((s * a2) * (p.c3 - q.c3)) = 0 := by linear_combination h2 - a2 * h3
    have hc3 : (s * a2) * (p.c3 - q.c3) = 0 := (mul_eq_zero.mp hd3).resolve_left (by norm_num)
    have hc1' : p.c1 = q.c1 := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hs)
    have hc3' : p.c3 = q.c3 := sub_eq_zero.mp ((mul_eq_zero.mp hc3).resolve_left (mul_ne_zero hs ha))
    have hc2 : p.c2 = q.c2 := by rw [hc3'] at h3; linarith
    cases p; cases q; simp_all
  · intro a2
    refine ⟨⟨⟨0,1,0,0⟩, by simp [InNilpIdeal], by simp⟩, ?_, ?_, ?_⟩
    · intro p q h
      simp [InNilpIdeal, fiberMul, h.1, h.2]
    · intro p q h
      simp [InNilpIdeal, fiberMul, h.1, h.2]
    · intro p q h k
      simp [fiberMul, h.1, h.2, k.1, k.2]
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intros; simp [axisChar, fiberMul]; ring
    · intros; simp [axisChar, fiberMul]; ring
    · simp [axisChar]; omega
  · exact euler
  · intro n d P a hd hP
    constructor
    · intro h
      have he := euler n d P a hP
      simp [sumI, h] at he
      refine ⟨he.resolve_left (by omega), ?_⟩
      intro i hi
      exact (mul_eq_zero.mp (h i)).resolve_left hi
    · rintro ⟨_, h⟩ i
      by_cases hi : a i = 0 <;> simp [hi, h]
  · refine ⟨?_, ?_⟩
    · simp [IsHomogeneous, polySum2, basisExp, sumFinNat]
    · intro a h i
      fin_cases i
      · simpa [evalDerivPoly, polySum2, evalDerivMonom, basisExp, evalMonom, prodFinInt, intPow] using h 0
      · simpa [evalDerivPoly, polySum2, evalDerivMonom, basisExp, evalMonom, prodFinInt, intPow] using h 1
  · refine ⟨?_, ⟨fun i => if i = 0 then 0 else 1, ?_, by decide⟩⟩
    · simp [IsHomogeneous, polyAxis2, basisExp, sumFinNat]
    · intro i
      fin_cases i <;> decide
