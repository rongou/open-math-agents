import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1

-- Credit: @Aranduil
open Finset
namespace Erdos396Certificates

/-- Binary modular exponentiation with an explicit recursion depth. -/
def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%p
  | s+1,n =>
    let v := residue p a s (n/2)
    (v*v*(if n%2=1 then a else 1))%p

private theorem residue_cast (p a s n : ℕ) (hs : n<2^s) :
    (residue p a s n : ZMod p) = (a:ZMod p)^n := by
  induction s generalizing n with
  | zero =>
    have : n=0 := by simpa using hs
    simp [this,residue,ZMod.natCast_mod]
  | succ s ih =>
    have small : n/2<2^s := by rw [pow_succ] at hs; omega
    rw [residue,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ small]
    by_cases h : n%2=1
    · simp only [if_pos h]
      conv_rhs => rw [show n=(n/2+n/2)+1 by omega,pow_succ,pow_add]
    · simp only [if_neg h,Nat.cast_one,mul_one]
      conv_rhs => rw [show n=n/2+n/2 by omega,pow_add]

private theorem residue_lt (p a s n : ℕ) (hp : 0<p) : residue p a s n<p := by
  cases s <;> exact Nat.mod_lt _ hp

/-- Every prime divisor of a certified product is one of its listed prime factors. -/
theorem mem_of_dvd_product {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (prime : ∀ q∈fs,q.Prime) (dvd : p∣fs.prod) : p∈fs := by
  induction fs with
  | nil => simp [hp.not_dvd_one] at dvd
  | cons q qs ih =>
    rw [List.prod_cons] at dvd
    rcases hp.dvd_mul.mp dvd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (prime q (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => prime r (by simp [hr])) h))

/-- Lucas primality certificate with binary modular exponentiation for every test. -/
theorem lucas_data (p a s : ℕ) (fs : List ℕ) (hp : 1<p) (bound : p<2^s)
    (factor : fs.prod=p-1) (pr : ∀ q∈fs,q.Prime)
    (full : residue p a s (p-1)=1)
    (small : fs.all (fun q => decide (residue p a s ((p-1)/q)≠1))=true) : p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · rw [← residue_cast p a s (p-1) (by omega),full,Nat.cast_one]
  · intro q qp qd eq
    have mem := mem_of_dvd_product qp fs pr (factor ▸ qd)
    have no := of_decide_eq_true (List.all_eq_true.mp small q mem)
    have hbound : (p-1)/q<2^s := (Nat.div_le_self _ _).trans_lt (by omega)
    rw [← residue_cast p a s _ hbound] at eq
    have val := congrArg ZMod.val eq
    rw [ZMod.val_natCast,ZMod.val_one'' (by omega : p≠1),Nat.mod_eq_of_lt (residue_lt _ _ _ _ (by omega))] at val
    exact no val

/-- Check each prime in the supplied factorization against its actual carry count. -/
def tests (n k i : ℕ) (fs : List ℕ) : Bool :=
  fs.all (fun p => decide (p≤k+1 ∨ padicValNat p (n-i)≤
    ((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card))

theorem offset (n k i : ℕ) (fs : List ℕ) (prod : fs.prod=n-i) (pr : ∀ q∈fs,q.Prime)
    (ok : tests n k i fs=true) :
    ∀ p : ℕ,p.Prime → k+1<p → p∣n-i →
      padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  intro p pp large dvd
  have mem := mem_of_dvd_product pp fs pr (prod ▸ dvd)
  exact (of_decide_eq_true (List.all_eq_true.mp ok p mem)).resolve_left (by omega)

end Erdos396Certificates

namespace Erdos396Finite

open Finset Erdos396Certificates

private theorem row_0_0 : ∀ p : ℕ,p.Prime → 0+1<p → p∣1-0 →
    padicValNat p (1-0)≤((Icc 1 (Nat.log p (2*1))).filter (fun j => p^j≤2*(1%p^j))).card := by
  apply offset 1 0 0 [] (by decide)
  ·
    simp
  · decide +kernel

private theorem witness_0 : ∃ t : ℕ, 0<t ∧
      let n := t * Nat.factorial (0+1)^(0+1)-1
      0<n ∧ ∀ p : ℕ,p.Prime → 0+1<p → ∀ i≤0, p∣n-i →
        padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  refine ⟨2,by decide,by decide,?_⟩
  intro p hp large i hi dvd
  interval_cases i
  · exact row_0_0 p hp large dvd

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

private theorem row_1_0 : ∀ p : ℕ,p.Prime → 1+1<p → p∣1599-0 →
    padicValNat p (1599-0)≤((Icc 1 (Nat.log p (2*1599))).filter (fun j => p^j≤2*(1599%p^j))).card := by
  apply offset 1599 1 0 [3,13,41] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_3
      | exact prime_13
      | exact prime_41
  · decide +kernel

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

private theorem row_1_1 : ∀ p : ℕ,p.Prime → 1+1<p → p∣1599-1 →
    padicValNat p (1599-1)≤((Icc 1 (Nat.log p (2*1599))).filter (fun j => p^j≤2*(1599%p^j))).card := by
  apply offset 1599 1 1 [2,17,47] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_17
      | exact prime_47
  · decide +kernel

private theorem witness_1 : ∃ t : ℕ, 0<t ∧
      let n := t * Nat.factorial (1+1)^(1+1)-1
      1<n ∧ ∀ p : ℕ,p.Prime → 1+1<p → ∀ i≤1, p∣n-i →
        padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  refine ⟨400,by decide,by decide,?_⟩
  intro p hp large i hi dvd
  interval_cases i
  · exact row_1_0 p hp large dvd
  · exact row_1_1 p hp large dvd

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_293 : Nat.Prime 293 := by decide +kernel

private theorem prime_541 : Nat.Prime 541 := by decide +kernel

private theorem row_2_0 : ∀ p : ℕ,p.Prime → 2+1<p → p∣1109591-0 →
    padicValNat p (1109591-0)≤((Icc 1 (Nat.log p (2*1109591))).filter (fun j => p^j≤2*(1109591%p^j))).card := by
  apply offset 1109591 2 0 [7,293,541] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_7
      | exact prime_293
      | exact prime_541
  · decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

private theorem prime_107 : Nat.Prime 107 := by decide +kernel

private theorem row_2_1 : ∀ p : ℕ,p.Prime → 2+1<p → p∣1109591-1 →
    padicValNat p (1109591-1)≤((Icc 1 (Nat.log p (2*1109591))).filter (fun j => p^j≤2*(1109591%p^j))).card := by
  apply offset 1109591 2 1 [2,5,17,61,107] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_17
      | exact prime_61
      | exact prime_107
  · decide +kernel

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

private theorem prime_103 : Nat.Prime 103 := by decide +kernel

private theorem prime_1237 : Nat.Prime 1237 := by
  apply lucas_data 1237 2 11 [2,2,3,103] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_103
  · decide +kernel
  · decide +kernel

private theorem row_2_2 : ∀ p : ℕ,p.Prime → 2+1<p → p∣1109591-2 →
    padicValNat p (1109591-2)≤((Icc 1 (Nat.log p (2*1109591))).filter (fun j => p^j≤2*(1109591%p^j))).card := by
  apply offset 1109591 2 2 [3,13,23,1237] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_3
      | exact prime_13
      | exact prime_23
      | exact prime_1237
  · decide +kernel

private theorem witness_2 : ∃ t : ℕ, 0<t ∧
      let n := t * Nat.factorial (2+1)^(2+1)-1
      2<n ∧ ∀ p : ℕ,p.Prime → 2+1<p → ∀ i≤2, p∣n-i →
        padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  refine ⟨5137,by decide,by decide,?_⟩
  intro p hp large i hi dvd
  interval_cases i
  · exact row_2_0 p hp large dvd
  · exact row_2_1 p hp large dvd
  · exact row_2_2 p hp large dvd

private theorem prime_521 : Nat.Prime 521 := by decide +kernel

private theorem prime_643 : Nat.Prime 643 := by decide +kernel

private theorem row_3_0 : ∀ p : ℕ,p.Prime → 3+1<p → p∣551079935-0 →
    padicValNat p (551079935-0)≤((Icc 1 (Nat.log p (2*551079935))).filter (fun j => p^j≤2*(551079935%p^j))).card := by
  apply offset 551079935 3 0 [5,7,47,521,643] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_5
      | exact prime_7
      | exact prime_47
      | exact prime_521
      | exact prime_643
  · decide +kernel

private theorem prime_701 : Nat.Prime 701 := by decide +kernel

private theorem prime_599 : Nat.Prime 599 := by decide +kernel

private theorem prime_4793 : Nat.Prime 4793 := by
  apply lucas_data 4793 3 13 [2,2,2,599] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_599
  · decide +kernel
  · decide +kernel

private theorem prime_9587 : Nat.Prime 9587 := by
  apply lucas_data 9587 2 14 [2,4793] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_4793
  · decide +kernel
  · decide +kernel

private theorem row_3_1 : ∀ p : ℕ,p.Prime → 3+1<p → p∣551079935-1 →
    padicValNat p (551079935-1)≤((Icc 1 (Nat.log p (2*551079935))).filter (fun j => p^j≤2*(551079935%p^j))).card := by
  apply offset 551079935 3 1 [2,41,701,9587] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_41
      | exact prime_701
      | exact prime_9587
  · decide +kernel

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_383 : Nat.Prime 383 := by decide +kernel

private theorem prime_601 : Nat.Prime 601 := by decide +kernel

private theorem prime_25243 : Nat.Prime 25243 := by
  apply lucas_data 25243 2 15 [2,3,7,601] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7
      | exact prime_601
  · decide +kernel
  · decide +kernel

private theorem row_3_2 : ∀ p : ℕ,p.Prime → 3+1<p → p∣551079935-2 →
    padicValNat p (551079935-2)≤((Icc 1 (Nat.log p (2*551079935))).filter (fun j => p^j≤2*(551079935%p^j))).card := by
  apply offset 551079935 3 2 [3,19,383,25243] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_3
      | exact prime_19
      | exact prime_383
      | exact prime_25243
  · decide +kernel

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

private theorem prime_173 : Nat.Prime 173 := by decide +kernel

private theorem prime_26297 : Nat.Prime 26297 := by
  apply lucas_data 26297 3 15 [2,2,2,19,173] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_19
      | exact prime_173
  · decide +kernel
  · decide +kernel

private theorem row_3_3 : ∀ p : ℕ,p.Prime → 3+1<p → p∣551079935-3 →
    padicValNat p (551079935-3)≤((Icc 1 (Nat.log p (2*551079935))).filter (fun j => p^j≤2*(551079935%p^j))).card := by
  apply offset 551079935 3 3 [2,2,13,13,31,26297] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_13
      | exact prime_31
      | exact prime_26297
  · decide +kernel

private theorem witness_3 : ∃ t : ℕ, 0<t ∧
      let n := t * Nat.factorial (3+1)^(3+1)-1
      3<n ∧ ∀ p : ℕ,p.Prime → 3+1<p → ∀ i≤3, p∣n-i →
        padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  refine ⟨1661,by decide,by decide,?_⟩
  intro p hp large i hi dvd
  interval_cases i
  · exact row_3_0 p hp large dvd
  · exact row_3_1 p hp large dvd
  · exact row_3_2 p hp large dvd
  · exact row_3_3 p hp large dvd

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

private theorem prime_947 : Nat.Prime 947 := by decide +kernel

private theorem prime_47351 : Nat.Prime 47351 := by
  apply lucas_data 47351 13 16 [2,5,5,947] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_947
  · decide +kernel
  · decide +kernel

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_397 : Nat.Prime 397 := by decide +kernel

private theorem prime_3079 : Nat.Prime 3079 := by
  apply lucas_data 3079 6 12 [2,3,3,3,3,19] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_26891987 : Nat.Prime 26891987 := by
  apply lucas_data 26891987 2 25 [2,11,397,3079] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_11
      | exact prime_397
      | exact prime_3079
  · decide +kernel
  · decide +kernel

private theorem row_4_0 : ∀ p : ℕ,p.Prime → 4+1<p → p∣3345123225599999-0 →
    padicValNat p (3345123225599999-0)≤((Icc 1 (Nat.log p (2*3345123225599999))).filter (fun j => p^j≤2*(3345123225599999%p^j))).card := by
  apply offset 3345123225599999 4 0 [37,71,47351,26891987] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_37
      | exact prime_71
      | exact prime_47351
      | exact prime_26891987
  · decide +kernel

private theorem prime_179 : Nat.Prime 179 := by decide +kernel

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

private theorem prime_4721 : Nat.Prime 4721 := by
  apply lucas_data 4721 6 13 [2,2,2,2,5,59] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_59
  · decide +kernel
  · decide +kernel

private theorem prime_331 : Nat.Prime 331 := by decide +kernel

private theorem prime_2216377 : Nat.Prime 2216377 := by
  apply lucas_data 2216377 10 22 [2,2,2,3,3,3,31,331] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_31
      | exact prime_331
  · decide +kernel
  · decide +kernel

private theorem row_4_1 : ∀ p : ℕ,p.Prime → 4+1<p → p∣3345123225599999-1 →
    padicValNat p (3345123225599999-1)≤((Icc 1 (Nat.log p (2*3345123225599999))).filter (fun j => p^j≤2*(3345123225599999%p^j))).card := by
  apply offset 3345123225599999 4 1 [2,19,47,179,4721,2216377] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_19
      | exact prime_47
      | exact prime_179
      | exact prime_4721
      | exact prime_2216377
  · decide +kernel

private theorem prime_8161 : Nat.Prime 8161 := by
  apply lucas_data 8161 7 13 [2,2,2,2,2,3,5,17] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_26049913 : Nat.Prime 26049913 := by
  apply lucas_data 26049913 5 25 [2,2,2,3,7,19,8161] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7
      | exact prime_19
      | exact prime_8161
  · decide +kernel
  · decide +kernel

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

private theorem prime_39929 : Nat.Prime 39929 := by
  apply lucas_data 39929 3 16 [2,2,2,7,23,31] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_23
      | exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_319433 : Nat.Prime 319433 := by
  apply lucas_data 319433 3 19 [2,2,2,39929] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_39929
  · decide +kernel
  · decide +kernel

private theorem prime_42804023 : Nat.Prime 42804023 := by
  apply lucas_data 42804023 5 26 [2,67,319433] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_67
      | exact prime_319433
  · decide +kernel
  · decide +kernel

private theorem row_4_2 : ∀ p : ℕ,p.Prime → 4+1<p → p∣3345123225599999-2 →
    padicValNat p (3345123225599999-2)≤((Icc 1 (Nat.log p (2*3345123225599999))).filter (fun j => p^j≤2*(3345123225599999%p^j))).card := by
  apply offset 3345123225599999 4 2 [3,26049913,42804023] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_3
      | exact prime_26049913
      | exact prime_42804023
  · decide +kernel

private theorem prime_2347 : Nat.Prime 2347 := by
  apply lucas_data 2347 3 12 [2,3,17,23] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_17
      | exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_4153 : Nat.Prime 4153 := by
  apply lucas_data 4153 5 13 [2,2,2,3,173] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_173
  · decide +kernel
  · decide +kernel

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

private theorem prime_1280567 : Nat.Prime 1280567 := by
  apply lucas_data 1280567 5 21 [2,7,7,73,179] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_73
      | exact prime_179
  · decide +kernel
  · decide +kernel

private theorem row_4_3 : ∀ p : ℕ,p.Prime → 4+1<p → p∣3345123225599999-3 →
    padicValNat p (3345123225599999-3)≤((Icc 1 (Nat.log p (2*3345123225599999))).filter (fun j => p^j≤2*(3345123225599999%p^j))).card := by
  apply offset 3345123225599999 4 3 [2,2,67,2347,4153,1280567] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_67
      | exact prime_2347
      | exact prime_4153
      | exact prime_1280567
  · decide +kernel

private theorem prime_191 : Nat.Prime 191 := by decide +kernel

private theorem prime_1303 : Nat.Prime 1303 := by
  apply lucas_data 1303 6 11 [2,3,7,31] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7
      | exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_211 : Nat.Prime 211 := by decide +kernel

private theorem prime_2111 : Nat.Prime 2111 := by
  apply lucas_data 2111 7 12 [2,5,211] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_211
  · decide +kernel
  · decide +kernel

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

private theorem prime_8269 : Nat.Prime 8269 := by
  apply lucas_data 8269 2 14 [2,2,3,13,53] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_13
      | exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_181919 : Nat.Prime 181919 := by
  apply lucas_data 181919 11 18 [2,11,8269] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_11
      | exact prime_8269
  · decide +kernel
  · decide +kernel

private theorem row_4_4 : ∀ p : ℕ,p.Prime → 4+1<p → p∣3345123225599999-4 →
    padicValNat p (3345123225599999-4)≤((Icc 1 (Nat.log p (2*3345123225599999))).filter (fun j => p^j≤2*(3345123225599999%p^j))).card := by
  apply offset 3345123225599999 4 4 [5,7,191,1303,2111,181919] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_5
      | exact prime_7
      | exact prime_191
      | exact prime_1303
      | exact prime_2111
      | exact prime_181919
  · decide +kernel

private theorem witness_4 : ∃ t : ℕ, 0<t ∧
      let n := t * Nat.factorial (4+1)^(4+1)-1
      4<n ∧ ∀ p : ℕ,p.Prime → 4+1<p → ∀ i≤4, p∣n-i →
        padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  refine ⟨134433,by decide,by decide,?_⟩
  intro p hp large i hi dvd
  interval_cases i
  · exact row_4_0 p hp large dvd
  · exact row_4_1 p hp large dvd
  · exact row_4_2 p hp large dvd
  · exact row_4_3 p hp large dvd
  · exact row_4_4 p hp large dvd

private theorem prime_733 : Nat.Prime 733 := by decide +kernel

private theorem prime_158329 : Nat.Prime 158329 := by
  apply lucas_data 158329 13 18 [2,2,2,3,3,3,733] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_733
  · decide +kernel
  · decide +kernel

private theorem prime_661 : Nat.Prime 661 := by decide +kernel

private theorem prime_3967 : Nat.Prime 3967 := by
  apply lucas_data 3967 6 12 [2,3,661] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_661
  · decide +kernel
  · decide +kernel

private theorem prime_277691 : Nat.Prime 277691 := by
  apply lucas_data 277691 6 19 [2,5,7,3967] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_7
      | exact prime_3967
  · decide +kernel
  · decide +kernel

private theorem prime_555383 : Nat.Prime 555383 := by
  apply lucas_data 555383 5 20 [2,277691] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_277691
  · decide +kernel
  · decide +kernel

private theorem prime_839 : Nat.Prime 839 := by decide +kernel

private theorem prime_67121 : Nat.Prime 67121 := by
  apply lucas_data 67121 6 17 [2,2,2,2,5,839] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_839
  · decide +kernel
  · decide +kernel

private theorem prime_134243 : Nat.Prime 134243 := by
  apply lucas_data 134243 2 18 [2,67121] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_67121
  · decide +kernel
  · decide +kernel

private theorem prime_4027291 : Nat.Prime 4027291 := by
  apply lucas_data 4027291 2 22 [2,3,5,134243] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_134243
  · decide +kernel
  · decide +kernel

private theorem prime_483274921 : Nat.Prime 483274921 := by
  apply lucas_data 483274921 7 29 [2,2,2,3,5,4027291] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_4027291
  · decide +kernel
  · decide +kernel

private theorem row_5_0 : ∀ p : ℕ,p.Prime → 5+1<p → p∣9221616202678271999999-0 →
    padicValNat p (9221616202678271999999-0)≤((Icc 1 (Nat.log p (2*9221616202678271999999))).filter (fun j => p^j≤2*(9221616202678271999999%p^j))).card := by
  apply offset 9221616202678271999999 5 0 [7,31,158329,555383,483274921] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_7
      | exact prime_31
      | exact prime_158329
      | exact prime_555383
      | exact prime_483274921
  · decide +kernel

private theorem prime_113 : Nat.Prime 113 := by decide +kernel

private theorem prime_683 : Nat.Prime 683 := by decide +kernel

private theorem prime_4099 : Nat.Prime 4099 := by
  apply lucas_data 4099 2 13 [2,3,683] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_683
  · decide +kernel
  · decide +kernel

private theorem prime_151 : Nat.Prime 151 := by decide +kernel

private theorem prime_97849 : Nat.Prime 97849 := by
  apply lucas_data 97849 13 17 [2,2,2,3,3,3,3,151] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_1049 : Nat.Prime 1049 := by decide +kernel

private theorem prime_12589 : Nat.Prime 12589 := by
  apply lucas_data 12589 2 14 [2,2,3,1049] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_1049
  · decide +kernel
  · decide +kernel

private theorem prime_167 : Nat.Prime 167 := by decide +kernel

private theorem prime_8017 : Nat.Prime 8017 := by
  apply lucas_data 8017 5 13 [2,2,2,2,3,167] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_167
  · decide +kernel
  · decide +kernel

private theorem prime_673429 : Nat.Prime 673429 := by
  apply lucas_data 673429 2 20 [2,2,3,7,8017] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7
      | exact prime_8017
  · decide +kernel
  · decide +kernel

private theorem prime_101733572173 : Nat.Prime 101733572173 := by
  apply lucas_data 101733572173 2 37 [2,2,3,12589,673429] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_12589
      | exact prime_673429
  · decide +kernel
  · decide +kernel

private theorem row_5_1 : ∀ p : ℕ,p.Prime → 5+1<p → p∣9221616202678271999999-1 →
    padicValNat p (9221616202678271999999-1)≤((Icc 1 (Nat.log p (2*9221616202678271999999))).filter (fun j => p^j≤2*(9221616202678271999999%p^j))).card := by
  apply offset 9221616202678271999999 5 1 [2,113,4099,97849,101733572173] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_113
      | exact prime_4099
      | exact prime_97849
      | exact prime_101733572173
  · decide +kernel

private theorem prime_223 : Nat.Prime 223 := by decide +kernel

private theorem prime_1531 : Nat.Prime 1531 := by
  apply lucas_data 1531 2 11 [2,3,3,5,17] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_523 : Nat.Prime 523 := by decide +kernel

private theorem prime_17783 : Nat.Prime 17783 := by
  apply lucas_data 17783 5 15 [2,17,523] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_17
      | exact prime_523
  · decide +kernel
  · decide +kernel

private theorem prime_6295183 : Nat.Prime 6295183 := by
  apply lucas_data 6295183 13 23 [2,3,59,17783] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_59
      | exact prime_17783
  · decide +kernel
  · decide +kernel

private theorem prime_241 : Nat.Prime 241 := by decide +kernel

private theorem prime_277 : Nat.Prime 277 := by decide +kernel

private theorem prime_110015537 : Nat.Prime 110015537 := by
  apply lucas_data 110015537 3 27 [2,2,2,2,103,241,277] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_103
      | exact prime_241
      | exact prime_277
  · decide +kernel
  · decide +kernel

private theorem row_5_2 : ∀ p : ℕ,p.Prime → 5+1<p → p∣9221616202678271999999-2 →
    padicValNat p (9221616202678271999999-2)≤((Icc 1 (Nat.log p (2*9221616202678271999999))).filter (fun j => p^j≤2*(9221616202678271999999%p^j))).card := by
  apply offset 9221616202678271999999 5 2 [3,13,223,1531,6295183,110015537] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_3
      | exact prime_13
      | exact prime_223
      | exact prime_1531
      | exact prime_6295183
      | exact prime_110015537
  · decide +kernel

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_1613 : Nat.Prime 1613 := by
  apply lucas_data 1613 3 11 [2,2,13,31] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_13
      | exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_32261 : Nat.Prime 32261 := by
  apply lucas_data 32261 2 15 [2,2,5,1613] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_1613
  · decide +kernel
  · decide +kernel

private theorem prime_8323339 : Nat.Prime 8323339 := by
  apply lucas_data 8323339 2 23 [2,3,43,32261] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_43
      | exact prime_32261
  · decide +kernel
  · decide +kernel

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

private theorem prime_7309 : Nat.Prime 7309 := by
  apply lucas_data 7309 6 13 [2,2,3,3,7,29] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7
      | exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_13097729 : Nat.Prime 13097729 := by
  apply lucas_data 13097729 3 24 [2,2,2,2,2,2,2,2,7,7309] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_7309
  · decide +kernel
  · decide +kernel

private theorem prime_719 : Nat.Prime 719 := by decide +kernel

private theorem prime_21147229 : Nat.Prime 21147229 := by
  apply lucas_data 21147229 2 25 [2,2,3,3,19,43,719] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_19
      | exact prime_43
      | exact prime_719
  · decide +kernel
  · decide +kernel

private theorem row_5_3 : ∀ p : ℕ,p.Prime → 5+1<p → p∣9221616202678271999999-3 →
    padicValNat p (9221616202678271999999-3)≤((Icc 1 (Nat.log p (2*9221616202678271999999))).filter (fun j => p^j≤2*(9221616202678271999999%p^j))).card := by
  apply offset 9221616202678271999999 5 3 [2,2,8323339,13097729,21147229] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_8323339
      | exact prime_13097729
      | exact prime_21147229
  · decide +kernel

private theorem prime_389 : Nat.Prime 389 := by decide +kernel

private theorem prime_22543 : Nat.Prime 22543 := by
  apply lucas_data 22543 3 15 [2,3,13,17,17] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_13
      | exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_17889223081 : Nat.Prime 17889223081 := by
  apply lucas_data 17889223081 23 35 [2,2,2,3,5,17,389,22543] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_17
      | exact prime_389
      | exact prime_22543
  · decide +kernel
  · decide +kernel

private theorem prime_911 : Nat.Prime 911 := by decide +kernel

private theorem prime_61949 : Nat.Prime 61949 := by
  apply lucas_data 61949 2 16 [2,2,17,911] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_17
      | exact prime_911
  · decide +kernel
  · decide +kernel

private theorem prime_127 : Nat.Prime 127 := by decide +kernel

private theorem prime_118873 : Nat.Prime 118873 := by
  apply lucas_data 118873 5 17 [2,2,2,3,3,13,127] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_13
      | exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_103096888679 : Nat.Prime 103096888679 := by
  apply lucas_data 103096888679 7 37 [2,7,61949,118873] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_61949
      | exact prime_118873
  · decide +kernel
  · decide +kernel

private theorem row_5_4 : ∀ p : ℕ,p.Prime → 5+1<p → p∣9221616202678271999999-4 →
    padicValNat p (9221616202678271999999-4)≤((Icc 1 (Nat.log p (2*9221616202678271999999))).filter (fun j => p^j≤2*(9221616202678271999999%p^j))).card := by
  apply offset 9221616202678271999999 5 4 [5,17889223081,103096888679] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_5
      | exact prime_17889223081
      | exact prime_103096888679
  · decide +kernel

private theorem prime_197 : Nat.Prime 197 := by decide +kernel

private theorem prime_199 : Nat.Prime 199 := by decide +kernel

private theorem prime_13931 : Nat.Prime 13931 := by
  apply lucas_data 13931 2 14 [2,5,7,199] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_7
      | exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_167173 : Nat.Prime 167173 := by
  apply lucas_data 167173 5 18 [2,2,3,13931] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_13931
  · decide +kernel
  · decide +kernel

private theorem prime_1003039 : Nat.Prime 1003039 := by
  apply lucas_data 1003039 3 20 [2,3,167173] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_167173
  · decide +kernel
  · decide +kernel

private theorem prime_4012157 : Nat.Prime 4012157 := by
  apply lucas_data 4012157 2 22 [2,2,1003039] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_1003039
  · decide +kernel
  · decide +kernel

private theorem prime_137 : Nat.Prime 137 := by decide +kernel

private theorem prime_613 : Nat.Prime 613 := by decide +kernel

private theorem prime_6131 : Nat.Prime 6131 := by
  apply lucas_data 6131 2 13 [2,5,613] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_613
  · decide +kernel
  · decide +kernel

private theorem prime_343337 : Nat.Prime 343337 := by
  apply lucas_data 343337 3 19 [2,2,2,7,6131] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_6131
  · decide +kernel
  · decide +kernel

private theorem prime_6114831971 : Nat.Prime 6114831971 := by
  apply lucas_data 6114831971 2 33 [2,5,13,137,343337] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_13
      | exact prime_137
      | exact prime_343337
  · decide +kernel
  · decide +kernel

private theorem prime_36688991827 : Nat.Prime 36688991827 := by
  apply lucas_data 36688991827 3 36 [2,3,6114831971] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_6114831971
  · decide +kernel
  · decide +kernel

private theorem row_5_5 : ∀ p : ℕ,p.Prime → 5+1<p → p∣9221616202678271999999-5 →
    padicValNat p (9221616202678271999999-5)≤((Icc 1 (Nat.log p (2*9221616202678271999999))).filter (fun j => p^j≤2*(9221616202678271999999%p^j))).card := by
  apply offset 9221616202678271999999 5 5 [2,3,53,197,4012157,36688991827] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_53
      | exact prime_197
      | exact prime_4012157
      | exact prime_36688991827
  · decide +kernel

private theorem witness_5 : ∃ t : ℕ, 0<t ∧
      let n := t * Nat.factorial (5+1)^(5+1)-1
      5<n ∧ ∀ p : ℕ,p.Prime → 5+1<p → ∀ i≤5, p∣n-i →
        padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  refine ⟨66193,by decide,by decide,?_⟩
  intro p hp large i hi dvd
  interval_cases i
  · exact row_5_0 p hp large dvd
  · exact row_5_1 p hp large dvd
  · exact row_5_2 p hp large dvd
  · exact row_5_3 p hp large dvd
  · exact row_5_4 p hp large dvd
  · exact row_5_5 p hp large dvd

private theorem prime_2609413 : Nat.Prime 2609413 := by
  apply lucas_data 2609413 2 22 [2,2,3,13,43,389] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_13
      | exact prime_43
      | exact prime_389
  · decide +kernel
  · decide +kernel

private theorem prime_101 : Nat.Prime 101 := by decide +kernel

private theorem prime_5657 : Nat.Prime 5657 := by
  apply lucas_data 5657 3 13 [2,2,2,7,101] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_101
  · decide +kernel
  · decide +kernel

private theorem prime_17423561 : Nat.Prime 17423561 := by
  apply lucas_data 17423561 3 25 [2,2,2,5,7,11,5657] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_7
      | exact prime_11
      | exact prime_5657
  · decide +kernel
  · decide +kernel

private theorem prime_34847123 : Nat.Prime 34847123 := by
  apply lucas_data 34847123 2 26 [2,17423561] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_17423561
  · decide +kernel
  · decide +kernel

private theorem prime_3191 : Nat.Prime 3191 := by
  apply lucas_data 3191 11 12 [2,5,11,29] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_11
      | exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_42061 : Nat.Prime 42061 := by
  apply lucas_data 42061 6 16 [2,2,3,5,701] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_701
  · decide +kernel
  · decide +kernel

private theorem prime_805299907 : Nat.Prime 805299907 := by
  apply lucas_data 805299907 2 30 [2,3,3191,42061] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_3191
      | exact prime_42061
  · decide +kernel
  · decide +kernel

private theorem prime_3221199629 : Nat.Prime 3221199629 := by
  apply lucas_data 3221199629 2 32 [2,2,805299907] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_805299907
  · decide +kernel
  · decide +kernel

private theorem prime_29055220653581 : Nat.Prime 29055220653581 := by
  apply lucas_data 29055220653581 3 45 [2,2,5,11,41,3221199629] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_11
      | exact prime_41
      | exact prime_3221199629
  · decide +kernel
  · decide +kernel

private theorem row_6_0 : ∀ p : ℕ,p.Prime → 6+1<p → p∣94110923542823413701672959999999-0 →
    padicValNat p (94110923542823413701672959999999-0)≤((Icc 1 (Nat.log p (2*94110923542823413701672959999999))).filter (fun j => p^j≤2*(94110923542823413701672959999999%p^j))).card := by
  apply offset 94110923542823413701672959999999 6 0 [179,199,2609413,34847123,29055220653581] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_179
      | exact prime_199
      | exact prime_2609413
      | exact prime_34847123
      | exact prime_29055220653581
  · decide +kernel

private theorem prime_239 : Nat.Prime 239 := by decide +kernel

private theorem prime_307 : Nat.Prime 307 := by decide +kernel

private theorem prime_401 : Nat.Prime 401 := by decide +kernel

private theorem prime_1019 : Nat.Prime 1019 := by decide +kernel

private theorem prime_2039 : Nat.Prime 2039 := by
  apply lucas_data 2039 7 11 [2,1019] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_1019
  · decide +kernel
  · decide +kernel

private theorem prime_4079 : Nat.Prime 4079 := by
  apply lucas_data 4079 11 12 [2,2039] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_2039
  · decide +kernel
  · decide +kernel

private theorem prime_35729 : Nat.Prime 35729 := by
  apply lucas_data 35729 3 16 [2,2,2,2,7,11,29] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_11
      | exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_1109 : Nat.Prime 1109 := by decide +kernel

private theorem prime_7818451 : Nat.Prime 7818451 := by
  apply lucas_data 7818451 7 23 [2,3,5,5,47,1109] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_47
      | exact prime_1109
  · decide +kernel
  · decide +kernel

private theorem prime_1801 : Nat.Prime 1801 := by
  apply lucas_data 1801 11 11 [2,2,2,3,3,5,5] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_4873507 : Nat.Prime 4873507 := by
  apply lucas_data 4873507 2 23 [2,3,11,41,1801] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_11
      | exact prime_41
      | exact prime_1801
  · decide +kernel
  · decide +kernel

private theorem prime_19494029 : Nat.Prime 19494029 := by
  apply lucas_data 19494029 2 25 [2,2,4873507] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_4873507
  · decide +kernel
  · decide +kernel

private theorem prime_350892523 : Nat.Prime 350892523 := by
  apply lucas_data 350892523 2 29 [2,3,3,19494029] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_19494029
  · decide +kernel
  · decide +kernel

private theorem prime_10973743989367493 : Nat.Prime 10973743989367493 := by
  apply lucas_data 10973743989367493 2 54 [2,2,7818451,350892523] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7818451
      | exact prime_350892523
  · decide +kernel
  · decide +kernel

private theorem row_6_1 : ∀ p : ℕ,p.Prime → 6+1<p → p∣94110923542823413701672959999999-1 →
    padicValNat p (94110923542823413701672959999999-1)≤((Icc 1 (Nat.log p (2*94110923542823413701672959999999))).filter (fun j => p^j≤2*(94110923542823413701672959999999%p^j))).card := by
  apply offset 94110923542823413701672959999999 6 1 [2,239,307,401,4079,35729,10973743989367493] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_239
      | exact prime_307
      | exact prime_401
      | exact prime_4079
      | exact prime_35729
      | exact prime_10973743989367493
  · decide +kernel

private theorem prime_1153 : Nat.Prime 1153 := by decide +kernel

private theorem prime_433 : Nat.Prime 433 := by decide +kernel

private theorem prime_5197 : Nat.Prime 5197 := by
  apply lucas_data 5197 7 13 [2,2,3,433] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_433
  · decide +kernel
  · decide +kernel

private theorem prime_280639 : Nat.Prime 280639 := by
  apply lucas_data 280639 6 19 [2,3,3,3,5197] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5197
  · decide +kernel
  · decide +kernel

private theorem prime_102897411907 : Nat.Prime 102897411907 := by
  apply lucas_data 102897411907 2 37 [2,3,53,1153,280639] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_53
      | exact prime_1153
      | exact prime_280639
  · decide +kernel
  · decide +kernel

private theorem prime_14199842843167 : Nat.Prime 14199842843167 := by
  apply lucas_data 14199842843167 3 44 [2,3,23,102897411907] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_23
      | exact prime_102897411907
  · decide +kernel
  · decide +kernel

private theorem prime_271 : Nat.Prime 271 := by decide +kernel

private theorem prime_557 : Nat.Prime 557 := by decide +kernel

private theorem prime_4457 : Nat.Prime 4457 := by
  apply lucas_data 4457 3 13 [2,2,2,557] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_557
  · decide +kernel
  · decide +kernel

private theorem prime_3469 : Nat.Prime 3469 := by
  apply lucas_data 3469 2 12 [2,2,3,17,17] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_416281 : Nat.Prime 416281 := by
  apply lucas_data 416281 11 19 [2,2,2,3,5,3469] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_3469
  · decide +kernel
  · decide +kernel

private theorem prime_177335707 : Nat.Prime 177335707 := by
  apply lucas_data 177335707 3 28 [2,3,71,416281] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_71
      | exact prime_416281
  · decide +kernel
  · decide +kernel

private theorem prime_11566497691412767 : Nat.Prime 11566497691412767 := by
  apply lucas_data 11566497691412767 3 54 [2,3,3,3,271,4457,177335707] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_271
      | exact prime_4457
      | exact prime_177335707
  · decide +kernel
  · decide +kernel

private theorem row_6_2 : ∀ p : ℕ,p.Prime → 6+1<p → p∣94110923542823413701672959999999-2 →
    padicValNat p (94110923542823413701672959999999-2)≤((Icc 1 (Nat.log p (2*94110923542823413701672959999999))).filter (fun j => p^j≤2*(94110923542823413701672959999999%p^j))).card := by
  apply offset 94110923542823413701672959999999 6 2 [3,191,14199842843167,11566497691412767] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_3
      | exact prime_191
      | exact prime_14199842843167
      | exact prime_11566497691412767
  · decide +kernel

private theorem prime_14897 : Nat.Prime 14897 := by
  apply lucas_data 14897 3 14 [2,2,2,2,7,7,19] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_181 : Nat.Prime 181 := by decide +kernel

private theorem prime_22807 : Nat.Prime 22807 := by
  apply lucas_data 22807 3 15 [2,3,3,7,181] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7
      | exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_6294733 : Nat.Prime 6294733 := by
  apply lucas_data 6294733 2 23 [2,2,3,23,22807] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_23
      | exact prime_22807
  · decide +kernel
  · decide +kernel

private theorem prime_12715360661 : Nat.Prime 12715360661 := by
  apply lucas_data 12715360661 2 34 [2,2,5,101,6294733] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_101
      | exact prime_6294733
  · decide +kernel
  · decide +kernel

private theorem prime_3853 : Nat.Prime 3853 := by
  apply lucas_data 3853 2 12 [2,2,3,3,107] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_3264721 : Nat.Prime 3264721 := by
  apply lucas_data 3264721 7 22 [2,2,2,2,3,5,61,223] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_61
      | exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_35397221616583 : Nat.Prime 35397221616583 := by
  apply lucas_data 35397221616583 3 46 [2,3,7,67,3853,3264721] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7
      | exact prime_67
      | exact prime_3853
      | exact prime_3264721
  · decide +kernel
  · decide +kernel

private theorem row_6_3 : ∀ p : ℕ,p.Prime → 6+1<p → p∣94110923542823413701672959999999-3 →
    padicValNat p (94110923542823413701672959999999-3)≤((Icc 1 (Nat.log p (2*94110923542823413701672959999999))).filter (fun j => p^j≤2*(94110923542823413701672959999999%p^j))).card := by
  apply offset 94110923542823413701672959999999 6 3 [2,2,11,11,29,14897,12715360661,35397221616583] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_11
      | exact prime_29
      | exact prime_14897
      | exact prime_12715360661
      | exact prime_35397221616583
  · decide +kernel

private theorem prime_36209 : Nat.Prime 36209 := by
  apply lucas_data 36209 3 16 [2,2,2,2,31,73] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_31
      | exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_2549 : Nat.Prime 2549 := by
  apply lucas_data 2549 2 12 [2,2,7,7,13] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_7
      | exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_20393 : Nat.Prime 20393 := by
  apply lucas_data 20393 3 15 [2,2,2,2549] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_2549
  · decide +kernel
  · decide +kernel

private theorem prime_3466811 : Nat.Prime 3466811 := by
  apply lucas_data 3466811 2 22 [2,5,17,20393] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_17
      | exact prime_20393
  · decide +kernel
  · decide +kernel

private theorem prime_47951 : Nat.Prime 47951 := by
  apply lucas_data 47951 7 16 [2,5,5,7,137] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_7
      | exact prime_137
  · decide +kernel
  · decide +kernel

private theorem prime_863119 : Nat.Prime 863119 := by
  apply lucas_data 863119 6 20 [2,3,3,47951] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_47951
  · decide +kernel
  · decide +kernel

private theorem prime_8631191 : Nat.Prime 8631191 := by
  apply lucas_data 8631191 14 24 [2,5,863119] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_863119
  · decide +kernel
  · decide +kernel

private theorem prime_51787147 : Nat.Prime 51787147 := by
  apply lucas_data 51787147 2 26 [2,3,8631191] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_8631191
  · decide +kernel
  · decide +kernel

private theorem prime_139 : Nat.Prime 139 := by decide +kernel

private theorem prime_11677 : Nat.Prime 11677 := by
  apply lucas_data 11677 2 14 [2,2,3,7,139] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7
      | exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_21013 : Nat.Prime 21013 := by
  apply lucas_data 21013 2 15 [2,2,3,17,103] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_17
      | exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_2453688011 : Nat.Prime 2453688011 := by
  apply lucas_data 2453688011 2 32 [2,5,11677,21013] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_11677
      | exact prime_21013
  · decide +kernel
  · decide +kernel

private theorem prime_1447675926491 : Nat.Prime 1447675926491 := by
  apply lucas_data 1447675926491 2 41 [2,5,59,2453688011] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_59
      | exact prime_2453688011
  · decide +kernel
  · decide +kernel

private theorem prime_2895351852983 : Nat.Prime 2895351852983 := by
  apply lucas_data 2895351852983 5 42 [2,1447675926491] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_1447675926491
  · decide +kernel
  · decide +kernel

private theorem row_6_4 : ∀ p : ℕ,p.Prime → 6+1<p → p∣94110923542823413701672959999999-4 →
    padicValNat p (94110923542823413701672959999999-4)≤((Icc 1 (Nat.log p (2*94110923542823413701672959999999))).filter (fun j => p^j≤2*(94110923542823413701672959999999%p^j))).card := by
  apply offset 94110923542823413701672959999999 6 4 [5,36209,3466811,51787147,2895351852983] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_5
      | exact prime_36209
      | exact prime_3466811
      | exact prime_51787147
      | exact prime_2895351852983
  · decide +kernel

private theorem prime_157 : Nat.Prime 157 := by decide +kernel

private theorem prime_439 : Nat.Prime 439 := by decide +kernel

private theorem prime_7716743 : Nat.Prime 7716743 := by
  apply lucas_data 7716743 5 23 [2,11,17,47,439] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_11
      | exact prime_17
      | exact prime_47
      | exact prime_439
  · decide +kernel
  · decide +kernel

private theorem prime_46300459 : Nat.Prime 46300459 := by
  apply lucas_data 46300459 2 26 [2,3,7716743] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_7716743
  · decide +kernel
  · decide +kernel

private theorem prime_89 : Nat.Prime 89 := by decide +kernel

private theorem prime_106775971 : Nat.Prime 106775971 := by
  apply lucas_data 106775971 7 27 [2,3,5,7,29,89,197] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_7
      | exact prime_29
      | exact prime_89
      | exact prime_197
  · decide +kernel
  · decide +kernel

private theorem prime_367 : Nat.Prime 367 := by decide +kernel

private theorem prime_769 : Nat.Prime 769 := by decide +kernel

private theorem prime_18973 : Nat.Prime 18973 := by
  apply lucas_data 18973 2 15 [2,2,3,3,17,31] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_17
      | exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_1188724969339 : Nat.Prime 1188724969339 := by
  apply lucas_data 1188724969339 2 41 [2,3,37,367,769,18973] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_37
      | exact prime_367
      | exact prime_769
      | exact prime_18973
  · decide +kernel
  · decide +kernel

private theorem row_6_5 : ∀ p : ℕ,p.Prime → 6+1<p → p∣94110923542823413701672959999999-5 →
    padicValNat p (94110923542823413701672959999999-5)≤((Icc 1 (Nat.log p (2*94110923542823413701672959999999))).filter (fun j => p^j≤2*(94110923542823413701672959999999%p^j))).card := by
  apply offset 94110923542823413701672959999999 6 5 [2,3,17,157,46300459,106775971,1188724969339] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_17
      | exact prime_157
      | exact prime_46300459
      | exact prime_106775971
      | exact prime_1188724969339
  · decide +kernel

private theorem prime_1741 : Nat.Prime 1741 := by
  apply lucas_data 1741 2 11 [2,2,3,5,29] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_14713 : Nat.Prime 14713 := by
  apply lucas_data 14713 5 14 [2,2,2,3,613] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_613
  · decide +kernel
  · decide +kernel

private theorem prime_570079 : Nat.Prime 570079 := by
  apply lucas_data 570079 3 20 [2,3,3,3,3,3,3,17,23] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_17
      | exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_4751 : Nat.Prime 4751 := by
  apply lucas_data 4751 19 13 [2,5,5,5,19] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_5
      | exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_123527 : Nat.Prime 123527 := by
  apply lucas_data 123527 5 17 [2,13,4751] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_13
      | exact prime_4751
  · decide +kernel
  · decide +kernel

private theorem prime_16552619 : Nat.Prime 16552619 := by
  apply lucas_data 16552619 2 24 [2,67,123527] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_67
      | exact prime_123527
  · decide +kernel
  · decide +kernel

private theorem prime_1489735711 : Nat.Prime 1489735711 := by
  apply lucas_data 1489735711 6 31 [2,3,3,5,16552619] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_5
      | exact prime_16552619
  · decide +kernel
  · decide +kernel

private theorem prime_8938414267 : Nat.Prime 8938414267 := by
  apply lucas_data 8938414267 2 34 [2,3,1489735711] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_1489735711
  · decide +kernel
  · decide +kernel

private theorem prime_287352141855517 : Nat.Prime 287352141855517 := by
  apply lucas_data 287352141855517 2 49 [2,2,3,3,19,47,8938414267] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_19
      | exact prime_47
      | exact prime_8938414267
  · decide +kernel
  · decide +kernel

private theorem prime_10344677106798613 : Nat.Prime 10344677106798613 := by
  apply lucas_data 10344677106798613 5 54 [2,2,3,3,287352141855517] (by decide) (by decide) (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_2
      | exact prime_3
      | exact prime_287352141855517
  · decide +kernel
  · decide +kernel

private theorem row_6_6 : ∀ p : ℕ,p.Prime → 6+1<p → p∣94110923542823413701672959999999-6 →
    padicValNat p (94110923542823413701672959999999-6)≤((Icc 1 (Nat.log p (2*94110923542823413701672959999999))).filter (fun j => p^j≤2*(94110923542823413701672959999999%p^j))).card := by
  apply offset 94110923542823413701672959999999 6 6 [7,89,1741,14713,570079,10344677106798613] (by decide)
  ·
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact prime_7
      | exact prime_89
      | exact prime_1741
      | exact prime_14713
      | exact prime_570079
      | exact prime_10344677106798613
  · decide +kernel

private theorem witness_6 : ∃ t : ℕ, 0<t ∧
      let n := t * Nat.factorial (6+1)^(6+1)-1
      6<n ∧ ∀ p : ℕ,p.Prime → 6+1<p → ∀ i≤6, p∣n-i →
        padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  refine ⟨1139269,by decide,by decide,?_⟩
  intro p hp large i hi dvd
  interval_cases i
  · exact row_6_0 p hp large dvd
  · exact row_6_1 p hp large dvd
  · exact row_6_2 p hp large dvd
  · exact row_6_3 p hp large dvd
  · exact row_6_4 p hp large dvd
  · exact row_6_5 p hp large dvd
  · exact row_6_6 p hp large dvd

theorem finite_witnesses (k : ℕ) (hk : k≤6) : ∃ t : ℕ, 0<t ∧
      let n := t * Nat.factorial (k+1)^(k+1)-1
      k<n ∧ ∀ p : ℕ,p.Prime → k+1<p → ∀ i≤k, p∣n-i →
        padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  interval_cases k
  · exact witness_0
  · exact witness_1
  · exact witness_2
  · exact witness_3
  · exact witness_4
  · exact witness_5
  · exact witness_6

end Erdos396Finite
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1.H1 := Erdos396Finite.finite_witnesses
