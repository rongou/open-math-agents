import OMAReductions.R_oeis_a257534_R2
import Mathlib

/-! The leading and trailing decimal tests are adapted from @Deldor14’s December 5
desk certificates #1412462, #1412774 and #1413956. The two-ended finite test
treats eleven through twenty digits. It uses the parent’s place and units lemmas. -/
namespace OMA.R_oeis_a257534_R2_H1_R1
open OMA.S_oeis_a257534 OMA.R_oeis_a257534_R2


private theorem digit_formula (r d j : ℕ) :
    (r+10^(j+1)*d)^2/10^(j+1)%10 = ((r^2/10^(j+1))%10+2*(r%10)*d)%10 := by
  let M := 10^(j+1)
  have hp : 0<M := by positivity
  change (r+M*d)^2/M%10 = (r^2/M%10+2*(r%10)*d)%10
  rw [show (r+M*d)^2=r^2+(2*r*d+M*d^2)*M by ring,Nat.add_mul_div_right _ _ hp]
  simp [M,pow_succ,Nat.add_mod,Nat.mul_mod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The two small exceptions and 74 exhaust the finite window. Every larger
solution has one of eighteen leading six-digit blocks. -/
theorem classify_or_leading : ∀ n : ℕ, ∀ t : List ℕ,
    Nat.digits 10 n = t ++ [7] → P1 n → P1 (n^2) →
    (n=74 ∨ n=74476 ∨ n=74474476) ∨
    (10^20 ≤ n ∧ ∃ k : ℕ, n/10^k ∈ ([744677, 744744, 744745, 744746, 744757, 744764, 744765, 744766, 744767, 746644, 746755, 746756, 746757, 746764, 746765, 746775, 746776, 746777] : List ℕ)) := by
  let ds : List ℕ := [4,5,6,7]
  let admissible (r c : ℕ) := ds.filter fun d =>
    let e := (c+2*r*d)%10
    4≤e && e≤7

  let liftDigits (j r : ℕ) :=
    (admissible (r%10) (r^2/10^(j+1)%10)).map fun d => r+10^(j+1)*d

  let suffixes : ℕ → List ℕ :=
    Nat.rec [4,6] (fun j parents => parents.flatMap (liftDigits j))

  have covers {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) (j : ℕ) (size : 10^j≤n) :
      n%10^(j+1) ∈ suffixes j := by
    induction j with
    | zero =>
      have h := (units hr hs).1
      simpa [suffixes] using h
    | succ j ih =>
      let M := 10^(j+1)
      let r := n%M
      let d := n/M%10
      have small : 10^j≤n := (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)).trans size
      have old := ih small
      have extend : n%(M*10)=r+M*d := Nat.mod_mul
      have sub : (r+M*d)^2/M%10 = n^2/M%10 := by
        rw [←extend,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
        exact congrArg (· / M) ((Nat.mod_modEq n (M*10)).pow 2)
      have g := hr.1 _ (at_place size)
      have gd : d ∈ ds := by change n/M%10∈[4,5,6,7]; simp only [List.mem_cons,List.not_mem_nil,or_false]; dsimp [M]; omega
      have v := hs.1 _ (at_place (size.trans (Nat.le_self_pow (by decide) _)))
      have eql : ((r^2/M)%10+2*(r%10)*d)%10=n^2/M%10 := (digit_formula r d j).symm.trans sub
      apply List.mem_flatMap.mpr
      refine ⟨r,old,List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨gd,?_⟩,?_⟩⟩
      · simp only [Bool.and_eq_true,decide_eq_true_eq]; rw [eql]; exact v
      · exact extend.symm

  let known (r : ℕ) : Prop := r=74 ∨ r=74476 ∨ r=74474476

  have bounded_from_table (K : ℕ)
      (table : ∀ j ∈ List.range K, ∀ n ∈ suffixes j, P1 n → P1 (n^2) → known n)
      {n : ℕ} (size : n <10^K) (h : P1 n) (hs : P1 (n^2)) : known n := by
    have pos : n≠0 := by rintro rfl; simpa [P1] using h
    let j := Nat.log 10 n
    have lo : 10^j≤n := Nat.pow_log_le_self _ pos
    have hi : n<10^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
    have idx : j<K := by
      by_contra! contra
      exact (Nat.not_le_of_lt size) ((Nat.pow_le_pow_right (by decide) contra).trans lo)
    exact table j (List.mem_range.mpr idx) n (by simpa only [Nat.mod_eq_of_lt hi] using covers h hs j lo) h hs

  have smallTable : ∀ j ∈ List.range 10, ∀ n ∈ suffixes j, P1 n → P1 (n^2) → known n := by
    dsimp only [suffixes,liftDigits,admissible,ds,known,P1]
    decide +kernel

  let allowed (n : ℕ) := ∀ d ∈ Nat.digits 10 n, 4≤d ∧ d≤7
  letI (n : ℕ) : Decidable (allowed n) := by unfold allowed; infer_instance
  have keep_quotient {n : ℕ} (h : allowed n) (k : ℕ) : allowed (n/10^k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      by_cases zero : n/10^k=0
      · simp [zero,allowed]
      · intro d hd
        apply ih d
        rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) zero]
        exact List.mem_cons_of_mem _ hd

  let possible (a h : ℕ) :=
    let low := a^2/10^h
    let high := ((a+1)^2-1)/10^h
    (List.range (high+1-low)).any fun i => decide (allowed (low+i))

  have square_possible (n k h : ℕ) (g : allowed (n^2)) : possible (n/10^k) h = true := by
    let T := 10^k
    let a := n/T
    let X := n^2/T^2
    have tpos : 0<T := by positivity
    have lo : a*T ≤ n := Nat.div_mul_le_self n T
    have hi : n < (a+1)*T := by simpa [a,Nat.mul_comm] using Nat.lt_mul_div_succ n tpos
    have xl : a^2≤X := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa only [←mul_pow] using Nat.pow_le_pow_left lo 2)
    have xh : X<(a+1)^2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [←mul_pow] using Nat.pow_lt_pow_left hi (by decide : (2:ℕ)≠0))
    have lower : a^2/10^h ≤ X/10^h := Nat.div_le_div_right xl
    have upper : X/10^h ≤ ((a+1)^2-1)/10^h := Nat.div_le_div_right (show X≤(a+1)^2-1 by omega)
    have good : allowed (X/10^h) := by
      have H := keep_quotient (keep_quotient g (k*2)) h
      simpa only [X,T,pow_mul] using H
    change (List.range (_+1-_)).any _ = true
    apply List.any_eq_true.mpr
    refine ⟨X/10^h - a^2/10^h, List.mem_range.mpr (by dsimp only [a,T] at *; omega),?_⟩
    apply decide_eq_true
    change allowed (a^2/10^h+(X/10^h-a^2/10^h))
    rwa [Nat.add_sub_of_le lower]

  let prefixes : ℕ → List ℕ := Nat.rec [7] (fun j parents =>
    parents.flatMap fun a => ([4,5,6,7].map fun d => 10*a+d).filter fun b => possible b (j+2))

  have coversLeading {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) (j k : ℕ) (seven : n/10^(k+j)=7) :
      n/10^k ∈ prefixes j := by
    induction j generalizing k with
    | zero => simpa [prefixes] using seven
    | succ j ih =>
      have step : n/10^((k+1)+j)=7 := by simpa only [show k+1+j=k+(j+1) by omega] using seven
      have parent := ih (k+1) step
      have bound : 10^(k+(j+1)) ≤ n := by
        simpa only [one_mul] using (Nat.le_div_iff_mul_le (by positivity : 0<10^(k+(j+1)))).mp (show 1≤n/10^(k+(j+1)) by omega)
      have small : 10^k ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k (j+1))).trans bound
      have digit := hr.1 _ (at_place small)
      have mem : n/10^k%10∈[4,5,6,7] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
      apply List.mem_flatMap.mpr
      refine ⟨n/10^(k+1),parent,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,?_⟩,square_possible _ _ _ hs.1⟩⟩
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      omega

  have leading6 : prefixes 5 = [744677, 744744, 744745, 744746, 744757, 744764, 744765, 744766, 744767, 746644, 746755, 746756, 746757, 746764, 746765, 746775, 746776, 746777] := by decide +kernel

  -- All lower ten-digit blocks in the suffix tree are paired with the surviving
  -- upper blocks. A bad digit between positions 10 and 23 rules out every pair.
  have separated : ∀ j ∈ List.range 10, ∀ h ∈ prefixes j, ∀ r ∈ suffixes 9,
      let sq := (h*10^10+r)^2
      ∃ i ∈ List.range 14, 10^(10+i) ≤ sq ∧
        (sq/10^(10+i)%10 < 4 ∨ 7 < sq/10^(10+i)%10) := by
    decide +kernel

  intro n t split hr hs
  have div7 : n/10^t.length=7 := by
    rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2≤10),split,List.drop_left]
    decide
  have width_lo : 10^t.length ≤ n := by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le (by positivity : 0<(10:ℕ)^t.length)).mp
      (by omega : 1 ≤ n/10^t.length)
  have width_hi : n<10^(t.length+1) := by
    have bound := Nat.lt_base_pow_length_digits (b:=10) (m:=n) (by decide)
    simpa only [split,List.length_append,List.length_cons,List.length_nil] using bound
  by_cases short : n<10^10
  · exact Or.inl (bounded_from_table 10 smallTable short hr hs)
  have wide : 10 ≤ t.length := by
    by_contra! h
    have u := Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) (show t.length+1≤10 by omega)
    omega
  by_cases medium : n<10^20
  · let j := t.length-10
    have jsmall : j<10 := by
      by_contra! h
      have u := Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) (show 20≤t.length by dsimp [j] at h; omega)
      omega
    have preMem := coversLeading hr hs j 10 (by simpa only [j,Nat.add_sub_of_le wide] using div7)
    have tail := covers hr hs 9 (by omega)
    obtain ⟨i,_,size,bad⟩ := separated j (List.mem_range.mpr jsmall) _ preMem _ tail
    have join : n/10^10*10^10+n%10^10 = n := by simpa only [Nat.mul_comm] using Nat.div_add_mod n (10^10)
    rw [join] at size bad
    have good := hs.1 _ (at_place size)
    omega
  · right
    refine ⟨by omega,t.length-5,?_⟩
    rw [←leading6]
    exact coversLeading hr hs 5 _ (by simpa only [Nat.sub_add_cancel (show 5≤t.length by omega)] using div7)

/-- All remaining candidates in the 744 prefix group. -/
def H1 : Prop := ∀ n k : ℕ, 10^20 ≤ n →
    n/10^k ∈ ([744677, 744744, 744745, 744746, 744757, 744764, 744765, 744766, 744767] : List ℕ) →
    P1 n → P1 (n^2) → False

/-- All remaining candidates in the 746 prefix group. -/
def H2 : Prop := ∀ n k : ℕ, 10^20 ≤ n →
    n/10^k ∈ ([746644, 746755, 746756, 746757, 746764, 746765, 746775, 746776, 746777] : List ℕ) →
    P1 n → P1 (n^2) → False

theorem main : H1 → H2 → OMA.R_oeis_a257534_R2.H1 := by
  intro hlow hhigh n t split hr hs _ _ tail
  rcases classify_or_leading n t split hr hs with (rfl|a|a) | ⟨large,k,head⟩
  · obtain ⟨i,_,size,e⟩ := tail
    have m := at_place size
    rw [show Nat.digits 10 74=[4,7] by decide] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    omega
  · exact Or.inl a
  · exact Or.inr a
  · have choice : n/10^k ∈ ([744677, 744744, 744745, 744746, 744757, 744764, 744765, 744766, 744767] ++ [746644, 746755, 746756, 746757, 746764, 746765, 746775, 746776, 746777] : List ℕ) := head
    rcases List.mem_append.mp choice with lo|hi
    · exact (hlow n k large lo hr hs).elim
    · exact (hhigh n k large hi hr hs).elim
end OMA.R_oeis_a257534_R2_H1_R1
