import OMAStatements.S_oeis_a299635

/-!
Ported from the merged proof of oeis-a299634 by Robert Leshner (the same statement); only the statement
namespace changes. This proves the three two-sided discrepancy assertions of Clark Kimberling,
A299634, A299635 and A299636 (2018). Table 9 of Kimberling and Moses, Fibonacci Quarterly
57(5), records the minimum-exclusion system. The proof independently derives the
bounded dilation error for its counting function q32. q31 zero of 1+2^(−s)+3^(−s)
would force q9 finite-window integral bound if q32(x)−6x/11 were bounded. The
rational q93 at T=12288 contradicts it. The bit masks and integer checkpoints
are verified against the original minima and the Euler recursions in the kernel.
-/

namespace Complementary
open OMA.S_oeis_a299635

private lemma q0 (m n j : ℕ) : (put m n).testBit j = true ↔ m.testBit j = true ∨ n=j := by
  simp [put,Nat.shiftLeft_eq,Nat.testBit_two_pow]

private lemma q1 (s : Round) (j : ℕ) :
    (occupied s).testBit j = true ↔ s.as.testBit j = true ∨ s.bs.testBit j = true ∨ s.cs.testBit j = true := by
  simp [occupied,or_assoc]

private lemma q2 (mask fuel lo : ℕ) (h : mask.testBit (lo+fuel)=false) :
    lo ≤ scan mask fuel lo ∧ mask.testBit (scan mask fuel lo)=false ∧
      ∀ j, lo ≤ j → j<scan mask fuel lo → mask.testBit j=true := by
  induction fuel generalizing lo with
  | zero => simp only [scan]; exact ⟨le_rfl,by simpa using h,fun _ _ _ ↦ by omega⟩
  | succ f ih =>
    cases h₀ : mask.testBit lo with
    | false => simp [scan,h₀]; omega
    | true =>
      have hh := ih (lo+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
      simp only [scan,h₀,if_true]
      exact ⟨by omega,hh.2.1,fun j hj hk ↦ by
        by_cases h' : j=lo
        · simpa [h'] using h₀
        · exact hh.2.2 j (by omega) hk⟩

private lemma q3 (m lo : ℕ) :
    lo ≤ firstFree m lo ∧ m.testBit (firstFree m lo)=false ∧
      ∀ j, lo ≤ j → j<firstFree m lo → m.testBit j=true := by
  apply q2
  apply Nat.testBit_lt_two_pow
  exact (Nat.lt_log2_self (n := m)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma q4 {m lo j : ℕ} (hle : lo ≤ j) (hj : m.testBit j=false) :
    firstFree m lo ≤ j := by
  by_contra! hn
  have := (q3 m lo).2.2 j hle hn
  simp_all

private structure Good (s : Round) : Prop where
  bpos : 0 < s.b
  apos : 0 < s.a
  aBound : s.a < 2*s.b
  cEq : s.c = s.a+s.b
  aTop : ∀ j, s.as.testBit j=true → j ≤ s.a
  bTop : ∀ j, s.bs.testBit j=true → j ≤ s.b
  cTop : ∀ j, s.cs.testBit j=true → j ≤ s.c
  cSep : ∀ j, s.cs.testBit j=true → s.cs.testBit (j+1)=false
  cover : ∀ j, 0<j → j ≤ s.b → (occupied s).testBit j=true

private theorem q5 : Good (prefixRound 0) := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · intro j hj
    change (2^1:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^2:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^3:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^3:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    subst j; decide
  · intro j hj hl
    change j ≤ 2 at hl; interval_cases j <;> decide

private lemma q6 {s : Round} (hs : Good s) :
    2*s.b ≤ (advance s).a ∧ (advance s).a ≤ 2*s.b+1 ∧ s.b < (advance s).b := by
  let x := 2*s.b
  have ha := (q3 (occupied s) x).1
  have hb := (q3 (put (occupied s) (firstFree (occupied s) x)) (s.b+1)).1
  change x ≤ firstFree (occupied s) x ∧ firstFree (occupied s) x ≤ x+1 ∧ _
  refine ⟨ha,?_,hb⟩
  by_cases h : (occupied s).testBit x=true
  · apply q4 (by omega)
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain h₀|h₀|h₀ := (q1 _ _).1 h
    · have := hs.aTop _ h₀; dsimp [x] at this; have := hs.aBound; omega
    · have := hs.bTop _ h₀; dsimp [x] at this; have := hs.bpos; omega
    obtain h₁|h₁|h₁ := (q1 _ _).1 hh
    · have := hs.aTop _ h₁; dsimp [x] at this; have := hs.aBound; omega
    · have := hs.bTop _ h₁; dsimp [x] at this; omega
    have := hs.cSep _ h₀; simp_all
  · exact (q4 (le_refl x) (Bool.eq_false_iff.mpr h)).trans (by omega)

private lemma q7 {s : Round} (hs : Good s) : Good (advance s) := by
  obtain ⟨ha,ha',hb⟩ := q6 hs
  have hA : s.a < (advance s).a := hs.aBound.trans_le ha
  have hC : s.c+2 ≤ (advance s).c := by
    change s.c+2 ≤ (advance s).a+(advance s).b
    have := hs.cEq; omega
  refine ⟨by omega,by omega,by omega,rfl,?_,?_,?_,?_,?_⟩
  · intro j hj
    obtain h|h := (q0 _ _ _).mp hj
    · exact (hs.aTop _ h).trans hA.le
    · exact le_of_eq h.symm
  · intro j hj
    obtain h|h := (q0 _ _ _).mp hj
    · exact (hs.bTop _ h).trans hb.le
    · exact le_of_eq h.symm
  · intro j hj
    obtain h|h := (q0 _ _ _).mp hj
    · have := hs.cTop _ h; omega
    · exact le_of_eq h.symm
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain h|h := (q0 _ _ _).mp hj <;> obtain h'|h' := (q0 _ _ _).mp hh
    · have := hs.cSep _ h; simp_all
    · change (advance s).c = j+1 at h'
      have := hs.cTop _ h; omega
    · change (advance s).c = j at h
      have := hs.cTop _ h'; omega
    · change (advance s).c = j at h
      change (advance s).c = j+1 at h'
      omega
  · intro j hj hle
    rw [q1]
    change (put s.as (advance s).a).testBit j=true ∨ (put s.bs (advance s).b).testBit j=true ∨ (put s.cs (advance s).c).testBit j=true
    simp only [q0]
    by_cases h₁ : j ≤ s.b
    · have := (q1 s j).1 (hs.cover _ hj h₁); tauto
    by_cases h₂ : j=(advance s).b
    · tauto
    have h := (q3 (put (occupied s) (advance s).a) (s.b+1)).2.2 j (by omega) (by exact lt_of_le_of_ne hle h₂)
    rw [q0,q1] at h
    tauto

private lemma q8 (n : ℕ) : Good (prefixRound n) := by
  induction n with
  | zero => exact q5
  | succ n ih => exact q7 ih

end Complementary


namespace Complementary
open OMA.S_oeis_a299635

private abbrev q9 (n : ℕ) := (prefixRound n).a
private abbrev q10 (n : ℕ) := (prefixRound n).b
private abbrev q11 (n : ℕ) := (prefixRound n).c

private theorem q12 (n : ℕ) : 2*q10 n ≤ q9 (n+1) ∧ q9 (n+1) ≤ 2*q10 n+1 :=
  ⟨(q6 (q8 n)).1,(q6 (q8 n)).2.1⟩
private theorem q13 : StrictMono q10 := strictMono_nat_of_lt_succ (fun n ↦ (q6 (q8 n)).2.2)
private theorem q14 : StrictMono q9 := strictMono_nat_of_lt_succ
  (fun n ↦ (q8 n).aBound.trans_le (q12 n).1)
private theorem q15 : StrictMono q11 := strictMono_nat_of_lt_succ (fun n ↦ by
  have h := q14 (Nat.lt_succ_self n)
  have g := q13 (Nat.lt_succ_self n)
  exact (q8 n).cEq.trans_lt (show q9 n+q10 n < q9 (n+1)+q10 (n+1) from add_lt_add h g))

private theorem q16 (n : ℕ) : 3*q10 n < q11 (n+1) ∧ q11 (n+1) < 3*q10 (n+1) := by
  have h := q12 n
  have hb : q10 n < q10 (n+1) := q13 (Nat.lt_succ_self n)
  change 3*q10 n < q9 (n+1)+q10 (n+1) ∧ q9 (n+1)+q10 (n+1)<3*q10 (n+1)
  omega

private def q17 (s : Round) : Prop := ∀ j,
    ¬(s.as.testBit j=true ∧ s.bs.testBit j=true) ∧
    ¬(s.as.testBit j=true ∧ s.cs.testBit j=true) ∧
    ¬(s.bs.testBit j=true ∧ s.cs.testBit j=true)

private theorem q18 (n : ℕ) : q17 (prefixRound n) := by
  induction n with
  | zero =>
    intro j
    change ¬((2^1 : ℕ).testBit j=true ∧ (2^2 : ℕ).testBit j=true) ∧
      ¬((2^1 : ℕ).testBit j=true ∧ (2^3 : ℕ).testBit j=true) ∧
      ¬((2^2 : ℕ).testBit j=true ∧ (2^3 : ℕ).testBit j=true)
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]; omega
  | succ n ih =>
    let s := prefixRound n
    let t := advance s
    have hga := q3 (occupied s) (2*s.b)
    have hgb := q3 (put (occupied s) t.a) (s.b+1)
    have hA : ¬(occupied s).testBit t.a = true := by simp [t,advance,hga.2.1]
    have hB : ¬(put (occupied s) t.a).testBit t.b = true := by exact Bool.eq_false_iff.mp hgb.2.1
    rw [q0,q1] at hB
    rw [q1] at hA
    have h : Good s := q8 n
    have hg := q6 h
    have hAB : t.a ≠ t.b := fun he ↦ hB (.inr he)
    have hTA : s.a<t.a := h.aBound.trans_le hg.1
    have hTB : s.b<t.b := hg.2.2
    have hcs : s.c < t.c := q15 (Nat.lt_succ_self n)
    have hCA : t.a < t.c := by change t.a<t.a+t.b; omega
    have hCB : t.b < t.c := by change t.b<t.a+t.b; omega
    have hOldC : ¬s.as.testBit t.c=true ∧ ¬s.bs.testBit t.c=true ∧ ¬s.cs.testBit t.c=true := by
      exact ⟨fun e ↦ (by have := h.aTop _ e; omega),fun e ↦ (by have := h.bTop _ e; omega),
        fun e ↦ (by have := h.cTop _ e; omega)⟩
    intro j
    change ¬((put s.as t.a).testBit j=true ∧ (put s.bs t.b).testBit j=true) ∧
      ¬((put s.as t.a).testBit j=true ∧ (put s.cs t.c).testBit j=true) ∧
      ¬((put s.bs t.b).testBit j=true ∧ (put s.cs t.c).testBit j=true)
    simp only [q0]
    have hi := ih j
    change ¬(s.as.testBit j=true ∧ s.bs.testBit j=true) ∧
      ¬(s.as.testBit j=true ∧ s.cs.testBit j=true) ∧
      ¬(s.bs.testBit j=true ∧ s.cs.testBit j=true) at hi
    by_cases e : t.a=j
    · subst j; simp_all +arith; omega
    by_cases e' : t.b=j
    · subst j; simp_all +arith; omega
    by_cases e'' : t.c=j
    · subst j; simp_all +arith
    tauto

private theorem q19 (f mask : Round → ℕ) (h₀ : ∀ j, (mask (prefixRound 0)).testBit j=true ↔ f (prefixRound 0)=j)
    (h₁ : ∀ s j, (mask (advance s)).testBit j=true ↔ (mask s).testBit j=true ∨ f (advance s)=j)
    (n j : ℕ) : (mask (prefixRound n)).testBit j=true ↔ ∃ i ≤ n, f (prefixRound i)=j := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    change (mask (advance (prefixRound n))).testBit j=true ↔ _
    rw [h₁,ih]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n+1,le_rfl,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases hl : i ≤ n
      · exact .inl ⟨i,hl,e⟩
      · have : i=n+1 := by omega
        subst i; exact .inr e

private lemma q20 (n j : ℕ) : (prefixRound n).as.testBit j=true ↔ ∃ i ≤ n, q9 i=j := by
  apply q19 Round.a Round.as
  · intro k
    change (2^1:ℕ).testBit k=true ↔ 1=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ q0 _ _ _

private lemma q21 (n j : ℕ) : (prefixRound n).bs.testBit j=true ↔ ∃ i ≤ n, q10 i=j := by
  apply q19 Round.b Round.bs
  · intro k
    change (2^2:ℕ).testBit k=true ↔ 2=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ q0 _ _ _

private lemma q22 (n j : ℕ) : (prefixRound n).cs.testBit j=true ↔ ∃ i ≤ n, q11 i=j := by
  apply q19 Round.c Round.cs
  · intro k
    change (2^3:ℕ).testBit k=true ↔ 3=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ q0 _ _ _

private lemma q23 {f : ℕ → ℕ} (hf : StrictMono f) (j : ℕ) : j ≤ f j := by
  induction j with
  | zero => omega
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self j)))

private lemma q24 {f : ℕ → ℕ} (hf : StrictMono f) (j : ℕ) :
    (∃ i ≤ j, f i=j) ↔ ∃ i, f i=j := by
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,h⟩; exact ⟨i,h ▸ q23 hf i,h⟩

private lemma q25 (j : ℕ) (hj : 0<j) :
    let q31 := ∃ i, q9 i=j
    let q32 := ∃ i, q10 i=j
    let q33 := ∃ i, q11 i=j
    (q31 ∨ q32 ∨ q33) ∧ ¬(q31 ∧ q32) ∧ ¬(q31 ∧ q33) ∧ ¬(q32 ∧ q33) := by
  have h := (q8 j).cover j hj (q23 q13 j)
  have hh := q18 j j
  change ¬((prefixRound j).as.testBit j=true ∧ (prefixRound j).bs.testBit j=true) ∧
    ¬((prefixRound j).as.testBit j=true ∧ (prefixRound j).cs.testBit j=true) ∧
    ¬((prefixRound j).bs.testBit j=true ∧ (prefixRound j).cs.testBit j=true) at hh
  rw [q1] at h
  simp only [q20,q21,q22,q24 q14,q24 q13,q24 q15] at h hh
  exact ⟨h,hh⟩

end Complementary


namespace Complementary
open OMA.S_oeis_a299635

private noncomputable def q26 (f : ℕ → ℕ) (hf : StrictMono f) (x : ℕ) : ℕ :=
  Nat.find (show ∃ n, x<f n from ⟨x+1, (Nat.lt_succ_self _).trans_le (q23 hf _)⟩)

private lemma q27 {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) : x < f (q26 f hf x) := by
  unfold q26; apply Nat.find_spec (p := fun n ↦ x < f n)
private lemma q28 {f : ℕ → ℕ} (hf : StrictMono f) (x i : ℕ) :
    i < q26 f hf x ↔ f i ≤ x := by
  constructor
  · exact fun h ↦ Nat.le_of_not_gt (Nat.find_min (p := fun n ↦ x < f n) _ h)
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) ((q27 hf x).trans_le (hf.monotone h'))

open Classical in
private lemma q29 {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) :
    q26 f hf (x+1) = q26 f hf x + (if ∃ i, f i=x+1 then 1 else 0) := by
  classical
  have h := q27 hf x
  have h₁ : q26 f hf x ≤ q26 f hf (x+1) := by
    by_contra! H
    have := (q28 hf _ _).1 H
    have hh := q27 hf (x+1)
    omega
  have h₂ : q26 f hf (x+1) ≤ q26 f hf x+1 := by
    by_contra! H
    have := (q28 hf _ _).1 H
    have h' : f (q26 f hf x) < f (q26 f hf x+1) := hf (by omega)
    omega
  split_ifs with he
  · obtain ⟨i,hi⟩ := he
    have l : i < q26 f hf (x+1) := (q28 hf _ _).2 hi.le
    have r : ¬ i < q26 f hf x := fun hn ↦ by have := (q28 hf _ _).1 hn; omega
    omega
  · by_contra! h'
    have l : q26 f hf x < q26 f hf (x+1) := by omega
    have hh := (q28 hf _ _).1 l
    exact he ⟨q26 f hf x,by omega⟩

private theorem q30 {f : ℕ → ℕ} (hf : StrictMono f) (h : 0<f 0) : q26 f hf 0=0 := by
  by_contra! he
  have hh := (q28 hf 0 0).1 (by omega : 0 < q26 f hf 0)
  omega

private noncomputable abbrev q31 := q26 q9 q14
private noncomputable abbrev q32 := q26 q10 q13
private noncomputable abbrev q33 := q26 q11 q15

private theorem q34 (x : ℕ) : q31 x + q32 x + q33 x=x := by
  classical
  induction x with
  | zero => simp only [q31,q32,q33,q30 q14 (by decide),q30 q13 (by decide),q30 q15 (by decide)]
  | succ x ih =>
    have hh := q25 (x+1) (by omega)
    dsimp only at hh
    dsimp only [q31,q32,q33] at ih ⊢
    rw [q29 q14,q29 q13,q29 q15]
    split_ifs <;> first | omega | tauto

private theorem q35 (x : ℕ) : q32 (x/2) ≤ q31 x ∧ q31 x ≤ q32 (x/2)+1 := by
  have hba (i : ℕ) : q9 i ≤ 2*q10 i := (q8 i).aBound.le
  constructor
  · by_contra! hn
    have h := (q28 q13 _ _).1 hn
    have h' := q27 q14 x
    have hh := hba (q31 x)
    change x < q9 (q31 x) at h'
    omega
  · by_contra! hn
    have h := (q28 q14 _ _).1 hn
    have h' := q27 q13 (x/2)
    have hh := (q12 (q32 (x/2))).1
    change x/2 < q10 (q32 (x/2)) at h'
    omega

private theorem q36 (x : ℕ) : q32 (x/3) ≤ q33 x ∧ q33 x ≤ q32 (x/3)+1 := by
  have hbc (i : ℕ) : q11 i ≤ 3*q10 i := by
    cases i with
    | zero => decide
    | succ i => exact (q16 i).2.le
  constructor
  · by_contra! hn
    have h := (q28 q13 _ _).1 hn
    have h' := q27 q15 x
    have hh := hbc (q33 x)
    change x < q11 (q33 x) at h'
    omega
  · by_contra! hn
    have h := (q28 q15 _ _).1 hn
    have h' := q27 q13 (x/3)
    have hh := (q16 (q32 (x/3))).1
    change x/3 < q10 (q32 (x/3)) at h'
    omega

private theorem q37 (x : ℕ) :
    q32 x+q32 (x/2)+q32 (x/3) ≤ x ∧ x ≤ q32 x+q32 (x/2)+q32 (x/3)+2 := by
  have := q34 x; have := q35 x; have := q36 x; omega

end Complementary


namespace Complementary
open OMA.S_oeis_a299635

private noncomputable def q38 (x : ℝ) := (q32 ⌊x⌋₊:ℝ) - 6*x/11

private lemma q39 : Measurable q38 :=
  ((measurable_from_nat (f := fun n ↦ (q32 n:ℝ))).comp Nat.measurable_floor).sub (by fun_prop)

private lemma q40 (x : ℝ) (hx : x<1) : q38 x = -6*x/11 := by
  have h := Nat.floor_eq_zero.mpr hx
  simp [q38,h,q32,q30 q13 (by decide)]; ring

private lemma q41 (x : ℝ) (hx : 0 ≤ x) :
    -3 ≤ q38 x+q38 (x/2)+q38 (x/3) ∧ q38 x+q38 (x/2)+q38 (x/3) ≤ 0 := by
  simp only [q38, Nat.floor_div_ofNat]
  have h := q37 ⌊x⌋₊
  have hl : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le hx
  have hu : x < (⌊x⌋₊:ℝ)+1 := Nat.lt_floor_add_one x
  have h₁ : (q32 ⌊x⌋₊:ℝ)+q32 (⌊x⌋₊/2)+q32 (⌊x⌋₊/3) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast h.1
  have h₂ : (⌊x⌋₊:ℝ) ≤ (q32 ⌊x⌋₊:ℝ)+q32 (⌊x⌋₊/2)+q32 (⌊x⌋₊/3)+2 := by exact_mod_cast h.2
  constructor <;> linarith

private theorem q42 (hu : ¬∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |q38 x| ≤ M) :
    (∀ K : ℤ, ∃ n : ℕ, 6*(q10 n:ℤ)-11*n < -K) ∧
    (∀ K : ℤ, ∃ n : ℕ, K < 6*(q10 n:ℤ)-11*n) := by
  constructor
  · intro K; by_contra! hb
    have ub (x : ℝ) (hx : 0 ≤ x) : q38 x ≤ |(K:ℝ)/11|+1 := by
      let j := q32 ⌊x⌋₊
      by_cases hj : j=0
      · unfold q38; change (j:ℝ)-6*x/11 ≤ _
        rw [hj]; norm_num; linarith [abs_nonneg ((K:ℝ)/11)]
      have hle : q10 (j-1) ≤ ⌊x⌋₊ := (q28 q13 _ _).1 (by change j-1<j; omega)
      have h := hb (j-1)
      have hb' : -(K:ℝ) ≤ 6*(q10 (j-1):ℝ)-11*((j-1:ℕ):ℝ) := by exact_mod_cast h
      have hle' : (q10 (j-1):ℝ) ≤ x := (by exact_mod_cast hle : (q10 (j-1):ℝ) ≤ (⌊x⌋₊:ℝ)).trans (Nat.floor_le hx)
      rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at hb'
      change (j:ℝ)-6*x/11 ≤ _
      linarith [le_abs_self ((K:ℝ)/11)]
    apply hu
    refine ⟨3+2*(|(K:ℝ)/11|+1),fun x hx ↦ abs_le.mpr ⟨?_,?_⟩⟩
    · have h := (q41 x hx).1
      have h₁ := ub (x/2) (by positivity)
      have h₂ := ub (x/3) (by positivity)
      linarith
    · linarith [ub x hx,abs_nonneg ((K:ℝ)/11)]
  · intro K; by_contra! hb
    have lb (x : ℝ) (hx : 0 ≤ x) : -(K:ℝ)/11-1 ≤ q38 x := by
      let j := q32 ⌊x⌋₊
      have hle : ⌊x⌋₊ < q10 j := q27 q13 _
      have hle' : x < (q10 j:ℝ) := (Nat.floor_lt hx).mp hle
      have hb' : 6*(q10 j:ℝ)-11*(j:ℝ) ≤ (K:ℝ) := by exact_mod_cast hb j
      change _ ≤ (j:ℝ)-6*x/11
      linarith
    apply hu
    refine ⟨3+2*(|-(K:ℝ)/11-1|),fun x hx ↦ abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [lb x hx,neg_abs_le (-(K:ℝ)/11-1),abs_nonneg (-(K:ℝ)/11-1)]
    · have h := (q41 x hx).2
      have h₁ := lb (x/2) (by positivity)
      have h₂ := lb (x/3) (by positivity)
      linarith [neg_abs_le (-(K:ℝ)/11-1)]

end Complementary


namespace Complementary
open MeasureTheory Set

private noncomputable def q43 (q38 : ℝ → ℝ) (T d : ℝ) (s : ℂ) (v : ℝ) : ℂ :=
  (q38 (T*v/d) : ℂ) * (v : ℂ)^(-s-1)

private theorem q44 (q38 : ℝ → ℝ) (T d : ℝ) (s : ℂ) (hd : 0 < d) :
    (∫ v in Ioi d, q43 q38 T d s v) =
      (d : ℂ)^(-s) * ∫ v in Ioi (1 : ℝ), q43 q38 T 1 s v := by
  have scale := integral_comp_mul_left_Ioi' (q43 q38 T d s) 1 hd
  rw [mul_one] at scale
  rw [← scale]
  have point : ∀ v ∈ Ioi (1:ℝ), q43 q38 T d s (d*v) =
      (d:ℂ)^(-s-1) * q43 q38 T 1 s v := by
    intro v hv
    have hv' : 0 ≤ v := by have := mem_Ioi.mp hv; linarith
    simp only [q43, div_one, Complex.ofReal_mul]
    rw [show T*(d*v)/d=T*v by field_simp, Complex.mul_cpow_ofReal_nonneg hd.le hv']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi point, integral_const_mul,
      ← Complex.coe_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  calc
    (d:ℂ) * (d:ℂ)^(-s-1) = (d:ℂ)^((1:ℂ)+(-s-1)) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hd.ne'), Complex.cpow_one]
    _ = _ := by congr 1; ring

/-- q31 bounded discrepancy under dilation forces this finite-window bound at
each zero of the scaling multiplier. Positive tails suffice for the estimate. -/
theorem q45 (q38 : ℝ → ℝ) (T : ℝ) (s : ℂ)
    (hT : 0 < T) (hs : 0 < s.re) (hm : Measurable q38)
    (hQ : ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |q38 x| ≤ M)
    (hH : ∀ x : ℝ, 0 < x → |q38 x + q38 (x/2) + q38 (x/3)| ≤ 3)
    (hz : 1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) = 0) :
    ‖(∫ v in (1:ℝ)..2, (q38 (T*v/2):ℂ)*(v:ℂ)^(-s-1)) +
      (∫ v in (1:ℝ)..3, (q38 (T*v/3):ℂ)*(v:ℂ)^(-s-1))‖ ≤ 3/s.re := by
  obtain ⟨M,hM⟩ := hQ
  have he : (-s-1).re < -1 := by simp; linarith
  have hint (d : ℝ) (hd : 0 < d) : IntegrableOn (q43 q38 T d s) (Ioi (1:ℝ)) := by
    apply (integrableOn_Ioi_cpow_of_lt he (by norm_num : (0:ℝ)<1)).bdd_mul (c:=M)
    · exact (Complex.measurable_ofReal.comp (hm.comp (measurable_const.mul measurable_id |>.div_const d))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
      have hv' : 0 ≤ v := by have := mem_Ioi.mp hv; linarith
      simpa using hM (T*v/d) (div_nonneg (mul_nonneg hT.le hv') hd.le)
  let I (d q9 : ℝ) := ∫ v in Ioi q9, q43 q38 T d s v
  have h2 := q44 q38 T 2 s (by norm_num)
  have h3 := q44 q38 T 3 s (by norm_num)
  change I 2 2 = (2:ℂ)^(-s) * I 1 1 at h2
  change I 3 3 = (3:ℂ)^(-s) * I 1 1 at h3
  have zero : I 1 1 + I 2 2 + I 3 3 = 0 := by
    rw [h2,h3]
    linear_combination (I 1 1) * hz
  change ‖(∫ v in (1:ℝ)..2, q43 q38 T 2 s v) +
    (∫ v in (1:ℝ)..3, q43 q38 T 3 s v)‖ ≤ _
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (hint 2 (by norm_num)) (by norm_num : (1:ℝ)≤2),
      ← intervalIntegral.integral_Ioi_sub_Ioi (hint 3 (by norm_num)) (by norm_num : (1:ℝ)≤3)]
  change ‖(I 2 1-I 2 2)+(I 3 1-I 3 3)‖ ≤ _
  rw [show (I 2 1-I 2 2)+(I 3 1-I 3 3)=I 1 1+I 2 1+I 3 1 by linear_combination -zero]
  dsimp only [I]
  have pair : IntegrableOn (fun v => q43 q38 T 1 s v + q43 q38 T 2 s v) (Ioi (1:ℝ)) :=
    (hint 1 (by norm_num)).add (hint 2 (by norm_num))
  rw [← integral_add (hint 1 (by norm_num)) (hint 2 (by norm_num)), ← integral_add pair (hint 3 (by norm_num))]
  calc
    _ ≤ ∫ v in Ioi (1:ℝ), 3*v^(-s.re-1) := by
      apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) (by norm_num : (0:ℝ)<1)).const_mul 3)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
      have hv' : 0 < v := by have := mem_Ioi.mp hv; linarith
      simp only [q43, div_one, ← add_mul, ← Complex.ofReal_add, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hv',
        Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (hH _ (mul_pos hT hv')) (Real.rpow_nonneg hv'.le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) (by norm_num : (0:ℝ)<1)]
      simp; ring

end Complementary


namespace Complementary
open Complex Finset

private abbrev q46 := ℚ × ℚ
private def q47 (u : q46) : ℂ := ⟨u.1,u.2⟩
private def q48 (u v : q46) : q46 := (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
private def q49 (u : q46) : ℕ → q46 × q46
  | 0 => ((1,0),(0,0))
  | n+1 =>
    let (y,s) := q49 u n
    let v := q48 y u
    ((v.1/(n+1),v.2/(n+1)),(s.1+y.1,s.2+y.2))

private lemma q50 (u : q46) (n : ℕ) :
    q47 (q49 u n).1=(q47 u)^n/n.factorial ∧
    q47 (q49 u n).2=∑ i ∈ range n, (q47 u)^i/i.factorial := by
  induction n with
  | zero => constructor <;> apply Complex.ext <;> norm_num [q49,q47]
  | succ n ih =>
    obtain ⟨hp,hs⟩ := ih
    have hm : q47 (q49 u (n+1)).1 = q47 ((q49 u n).1) * q47 u / (n+1) := by
      rw [show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by simp]
      apply Complex.ext
      · rw [Complex.div_natCast_re,Complex.mul_re]; dsimp [q49,q47,q48]; push_cast; ring
      · rw [Complex.div_natCast_im,Complex.mul_im]; dsimp [q49,q47,q48]; push_cast; ring
    have ha : q47 (q49 u (n+1)).2 = q47 ((q49 u n).2) + q47 ((q49 u n).1) := by
      apply Complex.ext <;> simp [q49,q47]
    rw [hm,ha,hp,hs,Finset.sum_range_succ,pow_succ,Nat.factorial_succ]
    push_cast
    constructor
    · field_simp
    · rfl

private noncomputable def q51 : ℂ := 0.73323483 + 13.97439287*I
private def q52 (l m : ℚ) : q46 := (-(73323483/100000000)*l, -(1397439287/100000000)*l + m*(3141592654/1000000000))
private def q53 := q52 (693147181/1000000000) 3
private def q54 := q52 (1098612289/1000000000) 5
private noncomputable def q55 : ℝ := 693147181/1000000000
private noncomputable def q56 : ℝ := 1098612289/1000000000

private lemma q57 : q51.re=0.73323483 ∧ q51.im=13.97439287 := by norm_num [q51,Complex.mul_re,Complex.mul_im]
private lemma q58 : ‖q51‖ ≤ 15 := (norm_le_abs_re_add_abs_im _).trans (by rw [q57.1,q57.2]; norm_num)

private lemma q59 (u : q46) (h : |u.1| + |u.2| ≤ 2) : ‖q47 u‖ ≤ 2 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  change |(u.1:ℝ)|+|(u.2:ℝ)| ≤ 2
  exact_mod_cast h

private lemma q60 (u : q46) (hu : |u.1|+|u.2| ≤ 2) :
    ‖exp (q47 u)-q47 (q49 u 16).2‖ ≤ 1/100000000 := by
  rw [(q50 u 16).2]
  have h := q59 u hu
  have hh := Complex.exp_bound' (x := q47 u) (n := 16) (by norm_num; linarith)
  apply hh.trans
  have ht := pow_le_pow_left₀ (norm_nonneg _) h 16
  norm_num [Nat.factorial] at *; linarith

private lemma q61 :
    ‖1 - q47 (q49 q53 16).2 - q47 (q49 q54 16).2‖ ≤ 1/100000000 := by
  have h : |1-((q49 q53 16).2).1-((q49 q54 16).2).1| +
      |0-((q49 q53 16).2).2-((q49 q54 16).2).2| ≤ 1/100000000 := by decide +kernel
  apply (norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,q47]
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  linarith

private lemma q62 (l l' : ℝ) (m : ℕ) (u : q46)
    (hu : q47 u = -l' * q51 + m * ((3141592654/1000000000 : ℂ)*I))
    (hl : |l-l'| ≤ 1/1000000000) (hm : m≤5) :
    ‖(- (l:ℂ) * q51 + m * ((Real.pi:ℂ)*I)) - q47 u‖ ≤ 1/40000000 := by
  have hp : |Real.pi - 3141592654/1000000000| ≤ 1/1000000000 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  have H : (- (l:ℂ)*q51 + m*((Real.pi:ℂ)*I)) - q47 u =
      -((l-l':ℝ):ℂ)*q51 + (m:ℂ)*((↑(Real.pi-3141592654/1000000000):ℂ)*I) := by
    rw [hu]; push_cast; ring
  rw [H]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,Complex.norm_I,mul_one]
  have hm' : (m:ℝ) ≤ 5 := by exact_mod_cast hm
  nlinarith [mul_le_mul hl q58 (norm_nonneg q51) (by norm_num : (0:ℝ) ≤ 1/1000000000),
    mul_le_mul hm' hp (abs_nonneg (Real.pi-3141592654/1000000000)) (by norm_num : (0:ℝ) ≤ 5)]

private noncomputable def q63 (l : ℝ) (z : ℂ) := exp (-(l:ℂ)*z)

private lemma q64 (l : ℝ) (m : ℕ) (u : q46) (oddM : (-1:ℂ)^m = -1)
    (hu : |u.1| + |u.2| ≤ 2) (hre : u.1 ≤ 0)
    (h : ‖(-(l:ℂ)*q51 + m*((Real.pi:ℂ)*I)) - q47 u‖ ≤ 1/40000000) :
    ‖q63 l q51 + q47 (q49 u 16).2‖ ≤ 1/10000000 := by
  let d := (-(l:ℂ)*q51 + m*((Real.pi:ℂ)*I))-q47 u
  have hd : ‖d‖ ≤ 1/40000000 := h
  have he : ‖exp (q47 u)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]; change (u.1:ℝ) ≤ 0; exact_mod_cast hre
  have he' := Complex.norm_exp_sub_one_le (x := d) (by linarith)
  have hident : exp (q47 u)*exp d = - q63 l q51 := by
    rw [← Complex.exp_add,show q47 u+d=-(l:ℂ)*q51+m*((Real.pi:ℂ)*I) by dsimp[d];ring,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,oddM,q63,mul_neg_one]
  have heq : q63 l q51 + q47 (q49 u 16).2 =
      -(exp (q47 u)*(exp d-1)) -(exp (q47 u)-q47 (q49 u 16).2) := by
    rw [mul_sub,hident]; ring
  rw [heq]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_mul]
  have hh := q60 u hu
  nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (exp d-1))]

private noncomputable def q65 (z : ℂ) : ℂ := 1+q63 (Real.log 2) z+q63 (Real.log 3) z

private lemma q66 : ‖q65 q51‖ ≤ 1/1000000 := by
  have h₂ := q64 (Real.log 2) 3 q53 (by norm_num) (by decide +kernel) (by decide +kernel) (by
    apply q62 (Real.log 2) q55 3 q53
    · apply Complex.ext <;> norm_num [q47,q53,q52,q55,q51,Complex.mul_re,Complex.mul_im]
    · rw [abs_le]; dsimp [q55]; constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
    · decide)
  have h₃ := q64 (Real.log 3) 5 q54 (by norm_num) (by decide +kernel) (by decide +kernel) (by
    apply q62 (Real.log 3) q56 5 q54
    · apply Complex.ext <;> norm_num [q47,q54,q52,q56,q51,Complex.mul_re,Complex.mul_im]
    · rw [abs_le]; dsimp [q56]; constructor <;> linarith [Real.log_three_lt_d9,Real.log_three_gt_d9]
    · decide)
  rw [show q65 q51 = (1-q47 (q49 q53 16).2-q47 (q49 q54 16).2) +
    (q63 (Real.log 2) q51+q47 (q49 q53 16).2)+(q63 (Real.log 3) q51+q47 (q49 q54 16).2) by unfold q65; ring]
  apply (norm_add_le _ _).trans
  have hsum := norm_add_le (1-q47 (q49 q53 16).2-q47 (q49 q54 16).2) (q63 (Real.log 2) q51+q47 (q49 q53 16).2)
  linarith [q61]

private lemma q67 {l : ℝ} (hl : 0 ≤ l) : ‖q63 l q51‖ ≤ 1 := by
  rw [q63,Complex.norm_exp,Real.exp_le_one_iff]
  simp [Complex.neg_re,Complex.mul_re,q57.1]
  positivity

private noncomputable def q68 : ℂ :=
  -(Real.log 2:ℂ)*q63 (Real.log 2) q51 - (Real.log 3:ℂ)*q63 (Real.log 3) q51

private lemma q69 : 1/2 ≤ ‖q68‖ := by
  have iden : (Real.log 3:ℂ) = q68 + (Real.log 3:ℂ)*q65 q51 -
      ((Real.log 3:ℂ)-(Real.log 2:ℂ))*q63 (Real.log 2) q51 := by
    dsimp [q68,q65]; ring
  have h := norm_sub_le (q68 + (Real.log 3:ℂ)*q65 q51) (((Real.log 3:ℂ)-(Real.log 2:ℂ))*q63 (Real.log 2) q51)
  rw [← iden] at h
  have h' := norm_add_le q68 ((Real.log 3:ℂ)*q65 q51)
  have q31 := Real.log_two_gt_d9; have q32 := Real.log_three_gt_d9
  have D := Real.log_three_lt_d9; have E := Real.log_two_lt_d9
  have hp := q67 (l := Real.log 2) (by linarith)
  simp only [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ Real.log 3 by linarith),
    abs_of_nonneg (show 0 ≤ Real.log 3-Real.log 2 by linarith)] at h h'
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ Real.log 3-Real.log 2 by linarith),
    mul_le_mul_of_nonneg_left q66 (show 0 ≤ Real.log 3 by linarith)]

private lemma q70 (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2) (h : ℂ)
    (hh : ‖h‖ = 1/100000) :
    ‖q63 l (q51+h) - q63 l q51 - (-(l:ℂ)*q63 l q51)*h‖ ≤ (2/100000)^2 := by
  let q : ℂ := -(l:ℂ)*h
  have hq : ‖q‖ ≤ 2/100000 := by
    dsimp [q]; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,hh]; linarith
  have e := Complex.norm_exp_sub_one_sub_id_le (x := q) (by linarith)
  have iden : q63 l (q51+h) - q63 l q51 - (-(l:ℂ)*q63 l q51)*h =
      q63 l q51 * (Complex.exp q-1-q) := by dsimp [q63,q]; rw [mul_add,Complex.exp_add]; ring
  rw [iden,norm_mul]
  apply (mul_le_mul_of_nonneg_right (q67 hl) (norm_nonneg _)).trans
  rw [one_mul]
  exact e.trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)

private lemma q71 {z : ℂ} (hz : ‖z-q51‖ = 1/100000) : 1/500000 ≤ ‖q65 z‖ := by
  let h := z-q51
  let e (l : ℝ) := q63 l (q51+h)-q63 l q51-(-(l:ℂ)*q63 l q51)*h
  have h₂ : ‖e (Real.log 2)‖ ≤ (2/100000)^2 := q70 _ (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9]) h hz
  have h₃ : ‖e (Real.log 3)‖ ≤ (2/100000)^2 := q70 _ (by linarith [Real.log_three_gt_d9]) (by linarith [Real.log_three_lt_d9]) h hz
  have iden : q68 * h = q65 z - (q65 q51 + e (Real.log 2) + e (Real.log 3)) := by
    dsimp [q68,e,h,q65]; rw [show q51+(z-q51)=z by ring]; ring
  have hn := norm_sub_le (q65 z) (q65 q51 + e (Real.log 2) + e (Real.log 3))
  rw [← iden,norm_mul,show ‖h‖=1/100000 from hz] at hn
  linarith [q69,q66,norm_add_le (q65 q51) (e (Real.log 2)),
    norm_add_le (q65 q51 + e (Real.log 2)) (e (Real.log 3))]

private theorem q72 : ∃ s : ℂ,
    ‖s-(0.73323483+13.97439287*I)‖ ≤ 1/100000 ∧ 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)=0 := by
  suffices H : ∃ s : ℂ, ‖s-q51‖ ≤ 1/100000 ∧ q65 s=0 by
    obtain ⟨s,hs,hh⟩ := H
    refine ⟨s,hs,?_⟩
    rw [cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),cpow_def_of_ne_zero (by norm_num : (3:ℂ) ≠ 0)]
    have h₂ : Complex.log (2:ℂ) = (Real.log 2:ℂ) := by
      simp
    have h₃ : Complex.log (3:ℂ) = (Real.log 3:ℂ) := by
      simp
    rw [h₂,h₃]
    simpa [q65,q63,mul_neg,neg_mul] using hh
  by_contra! h
  let r : ℝ := 1/100000
  have hr : 0<r := by norm_num [r]
  have hc : ∀ z ∈ closure (Metric.ball q51 r), q65 z ≠ 0 := by
    rw [closure_ball q51 hr.ne']; intro z hz
    exact h z (by simpa [Metric.mem_closedBall,dist_eq_norm,r] using hz)
  have hd : Differentiable ℂ q65 := by unfold q65 q63; fun_prop
  have hi : DifferentiableOn ℂ (fun z ↦ (q65 z)⁻¹) (closure (Metric.ball q51 r)) :=
    hd.differentiableOn.inv hc
  have hmax : ‖(q65 q51)⁻¹‖ ≤ 500000 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hi.diffContOnCl
    · intro z hz
      rw [frontier_ball q51 hr.ne',Metric.mem_sphere,dist_eq_norm] at hz
      have H := q71 hz
      rw [norm_inv,inv_le_comm₀ (by linarith : 0<‖q65 z‖) (by norm_num)]
      linarith
    · exact subset_closure (Metric.mem_ball_self hr)
  have hp := h q51 (by simp)
  rw [norm_inv,inv_le_comm₀ (norm_pos_iff.mpr hp) (by norm_num)] at hmax
  linarith [q66]

end Complementary


namespace Complementary
open Complex

private abbrev q73 : ℤ := 4294967296
private abbrev q74 : ℤ := 100000000
private abbrev q75 : ℤ := 173323483
private abbrev q76 : ℤ := 1397439287
private abbrev q77 := ℤ × ℤ

private noncomputable def q78 (v : q77) : ℂ := ⟨(v.1:ℝ)/q73,(v.2:ℝ)/q73⟩

private def q79 (i : ℕ) (u : q77) : q77 :=
  (u.1-(q75*u.1-q76*u.2)/(q74*i),u.2-(q75*u.2+q76*u.1)/(q74*i))

private theorem q80 (q9 q10 : ℤ) (hb : 0<q10) : |((q9/q10:ℤ):ℝ) - (q9:ℝ)/q10| ≤ 1 := by
  have h := Int.mul_ediv_add_emod q9 q10
  have hn := Int.emod_nonneg q9 (by omega : q10 ≠ 0)
  have hl := Int.emod_lt_of_pos q9 hb
  have h₁ : ((q10:ℝ)*(q9/q10:ℤ)+(q9%q10:ℤ)) = q9 := by exact_mod_cast h
  have h₂ : (0:ℝ) ≤ (q9%q10:ℤ) := by exact_mod_cast hn
  have h₃ : ((q9%q10:ℤ):ℝ)<q10 := by exact_mod_cast hl
  have hb' : 0<(q10:ℝ) := by exact_mod_cast hb
  have hlo : (q9:ℝ)/q10 ≤ (q9/q10:ℤ)+1 := (div_le_iff₀ hb').mpr (by nlinarith)
  have hhi : ((q9/q10:ℤ):ℝ) ≤ (q9:ℝ)/q10 := (le_div_iff₀ hb').mpr (by nlinarith)
  rw [abs_le]; constructor <;> linarith

private lemma q81 (i : ℕ) (hi : 0 < i) (u : q77) :
    ‖q78 (q79 i u)-q78 u*(1-(q51+1)/(i:ℂ))‖ ≤ 2/(q73:ℝ) := by
  let q31 := q75*u.1-q76*u.2
  let q32 := q75*u.2+q76*u.1
  let D := q74*(i:ℤ)
  have hd : 0<D := by dsimp [D,q74]; positivity
  have h₁ := q80 q31 D hd
  have h₂ := q80 q32 D hd
  have ii : (i:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hRe : (q78 (q79 i u)-q78 u*(1-(q51+1)/(i:ℂ))).re =
      -(((q31/D:ℤ):ℝ)-(q31:ℝ)/D)/(q73:ℝ) := by
    simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,q57.1,q57.2]
    dsimp [q78,q79,q31,q32,D]; push_cast; field_simp; ring
  have hIm : (q78 (q79 i u)-q78 u*(1-(q51+1)/(i:ℂ))).im =
      -(((q32/D:ℤ):ℝ)-(q32:ℝ)/D)/(q73:ℝ) := by
    simp only [Complex.sub_re,Complex.mul_im,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,q57.1,q57.2]
    dsimp [q78,q79,q31,q32,D]; push_cast; field_simp; ring
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [hRe,hIm,abs_div,abs_div,abs_neg,abs_neg]
  norm_num [q73] at *; linarith

private noncomputable def q82 (s : ℂ) (x : ℝ) := (x:ℂ)^(-s-1)
private lemma q83 (s : ℂ) : q82 s 1=1 := by simp [q82]

private lemma q84 (s : ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    q82 s (x*y)=q82 s x*q82 s y := by
  unfold q82
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hx hy]

private lemma q85 {s : ℂ} (hs : 0<s.re) {v : ℝ} (hv : 1 ≤ v) : ‖q82 s v‖ ≤ 1 := by
  rw [q82,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hv (by simp; linarith)

private lemma q86 (s : ℂ) (hs : ‖s+1‖ ≤ 16) (x : ℝ) (hx : 0≤x) (hx' : x ≤ 1/4096) :
    ‖q82 s (1+x)-1‖ ≤ 32*x ∧ ‖q82 s (1+x)-(1-(s+1)*(x:ℂ))‖ ≤ 272*x^2 := by
  let L := Real.log (1+x)
  have hp : 0<1+x := by linarith
  have hlog : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlog' : L ≤ x := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos hp]
  have hlog'' : x-L ≤ x^2 := by
    have h := Real.le_log_one_add_of_nonneg hx
    rw [div_le_iff₀ (by linarith : 0<x+2)] at h
    dsimp [L] at *
    nlinarith [mul_le_mul_of_nonneg_right hlog' hx,sq_nonneg x]
  let w : ℂ := -(s+1)*(L:ℂ)
  have hw : ‖w‖ ≤ 16*x := by
    dsimp [w]; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    exact mul_le_mul hs hlog' hlog (by norm_num)
  have he : q82 s (1+x) = Complex.exp w := by
    rw [q82,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [← Complex.ofReal_log hp.le]
    congr 1; dsimp [w,L]; ring
  rw [he]
  refine ⟨(Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith),?_⟩
  have H := Complex.norm_exp_sub_one_sub_id_le (x := w) (by linarith)
  have iden : Complex.exp w - (1 - (s+1)*(x:ℂ)) =
      (Complex.exp w-1-w)+(s+1)*((x-L:ℝ):ℂ) := by dsimp [w]; push_cast; ring
  rw [iden]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ x-L)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2,mul_le_mul hs hlog'' (by linarith : 0≤x-L) (by norm_num : (0:ℝ)≤16)]

private lemma q87 (i : ℕ) (hi : 4096 ≤ i) : ‖1-(q51+1)/(i:ℂ)‖ ≤ 1 := by
  have I : (4096:ℝ) ≤ i := by exact_mod_cast hi
  have hn : ‖1-(q51+1)/(i:ℂ)‖^2 = (1-1.73323483/(i:ℝ))^2 + (-13.97439287/(i:ℝ))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,q57.1,q57.2]
    ring
  have h : (1-1.73323483/(i:ℝ))^2+(-13.97439287/(i:ℝ))^2≤1 := by
    have hz : (0:ℝ) < i := by linarith
    field_simp
    nlinarith
  nlinarith [norm_nonneg (1-(q51+1)/(i:ℂ))]

private abbrev q88 (L : ℕ) : ℕ → q77
  | 0 => (q73,0)
  | k+1 => q79 (L+k) (q88 L k)

private lemma q89 {s : ℂ} (hs : ‖s-q51‖ ≤ 1/100000) (L k : ℕ) (hL : 4096≤L) (hk : k≤8192) :
    ‖q78 (q88 L k) - q82 s (((L+k:ℕ):ℝ)/L)‖ ≤ k*(1/60000:ℝ) := by
  have sre : 0<s.re := by
    have := (abs_le.1 ((Complex.abs_re_le_norm (s-q51)).trans hs)).1
    rw [Complex.sub_re,q57.1] at this; linarith
  have sN : ‖s+1‖ ≤ 16 := by
    have hh := norm_add_le (s-q51) (q51+1)
    rw [show s-q51+(q51+1)=s+1 by ring] at hh
    have H := Complex.norm_le_abs_re_add_abs_im (q51+1)
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,q57.1,q57.2] at H
    norm_num at H; linarith
  induction k with
  | zero =>
    simp [q78,show (L:ℝ) ≠ 0 by exact_mod_cast (by omega : L ≠ 0),q83]
    exact sub_self (1:ℂ)
  | succ k ih =>
    let i := L+k
    let u := q78 (q88 L k)
    let v := q82 s ((i:ℝ)/L)
    let t := 1/(i:ℝ)
    have hi : 4096 ≤ i := by dsimp [i]; omega
    have hir : (4096:ℝ) ≤ i := by exact_mod_cast hi
    have hLr : (4096:ℝ) ≤ L := by exact_mod_cast hL
    have tpos : 0 ≤ t := by dsimp [t]; positivity
    have tmax : t ≤ 1/4096 := by dsimp [t]; gcongr
    have v1 : ‖v‖ ≤ 1 := q85 sre ((one_le_div (by linarith)).mpr (by dsimp [i]; push_cast; linarith))
    have wt := (q86 s sN t tpos tmax).2
    have ho := q81 i (by omega) (q88 L k)
    let m := 1-(q51+1)/(i:ℂ)
    have hm : ‖m‖ ≤ 1 := q87 i hi
    have hround : ‖m - (1-(s+1)*(t:ℂ))‖ ≤ 1/100000*t := by
      have iden : m - (1-(s+1)*(t:ℂ))=(s-q51)*(t:ℂ) := by dsimp [m,t]; push_cast; ring
      rw [iden,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg tpos]
      exact mul_le_mul_of_nonneg_right hs tpos
    have he : ‖m-q82 s (1+t)‖ ≤ 1/100000*t+272*t^2 := by
      rw [norm_sub_rev] at wt
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hround wt)
    have Hv : q82 s (((L+(k+1):ℕ):ℝ)/L)=v*q82 s (1+t) := by
      rw [← q84 s (by positivity : 0 ≤ (i:ℝ)/L) (by linarith : 0≤1+t)]
      congr 1; dsimp [t,i]; push_cast; field_simp; ring
    rw [Hv]
    change ‖q78 (q79 i (q88 L k))-v*q82 s (1+t)‖ ≤ _
    have hi0 : ‖u-v‖ ≤ k*(1/60000:ℝ) := ih (by omega)
    have hw : ‖(u-v)*m‖ ≤ k*(1/60000:ℝ) := by
      rw [norm_mul]; simpa only [mul_one] using mul_le_mul hi0 hm (norm_nonneg _) (by positivity)
    have hz : ‖v*(m-q82 s (1+t))‖ ≤ 1/100000*t+272*t^2 := by
      rw [norm_mul]; simpa only [one_mul] using mul_le_mul v1 he (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have eqn : q78 (q79 i (q88 L k))-v*q82 s (1+t) =
      (q78 (q79 i (q88 L k))-u*m)+(u-v)*m+v*(m-q82 s (1+t)) := by ring
    rw [eqn]
    have H := norm_add_le (q78 (q79 i (q88 L k))-u*m) ((u-v)*m)
    have H' := norm_add_le ((q78 (q79 i (q88 L k))-u*m)+(u-v)*m) (v*(m-q82 s (1+t)))
    change ‖q78 (q79 i (q88 L k))-u*m‖ ≤ _ at ho
    push_cast
    nlinarith [pow_le_pow_left₀ tpos tmax 2]

end Complementary


namespace Complementary
open OMA.S_oeis_a299635 Complex Set MeasureTheory Finset
open scoped Interval

private noncomputable def q90 (i : ℕ) : ℤ := 11*(q32 i:ℤ)-6*i-3

private lemma q91 {s : ℂ} (hs : ‖s-q51‖ ≤ 1/100000) {L k : ℕ} (hL : 4096 ≤ L) (hk : k ≤ 8192)
    (v : ℝ) (hv : (L+k:ℝ)/L ≤ v) (hv' : v ≤ (L+k+1:ℝ)/L) :
    ‖q82 s v-q78 (q88 L k)‖ ≤ 3/20 := by
  let i : ℕ := L+k
  have hi : 4096 ≤ i := by dsimp [i]; omega
  have hir : (4096:ℝ) ≤ i := by exact_mod_cast hi
  have hLr : (4096:ℝ) ≤ L := by exact_mod_cast hL
  have ip : (0:ℝ) < i := by linarith
  have Lp : (0:ℝ)<L := by linarith
  have vmin : (i:ℝ)/L ≤ v := by simpa [i] using hv
  have vmax : v ≤ ((i:ℝ)+1)/L := by simpa [i] using hv'
  let t := v*(L:ℝ)/i-1
  have t0 : 0 ≤ t := by
    dsimp [t]; rw [sub_nonneg,le_div_iff₀ ip]; linarith [(div_le_iff₀ Lp).1 vmin]
  have tmax : t ≤ 1/4096 := by
    have hh : t ≤ 1/(i:ℝ) := by
      dsimp [t]; rw [sub_le_iff_le_add]; apply (div_le_iff₀ ip).2
      field_simp; linarith [(le_div_iff₀ Lp).1 vmax]
    exact hh.trans (by gcongr)
  have fac : v=((i:ℝ)/L)*(1+t) := by dsimp [t]; field_simp; ring
  have sr : 0<s.re := by
    have h := (abs_le.1 ((Complex.abs_re_le_norm (s-q51)).trans hs)).1
    rw [Complex.sub_re,q57.1] at h; linarith
  have sn : ‖s+1‖ ≤ 16 := by
    have h := norm_add_le (s-q51) (q51+1)
    rw [show s-q51+(q51+1)=s+1 by ring] at h
    have H := Complex.norm_le_abs_re_add_abs_im (q51+1)
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,q57.1,q57.2] at H
    norm_num at H; linarith
  have hw : ‖q82 s v-q82 s ((i:ℝ)/L)‖ ≤ 32*t := by
    rw [fac,q84 _ (by positivity : 0 ≤ (i:ℝ)/L) (by linarith : 0≤1+t),← mul_sub_one,norm_mul]
    have h1 := q85 sr (v := (i:ℝ)/L) ((one_le_div Lp).mpr (by dsimp [i]; push_cast; linarith))
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using (q86 s sn t t0 tmax).1)
  have hr := q89 hs L k hL hk
  have hR : ‖q82 s ((i:ℝ)/L) - q78 (q88 L k)‖ ≤ k*(1/60000:ℝ) := by simpa [i,norm_sub_rev] using hr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (q82 s ((i:ℝ)/L)) _).trans (by
    have K : (k:ℝ) ≤ 8192 := by exact_mod_cast hk
    linarith)

private lemma q92 {i : ℕ} {L v : ℝ} (hl : (i:ℝ) ≤ L*v) (hr : L*v < (i:ℝ)+1) :
    q38 (L*v) = q32 i - 6*L*v/11 := by
  have H : ⌊L*v⌋₊=i := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) i] : 0 ≤ L*v)).mpr ⟨hl,hr⟩
  rw [q38,H]; ring

private noncomputable def q93 (L k : ℕ) : ℝ := ((L:ℝ)+k)/L

private lemma q94 {L : ℕ} (hL : 0 < L) (k : ℕ) : q93 L k < q93 L (k+1) := by
  dsimp [q93]; push_cast; apply (div_lt_div_iff_of_pos_right (by exact_mod_cast hL : (0:ℝ)<L)).2; linarith

private lemma q95 (s : ℂ) {q9 q10 : ℝ} (ha : 0<q9) (_hab : q9≤q10) :
    ContinuousOn (q82 s) (Icc q9 q10) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply Complex.continuousAt_ofReal_cpow_const
  exact Or.inr (by linarith [hx.1])

private lemma q96 {s : ℂ} (hs : ‖s-q51‖ ≤ 1/100000) {L : ℕ} (hL : 4096 ≤ L) (k : ℕ) (hk : k ≤ 8192) :
    let i := L+k
    let p := q78 (q88 L k)
    let lo := q93 L k
    let hi := q93 L (k+1)
    ‖(∫ v in lo..hi, (q38 (L*v):ℂ)*q82 s v) - (q90 i:ℂ)*p / (11*L)‖ ≤
      (3/20)*((|q90 i|:ℝ)+3)/(11*L) := by
  let i := L+k
  let p := q78 (q88 L k)
  let lo := q93 L k
  let hi := q93 L (k+1)
  let g (v : ℝ) := (q32 i:ℝ)-6*L*v/11
  change ‖(∫ v in lo..hi, (q38 (L*v):ℂ)*q82 s v) - (q90 i:ℂ)*p / (11*L)‖ ≤ _
  have Lp : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have hlh : lo<hi := q94 (by omega) _
  have lr : lo=(i:ℝ)/L := by dsimp [lo,q93,i]; push_cast; ring
  have hr : hi=((i:ℝ)+1)/L := by dsimp [hi,q93,i]; push_cast; ring
  have hd : hi-lo=1/(L:ℝ) := by rw [lr,hr]; ring
  have G : ∀ v ∈ Ioo lo hi, q38 (L*v)=g v := by
    intro v hv; apply q92
    · rw [lr] at hv; linarith [(div_lt_iff₀ Lp).mp hv.1]
    · rw [hr] at hv; linarith [(lt_div_iff₀ Lp).mp hv.2]
  rw [intervalIntegral.integral_congr_Ioo_of_le hlh.le (g := fun v ↦ (g v:ℂ)*q82 s v)
    (fun v hv ↦ by rw [G v hv])]
  have hW : ContinuousOn (q82 s) (Icc lo hi) := q95 s (by rw [lr]; exact div_pos (by dsimp [i]; positivity) Lp) hlh.le
  have gcont : Continuous (fun v ↦ (g v:ℂ)) := by dsimp [g]; fun_prop
  have hplus : IntervalIntegrable (fun v ↦ (g v:ℂ)*q82 s v) volume lo hi :=
    ((gcont.continuousOn.mul hW).intervalIntegrable_of_Icc hlh.le)
  have hminus : IntervalIntegrable (fun v ↦ (g v:ℂ)*p) volume lo hi :=
    (gcont.mul continuous_const).intervalIntegrable _ _
  have ig : (∫ v in lo..hi, g v) = (q90 i:ℝ)/(11*L) := by
    have iden : g = fun x ↦ (q32 i:ℝ)-(6*(L:ℝ)/11)*x := by funext x; dsimp [g]; ring
    rw [iden]
    have hc : IntervalIntegrable (fun v : ℝ ↦ (6*(L:ℝ)/11)*v) volume lo hi :=
      ((by fun_prop) : Continuous (fun v : ℝ ↦ (6*(L:ℝ)/11)*v)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (q32 i:ℝ)) (g := fun v : ℝ ↦ (6*(L:ℝ)/11)*v) intervalIntegrable_const hc,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,lr,hr]
    simp only [smul_eq_mul,q90]; push_cast; field_simp; ring
  have ig' : (∫ v in lo..hi, (g v:ℂ)*p) = (q90 i:ℂ)*p / (11*L) := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,ig]
    push_cast; ring
  rw [← ig',← intervalIntegral.integral_sub hplus hminus]
  have hem : ∀ v ∈ Ι lo hi, ‖(g v:ℂ)*q82 s v-(g v:ℂ)*p‖ ≤ ((|q90 i|:ℝ)+3)/11*(3/20) := by
    intro v hv
    rw [uIoc_of_le hlh.le] at hv
    have hw := q91 hs hL hk v hv.1.le (by simpa [hi,q93,Nat.cast_add,Nat.cast_one,add_assoc] using hv.2)
    have hh : ‖(g v:ℂ)‖ ≤ ((|q90 i|:ℝ)+3)/11 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      have E : (q90 i:ℝ) = 11*(q32 i:ℝ)-6*(i:ℝ)-3 := by unfold q90; push_cast; ring
      have I₁ : (i:ℝ) ≤ v*L := (div_le_iff₀ Lp).mp (lr ▸ hv.1.le)
      have I₂ : v*L ≤ (i:ℝ)+1 := (le_div_iff₀ Lp).mp (hr ▸ hv.2)
      dsimp [g]; constructor <;> linarith [le_abs_self (q90 i:ℝ),neg_abs_le (q90 i:ℝ)]
    rw [← mul_sub,norm_mul]; exact mul_le_mul hh hw (norm_nonneg _) (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hem
  rw [abs_of_pos (sub_pos.mpr hlh),hd] at h
  convert h using 1; ring

end Complementary


namespace Complementary
open OMA.S_oeis_a299635

private def q97 : ℕ := 0x890446094080540841052445844482560494094151450954054905051440491548954050554825460980640981440484594041444904254046040405450855090444948581454650850516094194550954554861494045040554850951440954804455054054424151044805154961450444950941254961484091050595460541041445540841051440594461455540450451450954054405040055050581440494660841084050054961594155944594860595094051440840454660890545094095550854194425460981580981454904490051450954194961494144198805154041445045054850890491084009550854454904444085155541840055050594054805450580950454960544080545054041540841051444950895a54418954405454640450416054425440841450594040445044041560949194940950581565608890051440840454805050540954094560584040446450841444041045540554041454460954041560480560595084145440841444950840005090444494058490444814052050595460851450840054051044154950941450494048445044051450841144905440482444948490445054041450455054505640482414540854181154144154158554860454191860950494405051444948495040546044005550994454056440955804091054550550441454460994806455640458805050505440891840950440051450841650445194540950442540441044109450881860958480444944582560494054051460954164869868494550995804546084406444004560455054905404051054950840040041140050581540850594081540481054051054194550850454905404442440950454925440881445045198850958082540488080445054051450441041445944441454640594049460594154844490544460491450841040051460994194605494094950841554444450545440881458949594164825144054954454491450482450854454925450855806444948851440841454081054488050052044805040051044180050455084154050541564604850051440841450841052044814451048040045541490480454405444405444045154188184805484091440481040045041041044081004446050554154805144154824051450840244805040440440481040051460440040544084081560940450595084545050152054950894806091444548595194850450004041141440441444194460481444049044049440590480041405441490859090440490451450494050445054154550890454905444085155640840151440482454851804440554046444805040505450840450595008540594051450850450416440840454844494904050441450441040055050594560585194058594446454860490445440881450495050540594141540441045141450954154861480505054081540950440051450482560445194050490451450954494046095144154560854145140441540555084151440955058805051444080445440841052445950880454185184009460441051540494041560541450555050540594041154850890585450594164849480545044051450555054506540540540581454904490051450954090444594041450581444049460955850454094051440441454969864594091444504594154406054050054095460551460455164804154405444045450595054464924441404055094081154140550494490440594405454080480505460482440481051540594041440941454405050044054045440554190481560494094045094194660490594504054181460954454825460594044151054054814051490950594560484191860841254960451446540494154825460840454461854856460895804540994826460442450495054144154182565605994954904994814055850954540841454040040481041241054851880444090445450958540491450954154850850645460495064860858091084081550841150540950541450494560451440840154905144905454099948498154806560542540541459904590492450954194560595640554045040506440482440480050404050441450855194404454091440481444406404052050485184194054145064948490445044041440841040050450981440581540451440954040445044040550880444904154406050405440481454950484191054951840040041440450595041440850051050484184049460481040445054054414451490958090445154004560481454046091045540854194405050051054045450850594081550554084045084009460595054846051045550494154806054051054095080540594141568844450445450880450495850541044091450550494144554141450854450444194446444045040051440482454805050540958080460580560841094051054005454848590582560494094045094194948494480545044091450481050051040540954159090444660841565505884192054194850841052444644582440594424051054195550850454904054045050441051441490494560481044051054051440594040041405441050454490440490515050594054815450954560545440541484049460594494825440955804495054154154045154150554964514954a50881054141450495154945554960455941954085080504440841454805040051469904594141454460950542564604490446440451450841052444154005540554050646064154948495080645050492450595051445844454950481044050044051450594090445044194904481050548854182560454094052440480464805041444194180540580454805540594804055044158494805454044080445054051440441050540950440444185184049460481444054484150480451450594040041405241054851850440490055054150440451054560454045050446054056548494194805054584054861850581094091450841052045844480450481540851460482041540494041404151050495050440490546050494090445044008041141460441154055994904850545440481150481051440450451450954094046084091050595044144050051054084184009090481041005054548594195859444490055050554154560894141444441450954594561484184190581550955095145054848594041540840565905440516460895150454950851440481444059094064824151054860850492054081550958480444824051054850850545044051450495090444950482444044490445044154560554054446055085094850858051084091450841050540950454850546040445054008540841454405044181460840052445850894814491054950850541564604490446440481450481044544150480450580540441054042041041054844450040041404054549594054560405044051084045450590494805058181440841050540890440404451054951950441450941254844444091450595054905045145054181560540454055550850554846095144150454460542540441554604850446460442540441454450850051054805450484850494424455094190454905454640890446440891450959904454050045440594094815440481464950880545450855158894928841040405460481041444444480040545084080404451054195008540490091050554460451440851490854080545450851440950450445054154450941041444814451450950494446091484950859194054944495804451440841484049450594094905095085194854914851465909840051058950950442454844594446495640840094484045150480444904444085050052044805091444194049450494194051450854054491440442444045450590480251460541450554041540490051054948494905455940955640840645460881450590491540490582450441444505440482444805050051050540594150481444814051050408560841094051044005560554095145154460954805050451050491840594150482540444081505460441444005005540494082405484494144554154460845042505460499094850958081404051054890890541094195508494158a05454604444041494908490451054660851484840251044045154049440841414540954050594446052044825412
private def q98 : ℕ := 0x4b2b388e2936baa9f2e39db3e3b3368b7af8cfa7b38e39a2af89ab278b223b2f32aeb9bbcb3739ef3efadb8b23eb3da3e8af38e99d2a37bdb2af397bda8d33fb3926be29368fadbf8b2db3e3a320f339a2ef2928c3bdf9febeb3f38da28bbcb3b38ff2e7a7b39e39bb2b0db3e7bdb9a7a3789acb3acb2d283f2ebb2a8b7f9a0f33e3a3b38f2ef3a23b389e2936af2ffa6fa3bb8b273a7a29b3e22b289f3b7b8f39ff2b0da28ba3338f8ef3a22bb29a892f8f89bacf89f28f3f29ba29abca0332ab8eb2a98d33fb2db2838d29ef39b2e2ab28db296b3a29abab2b389b2f3b3e299b8b9979a79efacb9db3cba336aeaf23b283f3eb8fa3f88d3bcf29bacfa3bf8ba3333a2da3ca0db29f2b7b8f29e29293b29b3ea2aeb9f2e38db3e7afbaef3f8bb2a3a82f2f3b388d3bca08258339e2cf89e2938d39ef2cbb38a9a3cbb7a29acb7acf89e2a22b38db2926bea9bb8f8bb3e7aab3ab2db2920db3e7b3b8ef29faab3ba29bbbf9e9da3bebadb29b2ebb7b2f8eaeada29b893aa30d2a320d29832f29e339fb2b0da29b2934a9ad2882f9b28ba3aa3a8b79a6a3a8da2920b2492890ab33e7a369e98db286a3228a2920db2823a289f38b3f2bb31d3bcba336aebf7acb02259a29a9eb29a8b28ba3ca098e9b2f328b2db2e32b39ef2cbb3a8b7f8a1da29bad8a8f8baa3233b28b3f0b8f8db2cb27a28baabb2329b2920f33ef3b78efabbacb2ba29b2f338f99e292d9b3e7ada33389e3ca0db29f2b78cb2db3eb8b3da7bcb9b629e3f29da3f3a336a22ba2936bf28b9b683b29378b89f39b3f338f897acb3bb3e7aba3b28db3f3b3e38e39bb2b0db3e32af89b39a8bb3fb2e38da29bbfbbe36acbe7a338c38fb3db2f7a27a3a8bb3f3aeda988f389798f2eb28fa3b88a33b29a29378f89a39ba330a38ba3e729f2e38b39ef2cfb2399b3eba7b3e29d38e98db3cfbca9db297bcb6be2e7a7b28badbafb2f8b8fa7b29b2f39a799ff3fbecbe98fb3ee29b882292593ada2a32bb3ee2db3e7acb3bb2f3acb8d289f29738f39b2ef2da287b36b3b8feae7a3f39e39bf2f2db3e7bcff8f8b233a29a28322329b2f7a2b8da29aa388d32b69e39b3bab2b289a2920cb39a39e2da3e22b288f28ab27a3323a29bbca9d3bda08268b3f268b0d32a68bb2922b38e9adb3e32b782f29b8b34be2e7a330d38bb2cf89f3e28b283b3f3ab34bf2e7a338d38f238f99faab2bb28b2fb3928db3cb9af99b2eb2a7aba8b20da29ba3338f88b38f2938d383baaf39f2e38b39eeaea3b28db2930d238f9f32af29ff3a9d39eb2936aeb9a3e98d39ff2cbb238b329369b2ef2928d38da3e2098e932eb28b3733e3a7b3ef3ba39a8bb3eba7a3f8af39e78b79cfbedbef29399b2f7bbfbcbf9f8b232a29ba320dbf2f99bacf39fb2b2ba2db2936a783e3e33b39eeaf23b32db3f36baaef2928c28db3e32b29eca933ab99f2e38da28ba326a798e38ba3e3e88f29eba3b8a22b38da29338f28a9b68bb29a8ea9ca2db3e2098d93adb28b0f39ca2d3bcb8b32b38feae7a33ba3adb3938db2934baa8b29e2db29278b8989d32f328b3b32e32b282259b2978ffb2b3ba29729368b2db3e38b28d33f29a30d38a6833292433baf9fbeab0f33e7bcb99aa9b3efbda9a739f3f3db3aaf89e28ff3a37b2f72ef2da29a8f38e99d3acb2d389f3ea2a98d3acb3b28db2f32af29a8ab2b29ef3e3ab3cb3acb8d28db29338f2eb3b22b382e29ba3299b2836bb2e9ad3bcb39fb2b2ba29b292ba728b38e293892493aab082623bbf8ef2328d28bb3cba3399a29338b288ad3bdf29b397aaa8db3f3b32db399f38b8ff2cfab3da72eb39e29fb2b2bb29e29bacb0d3a3b2ab2e9af39cbb3bb8b2ba2db3fcae30ba3e3a7a29bbca3bb2f7aeda9223b2926aaa823b2888ad39f0b8b0d33eb2da2db2e23bb2da3cb2b39eb3926a9adb3cbab36af2f78eeaf8ada29a8bb3e3b33cb7aedadbf3a0d3bcf29baafabbf8a0ea8b728ab2a8b30d2a336a78bb2e78db2e3ada29a8bb3ca1db39b3e278b0d3babb3bf8ff8a3bb29b3cb78b39b29ab3a29aa330d338f9ca6a98d322f2938d283f3e3db7acfa332d32da3e729e2a273b29a830f8b898eab9af9eb2b273b2f3acf8988d3acb3939fcae7b3bb2a89bb2b2d3bcb6aa1d28b78ba299b8f8cfab34a9e4
private def q99 : ℕ := 0x20420408240824040020901008080422108228208210104940410901024084844220824900824420420421108020421124410924020810924404124240828021101028084200810208a24020084208420404124020240400800824220808920820408210910228084224244820220421140824088908920824908924409044424020220400824910220824844201024910020208920424020908104084840408400821124425044220408210920824082124425044408040840420428924240424080402108224901008080421108020a24209044224924020220408844220824900824200820400080920420428084200810909140808080808020801024425044a24084928908228910240428920824020844201008020224245020420424220824040924920808902224204124240828084a01028084224420408420040844220824902224425044424084202228400821124020084208810220424408820420410840808004024920808908224420408208040221124924088200080920420428900824400824220428040920408910940424201000824220424020084901008080421108210920810929124202210924200824224244020220402140424204124201008084220428900800808220408020084940824421224424040920428084944940810420040844201008020224400820420424040924040908940428200800808244220808084208020080408924020924020084224209020924020084940410020940428920808084224201008084208424820200008020820408208424020a08420408210084020880420428924240808844220808002024020840408084910920824084220410900810208220408020844220808081108420424200810104208424408420408220424020084220408920424220425100810104084224040224088081124084202124084a08924409010224088848240824810424200820421108210910210920400824240408002024920828908224020944201024928020040840424224810920408084224209020a24400844224944020228400820420420424201010848201024810200080844220808085120408221224224040920408104900808080408080824220810088240824a08400808210908228104940410900824020844240824902144409228248210908920828928020224240808200844208002008940408920424420424020020840424424820200080002002044002020428084901008810a24040084900810080424020840424088908920808810224420424020208104201024810224422124201010084208810221228408820928040104900810401000808220424020844220408080402108228908208084224244020a24020424240428902124408208420424208240410844220808080400080844240828902224240424424040910920808084924208208220424224201010084228424424a24085110104844200824424908224210844220410104220808908224422124220808928021108210910408844201008084224040080424210400820040880408400820400080840408088002020408920808084900820424084944240410220040844201008084220808080422010210084208840410020002008924084420410020224200824208200824208020221124088402208400824408040844200810080400080220402010080408040080040208240420424902124400821108084910104020844220808010108400820400808020200810080400080844240408002000824201008040084940824020220428920808224220420104880424424820424400840821108208910228921224408810220004000802044084200808084208088908240410084208020420408020424200828810400080084020908084420808a20820408020420408844220410900820408220424084908920810810224420424208040221124944040200204844200810104224408848020208020924020244208400820400820424220808020220428920080224020a24020844220808810220402144201008020224408208424420400820408084220408080400080920420428908940428221224020a08a24208244224409010420408224201010084220410920420424020a24084084900808080408844084220824902124409044400820420424040084901024810200080844220410104940408221224020810420408844220824908424020240824844202124225020224084221100808084900824920808084844201024920428400820421108201000808224201008080422108228920810020224088221208004024240408080421124020424020084940424084220424920420424020a24020081124408820420428224220428902144408424400824220408020844220424920424220444900824020900828084224420408420040844220824901020408208a24020084220428084208020424240824928220408901024020844200808084224425228244228901021108208810228902124200840424020801024040924240424844240408921144400802124200824208020224220428920424209110884208084020020920824040081124084020920410908420408020a24200824224040020400820424240410104200810080421124020a24020084201024084224200820420040200824020224200824902220410084940410901024020220824088909140410810a24220400824088084240824908224404124240428900808084840424020910084020844420824810a24225010408088848240808082124425010221108244900810902124404124240808020224209048224408944240810928020224040a24404144240408104220410920424084202124088104944940428a24424910810428910084020928220824908901008084224020002000810080402084080424408848400808201020408224220824a08900810844220824902124408820220444224240410920444409020228040840808040084920808081120424040920424084220410908940408844201008008124420421108420424224040a28910210a02124400844940424104900824084228a20408a20410884220824902224225010a24944020924020220400820444200810104200810002020400800820408084220808921224200808224040844200810084208200844020020880420410221208088900824084220444424408420408220408020084201008080400080810220828084200828084900808844201024900800808220408020020920810020208420402124200840420400824200810084224424810408088840424424848200080002002108020220428920402108040220040840420410202208020424240410080400808220424020908084208844420824a01020408221124002008940410084224020240821010224901008902224200820420040840424020224220808810a24040084920424901008020220808004024240428920424408240421010224920410902124400840424020840424040920800824020a24084084948408208220408224220810020220410928220424080408040844220424810424084208924084084220808908220408202224208244208020220400080844200810104224400820420424040928040020240428020940808080824020840424002024224408408a20428104940410901024020220824088910910210908400824220408040844220410080420040840400824040924084a20820408209140808084944920428408088880424088910220808080422108209108228104200828908104020840424088924920808810224420400824020220420408080421108084420410908940410080408020840424020844200828900800080084020908080420408908420408020420421120420428900824402124220824908940424224200824084408020424240428908424404124201024928020210920424084902124020221124084810924425108844424911120810080424084084220410921124424224924425010224a24088924040220800820408201008084224400820400080844248a20408a24084084224209020920424104944240408420408244200808844220808080422108202124002024900824900820444240444084910910210920800844220420410884220428920421108228208208910920410080408020801008020844220428901020408220408088910810210080420424410224088104940408901024020884200810020244400820402108202224088020900828020224400824900828910020020920408084a08424400824224020201000808220424020844200808080420424040920408020208088221208020424240410084208020908408084810400808844220428900800080084020884080424408848220408020420040920424084810200808840424225010224020220420408240424020944910210902224400820424228200824409048220428080824040844220808080422010228208210020220410084901008844240410100402124020424020084020084840420410920420408020420424240420410901020408220408004000802044084240408081124020928a24420410220424224200810081120410080421108020220408844220824901024020240808040840420428920408084200820040840424040202208004020820410080402001020424224408a24088928228908208420040920420424902124225020424084084208208084220824908a24225044408088202220428084920824920824844220424408408a24020084901008020944a20424200821144240810921120408910920808844200810084208020a20824021110104084840424409020220410880424040084920824a08400808210104020840424408820220424220408020844220410920820408210920410104208020208420408220408084908940424900824208240424820220824408820228020840808040844220808080420424040920408910220424240400808220424004008901008084224200820408088084240808002022108228220810910084210840424424820220424084944240408420408244200810084220410080408224202120410020220428020900808080424020100402010080424408208220040002002100800824224424a24020908940400820408020840808020224220428810424400820428088084201008080420424040420408020020208840424424848920408084220824082124408208208040844220428920424420420408844220424088084940424020224020924920808810924408240824844202120408908240424104900808084924240410220408244240408104900808084224208820220040840424400824220410210220410908104208920824088810224420424224244040420408244201010844220824a28810208900820040224200828901024402124200810084244424820400824224220808921128410910888408080400800824240410080402108208208210002000824220808040020020208840424088920080224020420080840420424908240408844201008844420808901000824224220808844201024810220408220424084908220824080402108210084208844220824810424208240821110210920808a21224020910908210928020208844201008084408020424220428901024420420824820221224408910844408844244a20828200080840428424820920408104224408208a24208244424944040200100908408020221120410020208420408208040220420040880408400820821108202224020424220410902224020844220808900824210844200808104208020224220428810400404844240424084220424900802124020420040840424424408424420424224a24040924944040200844224240810084220428810421124020420428104220408084208220424200810104208400820420040840420424020a24084810402108210084020840420401008940808080824020840408002024940424901024844221124209020924400820420408840420410848200828902120410104900808201002120424240408084208002020040924020424040104020910208424084208924084908240808220404120424240410a20824408820928040084020020840424410820420424080824088924820210902128440424224240408208020084424420808420408840424245020221110210200404840408020221124020424201008084084224040924020810a2420824042201021010490208
private def q100 : ℕ := 0xa09090a080808090809090705060705040302030304030304050505040403040506060505060705050605060707070708070809090a08090a0a0a090a090a0a0a0a08080909090a0b0b0b0c0c0d0e0c0d0c0c0d0e0f0f0e0e0f1010111010110f10110f0f100f10100e0d0d0d0e0f10100e0d0e0e0e0d0e0d0c0d0e0e0c0c0d0c0a070809090a0908090a0b0a0b090909090a0b0a0a0b0c0b0c0b0c0d0d0e0f0f0e0e0f0e0f0e0f100f10110f101112121313141314151616161718191a19191a1a1b1b1b1c1a1a1b1a1718191a1b1b1a1b1a1b1c1d1c1d1d1b1c1d1d1e1e1c1c1c1c1d1e1d1e1f1c1d1e1e1d1e1c1d1e1e1d1d1c1a1b1b1c1d1d1d1e1f20202020212020201f2021222122222121222324232425262627262624252524242324252627272828292829292827262727262728292a28272625262627262425262728272728282929292a2b2c2d2e2b2b2c2b2b2c2b2c2c2d2c2d2d2e2f2d2e2f2e2c2d2c2829292a292a292a2a292a2a28282829292a2b2c2a2a2928282626232425252626272728292a2a2b2a2b2c2d2d2e2f303030303132333333333233343536363536373536353636343432313233333435353434353435353536353637343536373839393a39393a3b393a3b3c3c3b3b3c3d3d3e3d3d3e3d3e3f403d3e3f3e3f3f3f40404140403f403d3e3e3f3e3f3e3f4041414041424343434445454646464746474746464748484647464748494746464646474646464546474747474646474646464645454142424344454444444545454647464746464646434344444546464748494a49494945464748464746474849494748494947474848494849494748494a4948494a4a4b4c4c4b4c4d4d4b48494a4a4b4a4a4b4948494a4a484847464746474747474848494848494a4a4b4c4d4e4f4e4d4e4e4f505051514f50515051525253545151525150515150515252515152535351514f5050515051515253514f4f4e4f4e4e4c4b4b4c4d4e4d4e4e4e4f4f5051515152535152525352535453535455565758585958585859555656575755545252535454515251525152525051525354515253535455555455565654515151525353535252515252514f4e4d4d4e4e4f504e4f5050514f4e4f4f4f50505051505051525351505051525352524f50515251525253545554545253535455555252515252525152535453534c4d4c4d4c4c4b4b4b4c4d4b4b4c4c4c4d4c4b4b4b4a4b49494948494849494a4b4c4d4d4d4c4c4d4d4e4d4e4d4d494a4a484949484846474849494a4a4b4a4b4c4b4b4b4c4b4b4c4c4a4a4a4a4a4a4949474848484849484847464747474847474848464645454545454647464646474646454645464745434444454444444546454647464746474849494747464746464647484646464746474646464748474848464748494849494a4a4b4c4d4d4d4d4e4d4d4d4e4d4e4f4f4f4f504f50515150505152524f504f505051505050515252515152535453505152525352514d4e4f505151505152535453535455535454555656545555565758595754555554555655565758575858595858575857585959595a58595a5b5c5c595a5b5b5c5d5d5e5f605e5e5e5f5f5d5e5d5d5c5d5c5d5e5d5b5b5c5c5d5c5a5b5c5d5c5b5758585959595858575859595a5959595a595a5b5c5c5d5d5b5c5d5e5d5c5b5c5d5e5c5b5a5959585757585859585856575758575858595a5a5a5857575758595958595a595a5b5b5c5b5b5c5d5a5b5c5a5b5b5b5b5c5b5c5d5d5e5d5e5f605f5f606162636263646464656565666768676768696a6b6c69696a6b6b6c6a6a6a68696a696965656667676666676869676869696a69696a6866676765666767686969686864605f5e5f5b5c5b5c5c5b5c5d5e5c5b5c5b5c5d5e5e5c5b5c5d5e5b5b5a595a5b58595958595a58595a5b5b5c5c5d5c5c5d5c5b5c5d5d5e5d5d5e5c5c5c5b5b5b595a5b5c5a5a5b5c5c5d5c5d5e5f5f5d5c5b5c5c5c5d5b5b5c5c5d5e5e5e5e5f5e5f5f60615f5e5f5f605e5e5e5c5959595a595a5a5859595a5a5a595958575656565657585959595959585958595a5a5b5c595a5b5c5d5b5a5b5c5c5d5c5c5d5e5f5e5f5f60606060605f605f6061616060616060616061616261615f5e5a5b5b5c5b5c5b5c5d5e5e5d5e5f6060605f6061616262606162626363646363626363646566666665656566656666666768686665646565666766676868696a6a6b6c6d6c6d6d6e6e6d6e6f6e6f6f6d6e6f6e6f7071727271727373737473747475747472737374737373747474757675767677787978797878797a7a7b797a7b7b7a7a7b7c7c7c7b7c7c7d7d7b7a797a7a7b7c797877787979787876777475747373737172706c6d6d6c6c6a6b6768676767686968686767686967686767686768696a6a6b6b6c6b6b6a6b6869696a6967676667676766666564656463636362636262636362625f5b5b5c5d5e5e5d5e5e5f5e5d5b5b5c5d5d5a5b5c5c5c5c595a5b5b5b595859595a5b5c5a5b5b5a5b5b5a58595a5a5a5758585959575655545050514f4e4d4c4b4b484744444444444344434445454645464748474546464747454647484847474546464747474646434444434142413f3f3c3c3a3a39383334343535363434302e2f302f2d2d2b2a2b2b2c2d2c2d2e2b2b2c2b2c2d2d2e2f2e2e2e2e2f2f302f302d2e2f2f2e2f2f2f303132313031323230312f3030313131303132323233333435363637373838383938373833313030302f30302e2e2c2d2d2d2c2d2d2e2e2e2f2e2d2c2d2d2d2b2a2b2a2a2828282929272829292828242324212223232223222322222324242324232321202120202121212122212122222021202020201f202120212122222324252323242323242424252425262525232324242425262728292927272425262526262424232323242525252525262424242122232425232223242424242122211f201f1f20202120201d1d1e1d1e1f1f20211e1e1f1f1d1e1f20211e1f1f2020211f1f201f1f201e1d1e1f20201d1d1b1b1c1d1c1c1c1c1c1d1d1d1e1d1b1c1a1a191a1a1b1919181713141415141514151516171718191918191a1a1b1a1b1c1d1b1c1c1c1d1e1f201f1f1f202121212222222322212221212122222220201f201f201f1f20212120212021221f202122232222212223242221201f1f2020201f2020212020212223222323242424252525252324232422232422212222232122232422221e1f1f201f201f1f1e1f1f202120202020202122232121202021202020202121222121222324242424252323242323242525262624252627272828292828292a2829292a2a2b28282728292a2728292a2b2c2a2a292a2b2b2b2b292a2b2c2c2d2c2d2e2e2b2c2b2c2c2d2c2c2a282828282929272726242525262626262728292a2928262627282727272828292924252626272625242324242525262424252623222324252624252625262626252627282929282928292a2728292a2b29272728292a2a292a29292a29292a2a2b2c2c2c2b2c2d2e2f2d2e2f3030302f3031312f3030303130302e2e2e2f2f302f2f3031323332323333343334343536343536333435333435333434353636363535353633333334343534343536373536343434343536363735343535353435363536353533333435343534353637373839393a3938393a38393a3738383939373635363637383738393a3b3c3c3c3d3e3e3f3f40413f40404040404041403f404142434242434444424341424341423f3f403e3f4041414142414243434344444544434445464647474848464546464747454647464644444546454645464748484948494a4a494a4b4b4c4c4c4c4c4b4c4a4748494a494a4a4847474849494849474849494848494a4a494a4949474848494a4a484949494a4b4947464445444546454645454445444242414041404142434142424344424142413f404140414041424240413f403d3d3b3c3c3a3a3b3c3c393a3b3c3d3c3c3d3c3c3b3c3c3d3e3d3d3e3e3c3d3e3c3c3c3b3c3d3c3d3d3e3e3f40413f3f403f4041414242434240404140414041404140414243434343444545434445464647454647484947464546474746464745464747454644454546454645464748464748494a4a4a4b4c4b4b4b494a4b4b4c4c4c4b4b4a4a4b4b4c4c4d4e4f4d4d4e4e4f4f4e4f505152504f5051505152525251525354535453535151515252525353535354555555555657585859575758595a5b5858595a5859595a5b5b5a5b5b5c5c5d5c5c5a5b5b5c5b5b5b5c5d5c5d5e5c5d5d5c5d5e5e5d5e5d5e5f5f6061626364626364656667676768696a6b6a6b6a6a6b6c6c6d6d6c6d6b6b6c6d6e6e6f6d6e6f707171717270706f706f70716f6b696867666565666463646565656565666664646361626161616162626362636364656566676464656566666665666768696768696a6a6a6a69696a696a6a6a6b6c6c6d6b6b6c6d6e6d6d6e6e6e6f6e6d6e6f6d6e6e6c6c6a696a6b6b6c6b6b6a6a6a6b6a6b6c6a6a6b6c6b6c6d6b6c6c6d6c6c6c6d6d6e6f706e6e6f6f70706d6d6a6b6c6d6c6d6c6d6d6e6d6d6e6d6e6f6e6f706e6f70707172737373727374737475757573747576767776777877777879777879777878797a7b7b7c7b7b7c7d7d7c7c7d7d7e7d7e7d7e7f80807f8081828282838483848585868788898a8788898a8b89888988868786868787858584848482827e7f7d7b797a797977787879787878797a7a7b7c7c7c7a7a7a7b7b797a7a7b7b7878777878787775767775737373727372727172727373727273747273747273737473747474757676767576757575767474727172726f6f6e6d696a68686968696a6869696768696768696a686868686969676868696a6866666566656563616162636262605f5f5f605f5e5e5f60605e5f5d5e5d5b5c5d5c5a5a595a5a5a5b5b5c5d5e5c5c5c5b5c5d5c5b5c5d5d5e5e5f5f60605c575657575555555455565758585756575755545552535352525151515051504e4e4f5050504f4f4e4d4b4a4a4b4a4b4c494a4b4b4a4b4a4a4b4b4c4c4c4b4c4d4e4f4c4d4c4c4c4d4c4d4e4f4b4b4b4c4d4c4c4b4b4b4c4d4b4b4b4a4b4b4a4a4a4b4c4d4b4b4b4c4b4c4d4e4d4b4c4b4c49494948494a48474849494a49484948494a4b4b4948494a4b4b4a4b4c4d4e4b4b49494a4948444546464745464748494a48494a4a4a4a4a494a4a4949494a4b4c4d4c4b4c4d4c4d4e4e4e4c4d4c4d4d4b4c4c4b4c4c4a4b4c4d4c494a4b494a4b4b4c4b4c4b4c4c4d4e4f4f4f4e4e4e4f4e4e4d4e4f4f504f4e4c4c4d4c4c4c4d4e4f4f504e4f504f4e4e4b4c4c4d4d4e4c4d4e4f4e4e4e4f4e4f4f4f4f505152515250515152515151525252535251515051525352525253545453515152514d4d4d4e4e4c4c4a4b4b4c4d4d4a4b4a4b4a4b4b494a4b4c4d4a4848494849494748494a49484746474846464645464743434444454646454545464748464748474849494a49494a4b48494a48484947484948494a4a4a4b4c4c4c4b4c4d4d4d4b4b4c4c4d4c4c494a4a4b4b4c4a4a4948494646464543444542434445464545464748474846464646474848474746474848494a4b4c4d4b4c4d4d4d4c4c4d4d4c4d4e4c4d4e4f4f4f4f4e4e4d4c4d4c4d4d4d4d4e4e4e4e4f504f4f4f4d4e4f5050504f504e4f4e4d4e4f4e4f4f50515253545453535453535354545554525253515152515150504f4e4f4e4f4f4e4f4f4f4e4e4f50505051525151504e4e4c4d4d4c4c4d4b4c4c4d4c4a4b4c4d4e4b47464745464646454445444344454545464444424243424242434443444243444546444445454445464646474647484849494a4b4c4a4b4c4c4d4e4d4b4c4d4c4d4c4c4a4a4b4c4b4c4b4c4d4e4e4e4e4f50504e4f5051514f4f5051525354515151525354525354535455555455565755545555565758565758575859595a5a5b5c5d5d5d5e5e5f5f5f606162626363646363626161626162616261626161626363636465666666676768696a6a6b6c6c6d6e6e6d6d6e6f707071727172737374757373747270717070706d6d6c6d6d6e6e6e6c6d6c68686869696a6b6b6c6d6c6c6d6d6e6f6e6f6e6e6e6f707070706f70717271717271727374747575767575747574747475757573737474747475747473717272737373717273747071717273717273737472737273737374737475737475767677777777777879797876777878787778777778777878797879797a7b7c7b7c7b7c7c7c7d7e7d7d7d7d7e7f7e7f808180807e7d7d7b7c79787677777878787778797a7b787978787879777776777879787978787877757675767777767677787778767778797a7978797a78797a7778787979777674747576767374737273737271727374737371727371727270707172726f70717273717172737474726f70717271716f70717272727273737172737273747272706d6d6d6e6d6e6e6c6d6d6e6e6b6b6a696a69696a68696a6b6969676767666666676768686565666767686666656666666364656565656364656464626162626363646263646566645f5e5f5d5e5e5e5d5c5d5e5e5d5e5e5f5f605e5e5c5c5d5a5a5b5c5b5c5d5b5c5d5c5c5a595a5a595a5b5a5b5c5d5c5c5c5d5b5b5c5b5b5a5a5a5b5a5a5b595a5b5c5c5d5e5e5e5e5e5f5e5f6061605e5f5e5f605f6061615f606060606161626162616263626061626061616161626161605e5f5f5e5e5f5f5f5f5f5f5d5c5d5c5c5b5c5c5d5b5b5c5c5c5c5d5c5c5b5958595a5b5958595a58575855545556565555545455565755565555535353525354545553545353545552535252525351514d4b4a4a4a494a4a4b4a494848494a4b48494a4b4c4d4d4e4f4f504f4e4e4f4e4f504f5051514f4f4d4d4e4f4e4e4c4b4c4c4d4d4a4a4b4a4a4b4a4b4b4c4b4c4c4d4e4c4d4e4b4b4c4b4b49494948494849494a4b4c4b4b494a4a4849464646454647454443444440413f403f3f3e3d3b383938393a393a3b3b3b3c3c3d3e3d3e3f3f404141424343444444444444414243444343424344454644454647474848494848494a4849484949494848474848494748494a4b4b4b4c4d4e4e4f4f50505151514f50504f50514f505150515252535253545555565556575857585859585959595959595a5a5b5c5a595a5a5b5959575858595a5b5c5d5b5c5d5d5b5c5b5c5d5e5e5f5d5d5e5f6060606160606162616263646363636364646262606161615f60606160616260606161606160606161606162616162616162606061616061615f5e5f60616160616263646363616161615f605e5f5f5e5e5f5f5f605f5e5f5e5f6060605f5f5d5e5e5e5e5f5e5e5f5f605f605f5f5e5e5f6061605f5e5f5f5f5d5c5c5c5d5c5c5b5c5b5b5a5b5b5c5c5d5e5f5d5e5f60615f5f60606060615f6061626161616061626262626161626361616160605e5f5e5f5f605f5f5d5c5d5c5d5e5b5c5d5e5d5d5d5e5e5e5f5e5e5f5f605f5d5c5c5d5c5d5e59595a5b5959575858595a5a57585757565755565657565651525253535353545455545454555554555554555554555655565758575757565758575858595a5b5b5c5a5a5a5b5a5a595a5b5b59595758585958585655555556575655565756565353545354555253545252514f50514f4e4d4b4a4948494a49494949494a46424142403e3e3f3f40414141424344454643444545464747464445444441424241413f3e3f404041404041424141424242404140414140414041413e3e3d3c3d3c3c3d3b3b3c3b3a38363636373635363737383839393a3b3c3c3b3b3a3b3b3b3a3b3c3b3b3b3c3d3d3d3d3c3c3c3a3b3b3b3b3c3b3c3d3d3e3f3e3f403f403f403f3f3f3f404041404041404140414142434243444141424341424243444546474545464546474748484848494748494a4a4b4a494a4b4a4a4a4b4b4b4c4b4b4c4b4c4d4e4b4b4a4b4c4d4d4e4e4f4e4e4d4e4d4d4d4e4e4e4f4e4e4d4d4e4f4d4d4c4c4c4d4e4e4e4e4d4d4e4b4c4b4a4b4c4c4a4a4b4b4c4b4b4a4a4a4b4a4a4a4b4b4a4b4b4a4b4c4d4c4d4d4c4d4e4d4d4d4e4e4f4e4f4f4f505151525250505150504f5051514f4f4f4f5050515050515253545555545454555653545151525352505152535451525353525353545452525151515253535454555454525353535455555654545556575757585959595a5a5a5b5b5c5c5b5a59575556565657565655535253535353525252524e4c4c4d4d4e4d4d4a484646464746454647464747484946464747454546434443424342434444454545464544454546464443444445454644444546444242434344454545444445454645434445464544454444444543444544454646464647464747464544454544444344444444444545464545464746464747474747484747474848484848494a49494a4a4b4b4c4d4e4b4c4d4d4e4f4e4e4e4f5051514f4f4f505050504e4e4d4e4d4d4b4b4c4d4c4d4c4d4e4f4f4d4e4f4f504e4f4e4f50514f4f50505152525252535454545455555556555656575859595a595a5b5b5657575657585758595a595a5a5b5a5a595a595a5b5b5b5b5a5b5c5d5e5e5d5d5e5f5f60606162636462615d5e5f5f5f5e5c5c5d5d5e5e5d5d5b5b5b5a5b5a5a5a5a57575857585555555454545252515252535352515253545251525353545352535453545555535454555555545455565454555555565656565454535453535151525352535253545553535051525252525352535452535354535454555654535454555353545151515051525252535353535454545554555655565758595a5a58595a5b5c5c5d5e5f5d5d5a5b5c5c5d5e5d5e5d5d5c5d5c5d5c5d5e5f5d5d5e5e5f60605e5e5f5e5f5f5e5f5f605f5e5d5e5e5e5e5e5d5e5f5f5d5c5b5c5c5c5c595a595a5758575657565758555657585958585958585758575757565755555554555452515253545353515051525051504f4f4b4c4d4d4e4f4e4f5050514f50515251525253535454555555565555565758585656555655555655545554545554555553545555565556575655545556575554545251525351525353545352515252524e4e4b4c4d4e4f4c4c4d4e4c4b4b494a4b4b4b4a4a4b4c4b4c4b4b4c4d4e4f4d4e4f505050504f4f4f504f4d4e4f4e4f504f504f4f5051515051525252525152535455525152504e4f4e4d4e4f4f4f4f4e4e4f4e4f4f4e4d4e4f4e4e4f5051525351515152535252535454555454555556575757565656565452535354555555545454555453545453545554555657565656565757575756535455555453515152525353545252535453515150515050505152505151525351525151525354545453545354545352525152535452
private abbrev q101 := 6742

/-- Decode q9 finite trace witness. The offset only compresses the certificate.
The per-round checks below verify the original two minimum-exclusion rules. -/
private def q102 (i : ℕ) := 11*i/6 + (q100 >>> (8*i)) % 256 - 80
private def q103 : ℕ → ℕ
  | 0 => 1
  | n+1 => let v := 2*q102 n; v + if q99.testBit v then 1 else 0

private def q104 (mask j : ℕ) := mask % (1 <<< (j+1))
private def q105 (i : ℕ) : Round :=
  let x := q103 i
  let y := q102 i
  ⟨x,y,x+y,q104 q97 x,q104 q98 y,q104 q99 (x+y)⟩

private def q106 (mask lo r : ℕ) : Bool :=
  decide (lo ≤ r) && !mask.testBit r && (List.range (r-lo)).all (fun k ↦ mask.testBit (lo+k))

private def q107 (s t : Round) : Bool :=
  q106 (occupied s) (2*s.b) t.a &&
  q106 (put (occupied s) t.a) (s.b+1) t.b &&
  (t.c==t.a+t.b) && (t.as==put s.as t.a) && (t.bs==put s.bs t.b) && (t.cs==put s.cs t.c)

private def q108 (j : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => q107 (q105 (j+k)) (q105 (j+k+1)) && q108 j k

end Complementary


namespace Complementary
open OMA.S_oeis_a299635

private lemma q109 {m lo r : ℕ} (h : q106 m lo r = true) : firstFree m lo = r := by
  simp [q106] at h
  obtain ⟨⟨hl,hr⟩,hs⟩ := h
  apply le_antisymm (q4 hl hr)
  by_contra! hh
  have ff := q3 m lo
  have U := hs (firstFree m lo-lo) (by omega)
  rw [show lo + (firstFree m lo-lo) = firstFree m lo by omega,ff.2.1] at U
  contradiction

private lemma q110 {s t : Round} (h : q107 s t=true) : advance s=t := by
  simp only [q107,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hA,hB⟩,hc⟩,ha⟩,hb⟩,hC⟩ := h
  obtain ⟨q9,q10,q11,as,bs,cs⟩ := t
  simp only at *
  dsimp [advance]
  rw [q109 hA,q109 hB,← hc,← ha,← hb,← hC]

private lemma q111 (j k : ℕ) (h : q108 j k=true) (i : ℕ) (hi : j ≤ i) (hi' : i<j+k) :
    advance (q105 i)=q105 (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [q108,Bool.and_eq_true] at h
    by_cases H : i=j+k
    · subst i; exact q110 h.1
    · exact ih h.2 (by omega)

private theorem q112 : q108 0 96=true := by decide +kernel
private theorem q113 : q108 96 96=true := by decide +kernel
private theorem q114 : q108 192 96=true := by decide +kernel
private theorem q115 : q108 288 96=true := by decide +kernel
private theorem q116 : q108 384 96=true := by decide +kernel
private theorem q117 : q108 480 96=true := by decide +kernel
private theorem q118 : q108 576 96=true := by decide +kernel
private theorem q119 : q108 672 96=true := by decide +kernel
private theorem q120 : q108 768 96=true := by decide +kernel
private theorem q121 : q108 864 96=true := by decide +kernel
private theorem q122 : q108 960 96=true := by decide +kernel
private theorem q123 : q108 1056 96=true := by decide +kernel
private theorem q124 : q108 1152 96=true := by decide +kernel
private theorem q125 : q108 1248 96=true := by decide +kernel
private theorem q126 : q108 1344 96=true := by decide +kernel
private theorem q127 : q108 1440 96=true := by decide +kernel
private theorem q128 : q108 1536 96=true := by decide +kernel
private theorem q129 : q108 1632 96=true := by decide +kernel
private theorem q130 : q108 1728 96=true := by decide +kernel
private theorem q131 : q108 1824 96=true := by decide +kernel
private theorem q132 : q108 1920 96=true := by decide +kernel
private theorem q133 : q108 2016 96=true := by decide +kernel
private theorem q134 : q108 2112 96=true := by decide +kernel
private theorem q135 : q108 2208 96=true := by decide +kernel
private theorem q136 : q108 2304 96=true := by decide +kernel
private theorem q137 : q108 2400 96=true := by decide +kernel
private theorem q138 : q108 2496 96=true := by decide +kernel
private theorem q139 : q108 2592 96=true := by decide +kernel
private theorem q140 : q108 2688 96=true := by decide +kernel
private theorem q141 : q108 2784 96=true := by decide +kernel
private theorem q142 : q108 2880 96=true := by decide +kernel
private theorem q143 : q108 2976 96=true := by decide +kernel
private theorem q144 : q108 3072 96=true := by decide +kernel
private theorem q145 : q108 3168 96=true := by decide +kernel
private theorem q146 : q108 3264 96=true := by decide +kernel
private theorem q147 : q108 3360 96=true := by decide +kernel
private theorem q148 : q108 3456 96=true := by decide +kernel
private theorem q149 : q108 3552 96=true := by decide +kernel
private theorem q150 : q108 3648 96=true := by decide +kernel
private theorem q151 : q108 3744 96=true := by decide +kernel
private theorem q152 : q108 3840 96=true := by decide +kernel
private theorem q153 : q108 3936 96=true := by decide +kernel
private theorem q154 : q108 4032 96=true := by decide +kernel
private theorem q155 : q108 4128 96=true := by decide +kernel
private theorem q156 : q108 4224 96=true := by decide +kernel
private theorem q157 : q108 4320 96=true := by decide +kernel
private theorem q158 : q108 4416 96=true := by decide +kernel
private theorem q159 : q108 4512 96=true := by decide +kernel
private theorem q160 : q108 4608 96=true := by decide +kernel
private theorem q161 : q108 4704 96=true := by decide +kernel
private theorem q162 : q108 4800 96=true := by decide +kernel
private theorem q163 : q108 4896 96=true := by decide +kernel
private theorem q164 : q108 4992 96=true := by decide +kernel
private theorem q165 : q108 5088 96=true := by decide +kernel
private theorem q166 : q108 5184 96=true := by decide +kernel
private theorem q167 : q108 5280 96=true := by decide +kernel
private theorem q168 : q108 5376 96=true := by decide +kernel
private theorem q169 : q108 5472 96=true := by decide +kernel
private theorem q170 : q108 5568 96=true := by decide +kernel
private theorem q171 : q108 5664 96=true := by decide +kernel
private theorem q172 : q108 5760 96=true := by decide +kernel
private theorem q173 : q108 5856 96=true := by decide +kernel
private theorem q174 : q108 5952 96=true := by decide +kernel
private theorem q175 : q108 6048 96=true := by decide +kernel
private theorem q176 : q108 6144 96=true := by decide +kernel
private theorem q177 : q108 6240 96=true := by decide +kernel
private theorem q178 : q108 6336 96=true := by decide +kernel
private theorem q179 : q108 6432 96=true := by decide +kernel
private theorem q180 : q108 6528 96=true := by decide +kernel
private theorem q181 : q108 6624 96=true := by decide +kernel
private theorem q182 : q108 6720 22=true := by decide +kernel
private theorem q183 (i : ℕ) (h : i < q101) : advance (q105 i)=q105 (i+1) := by
  change i<6742 at h
  by_cases h3360 : i<3360
  · by_cases h1632 : i<1632
    · by_cases h768 : i<768
      · by_cases h384 : i<384
        · by_cases h192 : i<192
          · by_cases h96 : i<96
            · exact q111 0 96 q112 i (by omega) (by omega)
            · exact q111 96 96 q113 i (by omega) (by omega)
          · by_cases h288 : i<288
            · exact q111 192 96 q114 i (by omega) (by omega)
            · exact q111 288 96 q115 i (by omega) (by omega)
        · by_cases h576 : i<576
          · by_cases h480 : i<480
            · exact q111 384 96 q116 i (by omega) (by omega)
            · exact q111 480 96 q117 i (by omega) (by omega)
          · by_cases h672 : i<672
            · exact q111 576 96 q118 i (by omega) (by omega)
            · exact q111 672 96 q119 i (by omega) (by omega)
      · by_cases h1152 : i<1152
        · by_cases h960 : i<960
          · by_cases h864 : i<864
            · exact q111 768 96 q120 i (by omega) (by omega)
            · exact q111 864 96 q121 i (by omega) (by omega)
          · by_cases h1056 : i<1056
            · exact q111 960 96 q122 i (by omega) (by omega)
            · exact q111 1056 96 q123 i (by omega) (by omega)
        · by_cases h1344 : i<1344
          · by_cases h1248 : i<1248
            · exact q111 1152 96 q124 i (by omega) (by omega)
            · exact q111 1248 96 q125 i (by omega) (by omega)
          · by_cases h1440 : i<1440
            · exact q111 1344 96 q126 i (by omega) (by omega)
            · by_cases h1536 : i<1536
              · exact q111 1440 96 q127 i (by omega) (by omega)
              · exact q111 1536 96 q128 i (by omega) (by omega)
    · by_cases h2496 : i<2496
      · by_cases h2016 : i<2016
        · by_cases h1824 : i<1824
          · by_cases h1728 : i<1728
            · exact q111 1632 96 q129 i (by omega) (by omega)
            · exact q111 1728 96 q130 i (by omega) (by omega)
          · by_cases h1920 : i<1920
            · exact q111 1824 96 q131 i (by omega) (by omega)
            · exact q111 1920 96 q132 i (by omega) (by omega)
        · by_cases h2208 : i<2208
          · by_cases h2112 : i<2112
            · exact q111 2016 96 q133 i (by omega) (by omega)
            · exact q111 2112 96 q134 i (by omega) (by omega)
          · by_cases h2304 : i<2304
            · exact q111 2208 96 q135 i (by omega) (by omega)
            · by_cases h2400 : i<2400
              · exact q111 2304 96 q136 i (by omega) (by omega)
              · exact q111 2400 96 q137 i (by omega) (by omega)
      · by_cases h2880 : i<2880
        · by_cases h2688 : i<2688
          · by_cases h2592 : i<2592
            · exact q111 2496 96 q138 i (by omega) (by omega)
            · exact q111 2592 96 q139 i (by omega) (by omega)
          · by_cases h2784 : i<2784
            · exact q111 2688 96 q140 i (by omega) (by omega)
            · exact q111 2784 96 q141 i (by omega) (by omega)
        · by_cases h3072 : i<3072
          · by_cases h2976 : i<2976
            · exact q111 2880 96 q142 i (by omega) (by omega)
            · exact q111 2976 96 q143 i (by omega) (by omega)
          · by_cases h3168 : i<3168
            · exact q111 3072 96 q144 i (by omega) (by omega)
            · by_cases h3264 : i<3264
              · exact q111 3168 96 q145 i (by omega) (by omega)
              · exact q111 3264 96 q146 i (by omega) (by omega)
  · by_cases h5088 : i<5088
    · by_cases h4224 : i<4224
      · by_cases h3744 : i<3744
        · by_cases h3552 : i<3552
          · by_cases h3456 : i<3456
            · exact q111 3360 96 q147 i (by omega) (by omega)
            · exact q111 3456 96 q148 i (by omega) (by omega)
          · by_cases h3648 : i<3648
            · exact q111 3552 96 q149 i (by omega) (by omega)
            · exact q111 3648 96 q150 i (by omega) (by omega)
        · by_cases h3936 : i<3936
          · by_cases h3840 : i<3840
            · exact q111 3744 96 q151 i (by omega) (by omega)
            · exact q111 3840 96 q152 i (by omega) (by omega)
          · by_cases h4032 : i<4032
            · exact q111 3936 96 q153 i (by omega) (by omega)
            · by_cases h4128 : i<4128
              · exact q111 4032 96 q154 i (by omega) (by omega)
              · exact q111 4128 96 q155 i (by omega) (by omega)
      · by_cases h4608 : i<4608
        · by_cases h4416 : i<4416
          · by_cases h4320 : i<4320
            · exact q111 4224 96 q156 i (by omega) (by omega)
            · exact q111 4320 96 q157 i (by omega) (by omega)
          · by_cases h4512 : i<4512
            · exact q111 4416 96 q158 i (by omega) (by omega)
            · exact q111 4512 96 q159 i (by omega) (by omega)
        · by_cases h4800 : i<4800
          · by_cases h4704 : i<4704
            · exact q111 4608 96 q160 i (by omega) (by omega)
            · exact q111 4704 96 q161 i (by omega) (by omega)
          · by_cases h4896 : i<4896
            · exact q111 4800 96 q162 i (by omega) (by omega)
            · by_cases h4992 : i<4992
              · exact q111 4896 96 q163 i (by omega) (by omega)
              · exact q111 4992 96 q164 i (by omega) (by omega)
    · by_cases h5952 : i<5952
      · by_cases h5472 : i<5472
        · by_cases h5280 : i<5280
          · by_cases h5184 : i<5184
            · exact q111 5088 96 q165 i (by omega) (by omega)
            · exact q111 5184 96 q166 i (by omega) (by omega)
          · by_cases h5376 : i<5376
            · exact q111 5280 96 q167 i (by omega) (by omega)
            · exact q111 5376 96 q168 i (by omega) (by omega)
        · by_cases h5664 : i<5664
          · by_cases h5568 : i<5568
            · exact q111 5472 96 q169 i (by omega) (by omega)
            · exact q111 5568 96 q170 i (by omega) (by omega)
          · by_cases h5760 : i<5760
            · exact q111 5664 96 q171 i (by omega) (by omega)
            · by_cases h5856 : i<5856
              · exact q111 5760 96 q172 i (by omega) (by omega)
              · exact q111 5856 96 q173 i (by omega) (by omega)
      · by_cases h6336 : i<6336
        · by_cases h6144 : i<6144
          · by_cases h6048 : i<6048
            · exact q111 5952 96 q174 i (by omega) (by omega)
            · exact q111 6048 96 q175 i (by omega) (by omega)
          · by_cases h6240 : i<6240
            · exact q111 6144 96 q176 i (by omega) (by omega)
            · exact q111 6240 96 q177 i (by omega) (by omega)
        · by_cases h6528 : i<6528
          · by_cases h6432 : i<6432
            · exact q111 6336 96 q178 i (by omega) (by omega)
            · exact q111 6432 96 q179 i (by omega) (by omega)
          · by_cases h6624 : i<6624
            · exact q111 6528 96 q180 i (by omega) (by omega)
            · by_cases h6720 : i<6720
              · exact q111 6624 96 q181 i (by omega) (by omega)
              · exact q111 6720 22 q182 i (by omega) (by omega)

private theorem q184 (n : ℕ) (hn : n ≤ q101) : prefixRound n=q105 n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change advance (prefixRound n) = _
    rw [ih (by omega)]
    exact q183 n (by omega)

private lemma q185 (j : ℕ) (hj : j ≤ 12288) :
    q98.testBit j = true ↔ ∃ i, q10 i=j := by
  have last : q10 q101=12290 := by rw [q10,q184 _ le_rfl]; decide +kernel
  have full : (q105 q101).bs=q98 := by decide +kernel
  rw [← full,← q184 _ le_rfl,q21]
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_,hi⟩
    by_contra! h; have := q13 h; omega

private lemma q186 (i : ℕ) (hi : i+1 ≤ 12288) :
    q32 (i+1) = q32 i + (if q98.testBit (i+1) then 1 else 0) := by
  classical
  rw [q32,q29]
  by_cases h : q98.testBit (i+1)=true
  · simp [h,(q185 _ hi).1 h]
  · simp [h,mt (q185 _ hi).2 h]

end Complementary


namespace Complementary
open OMA.S_oeis_a299635 Finset

private structure Sample where
  p : q77
  q26 : ℕ
  w : ℤ
  mass : ℤ
deriving DecidableEq

private def q187 (y : ℕ) : Sample := ⟨(q73,0),y,0,0⟩

private def q188 (i : ℕ) (q : Sample) : Sample :=
  let e : ℤ := 11*q.q26-6*i-3
  ⟨q79 i q.p,q.q26 + if q98.testBit (i+1) then 1 else 0,
    q.w + e*q.p.1,q.mass+|e|+3⟩

private def q189 (i : ℕ) (q : Sample) : ℕ → Sample
  | 0 => q
  | n+1 => q188 (i+n) (q189 i q n)

private lemma q190 (i m n : ℕ) (q : Sample) :
    q189 i q (m+n)=q189 (i+m) (q189 i q m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change q188 (i+(m+n)) (q189 i q (m+n))=q188 ((i+m)+n) (q189 (i+m) (q189 i q m) n)
    rw [ih,add_assoc]

private lemma q191 {L k n : ℕ} {q187₀ u v : Sample} (h : q189 L q187₀ k=u) (g : q189 (L+k) u n=v) :
    q189 L q187₀ (k+n)=v := by rw [q190,h,g]

private lemma q192 (L K N : ℕ) (hK : L+K ≤ 12288) (hN : q32 L=N) :
    let q := q189 L (q187 N) K
    q.p = q88 L K ∧ q.q26=q32 (L+K) ∧
    q.w = ∑ k ∈ range K, q90 (L+k)*(q88 L k).1 ∧
    q.mass = ∑ k ∈ range K, (|q90 (L+k)|+3) := by
  induction K with
  | zero => simp [q189,q187,q88,hN]
  | succ k ih =>
    obtain ⟨hp,hc,hw,hm⟩ := ih (by omega)
    simp only [q189,q188,q88,Finset.sum_range_succ]
    rw [hp,hc,hw,hm,show L+(k+1)=L+k+1 by omega,q186 _ (by omega)]
    simp only [q90,true_and]; omega

end Complementary


namespace Complementary
open OMA.S_oeis_a299635 Finset

private theorem q193 : Complementary.q32 6144=3331 := by
  have ha : q10 3330 ≤ 6144 := by rw [q10,q184 _ (by decide)]; decide +kernel
  have hb : 6144 < q10 3331 := by rw [q10,q184 _ (by decide)]; decide +kernel
  have hi := (q28 q13 6144 3330).2 ha
  have hj : ¬ 3331 < Complementary.q32 6144 := fun h ↦ (not_le_of_gt hb) ((q28 q13 _ _).1 h)
  change 3330<Complementary.q32 6144 at hi
  omega
private theorem q194 : q189 6144 (q187 3331) 64 = ⟨(4174993612,(-609080442)),3356,(-78599310844622),18733⟩ := by
  decide +kernel
private theorem q195 : q189 6144 (q187 3331) 128 = ⟨(3974470730,(-1178441442)),3400,(-153559398219730),37259⟩ := by
  exact q191 (k := 64) (n := 64) q194 (by decide +kernel)
private theorem q196 : q189 6144 (q187 3331) 192 = ⟨(3702671330,(-1698877997)),3441,(-205266406322842),50870⟩ := by
  exact q191 (k := 128) (n := 64) q195 (by decide +kernel)
private theorem q197 : q189 6144 (q187 3331) 256 = ⟨(3369590538,(-2162963601)),3477,(-243119626067403),61744⟩ := by
  exact q191 (k := 192) (n := 64) q196 (by decide +kernel)
private theorem q198 : q189 6144 (q187 3331) 320 = ⟨(2985660767,(-2565029613)),3511,(-275546444266727),72136⟩ := by
  exact q191 (k := 256) (n := 64) q197 (by decide +kernel)
private theorem q199 : q189 6144 (q187 3331) 384 = ⟨(2561490669,(-2901108633)),3550,(-300664505228805),81320⟩ := by
  exact q191 (k := 320) (n := 64) q198 (by decide +kernel)
private theorem q200 : q189 6144 (q187 3331) 448 = ⟨(2107630759,(-3168848025)),3583,(-317389565078118),88691⟩ := by
  exact q191 (k := 384) (n := 64) q199 (by decide +kernel)
private theorem q201 : q189 6144 (q187 3331) 512 = ⟨(1634367429,(-3367399506)),3617,(-337821402642414),99760⟩ := by
  exact q191 (k := 448) (n := 64) q200 (by decide +kernel)
private theorem q202 : q189 6144 (q187 3331) 576 = ⟨(1151546014,(-3497290350)),3661,(-346098023970246),105694⟩ := by
  exact q191 (k := 512) (n := 64) q201 (by decide +kernel)
private theorem q203 : q189 6144 (q187 3331) 640 = ⟨(668422898,(-3560281383)),3700,(-348686302680557),108561⟩ := by
  exact q191 (k := 576) (n := 64) q202 (by decide +kernel)
private theorem q204 : q189 6144 (q187 3331) 704 = ⟨(193545967,(-3559216470)),3739,(-348627407854561),109494⟩ := by
  exact q191 (k := 640) (n := 64) q203 (by decide +kernel)
private theorem q205 : q189 6144 (q187 3331) 768 = ⟨((-265337764),(-3497867659)),3776,(-348851694697571),113013⟩ := by
  exact q191 (k := 704) (n := 64) q204 (by decide +kernel)
private theorem q206 : q189 6144 (q187 3331) 832 = ⟨((-701348982),(-3380779711)),3815,(-351306494244947),118092⟩ := by
  exact q191 (k := 768) (n := 64) q205 (by decide +kernel)
private theorem q207 : q189 6144 (q187 3331) 896 = ⟨((-1108519244),(-3213117130)),3851,(-357878726946193),125468⟩ := by
  exact q191 (k := 832) (n := 64) q206 (by decide +kernel)
private theorem q208 : q189 6144 (q187 3331) 960 = ⟨((-1481812689),(-3000516378)),3885,(-367849214797754),133414⟩ := by
  exact q191 (k := 896) (n := 64) q207 (by decide +kernel)
private theorem q209 : q189 6144 (q187 3331) 1024 = ⟨((-1817128414),(-2748945476)),3917,(-377173609418038),139290⟩ := by
  exact q191 (k := 960) (n := 64) q208 (by decide +kernel)
private theorem q210 : q189 6144 (q187 3331) 1088 = ⟨((-2111286013),(-2464572669)),3950,(-383849604528728),142887⟩ := by
  exact q191 (k := 1024) (n := 64) q209 (by decide +kernel)
private theorem q211 : q189 6144 (q187 3331) 1152 = ⟨((-2361996499),(-2153645513)),3987,(-390961704624108),146251⟩ := by
  exact q191 (k := 1088) (n := 64) q210 (by decide +kernel)
private theorem q212 : q189 6144 (q187 3331) 1216 = ⟨((-2567820934),(-1822381289)),4025,(-403161789769816),151373⟩ := by
  exact q191 (k := 1152) (n := 64) q211 (by decide +kernel)
private theorem q213 : q189 6144 (q187 3331) 1280 = ⟨((-2728118997),(-1476869365)),4061,(-420024273583204),157923⟩ := by
  exact q191 (k := 1216) (n := 64) q212 (by decide +kernel)
private theorem q214 : q189 6144 (q187 3331) 1344 = ⟨((-2842989633),(-1122985742)),4101,(-447298310463288),167892⟩ := by
  exact q191 (k := 1280) (n := 64) q213 (by decide +kernel)
private theorem q215 : q189 6144 (q187 3331) 1408 = ⟨((-2913205641),(-766319866)),4136,(-478948994890809),179069⟩ := by
  exact q191 (k := 1344) (n := 64) q214 (by decide +kernel)
private theorem q216 : q189 6144 (q187 3331) 1472 = ⟨((-2940144106),(-412113465)),4173,(-512196210556084),190607⟩ := by
  exact q191 (k := 1408) (n := 64) q215 (by decide +kernel)
private theorem q217 : q189 6144 (q187 3331) 1536 = ⟨((-2925714317),(-65211055)),4211,(-552318106762595),204464⟩ := by
  exact q191 (k := 1472) (n := 64) q216 (by decide +kernel)
private theorem q218 : q189 6144 (q187 3331) 1600 = ⟨((-2872284572),269978424),4249,(-599180031844421),220805⟩ := by
  exact q191 (k := 1536) (n := 64) q217 (by decide +kernel)
private theorem q219 : q189 6144 (q187 3331) 1664 = ⟨((-2782609279),589509523),4281,(-646120503036316),237573⟩ := by
  exact q191 (k := 1600) (n := 64) q218 (by decide +kernel)
private theorem q220 : q189 6144 (q187 3331) 1728 = ⟨((-2659757358),889918461),4314,(-688078530394015),253151⟩ := by
  exact q191 (k := 1664) (n := 64) q219 (by decide +kernel)
private theorem q221 : q189 6144 (q187 3331) 1792 = ⟨((-2507043058),1168232419),4352,(-727635748316531),268639⟩ := by
  exact q191 (k := 1728) (n := 64) q220 (by decide +kernel)
private theorem q222 : q189 6144 (q187 3331) 1856 = ⟨((-2327959845),1421970755),4390,(-770831429145923),286688⟩ := by
  exact q191 (k := 1792) (n := 64) q221 (by decide +kernel)
private theorem q223 : q189 6144 (q187 3331) 1920 = ⟨((-2126118097),1649139071),4424,(-812373609569471),305494⟩ := by
  exact q191 (k := 1856) (n := 64) q222 (by decide +kernel)
private theorem q224 : q189 6144 (q187 3331) 1984 = ⟨((-1905187086),1848216970),4460,(-849057257648959),323869⟩ := by
  exact q191 (k := 1920) (n := 64) q223 (by decide +kernel)
private theorem q225 : q189 6144 (q187 3331) 2048 = ⟨((-1668841648),2018140395),4495,(-882359785523407),342660⟩ := by
  exact q191 (k := 1984) (n := 64) q224 (by decide +kernel)
private theorem q226 : q189 6144 (q187 3331) 2112 = ⟨((-1420713780),2158279375),4535,(-915408004953441),364276⟩ := by
  exact q191 (k := 2048) (n := 64) q225 (by decide +kernel)
private theorem q227 : q189 6144 (q187 3331) 2176 = ⟨((-1164349336),2268412003),4566,(-942011801032329),384977⟩ := by
  exact q191 (k := 2112) (n := 64) q226 (by decide +kernel)
private theorem q228 : q189 6144 (q187 3331) 2240 = ⟨((-903169856),2348695429),4600,(-962022255601805),404488⟩ := by
  exact q191 (k := 2176) (n := 64) q227 (by decide +kernel)
private theorem q229 : q189 6144 (q187 3331) 2304 = ⟨((-640439548),2399634536),4634,(-975899986554574),422556⟩ := by
  exact q191 (k := 2240) (n := 64) q228 (by decide +kernel)
private theorem q230 : q189 6144 (q187 3331) 2368 = ⟨((-379237314),2422049020),4668,(-984603489119777),439786⟩ := by
  exact q191 (k := 2304) (n := 64) q229 (by decide +kernel)
private theorem q231 : q189 6144 (q187 3331) 2432 = ⟨((-122433608),2417039447),4703,(-989256367891164),458422⟩ := by
  exact q191 (k := 2368) (n := 64) q230 (by decide +kernel)
private theorem q232 : q189 6144 (q187 3331) 2496 = ⟨(127327940,2385952874),4734,(-989309967126441),475395⟩ := by
  exact q191 (k := 2432) (n := 64) q231 (by decide +kernel)
private theorem q233 : q189 6144 (q187 3331) 2560 = ⟨(367644549,2330348476),4763,(-986037668723627),489066⟩ := by
  exact q191 (k := 2496) (n := 64) q232 (by decide +kernel)
private theorem q234 : q189 6144 (q187 3331) 2624 = ⟨(596364104,2251963681),4802,(-980376167079287),500876⟩ := by
  exact q191 (k := 2560) (n := 64) q233 (by decide +kernel)
private theorem q235 : q189 6144 (q187 3331) 2688 = ⟨(811591099,2152681117),4836,(-970602038437833),514928⟩ := by
  exact q191 (k := 2624) (n := 64) q234 (by decide +kernel)
private theorem q236 : q189 6144 (q187 3331) 2752 = ⟨(1011689074,2034496754),4860,(-961833227082093),524886⟩ := by
  exact q191 (k := 2688) (n := 64) q235 (by decide +kernel)
private theorem q237 : q189 6144 (q187 3331) 2816 = ⟨(1195279820,1899489512),4895,(-956949959010903),529507⟩ := by
  exact q191 (k := 2752) (n := 64) q236 (by decide +kernel)
private theorem q238 : q189 6144 (q187 3331) 2880 = ⟨(1361239670,1749792516),4919,(-955129189456371),532278⟩ := by
  exact q191 (k := 2816) (n := 64) q237 (by decide +kernel)
private theorem q239 : q189 6144 (q187 3331) 2944 = ⟨(1508693268,1587566190),4951,(-960000235751905),535855⟩ := by
  exact q191 (k := 2880) (n := 64) q238 (by decide +kernel)
private theorem q240 : q189 6144 (q187 3331) 3008 = ⟨(1637005096,1414973383),4982,(-968586716477852),541480⟩ := by
  exact q191 (k := 2944) (n := 64) q239 (by decide +kernel)
private theorem q241 : q189 6144 (q187 3331) 3072 = ⟨(1745769042,1234156503),5014,(-983399447492738),550418⟩ := by
  exact q191 (k := 3008) (n := 64) q240 (by decide +kernel)
private theorem q242 : q189 6144 (q187 3331) 3136 = ⟨(1834796419,1047216837),5043,(-1002147154155077),561052⟩ := by
  exact q191 (k := 3072) (n := 64) q241 (by decide +kernel)
private theorem q243 : q189 6144 (q187 3331) 3200 = ⟨(1904102617,856196019),5075,(-1031180322828364),576759⟩ := by
  exact q191 (k := 3136) (n := 64) q242 (by decide +kernel)
private theorem q244 : q189 6144 (q187 3331) 3264 = ⟨(1953892747,663059669),5114,(-1057678809202213),590686⟩ := by
  exact q191 (k := 3200) (n := 64) q243 (by decide +kernel)
private theorem q245 : q189 6144 (q187 3331) 3328 = ⟨(1984546424,469683141),5156,(-1076737362308682),600556⟩ := by
  exact q191 (k := 3264) (n := 64) q244 (by decide +kernel)
private theorem q246 : q189 6144 (q187 3331) 3392 = ⟨(1996602103,277839385),5196,(-1089289195093851),607051⟩ := by
  exact q191 (k := 3328) (n := 64) q245 (by decide +kernel)
private theorem q247 : q189 6144 (q187 3331) 3456 = ⟨(1990740973,89188837),5229,(-1099871318377512),612547⟩ := by
  exact q191 (k := 3392) (n := 64) q246 (by decide +kernel)
private theorem q248 : q189 6144 (q187 3331) 3520 = ⟨(1967770814,(-94728780)),5267,(-1106224763188023),615944⟩ := by
  exact q191 (k := 3456) (n := 64) q247 (by decide +kernel)
private theorem q249 : q189 6144 (q187 3331) 3584 = ⟨(1928609834,(-272500785)),5300,(-1114419654952541),620344⟩ := by
  exact q191 (k := 3520) (n := 64) q248 (by decide +kernel)
private theorem q250 : q189 6144 (q187 3331) 3648 = ⟨(1874270768,(-442846145)),5335,(-1122202459459266),624625⟩ := by
  exact q191 (k := 3584) (n := 64) q249 (by decide +kernel)
private theorem q251 : q189 6144 (q187 3331) 3712 = ⟨(1805845278,(-604618427)),5370,(-1129091885880788),628556⟩ := by
  exact q191 (k := 3648) (n := 64) q250 (by decide +kernel)
private theorem q252 : q189 6144 (q187 3331) 3776 = ⟨(1724488877,(-756807283)),5400,(-1139026147916411),634392⟩ := by
  exact q191 (k := 3712) (n := 64) q251 (by decide +kernel)
private theorem q253 : q189 6144 (q187 3331) 3840 = ⟨(1631406402,(-898538505)),5432,(-1153656232998608),643299⟩ := by
  exact q191 (k := 3776) (n := 64) q252 (by decide +kernel)
private theorem q254 : q189 6144 (q187 3331) 3904 = ⟨(1527838156,(-1029072830)),5476,(-1164303541396025),650184⟩ := by
  exact q191 (k := 3840) (n := 64) q253 (by decide +kernel)
private theorem q255 : q189 6144 (q187 3331) 3968 = ⟨(1415046837,(-1147803630)),5512,(-1168754146863681),653386⟩ := by
  exact q191 (k := 3904) (n := 64) q254 (by decide +kernel)
private theorem q256 : q189 6144 (q187 3331) 4032 = ⟨(1294305232,(-1254253553)),5548,(-1173520479296575),657096⟩ := by
  exact q191 (k := 3968) (n := 64) q255 (by decide +kernel)
private theorem q257 : q189 6144 (q187 3331) 4096 = ⟨(1166884736,(-1348070273)),5578,(-1178116695746717),661039⟩ := by
  exact q191 (k := 4032) (n := 64) q256 (by decide +kernel)
private theorem q258 : q189 6144 (q187 3331) 4160 = ⟨(1034044815,(-1429021489)),5619,(-1181867871999299),664599⟩ := by
  exact q191 (k := 4096) (n := 64) q257 (by decide +kernel)
private theorem q259 : q189 6144 (q187 3331) 4224 = ⟨(897023318,(-1496989227)),5655,(-1182690243682764),665917⟩ := by
  exact q191 (k := 4160) (n := 64) q258 (by decide +kernel)
private theorem q260 : q189 6144 (q187 3331) 4288 = ⟨(757027720,(-1551963613)),5693,(-1182490718614334),666583⟩ := by
  exact q191 (k := 4224) (n := 64) q259 (by decide +kernel)
private theorem q261 : q189 6144 (q187 3331) 4352 = ⟨(615227263,(-1594036176)),5732,(-1180305707364946),670012⟩ := by
  exact q191 (k := 4288) (n := 64) q260 (by decide +kernel)
private theorem q262 : q189 6144 (q187 3331) 4416 = ⟨(472745996,(-1623392819)),5766,(-1177920513859212),674594⟩ := by
  exact q191 (k := 4352) (n := 64) q261 (by decide +kernel)
private theorem q263 : q189 6144 (q187 3331) 4480 = ⟨(330656718,(-1640306490)),5799,(-1176351231390192),678635⟩ := by
  exact q191 (k := 4416) (n := 64) q262 (by decide +kernel)
private theorem q264 : q189 6144 (q187 3331) 4544 = ⟨(189975775,(-1645129710)),5832,(-1175640320219859),681552⟩ := by
  exact q191 (k := 4480) (n := 64) q263 (by decide +kernel)
private theorem q265 : q189 6144 (q187 3331) 4608 = ⟨(51658669,(-1638287005)),5868,(-1175354366101807),684115⟩ := by
  exact q191 (k := 4544) (n := 64) q264 (by decide +kernel)
private theorem q266 : q189 6144 (q187 3331) 4672 = ⟨((-83403506),(-1620267292)),5900,(-1175317475937047),685257⟩ := by
  exact q191 (k := 4608) (n := 64) q265 (by decide +kernel)
private theorem q267 : q189 6144 (q187 3331) 4736 = ⟨((-214386865),(-1591616284)),5937,(-1175394946585656),686024⟩ := by
  exact q191 (k := 4672) (n := 64) q266 (by decide +kernel)
private theorem q268 : q189 6144 (q187 3331) 4800 = ⟨((-340536817),(-1552929057)),5970,(-1175294776073453),686913⟩ := by
  exact q191 (k := 4736) (n := 64) q267 (by decide +kernel)
private theorem q269 : q189 6144 (q187 3331) 4864 = ⟨((-461169476),(-1504842705)),6004,(-1174773680772270),688382⟩ := by
  exact q191 (k := 4800) (n := 64) q268 (by decide +kernel)
private theorem q270 : q189 6144 (q187 3331) 4928 = ⟨((-575672429),(-1448029227)),6040,(-1175141617943122),689486⟩ := by
  exact q191 (k := 4864) (n := 64) q269 (by decide +kernel)
private theorem q271 : q189 6144 (q187 3331) 4992 = ⟨((-683504900),(-1383188636)),6076,(-1175223545009028),690078⟩ := by
  exact q191 (k := 4928) (n := 64) q270 (by decide +kernel)
private theorem q272 : q189 6144 (q187 3331) 5056 = ⟨((-784197372),(-1311042342)),6114,(-1177462183616976),693309⟩ := by
  exact q191 (k := 4992) (n := 64) q271 (by decide +kernel)
private theorem q273 : q189 6144 (q187 3331) 5120 = ⟨((-877350736),(-1232326843)),6150,(-1180089117942742),696648⟩ := by
  exact q191 (k := 5056) (n := 64) q272 (by decide +kernel)
private theorem q274 : q189 6144 (q187 3331) 5184 = ⟨((-962634952),(-1147787741)),6188,(-1184136433103496),701228⟩ := by
  exact q191 (k := 5120) (n := 64) q273 (by decide +kernel)
private theorem q275 : q189 6144 (q187 3331) 5248 = ⟨((-1039787340),(-1058174100)),6219,(-1188498010314002),705784⟩ := by
  exact q191 (k := 5184) (n := 64) q274 (by decide +kernel)
private theorem q276 : q189 6144 (q187 3331) 5312 = ⟨((-1108610472),(-964233151)),6259,(-1194755471026844),711779⟩ := by
  exact q191 (k := 5248) (n := 64) q275 (by decide +kernel)
private theorem q277 : q189 6144 (q187 3331) 5376 = ⟨((-1168969783),(-866705415)),6299,(-1204565943353025),720566⟩ := by
  exact q191 (k := 5312) (n := 64) q276 (by decide +kernel)
private theorem q278 : q189 6144 (q187 3331) 5440 = ⟨((-1220790872),(-766320140)),6337,(-1217953388192711),731958⟩ := by
  exact q191 (k := 5376) (n := 64) q277 (by decide +kernel)
private theorem q279 : q189 6144 (q187 3331) 5504 = ⟨((-1264056620),(-663791172)),6375,(-1237139999531840),747583⟩ := by
  exact q191 (k := 5440) (n := 64) q278 (by decide +kernel)
private theorem q280 : q189 6144 (q187 3331) 5568 = ⟨((-1298804039),(-559813175)),6409,(-1255788724925091),762326⟩ := by
  exact q191 (k := 5504) (n := 64) q279 (by decide +kernel)
private theorem q281 : q189 6144 (q187 3331) 5632 = ⟨((-1325121046),(-455058252)),6446,(-1276748459438254),778486⟩ := by
  exact q191 (k := 5568) (n := 64) q280 (by decide +kernel)
private theorem q282 : q189 6144 (q187 3331) 5696 = ⟨((-1343143039),(-350172932)),6485,(-1300088637584144),796162⟩ := by
  exact q191 (k := 5632) (n := 64) q281 (by decide +kernel)
private theorem q283 : q189 6144 (q187 3331) 5760 = ⟨((-1353049445),(-245775520)),6521,(-1327078993298163),816366⟩ := by
  exact q191 (k := 5696) (n := 64) q282 (by decide +kernel)
private theorem q284 : q189 6144 (q187 3331) 5824 = ⟨((-1355060162),(-142453801)),6562,(-1355751276214354),837723⟩ := by
  exact q191 (k := 5760) (n := 64) q283 (by decide +kernel)
private theorem q285 : q189 6144 (q187 3331) 5888 = ⟨((-1349432005),(-40763110)),6602,(-1390854859592743),863863⟩ := by
  exact q191 (k := 5824) (n := 64) q284 (by decide +kernel)
private theorem q286 : q189 6144 (q187 3331) 5952 = ⟨((-1336455118),58775294),6635,(-1426665824422221),890705⟩ := by
  exact q191 (k := 5888) (n := 64) q285 (by decide +kernel)
private theorem q287 : q189 6144 (q187 3331) 6016 = ⟨((-1316449431),155675503),6672,(-1460832940802192),916643⟩ := by
  exact q191 (k := 5952) (n := 64) q286 (by decide +kernel)
private theorem q288 : q189 6144 (q187 3331) 6080 = ⟨((-1289761145),249487969),6709,(-1497564918590480),945010⟩ := by
  exact q191 (k := 6016) (n := 64) q287 (by decide +kernel)
private theorem q289 : q189 6144 (q187 3331) 6144 = ⟨((-1256759277),339800198),6742,(-1534557950151267),974233⟩ := by
  exact q191 (k := 6080) (n := 64) q288 (by decide +kernel)
private theorem q290 :
    (∑ k ∈ range 6144, q90 (6144+k)*(q88 6144 k).1) = -1534557950151267 ∧
    (∑ k ∈ range 6144, (|q90 (6144+k)|+3)) = 974233 := by
  obtain ⟨_,_,h₁,h₂⟩ := q192 6144 6144 3331 (by decide) q193
  rw [q289] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩
private theorem q291 : Complementary.q32 4096=2214 := by
  have ha : q10 2213 ≤ 4096 := by rw [q10,q184 _ (by decide)]; decide +kernel
  have hb : 4096 < q10 2214 := by rw [q10,q184 _ (by decide)]; decide +kernel
  have hi := (q28 q13 4096 2213).2 ha
  have hj : ¬ 2214 < Complementary.q32 4096 := fun h ↦ (not_le_of_gt hb) ((q28 q13 _ _).1 h)
  change 2213<Complementary.q32 4096 at hi
  omega
private theorem q292 : q189 4096 (q187 2214) 64 = ⟨(4084695013,(-899608189)),2248,(-69272543784565),16656⟩ := by
  decide +kernel
private theorem q293 : q189 4096 (q187 2214) 128 = ⟨(3703413534,(-1699559878)),2285,(-124399609197190),30927⟩ := by
  exact q191 (k := 64) (n := 64) q292 (by decide +kernel)
private theorem q294 : q189 4096 (q187 2214) 192 = ⟨(3184160274,(-2373219368)),2320,(-169049256703309),44045⟩ := by
  exact q191 (k := 128) (n := 64) q293 (by decide +kernel)
private theorem q295 : q189 4096 (q187 2214) 256 = ⟨(2562232166,(-2902813188)),2361,(-203829208186272),56219⟩ := by
  exact q191 (k := 192) (n := 64) q294 (by decide +kernel)
private theorem q296 : q189 4096 (q187 2214) 320 = ⟨(1873254211,(-3278955887)),2392,(-228463646517324),67592⟩ := by
  exact q191 (k := 256) (n := 64) q295 (by decide +kernel)
private theorem q297 : q189 4096 (q187 2214) 384 = ⟨(1151558937,(-3499867554)),2434,(-241451782704420),76052⟩ := by
  exact q191 (k := 320) (n := 64) q296 (by decide +kernel)
private theorem q298 : q189 4096 (q187 2214) 448 = ⟨(428893990,(-3570379363)),2478,(-244460441009991),79520⟩ := by
  exact q191 (k := 384) (n := 64) q297 (by decide +kernel)
private theorem q299 : q189 4096 (q187 2214) 512 = ⟨((-266544647),(-3500813230)),2517,(-244580134097296),80878⟩ := by
  exact q191 (k := 448) (n := 64) q298 (by decide +kernel)
private theorem q300 : q189 4096 (q187 2214) 576 = ⟨((-910771273),(-3305809434)),2557,(-247064843068666),84863⟩ := by
  exact q191 (k := 512) (n := 64) q299 (by decide +kernel)
private theorem q301 : q189 4096 (q187 2214) 640 = ⟨((-1484389114),(-3003163104)),2586,(-251995360661058),89319⟩ := by
  exact q191 (k := 576) (n := 64) q300 (by decide +kernel)
private theorem q302 : q189 4096 (q187 2214) 704 = ⟨((-1972723847),(-2612717404)),2620,(-253989297111375),90713⟩ := by
  exact q191 (k := 640) (n := 64) q301 (by decide +kernel)
private theorem q303 : q189 4096 (q187 2214) 768 = ⟨((-2365750676),(-2155349133)),2655,(-253974714281404),91640⟩ := by
  exact q191 (k := 704) (n := 64) q302 (by decide +kernel)
private theorem q304 : q189 4096 (q187 2214) 832 = ⟨((-2657854616),(-1652071283)),2691,(-257043764274948),93043⟩ := by
  exact q191 (k := 768) (n := 64) q303 (by decide +kernel)
private theorem q305 : q189 4096 (q187 2214) 896 = ⟨((-2847462758),(-1123267224)),2731,(-266389581392990),96600⟩ := by
  exact q191 (k := 832) (n := 64) q304 (by decide +kernel)
private theorem q306 : q189 4096 (q187 2214) 960 = ⟨((-2936584789),(-588063173)),2761,(-275346462445382),99891⟩ := by
  exact q191 (k := 896) (n := 64) q305 (by decide +kernel)
private theorem q307 : q189 4096 (q187 2214) 1024 = ⟨((-2930294790),(-63838605)),2800,(-285424592000310),103510⟩ := by
  exact q191 (k := 960) (n := 64) q306 (by decide +kernel)
private theorem q308 : q189 4096 (q187 2214) 1088 = ⟨((-2836183127),434130862),2832,(-296269004366812),107446⟩ := by
  exact q191 (k := 1024) (n := 64) q307 (by decide +kernel)
private theorem q309 : q189 4096 (q187 2214) 1152 = ⟨((-2663803021),892907640),2862,(-299941158606356),109193⟩ := by
  exact q191 (k := 1088) (n := 64) q308 (by decide +kernel)
private theorem q310 : q189 4096 (q187 2214) 1216 = ⟨((-2424131879),1302015571),2900,(-300912547477471),109981⟩ := by
  exact q191 (k := 1152) (n := 64) q309 (by decide +kernel)
private theorem q311 : q189 4096 (q187 2214) 1280 = ⟨((-2129063306),1653466587),2934,(-304057779797565),111546⟩ := by
  exact q191 (k := 1216) (n := 64) q310 (by decide +kernel)
private theorem q312 : q189 4096 (q187 2214) 1344 = ⟨((-1790941627),1941705361),2969,(-308126701131358),113813⟩ := by
  exact q191 (k := 1280) (n := 64) q311 (by decide +kernel)
private theorem q313 : q189 4096 (q187 2214) 1408 = ⟨((-1422147221),2163486945),3007,(-312897125466985),117024⟩ := by
  exact q191 (k := 1344) (n := 64) q312 (by decide +kernel)
private theorem q314 : q189 4096 (q187 2214) 1472 = ⟨((-1034737732),2317701797),3042,(-316491104947989),120156⟩ := by
  exact q191 (k := 1408) (n := 64) q313 (by decide +kernel)
private theorem q315 : q189 4096 (q187 2214) 1536 = ⟨((-640147486),2405161996),3075,(-318466550635565),122692⟩ := by
  exact q191 (k := 1472) (n := 64) q314 (by decide +kernel)
private theorem q316 : q189 4096 (q187 2214) 1600 = ⟨((-248945200),2428361003),3111,(-319375890400418),124984⟩ := by
  exact q191 (k := 1536) (n := 64) q315 (by decide +kernel)
private theorem q317 : q189 4096 (q187 2214) 1664 = ⟨(129351798,2391218201),3140,(-319540956801182),126256⟩ := by
  exact q191 (k := 1600) (n := 64) q316 (by decide +kernel)
private theorem q318 : q189 4096 (q187 2214) 1728 = ⟨(486410071,2298817952),3172,(-320602022303989),129533⟩ := by
  exact q191 (k := 1664) (n := 64) q317 (by decide +kernel)
private theorem q319 : q189 4096 (q187 2214) 1792 = ⟨(815163496,2157151273),3204,(-323514608841853),134121⟩ := by
  exact q191 (k := 1728) (n := 64) q318 (by decide +kernel)
private theorem q320 : q189 4096 (q187 2214) 1856 = ⟨(1109852653,1972867056),3235,(-331068609431398),142055⟩ := by
  exact q191 (k := 1792) (n := 64) q319 (by decide +kernel)
private theorem q321 : q189 4096 (q187 2214) 1920 = ⟨(1366025568,1753038027),3262,(-344464054433026),152950⟩ := by
  exact q191 (k := 1856) (n := 64) q320 (by decide +kernel)
private theorem q322 : q189 4096 (q187 2214) 1984 = ⟨(1580505430,1504945619),3297,(-363756375378272),166234⟩ := by
  exact q191 (k := 1920) (n := 64) q321 (by decide +kernel)
private theorem q323 : q189 4096 (q187 2214) 2048 = ⟨(1751330869,1235886579),3331,(-389160247880971),181643⟩ := by
  exact q191 (k := 1984) (n := 64) q322 (by decide +kernel)
private theorem q324 : q189 4096 (q187 2214) 2112 = ⟨(1877674288,953003116),3356,(-422929571114987),200376⟩ := by
  exact q191 (k := 2048) (n := 64) q323 (by decide +kernel)
private theorem q325 : q189 4096 (q187 2214) 2176 = ⟨(1959743323,663137578),3400,(-458116481559514),218902⟩ := by
  exact q191 (k := 2112) (n := 64) q324 (by decide +kernel)
private theorem q326 : q189 4096 (q187 2214) 2240 = ⟨(1998670279,372711658),3441,(-484705421031608),232513⟩ := by
  exact q191 (k := 2176) (n := 64) q325 (by decide +kernel)
private theorem q327 : q189 4096 (q187 2214) 2304 = ⟨(1996393809,87629736),3477,(-506079109874714),243387⟩ := by
  exact q191 (k := 2240) (n := 64) q326 (by decide +kernel)
private theorem q328 : q189 4096 (q187 2214) 2368 = ⟨(1955536697,(-186794776)),3511,(-526262696291753),253779⟩ := by
  exact q191 (k := 2304) (n := 64) q327 (by decide +kernel)
private theorem q329 : q189 4096 (q187 2214) 2432 = ⟨(1879283139,(-445891448)),3550,(-543556504281399),262963⟩ := by
  exact q191 (k := 2368) (n := 64) q328 (by decide +kernel)
private theorem q330 : q189 4096 (q187 2214) 2496 = ⟨(1771258279,(-685665031)),3583,(-556666069795034),270334⟩ := by
  exact q191 (k := 2432) (n := 64) q329 (by decide +kernel)
private theorem q331 : q189 4096 (q187 2214) 2560 = ⟨(1635412429,(-902809692)),3617,(-575236695017292),281403⟩ := by
  exact q191 (k := 2496) (n := 64) q330 (by decide +kernel)
private theorem q332 : q189 4096 (q187 2214) 2624 = ⟨(1475911888,(-1094707416)),3661,(-584270181366309),287337⟩ := by
  exact q191 (k := 2560) (n := 64) q331 (by decide +kernel)
private theorem q333 : q189 4096 (q187 2214) 2688 = ⟨(1297037745,(-1259412655)),3700,(-588040367216941),290204⟩ := by
  exact q191 (k := 2624) (n := 64) q332 (by decide +kernel)
private theorem q334 : q189 4096 (q187 2214) 2752 = ⟨(1103093849,(-1395625358)),3739,(-587648294867209),291137⟩ := by
  exact q191 (k := 2688) (n := 64) q333 (by decide +kernel)
private theorem q335 : q189 4096 (q187 2214) 2816 = ⟨(898324564,(-1502654408)),3776,(-584360980883617),294656⟩ := by
  exact q191 (k := 2752) (n := 64) q334 (by decide +kernel)
private theorem q336 : q189 4096 (q187 2214) 2880 = ⟨(686842792,(-1580373457)),3815,(-580525751621943),299735⟩ := by
  exact q191 (k := 2816) (n := 64) q335 (by decide +kernel)
private theorem q337 : q189 4096 (q187 2214) 2944 = ⟨(472568333,(-1629170964)),3851,(-576388002756171),307111⟩ := by
  exact q191 (k := 2880) (n := 64) q336 (by decide +kernel)
private theorem q338 : q189 4096 (q187 2214) 3008 = ⟨(259176546,(-1649896196)),3885,(-573497810897228),315057⟩ := by
  exact q191 (k := 2944) (n := 64) q337 (by decide +kernel)
private theorem q339 : q189 4096 (q187 2214) 3072 = ⟨(50056933,(-1643802648)),3917,(-572578016029283),320933⟩ := by
  exact q191 (k := 3008) (n := 64) q338 (by decide +kernel)
private theorem q340 : q189 4096 (q187 2214) 3136 = ⟨((-151718725),(-1612490338)),3950,(-572737222965373),324530⟩ := by
  exact q191 (k := 3072) (n := 64) q339 (by decide +kernel)
private theorem q341 : q189 4096 (q187 2214) 3200 = ⟨((-343419307),(-1557848126)),3987,(-573530447531182),327894⟩ := by
  exact q191 (k := 3136) (n := 64) q340 (by decide +kernel)
private theorem q342 : q189 4096 (q187 2214) 3264 = ⟨((-522669036),(-1481997135)),4025,(-575697067072199),333016⟩ := by
  exact q191 (k := 3200) (n := 64) q341 (by decide +kernel)
private theorem q343 : q189 4096 (q187 2214) 3328 = ⟨((-687454587),(-1387236129)),4061,(-579555235469742),339566⟩ := by
  exact q191 (k := 3264) (n := 64) q342 (by decide +kernel)
private theorem q344 : q189 4096 (q187 2214) 3392 = ⟨((-836125463),(-1275989611)),4101,(-587020774290125),349535⟩ := by
  exact q191 (k := 3328) (n := 64) q343 (by decide +kernel)
private theorem q345 : q189 4096 (q187 2214) 3456 = ⟨((-967388413),(-1150759111)),4136,(-596933156114791),360712⟩ := by
  exact q191 (k := 3392) (n := 64) q344 (by decide +kernel)
private theorem q346 : q189 4096 (q187 2214) 3520 = ⟨((-1080296646),(-1014078287)),4173,(-608573445770909),372250⟩ := by
  exact q191 (k := 3456) (n := 64) q345 (by decide +kernel)
private theorem q347 : q189 4096 (q187 2214) 3584 = ⟨((-1174234675),(-868471949)),4211,(-624010132520970),386107⟩ := by
  exact q191 (k := 3520) (n := 64) q346 (by decide +kernel)
private theorem q348 : q189 4096 (q187 2214) 3648 = ⟨((-1248899526),(-716419394)),4249,(-643607753787419),402448⟩ := by
  exact q191 (k := 3584) (n := 64) q347 (by decide +kernel)
private theorem q349 : q189 4096 (q187 2214) 3712 = ⟨((-1304279024),(-560322010)),4281,(-664779806729345),419216⟩ := by
  exact q191 (k := 3648) (n := 64) q348 (by decide +kernel)
private theorem q350 : q189 4096 (q187 2214) 3776 = ⟨((-1340627863),(-402475297)),4314,(-685136655742393),434794⟩ := by
  exact q191 (k := 3712) (n := 64) q349 (by decide +kernel)
private theorem q351 : q189 4096 (q187 2214) 3840 = ⟨((-1358442036),(-245045143)),4352,(-705801794029164),450282⟩ := by
  exact q191 (k := 3776) (n := 64) q350 (by decide +kernel)
private theorem q352 : q189 4096 (q187 2214) 3904 = ⟨((-1358432236),(-90048312)),4390,(-730085446822280),468331⟩ := by
  exact q191 (k := 3840) (n := 64) q351 (by decide +kernel)
private theorem q353 : q189 4096 (q187 2214) 3968 = ⟨((-1341496751),60663060),4424,(-755243924557691),487137⟩ := by
  exact q191 (k := 3904) (n := 64) q352 (by decide +kernel)
private theorem q354 : q189 4096 (q187 2214) 4032 = ⟨((-1308694281),205413165),4460,(-779362508180693),505512⟩ := by
  exact q191 (k := 3968) (n := 64) q353 (by decide +kernel)
private theorem q355 : q189 4096 (q187 2214) 4096 = ⟨((-1261217100),342710674),4495,(-803292258298858),524303⟩ := by
  exact q191 (k := 4032) (n := 64) q354 (by decide +kernel)
private theorem q356 : q189 4096 (q187 2214) 4160 = ⟨((-1200364936),471253597),4535,(-829667619035540),545919⟩ := by
  exact q191 (k := 4096) (n := 64) q355 (by decide +kernel)
private theorem q357 : q189 4096 (q187 2214) 4224 = ⟨((-1127519792),589931118),4566,(-853582064361011),566620⟩ := by
  exact q191 (k := 4160) (n := 64) q356 (by decide +kernel)
private theorem q358 : q189 4096 (q187 2214) 4288 = ⟨((-1044122081),697822766),4600,(-874585773428656),586131⟩ := by
  exact q191 (k := 4224) (n := 64) q357 (by decide +kernel)
private theorem q359 : q189 4096 (q187 2214) 4352 = ⟨((-951648106),794195123),4634,(-892464800668664),604199⟩ := by
  exact q191 (k := 4288) (n := 64) q358 (by decide +kernel)
private theorem q360 : q189 4096 (q187 2214) 4416 = ⟨((-851589191),878496473),4668,(-907844291042310),621429⟩ := by
  exact q191 (k := 4352) (n := 64) q359 (by decide +kernel)
private theorem q361 : q189 4096 (q187 2214) 4480 = ⟨((-745432504),950349609),4703,(-922594968228478),640065⟩ := by
  exact q191 (k := 4416) (n := 64) q360 (by decide +kernel)
private theorem q362 : q189 4096 (q187 2214) 4544 = ⟨((-634643634),1009543100),4734,(-934227142877978),657038⟩ := by
  exact q191 (k := 4480) (n := 64) q361 (by decide +kernel)
private theorem q363 : q189 4096 (q187 2214) 4608 = ⟨((-520650999),1056021319),4763,(-942051897253641),670709⟩ := by
  exact q191 (k := 4544) (n := 64) q362 (by decide +kernel)
private theorem q364 : q189 4096 (q187 2214) 4672 = ⟨((-404832109),1089873445),4802,(-947404251647323),682519⟩ := by
  exact q191 (k := 4608) (n := 64) q363 (by decide +kernel)
private theorem q365 : q189 4096 (q187 2214) 4736 = ⟨((-288501615),1111321704),4836,(-952208722448539),696571⟩ := by
  exact q191 (k := 4672) (n := 64) q364 (by decide +kernel)
private theorem q366 : q189 4096 (q187 2214) 4800 = ⟨((-172901143),1120709090),4860,(-954545715403429),706529⟩ := by
  exact q191 (k := 4736) (n := 64) q365 (by decide +kernel)
private theorem q367 : q189 4096 (q187 2214) 4864 = ⟨((-59190893),1118486722),4895,(-955065084543962),711150⟩ := by
  exact q191 (k := 4800) (n := 64) q366 (by decide +kernel)
private theorem q368 : q189 4096 (q187 2214) 4928 = ⟨(51557129,1105201079),4919,(-955156068614777),713921⟩ := by
  exact q191 (k := 4864) (n := 64) q367 (by decide +kernel)
private theorem q369 : q189 4096 (q187 2214) 4992 = ⟨(158364321,1081481220),4951,(-955518639824892),717498⟩ := by
  exact q191 (k := 4928) (n := 64) q368 (by decide +kernel)
private theorem q370 : q189 4096 (q187 2214) 5056 = ⟨(260349178,1048026199),4982,(-956684262682183),723123⟩ := by
  exact q191 (k := 4992) (n := 64) q369 (by decide +kernel)
private theorem q371 : q189 4096 (q187 2214) 5120 = ⟨(356729618,1005592755),5014,(-959391745398203),732061⟩ := by
  exact q191 (k := 5056) (n := 64) q370 (by decide +kernel)
private theorem q372 : q189 4096 (q187 2214) 5184 = ⟨(446824055,954983419),5043,(-963629798497050),742695⟩ := by
  exact q191 (k := 5120) (n := 64) q371 (by decide +kernel)
private theorem q373 : q189 4096 (q187 2214) 5248 = ⟨(530051275,897035128),5075,(-971220789341683),758402⟩ := by
  exact q191 (k := 5184) (n := 64) q372 (by decide +kernel)
private theorem q374 : q189 4096 (q187 2214) 5312 = ⟨(605929302,832608398),5114,(-979002986898504),772329⟩ := by
  exact q191 (k := 5248) (n := 64) q373 (by decide +kernel)
private theorem q375 : q189 4096 (q187 2214) 5376 = ⟨(674073297,762577178),5156,(-985170641949060),782199⟩ := by
  exact q191 (k := 5312) (n := 64) q374 (by decide +kernel)
private theorem q376 : q189 4096 (q187 2214) 5440 = ⟨(734192645,687819349),5196,(-989590955265172),788694⟩ := by
  exact q191 (k := 5376) (n := 64) q375 (by decide +kernel)
private theorem q377 : q189 4096 (q187 2214) 5504 = ⟨(786087322,609207991),5229,(-993630441930098),794190⟩ := by
  exact q191 (k := 5440) (n := 64) q376 (by decide +kernel)
private theorem q378 : q189 4096 (q187 2214) 5568 = ⟨(829643650,527603387),5267,(-996211222707125),797587⟩ := by
  exact q191 (k := 5504) (n := 64) q377 (by decide +kernel)
private theorem q379 : q189 4096 (q187 2214) 5632 = ⟨(864829543,443845796),5300,(-999787160456978),801987⟩ := by
  exact q191 (k := 5568) (n := 64) q378 (by decide +kernel)
private theorem q380 : q189 4096 (q187 2214) 5696 = ⟨(891689326,358748986),5335,(-1003379756593293),806268⟩ := by
  exact q191 (k := 5632) (n := 64) q379 (by decide +kernel)
private theorem q381 : q189 4096 (q187 2214) 5760 = ⟨(910338263,273094563),5370,(-1006749553477548),810199⟩ := by
  exact q191 (k := 5696) (n := 64) q380 (by decide +kernel)
private theorem q382 : q189 4096 (q187 2214) 5824 = ⟨(920956792,187627010),5400,(-1011925410931616),816035⟩ := by
  exact q191 (k := 5760) (n := 64) q381 (by decide +kernel)
private theorem q383 : q189 4096 (q187 2214) 5888 = ⟨(923784648,103049493),5432,(-1019969422998878),824942⟩ := by
  exact q191 (k := 5824) (n := 64) q382 (by decide +kernel)
private theorem q384 : q189 4096 (q187 2214) 5952 = ⟨(919114854,20020355),5476,(-1026143883006238),831827⟩ := by
  exact q191 (k := 5888) (n := 64) q383 (by decide +kernel)
private theorem q385 : q189 4096 (q187 2214) 6016 = ⟨(907287739,(-60849692)),5512,(-1028896362201998),835029⟩ := by
  exact q191 (k := 5952) (n := 64) q384 (by decide +kernel)
private theorem q386 : q189 4096 (q187 2214) 6080 = ⟨(888684934,(-138999762)),5548,(-1032057297153103),838739⟩ := by
  exact q191 (k := 6016) (n := 64) q385 (by decide +kernel)
private theorem q387 : q189 4096 (q187 2214) 6144 = ⟨(863723488,(-213920336)),5578,(-1035341655817349),842682⟩ := by
  exact q191 (k := 6080) (n := 64) q386 (by decide +kernel)
private theorem q388 : q189 4096 (q187 2214) 6208 = ⟨(832850121,(-285154276)),5619,(-1038210340644765),846242⟩ := by
  exact q191 (k := 6144) (n := 64) q387 (by decide +kernel)
private theorem q389 : q189 4096 (q187 2214) 6272 = ⟨(796535632,(-352297290)),5655,(-1038885700394581),847560⟩ := by
  exact q191 (k := 6208) (n := 64) q388 (by decide +kernel)
private theorem q390 : q189 4096 (q187 2214) 6336 = ⟨(755269542,(-414997896)),5693,(-1038689513933860),848226⟩ := by
  exact q191 (k := 6272) (n := 64) q389 (by decide +kernel)
private theorem q391 : q189 4096 (q187 2214) 6400 = ⟨(709554970,(-472956963)),5732,(-1036329214107889),851655⟩ := by
  exact q191 (k := 6336) (n := 64) q390 (by decide +kernel)
private theorem q392 : q189 4096 (q187 2214) 6464 = ⟨(659903752,(-525926843)),5766,(-1033322907021043),856237⟩ := by
  exact q191 (k := 6400) (n := 64) q391 (by decide +kernel)
private theorem q393 : q189 4096 (q187 2214) 6528 = ⟨(606831879,(-573710138)),5799,(-1030875306456543),860278⟩ := by
  exact q191 (k := 6464) (n := 64) q392 (by decide +kernel)
private theorem q394 : q189 4096 (q187 2214) 6592 = ⟨(550855219,(-616158136)),5832,(-1029296519659676),863195⟩ := by
  exact q191 (k := 6528) (n := 64) q393 (by decide +kernel)
private theorem q395 : q189 4096 (q187 2214) 6656 = ⟨(492485553,(-653169000)),5868,(-1028059144509966),865758⟩ := by
  exact q191 (k := 6592) (n := 64) q394 (by decide +kernel)
private theorem q396 : q189 4096 (q187 2214) 6720 = ⟨(432226915,(-684685669)),5900,(-1028009864863304),866900⟩ := by
  exact q191 (k := 6656) (n := 64) q395 (by decide +kernel)
private theorem q397 : q189 4096 (q187 2214) 6784 = ⟨(370572293,(-710693598)),5937,(-1027843015942734),867667⟩ := by
  exact q191 (k := 6720) (n := 64) q396 (by decide +kernel)
private theorem q398 : q189 4096 (q187 2214) 6848 = ⟨(308000613,(-731218303)),5970,(-1027935115386004),868556⟩ := by
  exact q191 (k := 6784) (n := 64) q397 (by decide +kernel)
private theorem q399 : q189 4096 (q187 2214) 6912 = ⟨(244974066,(-746322771)),6004,(-1028268224923944),870025⟩ := by
  exact q191 (k := 6848) (n := 64) q398 (by decide +kernel)
private theorem q400 : q189 4096 (q187 2214) 6976 = ⟨(181935739,(-756104798)),6040,(-1028121299263425),871129⟩ := by
  exact q191 (k := 6912) (n := 64) q399 (by decide +kernel)
private theorem q401 : q189 4096 (q187 2214) 7040 = ⟨(119307570,(-760694220)),6076,(-1028103824274696),871721⟩ := by
  exact q191 (k := 6976) (n := 64) q400 (by decide +kernel)
private theorem q402 : q189 4096 (q187 2214) 7104 = ⟨(57488594,(-760250089)),6114,(-1027839391673828),874952⟩ := by
  exact q191 (k := 7040) (n := 64) q401 (by decide +kernel)
private theorem q403 : q189 4096 (q187 2214) 7168 = ⟨((-3146509),(-754957882)),6150,(-1027761047704870),878291⟩ := by
  exact q191 (k := 7104) (n := 64) q402 (by decide +kernel)
private theorem q404 : q189 4096 (q187 2214) 7232 = ⟨((-62248616),(-745026654)),6188,(-1027910321866918),882871⟩ := by
  exact q191 (k := 7168) (n := 64) q403 (by decide +kernel)
private theorem q405 : q189 4096 (q187 2214) 7296 = ⟨((-119495071),(-730686260)),6219,(-1028299714472974),887427⟩ := by
  exact q191 (k := 7232) (n := 64) q404 (by decide +kernel)
private theorem q406 : q189 4096 (q187 2214) 7360 = ⟨((-174590353),(-712184593)),6259,(-1029169893936709),893422⟩ := by
  exact q191 (k := 7296) (n := 64) q405 (by decide +kernel)
private theorem q407 : q189 4096 (q187 2214) 7424 = ⟨((-227266500),(-689784878)),6299,(-1030913105118249),902209⟩ := by
  exact q191 (k := 7360) (n := 64) q406 (by decide +kernel)
private theorem q408 : q189 4096 (q187 2214) 7488 = ⟨((-277283345),(-663763073)),6337,(-1033738112136360),913601⟩ := by
  exact q191 (k := 7424) (n := 64) q407 (by decide +kernel)
private theorem q409 : q189 4096 (q187 2214) 7552 = ⟨((-324428479),(-634405322)),6375,(-1038386241897740),929226⟩ := by
  exact q191 (k := 7488) (n := 64) q408 (by decide +kernel)
private theorem q410 : q189 4096 (q187 2214) 7616 = ⟨((-368517120),(-602005543)),6409,(-1043421964998650),943969⟩ := by
  exact q191 (k := 7552) (n := 64) q409 (by decide +kernel)
private theorem q411 : q189 4096 (q187 2214) 7680 = ⟨((-409391701),(-566863096)),6446,(-1049635673469836),960129⟩ := by
  exact q191 (k := 7616) (n := 64) q410 (by decide +kernel)
private theorem q412 : q189 4096 (q187 2214) 7744 = ⟨((-446921400),(-529280568)),6485,(-1057131210314179),977805⟩ := by
  exact q191 (k := 7680) (n := 64) q411 (by decide +kernel)
private theorem q413 : q189 4096 (q187 2214) 7808 = ⟨((-481001465),(-489561711)),6521,(-1066417854202159),998009⟩ := by
  exact q191 (k := 7744) (n := 64) q412 (by decide +kernel)
private theorem q414 : q189 4096 (q187 2214) 7872 = ⟨((-511552426),(-448009481)),6562,(-1076928045218457),1019366⟩ := by
  exact q191 (k := 7808) (n := 64) q413 (by decide +kernel)
private theorem q415 : q189 4096 (q187 2214) 7936 = ⟨((-538519193),(-404924217)),6602,(-1090563092133867),1045506⟩ := by
  exact q191 (k := 7872) (n := 64) q414 (by decide +kernel)
private theorem q416 : q189 4096 (q187 2214) 8000 = ⟨((-561870095),(-360601967)),6635,(-1105223813136034),1072348⟩ := by
  exact q191 (k := 7936) (n := 64) q415 (by decide +kernel)
private theorem q417 : q189 4096 (q187 2214) 8064 = ⟨((-581595762),(-315332925)),6672,(-1119949720459683),1098286⟩ := by
  exact q191 (k := 8000) (n := 64) q416 (by decide +kernel)
private theorem q418 : q189 4096 (q187 2214) 8128 = ⟨((-597708005),(-269400018)),6709,(-1136570521521259),1126653⟩ := by
  exact q191 (k := 8064) (n := 64) q417 (by decide +kernel)
private theorem q419 : q189 4096 (q187 2214) 8192 = ⟨((-610238596),(-223077632)),6742,(-1154107743656237),1155876⟩ := by
  exact q191 (k := 8128) (n := 64) q418 (by decide +kernel)
private theorem q420 :
    (∑ k ∈ range 8192, q90 (4096+k)*(q88 4096 k).1) = -1154107743656237 ∧
    (∑ k ∈ range 8192, (|q90 (4096+k)|+3)) = 1155876 := by
  obtain ⟨_,_,h₁,h₂⟩ := q192 4096 8192 2214 (by decide) q291
  rw [q419] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩
end Complementary


namespace Complementary
open OMA.S_oeis_a299635 Complex Finset Set MeasureTheory

private lemma q421 (s : ℂ) (hs : ‖s-q51‖ ≤ 1/100000) (L K : ℕ)
    (hL : 4096 ≤ L) (hK : K ≤ 8192) (W M : ℤ)
    (hW : (∑ k ∈ range K, q90 (L+k)*(q88 L k).1) = W)
    (hM : (∑ k ∈ range K, (|q90 (L+k)|+3)) = M) :
    (∫ v in q93 L 0..q93 L K, (q38 (L*v):ℂ)*q82 s v).re ≤
      (W:ℝ)/(11*q73*L)+(3/20)*(M:ℝ)/(11*L) := by
  have Lp : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  let f (v : ℝ) := (q38 (L*v):ℂ)*q82 s v
  have hint (k : ℕ) : IntervalIntegrable f volume (q93 L k) (q93 L (k+1)) := by
    have hl := q94 (L := L) (by omega) k
    let g (v : ℝ) := ((q32 (L+k):ℝ)-6*L*v/11:ℂ)*q82 s v
    have hg : ContinuousOn g (Icc (q93 L k) (q93 L (k+1))) := by
      apply ContinuousOn.mul
      · dsimp; fun_prop
      · apply q95 s _ hl.le
        unfold q93; positivity
    apply (hg.intervalIntegrable_of_Icc hl.le).congr_uIoo
    rw [uIoo_of_le hl.le]
    intro v hv
    have h₁ := (div_lt_iff₀ Lp).mp hv.1
    have h₂ := (lt_div_iff₀ Lp).mp hv.2
    have H : q38 (L*v) = (q32 (L+k):ℝ)-6*L*v/11 := by
      apply q92 <;> push_cast at * <;> linarith
    dsimp [f,g]; rw [H]; push_cast; ring
  have split := intervalIntegral.sum_integral_adjacent_intervals (a := q93 L) (n := K) (fun k _ ↦ hint k)
  change (∫ v in q93 L 0..q93 L K, f v).re ≤ _
  rw [← split,Complex.re_sum]
  have hc (k : ℕ) (hk : k<K) :
      (∫ v in q93 L k..q93 L (k+1), f v).re ≤
        ((q90 (L+k)*(q88 L k).1:ℤ):ℝ)/(11*q73*L) +
        (3/20)*((|q90 (L+k)|+3:ℤ):ℝ)/(11*L) := by
    have he := q96 hs hL k (by omega)
    dsimp only at he
    have H := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).2
    change (∫ v in q93 L k..q93 L (k+1), f v).re ≤ _
    rw [Complex.sub_re] at H
    have hn : ((q90 (L+k):ℂ) * q78 (q88 L k) / (11*L)).re =
        ((q90 (L+k)*(q88 L k).1:ℤ):ℝ)/(11*q73*L) := by
      rw [show (11*(L:ℂ))=((11*L:ℕ):ℂ) by push_cast; ring,Complex.div_natCast_re,
        Complex.mul_re]; simp [q78,q73]; ring
    rw [hn] at H
    push_cast; push_cast at H; linarith
  apply (Finset.sum_le_sum fun k hk ↦ hc k (mem_range.mp hk)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,← Finset.mul_sum,
    ← Int.cast_sum,← Int.cast_sum,hW,hM]

private theorem q422 : ¬ ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |q38 x| ≤ M := by
  intro hQ
  obtain ⟨s,hs,hz⟩ := q72
  change ‖s-q51‖ ≤ _ at hs
  have sr : 0.73 < s.re := by
    have hr := (abs_le.mp ((Complex.abs_re_le_norm (s-q51)).trans hs)).1
    rw [Complex.sub_re,q57.1] at hr; linarith
  have hu := q45 q38 12288 s (by norm_num) (by linarith) q39 hQ
    (fun x hx ↦ by obtain ⟨l,u⟩ := q41 x hx.le; exact abs_le.mpr ⟨l,by linarith⟩) hz
  let z₂ := ∫ v in (1:ℝ)..2, (q38 (6144*v):ℂ)*q82 s v
  let z₃ := ∫ v in (1:ℝ)..3, (q38 (4096*v):ℂ)*q82 s v
  have Hb : ‖z₂+z₃‖ ≤ 3/s.re := by
    have eq₂ (v : ℝ) : 12288*v/2=6144*v := by ring
    have eq₃ (v : ℝ) : 12288*v/3=4096*v := by ring
    simpa only [eq₂,eq₃,z₂,z₃,q82] using hu
  have h₂ := q421 s hs 6144 6144 (by decide) (by decide) _ _ q290.1 q290.2
  have h₃ := q421 s hs 4096 8192 (by decide) (by decide) _ _ q420.1 q420.2
  norm_num [q93,q73] at h₂ h₃
  have H₂ : z₂.re ≤ -5.28+0.15*14.42 := by dsimp [z₂]; linarith
  have H₃ : z₃.re ≤ -5.96+0.15*25.66 := by dsimp [z₃]; linarith
  have H := (abs_le.mp (Complex.abs_re_le_norm (z₂+z₃))).1
  rw [Complex.add_re] at H
  have h' : 3/s.re < 4.11 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

theorem q423 : OMA.S_oeis_a299635.Statement := by
  intro i K
  obtain ⟨hlo,hhi⟩ := q42 q422
  obtain ⟨m,hm⟩ := hlo (K+20)
  obtain ⟨n,hn⟩ := hhi (K+20)
  fin_cases i
  · refine ⟨m+1,n+1,?_,?_⟩
    · change 3*(q9 (m+1):ℤ)-11*(m+1:ℕ) < -K
      have h := (q12 m).2
      omega
    · change K < 3*(q9 (n+1):ℤ)-11*(n+1:ℕ)
      have h := (q12 n).1
      omega
  · exact ⟨m,n,by change 6*(q10 m:ℤ)-11*m < -K; omega,by change K<6*(q10 n:ℤ)-11*n; omega⟩
  · refine ⟨m,n+1,?_,?_⟩
    · change 2*(q11 m:ℤ)-11*m < -K
      have h : q11 m ≤ 3*q10 m := by cases m with
        | zero => decide
        | succ m => exact (q16 m).2.le
      omega
    · change K < 2*(q11 (n+1):ℤ)-11*(n+1:ℕ)
      have h := (q16 n).1
      omega

end Complementary

theorem OMA.solution : type_of% @OMA.S_oeis_a299635.main := Complementary.q423
