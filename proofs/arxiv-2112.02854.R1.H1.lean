import OMAReductions.R_arxiv_2112_02854_R1
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Step arxiv-2112.02854.R1.H1: hypothesis H1 of reduction arxiv-2112.02854.R1.
-- Vendors the merged root proof proofs/arxiv-2112.02854.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_arxiv_2112_02854_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
/-!
Whole-root construction for arXiv:2112.02854.
Formalization: @max-otc, #65767.
Main new argument: two uniform odd-alphabet return-lattice constructions,
with short-run bounds and explicit finite exceptional cases. The lower-bound
finite-state proof and floor-potential colouring bridges are developed here.
The even-alphabet family follows Dvořáková, Opočenská, Pelantová and Shur,
On minimal critical exponent of balanced sequences, TCS2022,
DOI10.1016/j.tcs.2022.04.021 (refereed).
Selected generic Hughes ingredients are credited with Uses/license lines below.
No certificate or target-specific proof for Hughes's 7/9/10 cases is used.
-/

-- Component: BalancedLowerResearch-v9.lean

namespace D7BalancedTrace

/- Finite gap dynamics extracted from a balanced Pansiot word. -/
structure System (A : Type*) (d : ℕ) where
  word : ℕ → A
  next : ℕ → ℕ
  step : ℕ → ℤ
  bounds : ∀ i, -1 ≤ step i ∧ step i ≤ 1
  next_eq : ∀ i, (next i : ℤ) = (i : ℤ) + d + step i
  injective : Function.Injective next
  adjacent : ∀ i, step i ≠ step (i + 1)
  linked : ∀ i, word (next i) = word i
  no_opposite : ∀ i j, word i = word j → step i * step j ≠ -1

variable {A : Type*} {d : ℕ} (S : System A d)

namespace System

def Frequent (a : A) : Prop := ∃ i, S.word i = a ∧ S.step i = -1
def Rare (a : A) : Prop := ∃ i, S.word i = a ∧ S.step i = 1

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem zero_right {i : ℕ} (hi : S.step i = 0) : S.step (i + 1) = 1 := by
  have hb := S.bounds (i + 1)
  have hadj := S.adjacent i
  have hn : S.step (i + 1) ≠ -1 := by
    intro h
    have h0 := S.next_eq i
    have h1 := S.next_eq (i + 1)
    have heq : S.next i = S.next (i + 1) := by omega
    have := S.injective heq
    omega
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem plus_right {i : ℕ} (hi : S.step i = 1) : S.step (i + 1) = -1 := by
  have hb := S.bounds (i + 1)
  have hadj := S.adjacent i
  have hn : S.step (i + 1) ≠ 0 := by
    intro h
    have h0 := S.next_eq i
    have h1 := S.next_eq (i + 1)
    have heq : S.next i = S.next (i + 1) := by omega
    have := S.injective heq
    omega
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem minus_left {i : ℕ} (hi : S.step (i + 1) = -1) : S.step i = 1 := by
  have hb := S.bounds i
  have hadj := S.adjacent i
  have hn : S.step i ≠ 0 := by
    intro h
    have h0 := S.next_eq i
    have h1 := S.next_eq (i + 1)
    have heq : S.next i = S.next (i + 1) := by omega
    have := S.injective heq
    omega
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem zero_left {i : ℕ} (hi : S.step (i + 1) = 0) : S.step i = -1 := by
  have hb := S.bounds i
  have hadj := S.adjacent i
  have hn : S.step i ≠ 1 := by
    intro h
    have h0 := S.next_eq i
    have h1 := S.next_eq (i + 1)
    have heq : S.next i = S.next (i + 1) := by omega
    have := S.injective heq
    omega
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem frequent_not_plus {i : ℕ} (hF : S.Frequent (S.word i)) : S.step i ≠ 1 := by
  rintro hi
  rcases hF with ⟨j, hw, hj⟩
  have h := S.no_opposite j i hw
  norm_num [hj, hi] at h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem rare_not_minus {i : ℕ} (hR : S.Rare (S.word i)) : S.step i ≠ -1 := by
  rintro hi
  rcases hR with ⟨j, hw, hj⟩
  have h := S.no_opposite j i hw
  norm_num [hj, hi] at h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem zero_next_ne_zero {i : ℕ} (hi : S.step i = 0) : S.step (S.next i) ≠ 0 := by
  intro hn
  have hp := S.zero_right hi
  have hpn := S.zero_right hn
  have hmn : S.step (S.next i + 2) = -1 := by
    have := S.plus_right hpn
    simpa [Nat.add_assoc] using this
  have heq : S.next (i + 1) = S.next i + 2 := by
    have h0 := S.next_eq i
    have h1 := S.next_eq (i + 1)
    omega
  have hw : S.word (i + 1) = S.word (S.next i + 2) := by
    rw [← heq]
    exact (S.linked (i + 1)).symm
  have h := S.no_opposite (i + 1) (S.next i + 2) hw
  norm_num [hp, hmn] at h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem frequent_vertical_step {i : ℕ} (hi : S.step i = 0)
    (hF : S.Frequent (S.word i)) :
    S.step (i + d + 1) = 0 ∧ S.Frequent (S.word (i + d + 1)) := by
  have hp := S.zero_right hi
  have hm : S.step (i + 2) = -1 := by
    have := S.plus_right hp
    simpa [Nat.add_assoc] using this
  have hFnext : S.Frequent (S.word (S.next i)) := by
    simpa only [S.linked i] using hF
  have hnotp := S.frequent_not_plus hFnext
  have hnot0 := S.zero_next_ne_zero hi
  have hb := S.bounds (S.next i)
  have hminus : S.step (S.next i) = -1 := by omega
  have hnext1 : S.next (i + 1) = S.next i + 2 := by
    have h0 := S.next_eq i
    have h1 := S.next_eq (i + 1)
    omega
  have hnotminus : S.step (S.next i + 2) ≠ -1 := by
    intro h
    have hw : S.word (i + 1) = S.word (S.next i + 2) := by
      rw [← hnext1]
      exact (S.linked (i + 1)).symm
    have hc := S.no_opposite (i + 1) (S.next i + 2) hw
    norm_num [hp, h] at hc
  have hnewb := S.bounds (S.next i + 1)
  have hnewadj := S.adjacent (S.next i)
  have hnewnotp : S.step (S.next i + 1) ≠ 1 := by
    intro h
    have hx := S.plus_right h
    have hx' : S.step (S.next i + 2) = -1 := by
      simpa [Nat.add_assoc] using hx
    exact hnotminus hx'
  have hnew : S.step (S.next i + 1) = 0 := by omega
  have htarget : S.next i + 1 = i + d + 1 := by
    have h0 := S.next_eq i
    omega
  have hnext2 : S.next (i + 2) = S.next i + 1 := by
    have h0 := S.next_eq i
    have h2 := S.next_eq (i + 2)
    omega
  rw [← htarget]
  refine ⟨hnew, i + 2, ?_, hm⟩
  rw [← hnext2]
  exact (S.linked (i + 2)).symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem rare_vertical_step {i : ℕ} (hi : S.step (i + 2) = 0)
    (hR : S.Rare (S.word (i + 2))) :
    S.step (i + d + 1) = 0 ∧ S.Rare (S.word (i + d + 1)) := by
  have hm : S.step (i + 1) = -1 := by
    have := S.zero_left hi
    simpa [Nat.add_assoc] using this
  have hp := S.minus_left hm
  have hRnext : S.Rare (S.word (S.next (i + 2))) := by
    simpa only [S.linked (i + 2)] using hR
  have hn := S.rare_not_minus hRnext
  have hn0 := S.zero_next_ne_zero hi
  have hb := S.bounds (S.next (i + 2))
  have hplus : S.step (S.next (i + 2)) = 1 := by omega
  have heq : S.next (i + 2) = i + d + 2 := by
    have h2 := S.next_eq (i + 2)
    omega
  have hright : S.step (i + d + 2) = 1 := by simpa only [heq] using hplus
  have hnext1 : S.next (i + 1) = i + d := by
    have h1 := S.next_eq (i + 1)
    omega
  have hF : S.Frequent (S.word (i + d)) := by
    refine ⟨i + 1, ?_, hm⟩
    rw [← hnext1]
    exact (S.linked (i + 1)).symm
  have hnotp := S.frequent_not_plus hF
  have hnewb := S.bounds (i + d + 1)
  have hnewadj : S.step (i + d + 1) ≠ S.step (i + d + 2) := by
    simpa [Nat.add_assoc] using S.adjacent (i + d + 1)
  have hnewnotm : S.step (i + d + 1) ≠ -1 := by
    intro h
    have hx := S.minus_left h
    exact hnotp hx
  have hnew : S.step (i + d + 1) = 0 := by omega
  have hnext0 : S.next i = i + d + 1 := by
    have h0 := S.next_eq i
    omega
  refine ⟨hnew, i, ?_, hp⟩
  rw [← hnext0]
  exact (S.linked i).symm


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem frequent_rare_disjoint (a : A) : ¬ (S.Frequent a ∧ S.Rare a) := by
  rintro ⟨⟨i, hi, hsi⟩, ⟨j, hj, hsj⟩⟩
  have hw : S.word i = S.word j := hi.trans hj.symm
  have hc := S.no_opposite i j hw
  norm_num [hsi, hsj] at hc

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem progression_collision (a b E : ℕ) :
    ∃ t u : ℕ, a + t * (E + 3) = b + u * (E + 1) ∨
      a + t * (E + 3) + 1 = b + u * (E + 1) ∨
      a + t * (E + 3) = b + u * (E + 1) + 1 := by
  rcases le_total a b with hab | hba
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hab
    let h := q / 2
    have hpar : q = 2 * h ∨ q = 2 * h + 1 := by dsimp [h]; omega
    rcases hpar with he | ho
    · refine ⟨h, h, Or.inl ?_⟩
      rw [hq, he]
      ring
    · refine ⟨h, h, Or.inr (Or.inl ?_)⟩
      rw [hq, ho]
      ring
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hba
    let h := q / 2
    have hpar : q = 2 * h ∨ q = 2 * h + 1 := by dsimp [h]; omega
    rcases hpar with he | ho
    · refine ⟨h * E, h * (E + 2), Or.inl ?_⟩
      rw [hq, he]
      ring
    · refine ⟨h * E, h * (E + 2), Or.inr (Or.inr ?_)⟩
      rw [hq, ho]
      ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem frequent_progression {i : ℕ} (hi : S.step i = 0)
    (hF : S.Frequent (S.word i)) (n : ℕ) :
    S.step (i + n * (d + 1)) = 0 ∧ S.Frequent (S.word (i + n * (d + 1))) := by
  induction n with
  | zero => simpa using And.intro hi hF
  | succ n ih =>
    have ht := S.frequent_vertical_step ih.1 ih.2
    have heq : i + (n + 1) * (d + 1) = (i + n * (d + 1)) + d + 1 := by ring
    simpa only [heq] using ht

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem rare_progression {E i : ℕ} (T : System A (E + 2))
    (hi : T.step (i + 2) = 0) (hR : T.Rare (T.word (i + 2))) (n : ℕ) :
    T.step (i + 2 + n * (E + 1)) = 0 ∧
      T.Rare (T.word (i + 2 + n * (E + 1))) := by
  induction n with
  | zero => simpa using And.intro hi hR
  | succ n ih =>
    have heq : i + 2 + n * (E + 1) = (i + n * (E + 1)) + 2 := by ring
    rw [heq] at ih
    have ht := T.rare_vertical_step ih.1 ih.2
    have heq' : i + 2 + (n + 1) * (E + 1) =
        (i + n * (E + 1)) + (E + 2) + 1 := by ring
    simpa only [heq'] using ht

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem vertical_classes_separate {E : ℕ} (T : System A (E + 2)) :
    ¬ ((∃ i, 2 ≤ i ∧ T.step i = 0 ∧ T.Frequent (T.word i)) ∧
      (∃ i, 2 ≤ i ∧ T.step i = 0 ∧ T.Rare (T.word i))) := by
  rintro ⟨⟨i, hi, hsi, hFi⟩, ⟨j, hj, hsj, hRj⟩⟩
  obtain ⟨j0, hj0⟩ : ∃ j0, j = j0 + 2 := ⟨j - 2, by omega⟩
  obtain ⟨t, u, hc⟩ := progression_collision i j E
  have hF : T.step (i + t * (E + 3)) = 0 ∧
      T.Frequent (T.word (i + t * (E + 3))) := by
    simpa [Nat.add_assoc] using T.frequent_progression hsi hFi t
  have hR : T.step (j + u * (E + 1)) = 0 ∧
      T.Rare (T.word (j + u * (E + 1))) := by
    subst j
    exact T.rare_progression hsj hRj u
  rcases hc with heq | hne | hne
  · rw [heq] at hF
    exact T.frequent_rare_disjoint _ ⟨hF.2, hR.2⟩
  · have ha := T.adjacent (i + t * (E + 3))
    have hs : T.step (i + t * (E + 3) + 1) = 0 := by rw [hne]; exact hR.1
    exact ha (by rw [hF.1, hs])
  · have ha := T.adjacent (j + u * (E + 1))
    have hs : T.step (j + u * (E + 1) + 1) = 0 := by rw [← hne]; exact hF.1
    exact ha (by rw [hR.1, hs])

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eventually_pure_class {E : ℕ} (T : System A (E + 2)) :
    (∀ i, 2 ≤ i → T.Frequent (T.word i) → T.step i = -1) ∨
      (∀ i, 2 ≤ i → T.Rare (T.word i) → T.step i = 1) := by
  classical
  by_cases hF : ∃ i, 2 ≤ i ∧ T.step i = 0 ∧ T.Frequent (T.word i)
  · right
    intro i hi hRi
    have hm := T.rare_not_minus hRi
    have hz : T.step i ≠ 0 := by
      intro h
      exact T.vertical_classes_separate ⟨hF, i, hi, h, hRi⟩
    have hb := T.bounds i
    omega
  · left
    intro i hi hFi
    have hp := T.frequent_not_plus hFi
    have hz : T.step i ≠ 0 := by
      intro h
      exact hF ⟨i, hi, h, hFi⟩
    have hb := T.bounds i
    omega


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem pure_frequent_minus_period {E : ℕ} (T : System A (E + 2))
    (hpred : ∀ j, E + 3 ≤ j → ∃ p, T.next p = j)
    (hpure : ∀ i, 2 ≤ i → T.Frequent (T.word i) → T.step i = -1)
    {i : ℕ} (hi : 4 ≤ i) : T.step i = -1 ↔ T.step (i + (E + 1)) = -1 := by
  constructor
  · intro hs
    have hnext : T.next i = i + (E + 1) := by
      have hf := T.next_eq i
      omega
    have hF : T.Frequent (T.word (i + (E + 1))) := by
      refine ⟨i, ?_, hs⟩
      rw [← hnext]
      exact (T.linked i).symm
    exact hpure _ (by omega) hF
  · intro hs
    obtain ⟨p, hp⟩ := hpred (i + (E + 1)) (by omega)
    have hfb := T.bounds p
    have hfp := T.next_eq p
    have hp2 : 2 ≤ p := by omega
    have hF : T.Frequent (T.word p) := by
      refine ⟨i + (E + 1), ?_, hs⟩
      rw [← hp]
      exact T.linked p
    have hsp := hpure p hp2 hF
    have hpi : p = i := by omega
    simpa only [hpi] using hsp

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem pure_frequent_step_period {E : ℕ} (T : System A (E + 2))
    (hpred : ∀ j, E + 3 ≤ j → ∃ p, T.next p = j)
    (hpure : ∀ i, 2 ≤ i → T.Frequent (T.word i) → T.step i = -1)
    {i : ℕ} (hi : 4 ≤ i) : T.step (i + (E + 1)) = T.step i := by
  have hm := T.pure_frequent_minus_period hpred hpure hi
  have hp : T.step i = 1 ↔ T.step (i + (E + 1)) = 1 := by
    constructor
    · intro h
      have h1 := T.plus_right h
      have h2 := (T.pure_frequent_minus_period hpred hpure (show 4 ≤ i + 1 by omega)).mp h1
      have h2' : T.step (i + (E + 1) + 1) = -1 := by
        convert h2 using 1 <;> congr 1 <;> omega
      exact T.minus_left h2'
    · intro h
      have h1 := T.plus_right h
      have h1' : T.step ((i + 1) + (E + 1)) = -1 := by
        convert h1 using 1 <;> congr 1 <;> omega
      have h2 := (T.pure_frequent_minus_period hpred hpure (show 4 ≤ i + 1 by omega)).mpr h1'
      exact T.minus_left h2
  have hbi := T.bounds i
  have hbt := T.bounds (i + (E + 1))
  by_cases h : T.step i = -1
  · rw [h, hm.mp h]
  · by_cases h' : T.step i = 1
    · rw [h', hp.mp h']
    · have ht0 : T.step i = 0 := by omega
      have ht1 : T.step (i + (E + 1)) = 0 := by
        have hn := mt hm.mpr h
        have hn' := mt hp.mpr h'
        omega
      rw [ht0, ht1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem pure_rare_plus_period {E : ℕ} (T : System A (E + 2))
    (hpred : ∀ j, E + 3 ≤ j → ∃ p, T.next p = j)
    (hpure : ∀ i, 2 ≤ i → T.Rare (T.word i) → T.step i = 1)
    {i : ℕ} (hi : 2 ≤ i) : T.step i = 1 ↔ T.step (i + (E + 3)) = 1 := by
  constructor
  · intro hs
    have hnext : T.next i = i + (E + 3) := by
      have hf := T.next_eq i
      omega
    have hR : T.Rare (T.word (i + (E + 3))) := by
      refine ⟨i, ?_, hs⟩
      rw [← hnext]
      exact (T.linked i).symm
    exact hpure _ (by omega) hR
  · intro hs
    obtain ⟨p, hp⟩ := hpred (i + (E + 3)) (by omega)
    have hfb := T.bounds p
    have hfp := T.next_eq p
    have hp2 : 2 ≤ p := by omega
    have hR : T.Rare (T.word p) := by
      refine ⟨i + (E + 3), ?_, hs⟩
      rw [← hp]
      exact T.linked p
    have hsp := hpure p hp2 hR
    have hpi : p = i := by omega
    simpa only [hpi] using hsp

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem pure_rare_step_period {E : ℕ} (T : System A (E + 2))
    (hpred : ∀ j, E + 3 ≤ j → ∃ p, T.next p = j)
    (hpure : ∀ i, 2 ≤ i → T.Rare (T.word i) → T.step i = 1)
    {i : ℕ} (hi : 4 ≤ i) : T.step (i + (E + 3)) = T.step i := by
  have hp := T.pure_rare_plus_period hpred hpure (show 2 ≤ i by omega)
  have hm : T.step i = -1 ↔ T.step (i + (E + 3)) = -1 := by
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    subst i
    have hj2 : 2 ≤ j := by omega
    constructor
    · intro h
      have h1 := T.minus_left h
      have h2 := (T.pure_rare_plus_period hpred hpure hj2).mp h1
      have h3 := T.plus_right h2
      convert h3 using 1 <;> congr 1 <;> omega
    · intro h
      have h' : T.step ((j + (E + 3)) + 1) = -1 := by
        convert h using 1 <;> congr 1 <;> omega
      have h1 := T.minus_left h'
      have h2 := (T.pure_rare_plus_period hpred hpure hj2).mpr h1
      exact T.plus_right h2
  have hbi := T.bounds i
  have hbt := T.bounds (i + (E + 3))
  by_cases h : T.step i = -1
  · rw [h, hm.mp h]
  · by_cases h' : T.step i = 1
    · rw [h', hp.mp h']
    · have ht0 : T.step i = 0 := by omega
      have ht1 : T.step (i + (E + 3)) = 0 := by
        have hn := mt hm.mpr h
        have hn' := mt hp.mpr h'
        omega
      rw [ht0, ht1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eventually_step_periodic {E : ℕ} (T : System A (E + 2))
    (hpred : ∀ j, E + 3 ≤ j → ∃ p, T.next p = j) :
    ∃ P : ℕ, 0 < P ∧ ∀ i, 4 ≤ i → T.step (i + P) = T.step i := by
  rcases T.eventually_pure_class with hF | hR
  · exact ⟨E + 1, by omega, fun _ hi => T.pure_frequent_step_period hpred hF hi⟩
  · exact ⟨E + 3, by omega, fun _ hi => T.pure_rare_step_period hpred hR hi⟩


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem step_add_mul (N P : ℕ)
    (hper : ∀ i, N ≤ i → S.step (i + P) = S.step i)
    {i : ℕ} (hi : N ≤ i) (k : ℕ) : S.step (i + k * P) = S.step i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : i + (k + 1) * P = (i + k * P) + P := by ring
    rw [heq, hper _ (by omega), ih]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem window_synchronizes (hd : 2 ≤ d)
    (hpred : ∀ j, d + 1 ≤ j → ∃ p, S.next p = j)
    {a b : ℕ}
    (hw : ∀ k, k < d + 1 → S.word (a + k) = S.word (b + k))
    (hs : ∀ k, S.step (a + k) = S.step (b + k)) :
    ∀ k, S.word (a + k) = S.word (b + k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < d + 1
    · exact hw k hk
    · obtain ⟨p, hp⟩ := hpred (b + k) (by omega)
      have hfp := S.next_eq p
      have hbp := S.bounds p
      have hp0 : b ≤ p := by omega
      have hp1 : p < b + k := by omega
      let z := p - b
      have hzp : p = b + z := by dsimp [z]; omega
      have hzk : z < k := by dsimp [z]; omega
      have hsz : S.step (a + z) = S.step p := by simpa only [← hzp] using hs z
      have hfaz := S.next_eq (a + z)
      have hnext : S.next (a + z) = a + k := by omega
      have hwa := S.linked (a + z)
      rw [hnext] at hwa
      have hwb := S.linked p
      rw [hp, hzp] at hwb
      exact hwa.trans ((ih z hzk).trans hwb.symm)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem periodic_tail_of_step_period [Finite A] (hd : 2 ≤ d)
    (hpred : ∀ j, d + 1 ≤ j → ∃ p, S.next p = j)
    (N P : ℕ) (hP : 0 < P)
    (hper : ∀ i, N ≤ i → S.step (i + P) = S.step i) :
    ∃ a p : ℕ, 0 < p ∧ ∀ k, S.word (a + k) = S.word (a + p + k) := by
  classical
  let W : ℕ → (Fin (d + 1) → A) := fun k j => S.word (N + k * P + j.val)
  obtain ⟨i0, j0, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite W
  have hex : ∃ i j, i < j ∧ W i = W j := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i0, j0, hij, heq⟩
    · exact ⟨j0, i0, hji, heq.symm⟩
  obtain ⟨i, j, hij, hW⟩ := hex
  let a := N + i * P
  let b := N + j * P
  let p := (j - i) * P
  have hp : 0 < p := Nat.mul_pos (Nat.sub_pos_of_lt hij) hP
  have hb : b = a + p := by
    have hj : j = i + (j - i) := by omega
    dsimp [a, b, p]
    calc
      N + j * P = N + (i + (j - i)) * P := congrArg (fun x : ℕ => N + x * P) hj
      _ = N + i * P + (j - i) * P := by ring
  have hwin : ∀ k, k < d + 1 → S.word (a + k) = S.word (b + k) := by
    intro k hk
    have h := congrFun hW (⟨k, hk⟩ : Fin (d + 1))
    simpa only [W, a, b] using h
  have hgap : ∀ k, S.step (a + k) = S.step (b + k) := by
    intro k
    have haN : N ≤ a + k := by dsimp [a]; omega
    have ht := S.step_add_mul N P hper haN (j - i)
    have hidx : b + k = (a + k) + (j - i) * P := by
      dsimp [p] at hb
      rw [hb]
      ring
    rw [hidx]
    exact ht.symm
  have hsync := S.window_synchronizes hd hpred hwin hgap
  refine ⟨a, p, hp, ?_⟩
  intro k
  simpa only [hb] using hsync k

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem has_periodic_tail [Finite A] {E : ℕ} (T : System A (E + 2))
    (hpred : ∀ j, E + 3 ≤ j → ∃ p, T.next p = j) :
    ∃ a p : ℕ, 0 < p ∧ ∀ k, T.word (a + k) = T.word (a + p + k) := by
  obtain ⟨P, hP, hper⟩ := T.eventually_step_periodic hpred
  exact T.periodic_tail_of_step_period (by omega) (by simpa [Nat.add_assoc] using hpred)
    4 P hP hper

end System
end D7BalancedTrace

namespace D7BalancedLower

variable {d : ℕ} (w : ℕ → Fin d)

def StrongFree (D : ℕ) : Prop :=
  ∀ i p r : ℕ, 0 < p → (∀ k < r, w (i + k) = w (i + p + k)) → D * r < p

def Separated (g : ℕ) : Prop :=
  ∀ i p : ℕ, 0 < p → w i = w (i + p) → g ≤ p

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem separated_of_free {g : ℕ} (h : StrongFree w (g - 1)) (hg : 1 ≤ g) :
    Separated w g := by
  intro i p hp heq
  have h' := h i p 1 hp (by
    intro k hk
    have hk0 : k = 0 := by omega
    simpa [hk0] using heq)
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem separated_pair {g i j : ℕ} (hs : Separated w g) (hij : i < j)
    (heq : w i = w j) : i + g ≤ j := by
  have h := hs i (j - i) (by omega) (by simpa [Nat.add_sub_of_le (le_of_lt hij)] using heq)
  omega

/- A length d block avoiding one letter must repeat its endpoints, if equal
letters are at least d-1 positions apart. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem missing_forces_period (hd : 2 ≤ d) (hs : Separated w (d - 1))
    (i : ℕ) (a : Fin d) (hm : ∀ k, k < d → w (i + k) ≠ a) :
    w i = w (i + (d - 1)) := by
  classical
  by_contra hne
  have hinj : Function.Injective (fun k : Fin d => w (i + k.val)) := by
    intro j k heq
    by_contra hjk
    have hjkv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    rcases lt_or_gt_of_ne hjkv with hlt | hlt
    · have hdist := separated_pair w hs (by omega : i + j.val < i + k.val) heq
      have hj0 : j.val = 0 := by omega
      have hkg : k.val = d - 1 := by omega
      exact hne (by simpa [hj0, hkg] using heq)
    · have hdist := separated_pair w hs (by omega : i + k.val < i + j.val) heq.symm
      have hk0 : k.val = 0 := by omega
      have hjg : j.val = d - 1 := by omega
      exact hne (by simpa [hk0, hjg] using heq.symm)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj a
  exact hm k.val k.isLt hk

/- A block avoiding two distinct letters has length at most d-2. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem short_of_two_missing (hd : 2 ≤ d) (hs : Separated w (d - 1))
    (i L : ℕ) (a b : Fin d) (hab : a ≠ b)
    (ha : ∀ k < L, w (i + k) ≠ a) (hb : ∀ k < L, w (i + k) ≠ b) :
    L ≤ d - 2 := by
  classical
  by_contra hnot
  have hL : d - 1 ≤ L := by omega
  let f : ℕ → Fin d := fun k => w (i + k)
  have hinj : Set.InjOn f (↑(Finset.range (d - 1)) : Set ℕ) := by
    intro j hj k hk heq
    have hj' : j < d - 1 := Finset.mem_range.mp hj
    have hk' : k < d - 1 := Finset.mem_range.mp hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := separated_pair w hs (by omega : i + j < i + k) heq
      omega
    · have := separated_pair w hs (by omega : i + k < i + j) heq.symm
      omega
  have hsub : (Finset.range (d - 1)).image f ⊆ (Finset.univ.erase a).erase b := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hk' : k < L := lt_of_lt_of_le (Finset.mem_range.mp hk) hL
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨hb k hk', ha k hk'⟩
  have hcard := Finset.card_le_card hsub
  have hcardf : ((Finset.range (d - 1)).image f).card = d - 1 := by
    rw [Finset.card_image_iff.mpr hinj, Finset.card_range]
  have hab' : b ≠ a := Ne.symm hab
  simp only [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab', Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hcard
  omega

/- Consecutive occurrences of a letter cannot have the same following letter. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem no_repeated_successor (hd : 5 ≤ d) (hf : StrongFree w (d - 2))
    (hs : Separated w (d - 1)) (i p : ℕ) (hp : 0 < p)
    (heq : w i = w (i + p))
    (hmid : ∀ k, 0 < k → k < p → w (i + k) ≠ w i) :
    w (i + 1) ≠ w (i + p + 1) := by
  intro hb
  have hpg : d - 1 ≤ p := hs i p hp heq
  have hab : w i ≠ w (i + 1) := by
    intro h
    have := hs i 1 (by omega) h
    omega
  by_cases hex : ∃ k, 2 ≤ k ∧ k < p ∧ w (i + k) = w (i + 1)
  · obtain ⟨k, hk2, hkp, hkb⟩ := hex
    have hfirst := separated_pair w hs (by omega : i + 1 < i + k) hkb.symm
    have hlast := separated_pair w hs (by omega : i + k < i + p + 1) (hkb.trans hb)
    have hp2 : 2 * (d - 1) ≤ p := by omega
    have hrun : ∀ t < d - 2, w ((i + 1) + t) = w ((i + 1) + (d - 1) + t) := by
      intro t ht
      have h := missing_forces_period w (by omega) hs ((i + 1) + t) (w i) (by
        intro z hz
        have hk : 0 < 1 + t + z ∧ 1 + t + z < p := by omega
        simpa [Nat.add_assoc] using hmid (1 + t + z) hk.1 hk.2)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    have hbad := hf (i + 1) (d - 1) (d - 2) (by omega) hrun
    have hD : 3 ≤ d - 2 := by omega
    have hrel : d - 1 = (d - 2) + 1 := by omega
    rw [hrel] at hbad
    nlinarith
  · have hX : p - 2 ≤ d - 2 := short_of_two_missing w (by omega) hs (i + 2) (p - 2)
        (w i) (w (i + 1)) hab
        (by intro k hk; have hk' : 0 < 2 + k ∧ 2 + k < p := by omega
            simpa [Nat.add_assoc] using hmid (2 + k) hk'.1 hk'.2)
        (by intro k hk h
            exact hex ⟨2 + k, by omega, by omega, by simpa [Nat.add_assoc] using h⟩)
    have hbad := hf i p 2 hp (by
      intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simpa using heq
      · simpa [Nat.add_assoc] using hb)
    omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem complete_window (hd : 5 ≤ d) (hf : StrongFree w (d - 2))
    (hs : Separated w (d - 1)) (i : ℕ) (a : Fin d) :
    ∃ k, k < d + 1 ∧ w (i + k) = a := by
  by_contra hnot
  have hmiss : ∀ k < d + 1, w (i + k) ≠ a := by
    intro k hk h
    exact hnot ⟨k, hk, h⟩
  have h0 := missing_forces_period w (by omega) hs i a (by intro k hk; exact hmiss k (by omega))
  have h1 := missing_forces_period w (by omega) hs (i + 1) a (by
    intro k hk; simpa [Nat.add_assoc] using hmiss (1 + k) (by omega))
  have hmid : ∀ k, 0 < k → k < d - 1 → w (i + k) ≠ w i := by
    intro k hk0 hk h
    have := hs i k hk0 h.symm
    omega
  exact no_repeated_successor w hd hf hs i (d - 1) (by omega) h0 hmid
    (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1)

end D7BalancedLower


namespace D7BalancedLower

variable {d : ℕ} (w : ℕ → Fin d)

structure Gaps where
  gap : ℕ → ℕ
  positive : ∀ i, 0 < gap i
  lower : ∀ i, d - 1 ≤ gap i
  upper : ∀ i, gap i ≤ d + 1
  linked : ∀ i, w (i + gap i) = w i
  minimal : ∀ i k, 0 < k → k < gap i → w (i + k) ≠ w i

noncomputable def gaps (hd : 5 ≤ d) (hf : StrongFree w (d - 2))
    (hs : Separated w (d - 1)) : Gaps w := by
  classical
  have hex : ∀ i, ∃ p : ℕ, 0 < p ∧ w (i + p) = w i := by
    intro i
    obtain ⟨k, hk, hw⟩ := complete_window w hd hf hs (i + 1) (w i)
    exact ⟨1 + k, by omega, by simpa [Nat.add_assoc] using hw⟩
  let g : ℕ → ℕ := fun i => Nat.find (hex i)
  have hg : ∀ i, 0 < g i ∧ w (i + g i) = w i := fun i => Nat.find_spec (hex i)
  have hmin : ∀ i k, 0 < k → w (i + k) = w i → g i ≤ k := by
    intro i k hk heq
    exact Nat.find_min' (hex i) ⟨hk, heq⟩
  refine ⟨g, fun i => (hg i).1, ?_, ?_, fun i => (hg i).2, ?_⟩
  · intro i
    exact hs i (g i) (hg i).1 (hg i).2.symm
  · intro i
    obtain ⟨k, hk, hw⟩ := complete_window w hd hf hs (i + 1) (w i)
    have h := hmin i (1 + k) (by omega) (by simpa [Nat.add_assoc] using hw)
    omega
  · intro i k hk hkg hw
    have := hmin i k hk hw
    omega

namespace Gaps
variable {w} (G : Gaps w)

def next (i : ℕ) : ℕ := i + G.gap i

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem next_gt (i : ℕ) : i < G.next i := by
  have := G.positive i
  simp only [next]
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem next_injective : Function.Injective G.next := by
  intro i j hij
  by_contra hne
  have hlt : ∀ a b, a < b → G.next a = G.next b → False := by
    intro a b hab heq
    have hb := G.next_gt b
    have hba : b < G.next a := by omega
    have hletter : w (a + (b - a)) = w a := by
      rw [Nat.add_sub_of_le (le_of_lt hab)]
      exact (G.linked b).symm.trans (by simpa only [next] using congrArg w heq.symm) |>.trans (G.linked a)
    have hgap : b - a < G.gap a := by dsimp [next] at hba; omega
    exact G.minimal a (b - a) (by omega) hgap hletter
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt i j h hij
  · exact hlt j i h hij.symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem adjacent_gap_ne (hd : 5 ≤ d) (hf : StrongFree w (d - 2))
    (hs : Separated w (d - 1)) (i : ℕ) : G.gap i ≠ G.gap (i + 1) := by
  intro heq
  have hbad := no_repeated_successor w hd hf hs i (G.gap i) (G.positive i)
    (G.linked i).symm (G.minimal i)
  apply hbad
  have h := G.linked (i + 1)
  rw [← heq] at h
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h.symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem predecessor_of_previous {j : ℕ} (hprev : ∃ i, i < j ∧ w i = w j) :
    ∃ p, G.next p = j := by
  classical
  let s := (Finset.range j).filter (fun i => w i = w j)
  have hs : s.Nonempty := by
    obtain ⟨i, hi, hw⟩ := hprev
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hw⟩⟩
  let p := s.max' hs
  have hpm : p ∈ s := Finset.max'_mem s hs
  have hpj : p < j := Finset.mem_range.mp (Finset.mem_filter.mp hpm).1
  have hpw : w p = w j := (Finset.mem_filter.mp hpm).2
  have hle : G.next p ≤ j := by
    by_contra hnot
    have hgap : j - p < G.gap p := by dsimp [next] at hnot; omega
    have hneq := G.minimal p (j - p) (by omega) hgap
    exact hneq (by rw [Nat.add_sub_of_le (le_of_lt hpj)]; exact hpw.symm)
  by_cases heq : G.next p = j
  · exact ⟨p, heq⟩
  · have hlt : G.next p < j := by omega
    have hmem : G.next p ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, (G.linked p).trans hpw⟩
    have hmax : G.next p ≤ p := Finset.le_max' s (G.next p) hmem
    have hgt := G.next_gt p
    omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem predecessor (hd : 5 ≤ d) (hf : StrongFree w (d - 2))
    (hs : Separated w (d - 1)) (j : ℕ) (hj : d + 1 ≤ j) :
    ∃ p, G.next p = j := by
  obtain ⟨k, hk, hw⟩ := complete_window w hd hf hs (j - (d + 1)) (w j)
  exact G.predecessor_of_previous ⟨j - (d + 1) + k, by omega, hw⟩

end Gaps

/- Same integer count convention as the official statement. -/
def count (w : ℕ → Fin d) (i n : ℕ) (a : Fin d) : ℤ :=
  (((Finset.range n).filter (fun k => w (i + k) = a)).card : ℤ)

def Balanced (w : ℕ → Fin d) : Prop :=
  ∀ i j n a, |count w i n a - count w j n a| ≤ 1

namespace Gaps
variable {w} (G : Gaps w)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem not_opposite_gaps (hd : 3 ≤ d) (hB : Balanced w)
    (i j : ℕ) (hw : w i = w j) (hi : G.gap i = d - 1) : G.gap j ≠ d + 1 := by
  classical
  intro hj
  have hdg : 0 < d - 1 := by omega
  have h0 : 0 ∈ (Finset.range d).filter (fun k => w (i + k) = w i) := by simp; omega
  have hg : d - 1 ∈ (Finset.range d).filter (fun k => w (i + k) = w i) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa only [hi] using G.linked i⟩
  have hsub : ({0, d - 1} : Finset ℕ) ⊆
      (Finset.range d).filter (fun k => w (i + k) = w i) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact h0
    · exact hg
  have hcard := Finset.card_le_card hsub
  have htwo : 2 ≤ count w i d (w i) := by
    have hc : ({0, d - 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    rw [hc] at hcard
    dsimp [count]
    exact_mod_cast hcard
  have hzero : count w (j + 1) d (w i) = 0 := by
    have hemp : (Finset.range d).filter (fun k => w (j + 1 + k) = w i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk, heq⟩ := Finset.mem_filter.mp hk
      have hk' := Finset.mem_range.mp hk
      exact G.minimal j (1 + k) (by omega) (by rw [hj]; omega)
        (by simpa [Nat.add_assoc, hw] using heq)
    simp only [count, hemp, Finset.card_empty, Nat.cast_zero]
  have hb := hB i (j + 1) d (w i)
  rw [hzero, sub_zero, abs_of_nonneg (by omega)] at hb
  omega

noncomputable def toSystem (hd : 5 ≤ d) (hf : StrongFree w (d - 2))
    (hs : Separated w (d - 1)) (hB : Balanced w) : D7BalancedTrace.System (Fin d) d := by
  let s : ℕ → ℤ := fun i => (G.gap i : ℤ) - d
  have hb : ∀ i, -1 ≤ s i ∧ s i ≤ 1 := by
    intro i
    have hlo := G.lower i
    have hup := G.upper i
    dsimp [s]
    omega
  refine ⟨w, G.next, s, hb, ?_, G.next_injective, ?_, G.linked, ?_⟩
  · intro i
    simp only [next, Nat.cast_add, s]
    ring
  · intro i heq
    apply G.adjacent_gap_ne hd hf hs i
    have : (G.gap i : ℤ) = G.gap (i + 1) := by dsimp [s] at heq; omega
    omega
  · intro i j hw heq
    have hi := hb i
    have hj := hb j
    have hcases : (s i = -1 ∧ s j = 1) ∨ (s i = 1 ∧ s j = -1) := by
      have hc : s i = -1 ∨ s i = 0 ∨ s i = 1 := by omega
      rcases hc with h | h | h <;> rw [h] at heq <;> simp only [neg_one_mul, zero_mul, one_mul] at heq
      · exact Or.inl ⟨h, by omega⟩
      · omega
      · exact Or.inr ⟨h, by omega⟩
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · apply G.not_opposite_gaps (by omega) hB i j hw
        (by dsimp [s] at hi; omega)
      dsimp [s] at hj
      omega
    · apply G.not_opposite_gaps (by omega) hB j i hw.symm
        (by dsimp [s] at hj; omega)
      dsimp [s] at hi
      omega

end Gaps
end D7BalancedLower

namespace D7BalancedLower

variable {d : ℕ}

noncomputable def critical (w : ℕ → Fin d) : ENNReal :=
  ⨆ (i : ℕ) (n : ℕ) (p : ℕ) (_ : 0 < p ∧ ∀ k, k + p < n → w (i + k) = w (i + k + p)),
    ((n : ENNReal) / (p : ENNReal))

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem matched_ratio_le (w : ℕ → Fin d) (i p r : ℕ) (hp : 0 < p)
    (hrun : ∀ k < r, w (i + k) = w (i + p + k)) :
    (((p + r : ℕ) : ENNReal) / (p : ENNReal)) ≤ critical w := by
  have hper : 0 < p ∧ ∀ k, k + p < p + r → w (i + k) = w (i + k + p) := by
    refine ⟨hp, ?_⟩
    intro k hk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun k (by omega)
  exact le_iSup_of_le i (le_iSup_of_le (p + r) (le_iSup_of_le p (le_iSup_of_le hper le_rfl)))

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem ratio_bound_of_nat {D p r : ℕ} (hD : 0 < D) (hp : 0 < p) (hr : p ≤ D * r) :
    (((D + 1 : ℕ) : ENNReal) / (D : ENNReal)) ≤
      (((p + r : ℕ) : ENNReal) / (p : ENNReal)) := by
  have hD0 : (D : ENNReal) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hp0 : (p : ENNReal) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  apply (ENNReal.div_le_iff hD0 (by simp)).mpr
  have heq : (((p + r : ℕ) : ENNReal) / (p : ENNReal)) * (D : ENNReal) =
      (((p + r : ℕ) : ENNReal) * (D : ENNReal)) / (p : ENNReal) := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [heq]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hp0) (Or.inl (by simp))).mpr
  have hn : (D + 1) * p ≤ (p + r) * D := by nlinarith
  exact_mod_cast hn

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem free_of_critical_lt (w : ℕ → Fin d) {D : ℕ} (hD : 0 < D)
    (hcrit : critical w < (((D + 1 : ℕ) : ENNReal) / (D : ENNReal))) :
    StrongFree w D := by
  intro i p r hp hrun
  by_contra hnot
  have hrat := ratio_bound_of_nat hD hp (by omega : p ≤ D * r)
  have hle := matched_ratio_le w i p r hp hrun
  exact (not_lt_of_ge (hrat.trans hle)) hcrit

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem periodic_tail_critical_ge_two (w : ℕ → Fin d)
    (hper : ∃ a p : ℕ, 0 < p ∧ ∀ k, w (a + k) = w (a + p + k)) :
    2 ≤ critical w := by
  obtain ⟨a, p, hp, hper⟩ := hper
  have hle := matched_ratio_le w a p p hp (fun k _ => hper k)
  have hp0 : (p : ENNReal) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have heq : (((p + p : ℕ) : ENNReal) / (p : ENNReal)) = 2 := by
    push_cast
    rw [← two_mul, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hp0 (by simp), mul_one]
  rwa [heq] at hle

/- Whole lower-bound component, independent of any construction of an extremizer. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem critical_lower_bound {E : ℕ} (hE : 3 ≤ E) (w : ℕ → Fin (E + 2))
    (hB : Balanced w) :
    (((E + 1 : ℕ) : ENNReal) / (E : ENNReal)) ≤ critical w := by
  by_contra hnot
  have hcrit : critical w < (((E + 1 : ℕ) : ENNReal) / (E : ENNReal)) := lt_of_not_ge hnot
  have hf : StrongFree w ((E + 2) - 2) := by
    simpa using free_of_critical_lt w (by omega : 0 < E) hcrit
  have hs : Separated w ((E + 2) - 1) := by
    simpa using separated_of_free w (g := E + 1) (by simpa using hf) (by omega)
  let G := gaps w (by omega : 5 ≤ E + 2) hf hs
  let T := G.toSystem (by omega) hf hs hB
  have hpred : ∀ j, E + 3 ≤ j → ∃ p, T.next p = j := by
    intro j hj
    exact G.predecessor (by omega) hf hs j (by omega)
  have htail := T.has_periodic_tail hpred
  have htwo := periodic_tail_critical_ge_two w htail
  have htarget : (((E + 1 : ℕ) : ENNReal) / (E : ENNReal)) ≤ 2 := by
    apply (ENNReal.div_le_iff (by exact_mod_cast (show E ≠ 0 by omega)) (by simp)).mpr
    have hn : E + 1 ≤ 2 * E := by omega
    exact_mod_cast hn
  exact (not_lt_of_ge (htarget.trans htwo)) hcrit

end D7BalancedLower


-- Component: WordModel-passed

-- Component: mechanical definition

namespace D7BalancedRotation
noncomputable def mechanical (α : ℝ) (n : ℕ) : Bool := by
  classical
  exact decide (1 - α ≤ Int.fract (((n + 1 : ℕ) : ℝ) * α))

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem mechanical_iff_fract {α : ℝ} (_hα1 : α < 1) (n : ℕ) :
    mechanical α n = true ↔ 1 - α ≤ Int.fract (((n + 1 : ℕ) : ℝ) * α) := by
  classical
  simp [mechanical]


end D7BalancedRotation

-- Component: BalancedWordIndices-v1-extra.lean

namespace D7BalancedWord

open D7BalancedRotation

def prefixA (u : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixA u n + if u n = true then 1 else 0

def prefixB (u : ℕ → Bool) (n : ℕ) : ℕ := n - prefixA u n

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixA_le (u : ℕ → Bool) (n : ℕ) : prefixA u n ≤ n := by
  induction n with
  | zero => simp [prefixA]
  | succ n ih => simp only [prefixA]; split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixA_succ (u : ℕ → Bool) (n : ℕ) :
    prefixA u (n + 1) = prefixA u n + if u n = true then 1 else 0 := rfl

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixB_succ (u : ℕ → Bool) (n : ℕ) :
    prefixB u (n + 1) = prefixB u n + if u n = true then 0 else 1 := by
  have h := prefixA_le u n
  simp only [prefixB, prefixA_succ]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem mechanical_floor_step {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1) (n : ℕ) :
    ⌊((n + 2 : ℕ) : ℝ) * alpha⌋ = ⌊((n + 1 : ℕ) : ℝ) * alpha⌋ +
      (if mechanical alpha n = true then 1 else 0 : ℤ) := by
  let x : ℝ := ((n + 1 : ℕ) : ℝ) * alpha
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  have hdecomp : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hidx : ((n + 2 : ℕ) : ℝ) * alpha = x + alpha := by dsimp [x]; push_cast; ring
  rw [hidx]
  change ⌊x + alpha⌋ = ⌊x⌋ + (if mechanical alpha n = true then 1 else 0 : ℤ)
  by_cases h : mechanical alpha n = true
  · rw [if_pos h]
    have ht := (mechanical_iff_fract ha1 n).mp h
    change 1 - alpha ≤ Int.fract x at ht
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  · rw [if_neg h, add_zero]
    have ht : Int.fract x < 1 - alpha := by
      have := mt (mechanical_iff_fract ha1 n).mpr h
      exact lt_of_not_ge this
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixA_floor {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1) (n : ℕ) :
    (prefixA (mechanical alpha) n : ℤ) = ⌊((n + 1 : ℕ) : ℝ) * alpha⌋ := by
  induction n with
  | zero =>
    simp only [prefixA, Nat.cast_zero, zero_add, Nat.cast_one, one_mul]
    exact (Int.floor_eq_zero_iff.mpr ⟨le_of_lt ha0, ha1⟩).symm
  | succ n ih =>
    rw [prefixA_succ]
    push_cast
    rw [ih]
    have h := mechanical_floor_step ha0 ha1 n
    convert h.symm using 1 <;> push_cast <;> ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixB_floor {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (n : ℕ) :
    (prefixB (mechanical alpha) n : ℤ) = ⌊((n + 1 : ℕ) : ℝ) * (1 - alpha)⌋ := by
  have hlo := prefixA_le (mechanical alpha) n
  rw [prefixB, Nat.cast_sub hlo, prefixA_floor ha0 ha1]
  let x : ℝ := ((n + 1 : ℕ) : ℝ) * alpha
  have hir : Irrational x := hi.natCast_mul (by omega)
  have hx0 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hir.ne_int ⌊x⌋).symm
  have hx1 := Int.lt_floor_add_one x
  apply (Int.floor_eq_iff.mpr ?_).symm
  dsimp [x] at hx0 hx1
  push_cast at *
  constructor <;> nlinarith

end D7BalancedWord

-- Component: BalancedFloorModel-v1-extra.lean

namespace D7BalancedLower

variable {d : ℕ}

/- A letter has a floor-counting potential of positive density. -/
def FloorModel (w : ℕ → Fin d) : Prop :=
  ∀ a, ∃ rho x : ℝ, 0 < rho ∧ ∀ n : ℕ,
    ⌊((n + 1 : ℕ) : ℝ) * rho + x⌋ - ⌊(n : ℝ) * rho + x⌋ =
      (if w n = a then 1 else 0 : ℤ)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem count_succ (w : ℕ → Fin d) (i n : ℕ) (a : Fin d) :
    count w i (n + 1) a = count w i n a + (if w (i + n) = a then 1 else 0 : ℤ) := by
  classical
  by_cases h : w (i + n) = a
  · simp [count, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter, Finset.mem_range]
  · simp [count, Finset.range_add_one, Finset.filter_insert, h]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem count_eq_potential (w : ℕ → Fin d) (a : Fin d) (rho x : ℝ)
    (hpot : ∀ n : ℕ, ⌊((n + 1 : ℕ) : ℝ) * rho + x⌋ - ⌊(n : ℝ) * rho + x⌋ =
      (if w n = a then 1 else 0 : ℤ)) (i L : ℕ) :
    count w i L a = ⌊((i + L : ℕ) : ℝ) * rho + x⌋ - ⌊(i : ℝ) * rho + x⌋ := by
  induction L with
  | zero => simp [count]
  | succ L ih =>
    rw [count_succ, ih]
    have h := hpot (i + L)
    have hidx : i + L + 1 = i + (L + 1) := by omega
    rw [hidx] at h
    omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem floor_difference_bounds (x y : ℝ) :
    ⌊y⌋ ≤ ⌊x + y⌋ - ⌊x⌋ ∧ ⌊x + y⌋ - ⌊x⌋ ≤ ⌊y⌋ + 1 := by
  have h0 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have h2 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h3 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  have h4 : (⌊x + y⌋ : ℝ) ≤ x + y := Int.floor_le (x + y)
  have h5 : x + y < (⌊x + y⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + y)
  have hlo : (⌊x⌋ : ℝ) + ⌊y⌋ < (⌊x + y⌋ : ℝ) + 1 := by linarith
  have hhi : (⌊x + y⌋ : ℝ) < (⌊x⌋ : ℝ) + ⌊y⌋ + 2 := by linarith
  have hloZ : ⌊x⌋ + ⌊y⌋ < ⌊x + y⌋ + 1 := by exact_mod_cast hlo
  have hhiZ : ⌊x + y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := by exact_mod_cast hhi
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem balanced_of_floorModel (w : ℕ → Fin d) (hF : FloorModel w) : Balanced w := by
  intro i j L a
  obtain ⟨rho, x, hrho, hp⟩ := hF a
  rw [count_eq_potential w a rho x hp i L, count_eq_potential w a rho x hp j L]
  have hi := floor_difference_bounds ((i : ℝ) * rho + x) ((L : ℝ) * rho)
  have hj := floor_difference_bounds ((j : ℝ) * rho + x) ((L : ℝ) * rho)
  have hei : (((i + L : ℕ) : ℝ) * rho + x) = ((i : ℝ) * rho + x) + (L : ℝ) * rho := by push_cast; ring
  have hej : (((j + L : ℕ) : ℝ) * rho + x) = ((j : ℝ) * rho + x) + (L : ℝ) * rho := by push_cast; ring
  rw [hei, hej]
  exact abs_le.mpr ⟨by omega, by omega⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem surjective_of_floorModel (w : ℕ → Fin d) (hF : FloorModel w) : Function.Surjective w := by
  intro a
  obtain ⟨rho, x, hrho, hp⟩ := hF a
  by_contra hnot
  have hne : ∀ n, w n ≠ a := by intro n hn; exact hnot ⟨n, hn⟩
  have hcounts : ∀ n, count w 0 n a = 0 := by
    intro n
    simp [count, hne]
  obtain ⟨n, hn⟩ := exists_nat_gt ((((⌊x⌋ : ℤ) : ℝ) + 1 - x) / rho)
  have hlarge : ((⌊x⌋ : ℤ) : ℝ) + 1 < (n : ℝ) * rho + x := by
    have h := (div_lt_iff₀ hrho).mp hn
    linarith
  have hfloor : ⌊x⌋ + 1 ≤ ⌊(n : ℝ) * rho + x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have heq := count_eq_potential w a rho x hp 0 n
  simp only [zero_add, Nat.cast_zero, zero_mul, hcounts] at heq
  omega

end D7BalancedLower

-- Component: BalancedResidueFloor-v1-extra.lean

namespace D7BalancedWord

open D7BalancedRotation

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem ediv_residue_step (t g c : ℤ) (hg : 0 < g) (hc0 : 0 ≤ c) (hc1 : c < g) :
    (t + g - c) / g - (t + g - 1 - c) / g = if t % g = c then 1 else 0 := by
  have hr0 := Int.emod_nonneg t (ne_of_gt hg)
  have hr1 := Int.emod_lt_of_pos t hg
  have hdecomp : t % g + g * (t / g) = t := Int.emod_add_mul_ediv t g
  by_cases heq : t % g = c
  · have h1 : (t + g - c) / g = t / g + 1 := by
      apply (Int.ediv_eq_iff_of_pos hg).mpr
      constructor <;> nlinarith
    have h2 : (t + g - 1 - c) / g = t / g := by
      apply (Int.ediv_eq_iff_of_pos hg).mpr
      constructor <;> nlinarith
    rw [h1, h2, if_pos heq]
    omega
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have h1 : (t + g - c) / g = t / g := by
        apply (Int.ediv_eq_iff_of_pos hg).mpr
        constructor <;> nlinarith
      have h2 : (t + g - 1 - c) / g = t / g := by
        apply (Int.ediv_eq_iff_of_pos hg).mpr
        constructor <;> nlinarith
      rw [h1, h2, if_neg heq]
      omega
    · have h1 : (t + g - c) / g = t / g + 1 := by
        apply (Int.ediv_eq_iff_of_pos hg).mpr
        constructor <;> nlinarith
      have h2 : (t + g - 1 - c) / g = t / g + 1 := by
        apply (Int.ediv_eq_iff_of_pos hg).mpr
        constructor <;> nlinarith
      rw [h1, h2, if_neg heq]
      omega

noncomputable def residuePotential (beta : ℝ) (g : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  ⌊((((n + 1 : ℕ) : ℝ) * beta) + (((g : ℤ) - 1 - c : ℤ) : ℝ)) / g⌋

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem residuePotential_quotient {beta : ℝ} (hb0 : 0 < beta) (hb1 : beta < 1)
    (g : ℕ) (c : ℤ) (n : ℕ) :
    residuePotential beta g c n = ((prefixA (mechanical beta) n : ℤ) + g - 1 - c) / g := by
  rw [residuePotential, Int.floor_div_natCast, Int.floor_add_intCast, ← prefixA_floor hb0 hb1]
  congr 1
  ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem residuePotential_step {beta : ℝ} (hb0 : 0 < beta) (hb1 : beta < 1)
    {g : ℕ} (hg : 0 < g) {c : ℤ} (hc0 : 0 ≤ c) (hc1 : c < g) (n : ℕ) :
    residuePotential beta g c (n + 1) - residuePotential beta g c n =
      if mechanical beta n = true ∧ (prefixA (mechanical beta) n : ℤ) % g = c then 1 else 0 := by
  rw [residuePotential_quotient hb0 hb1, residuePotential_quotient hb0 hb1, prefixA_succ]
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  by_cases hb : mechanical beta n = true
  · simp only [hb, ↓reduceIte, Nat.cast_add, Nat.cast_one, true_and]
    have heq : (prefixA (mechanical beta) n : ℤ) + 1 + g - 1 - c =
        (prefixA (mechanical beta) n : ℤ) + g - c := by ring
    rw [heq]
    exact ediv_residue_step _ _ _ hgZ hc0 hc1
  · simp [hb]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem floorModel_of_residue_coding {d : ℕ} (w : ℕ → Fin d)
    (hcode : ∀ a, ∃ beta : ℝ, ∃ g : ℕ, ∃ c : ℤ,
      0 < beta ∧ beta < 1 ∧ 0 < g ∧ 0 ≤ c ∧ c < g ∧
      ∀ n, w n = a ↔ mechanical beta n = true ∧
        (prefixA (mechanical beta) n : ℤ) % g = c) :
    D7BalancedLower.FloorModel w := by
  intro a
  obtain ⟨beta, g, c, hb0, hb1, hg, hc0, hc1, hcode⟩ := hcode a
  let rho : ℝ := beta / g
  let x : ℝ := (beta + (((g : ℤ) - 1 - c : ℤ) : ℝ)) / g
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨rho, x, div_pos hb0 hgR, ?_⟩
  intro n
  have hstep := residuePotential_step hb0 hb1 hg hc0 hc1 n
  have hV : ∀ j, residuePotential beta g c j = ⌊(j : ℝ) * rho + x⌋ := by
    intro j
    unfold residuePotential
    congr 1
    dsimp [rho, x]
    push_cast
    field_simp [ne_of_gt hgR]
    ring
  rw [hV, hV] at hstep
  simpa only [← hcode n] using hstep

end D7BalancedWord

-- Component: BalancedColoring-v1-extra.lean

namespace D7BalancedWord

open D7BalancedRotation

def color {d : ℕ} (u : ℕ → Bool) (y z : ℕ → Fin d) (n : ℕ) : Fin d :=
  if u n = true then y (prefixA u n) else z (prefixB u n)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem complement_prefix {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (n : ℕ) :
    prefixA (mechanical (1 - alpha)) n = prefixB (mechanical alpha) n := by
  have hb0 : 0 < 1 - alpha := by linarith
  have hb1 : 1 - alpha < 1 := by linarith
  have hA := prefixA_floor hb0 hb1 n
  have hB := prefixB_floor ha0 ha1 hi n
  exact_mod_cast hA.trans hB.symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem mechanical_complement {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (n : ℕ) :
    mechanical (1 - alpha) n = true ↔ mechanical alpha n ≠ true := by
  have h0 := complement_prefix ha0 ha1 hi n
  have h1 := complement_prefix ha0 ha1 hi (n + 1)
  rw [prefixA_succ, prefixB_succ, h0] at h1
  by_cases hA : mechanical alpha n = true <;>
    by_cases hB : mechanical (1 - alpha) n = true <;> simp_all

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem color_true_iff {d : ℕ} (u : ℕ → Bool) (y z : ℕ → Fin d) (a : Fin d)
    (hz : ∀ t, z t ≠ a) (n : ℕ) :
    color u y z n = a ↔ u n = true ∧ y (prefixA u n) = a := by
  by_cases h : u n = true <;> simp [color, h, hz]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem color_false_iff {d : ℕ} (u : ℕ → Bool) (y z : ℕ → Fin d) (a : Fin d)
    (hy : ∀ t, y t ≠ a) (n : ℕ) :
    color u y z n = a ↔ u n ≠ true ∧ z (prefixB u n) = a := by
  by_cases h : u n = true <;> simp [color, h, hy]

/- Elementary floor-count proof of the constant-gap coloring principle. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem color_floorModel {d : ℕ} {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (y z : ℕ → Fin d)
    (hpart : ∀ a : Fin d,
      (∃ g : ℕ, ∃ c : ℤ, 0 < g ∧ 0 ≤ c ∧ c < g ∧
        (∀ t, y t = a ↔ (t : ℤ) % g = c) ∧ (∀ t, z t ≠ a)) ∨
      (∃ g : ℕ, ∃ c : ℤ, 0 < g ∧ 0 ≤ c ∧ c < g ∧
        (∀ t, z t = a ↔ (t : ℤ) % g = c) ∧ (∀ t, y t ≠ a))) :
    D7BalancedLower.FloorModel (color (mechanical alpha) y z) := by
  apply floorModel_of_residue_coding
  intro a
  rcases hpart a with ⟨g, c, hg, hc0, hc1, hy, hz⟩ | ⟨g, c, hg, hc0, hc1, hz, hy⟩
  · refine ⟨alpha, g, c, ha0, ha1, hg, hc0, hc1, ?_⟩
    intro n
    rw [color_true_iff _ _ _ _ hz, hy]
  · refine ⟨1 - alpha, g, c, by linarith, by linarith, hg, hc0, hc1, ?_⟩
    intro n
    rw [color_false_iff _ _ _ _ hy, hz, mechanical_complement ha0 ha1 hi,
      complement_prefix ha0 ha1 hi]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixA_mono (u : ℕ → Bool) : Monotone (prefixA u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefixA_succ]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixB_mono (u : ℕ → Bool) : Monotone (prefixB u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefixB_succ]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefix_sum (u : ℕ → Bool) (n : ℕ) : prefixA u n + prefixB u n = n := by
  have h := prefixA_le u n
  dsimp [prefixB]
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem binary_match_of_color_match {d : ℕ} (u : ℕ → Bool) (y z : ℕ → Fin d)
    (hdis : ∀ a b, y a ≠ z b) {i j : ℕ} (h : color u y z i = color u y z j) : u i = u j := by
  by_cases hi : u i = true <;> by_cases hj : u j = true
  · exact hi.trans hj.symm
  · simp only [color, if_pos hi, if_neg hj] at h
    exact False.elim (hdis _ _ h)
  · simp only [color, if_neg hi, if_pos hj] at h
    exact False.elim (hdis _ _ h.symm)
  · cases hui : u i <;> cases huj : u j <;> simp_all

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixA_match_shift (u : ℕ → Bool) (i p r : ℕ)
    (hmatch : ∀ k < r, u (i + k) = u (i + p + k)) :
    ∀ k, k ≤ r → prefixA u (i + p + k) + prefixA u i =
      prefixA u (i + k) + prefixA u (i + p) := by
  intro k
  induction k with
  | zero => intro hk; simp [Nat.add_comm]
  | succ k ih =>
    intro hk
    have hk' : k < r := by omega
    have hprev := ih (by omega)
    have hm := hmatch k hk'
    have hidx1 : i + p + (k + 1) = (i + p + k) + 1 := by omega
    have hidx2 : i + (k + 1) = (i + k) + 1 := by omega
    rw [hidx1, hidx2, prefixA_succ, prefixA_succ, ← hm]
    omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem matching_prefix_counts (u : ℕ → Bool) (i p r : ℕ)
    (hmatch : ∀ k < r, u (i + k) = u (i + p + k)) :
    ∃ a b : ℕ, p = a + b ∧ ∀ k, k ≤ r →
      prefixA u (i + p + k) = prefixA u (i + k) + a ∧
      prefixB u (i + p + k) = prefixB u (i + k) + b := by
  let a := prefixA u (i + p) - prefixA u i
  let b := prefixB u (i + p) - prefixB u i
  have hA := prefixA_mono u (show i ≤ i + p by omega)
  have hB := prefixB_mono u (show i ≤ i + p by omega)
  have hs0 := prefix_sum u i
  have hs1 := prefix_sum u (i + p)
  refine ⟨a, b, by dsimp [a, b]; omega, ?_⟩
  intro k hk
  have hshift := prefixA_match_shift u i p r hmatch k hk
  have hs2 := prefix_sum u (i + k)
  have hs3 := prefix_sum u (i + p + k)
  dsimp [a, b]
  constructor <;> omega

end D7BalancedWord

-- Component: BalancedCycleColors-v1-extra.lean

namespace D7BalancedWord

open D7BalancedRotation

/- The family uses r A-colors and two interleaved B-cycles of sizes m-1,m. -/
def alphabetSize (r m : ℕ) : ℕ := r + (m - 1) + m

def cycleA (r m : ℕ) (hr : 0 < r) (t : ℕ) : Fin (alphabetSize r m) :=
  ⟨t % r, by have := Nat.mod_lt t hr; dsimp [alphabetSize]; omega⟩

def cycleB (r m : ℕ) (hm : 2 ≤ m) (t : ℕ) : Fin (alphabetSize r m) :=
  if t % 2 = 0 then
    ⟨r + (t / 2) % (m - 1), by
      have := Nat.mod_lt (t / 2) (by omega : 0 < m - 1)
      dsimp [alphabetSize]
      omega⟩
  else
    ⟨r + (m - 1) + (t / 2) % m, by
      have := Nat.mod_lt (t / 2) (by omega : 0 < m)
      dsimp [alphabetSize]
      omega⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycleB_ge (r m : ℕ) (hm : 2 ≤ m) (t : ℕ) : r ≤ (cycleB r m hm t).val := by
  simp only [cycleB]
  split_ifs <;> simp only <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem mod_two_even (t g c : ℕ) : t % (2 * g) = 2 * c ↔ t % 2 = 0 ∧ (t / 2) % g = c := by
  rw [Nat.mod_mul]
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem mod_two_odd (t g c : ℕ) : t % (2 * g) = 2 * c + 1 ↔ t % 2 ≠ 0 ∧ (t / 2) % g = c := by
  rw [Nat.mod_mul]
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycleB_even_iff (r m : ℕ) (hm : 2 ≤ m) (a : Fin (alphabetSize r m))
    (ha0 : r ≤ a.val) (ha1 : a.val < r + (m - 1)) (t : ℕ) :
    cycleB r m hm t = a ↔ t % (2 * (m - 1)) = 2 * (a.val - r) := by
  rw [mod_two_even]
  by_cases ht : t % 2 = 0
  · simp [cycleB, ht, Fin.ext_iff] <;> omega
  · have hmod := Nat.mod_lt (t / 2) (by omega : 0 < m)
    simp [cycleB, ht, Fin.ext_iff] <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycleB_odd_iff (r m : ℕ) (hm : 2 ≤ m) (a : Fin (alphabetSize r m))
    (ha0 : r + (m - 1) ≤ a.val) (t : ℕ) :
    cycleB r m hm t = a ↔ t % (2 * m) = 2 * (a.val - (r + (m - 1))) + 1 := by
  rw [mod_two_odd]
  by_cases ht : t % 2 = 0
  · have hmod := Nat.mod_lt (t / 2) (by omega : 0 < m - 1)
    simp [cycleB, ht, Fin.ext_iff] <;> omega
  · simp [cycleB, ht, Fin.ext_iff] <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem int_mod_nat_iff (t g c : ℕ) : (t : ℤ) % (g : ℤ) = (c : ℤ) ↔ t % g = c := by
  norm_cast

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_partition (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) :
    ∀ a : Fin (alphabetSize r m),
      (∃ g : ℕ, ∃ c : ℤ, 0 < g ∧ 0 ≤ c ∧ c < g ∧
        (∀ t, cycleA r m hr t = a ↔ (t : ℤ) % g = c) ∧ (∀ t, cycleB r m hm t ≠ a)) ∨
      (∃ g : ℕ, ∃ c : ℤ, 0 < g ∧ 0 ≤ c ∧ c < g ∧
        (∀ t, cycleB r m hm t = a ↔ (t : ℤ) % g = c) ∧ (∀ t, cycleA r m hr t ≠ a)) := by
  intro a
  by_cases ha : a.val < r
  · left
    refine ⟨r, (a.val : ℤ), hr, by positivity, by exact_mod_cast ha, ?_, ?_⟩
    · intro t
      rw [int_mod_nat_iff]
      exact Fin.ext_iff
    · intro t heq
      have h := cycleB_ge r m hm t
      rw [heq] at h
      omega
  · right
    have ha0 : r ≤ a.val := by omega
    by_cases hb : a.val < r + (m - 1)
    · refine ⟨2 * (m - 1), (2 * (a.val - r) : ℕ), by omega, by positivity, ?_, ?_, ?_⟩
      · have : 2 * (a.val - r) < 2 * (m - 1) := by omega
        exact_mod_cast this
      · intro t
        rw [int_mod_nat_iff]
        exact cycleB_even_iff r m hm a ha0 hb t
      · intro t heq
        have h := Nat.mod_lt t hr
        have hv := congrArg Fin.val heq
        change t % r = a.val at hv
        omega
    · have hb0 : r + (m - 1) ≤ a.val := by omega
      have hab : a.val < r + (m - 1) + m := a.isLt
      refine ⟨2 * m, (2 * (a.val - (r + (m - 1))) + 1 : ℕ), by omega, by positivity, ?_, ?_, ?_⟩
      · have : 2 * (a.val - (r + (m - 1))) + 1 < 2 * m := by omega
        exact_mod_cast this
      · intro t
        rw [int_mod_nat_iff]
        exact cycleB_odd_iff r m hm a hb0 t
      · intro t heq
        have h := Nat.mod_lt t hr
        have hv := congrArg Fin.val heq
        change t % r = a.val at hv
        omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_disjoint (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) :
    ∀ a b, cycleA r m hr a ≠ cycleB r m hm b := by
  intro a b h
  have ha := Nat.mod_lt a hr
  have hb := cycleB_ge r m hm b
  have hv := congrArg Fin.val h
  change a % r = (cycleB r m hm b).val at hv
  omega

noncomputable def cycleWord (alpha : ℝ) (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) :
    ℕ → Fin (alphabetSize r m) := color (mechanical alpha) (cycleA r m hr) (cycleB r m hm)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycleWord_floorModel {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) :
    D7BalancedLower.FloorModel (cycleWord alpha r m hr hm) :=
  color_floorModel ha0 ha1 hi _ _ (cycle_partition r m hr hm)

end D7BalancedWord

-- Component: BalancedWordErrors-v1-extra.lean

namespace D7BalancedWord

open D7BalancedRotation

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem prefixA_flat (u : ℕ → Bool) (i L : ℕ)
    (hn : ∀ k < L, u (i + k) ≠ true) : prefixA u (i + L) = prefixA u i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h0 := ih (fun k hk => hn k (by omega))
    have hlast := hn L (by omega)
    have hidx : i + (L + 1) = (i + L) + 1 := by omega
    rw [hidx, prefixA_succ, if_neg hlast, Nat.add_zero, h0]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem mechanical_match_error {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (i p a : ℕ) (hi : mechanical alpha i = true) (hip : mechanical alpha (i + p) = true)
    (hshift : prefixA (mechanical alpha) (i + p) = prefixA (mechanical alpha) i + a) :
    |(p : ℝ) * alpha - a| < alpha := by
  let x := Int.fract (((i + 1 : ℕ) : ℝ) * alpha)
  let y := Int.fract (((i + p + 1 : ℕ) : ℝ) * alpha)
  have hxlo : 1 - alpha ≤ x := (mechanical_iff_fract ha1 i).mp hi
  have hylo : 1 - alpha ≤ y := (mechanical_iff_fract ha1 (i + p)).mp hip
  have hxhi : x < 1 := Int.fract_lt_one _
  have hyhi : y < 1 := Int.fract_lt_one _
  have hx : (prefixA (mechanical alpha) i : ℝ) + x = ((i + 1 : ℕ) : ℝ) * alpha := by
    have h := Int.floor_add_fract (((i + 1 : ℕ) : ℝ) * alpha)
    rw [← prefixA_floor ha0 ha1] at h
    simpa only [Int.cast_natCast] using h
  have hy : (prefixA (mechanical alpha) (i + p) : ℝ) + y = ((i + p + 1 : ℕ) : ℝ) * alpha := by
    have h := Int.floor_add_fract (((i + p + 1 : ℕ) : ℝ) * alpha)
    rw [← prefixA_floor ha0 ha1] at h
    simpa only [Int.cast_natCast] using h
  have hsR : (prefixA (mechanical alpha) (i + p) : ℝ) =
      (prefixA (mechanical alpha) i : ℝ) + a := by exact_mod_cast hshift
  push_cast at hx hy
  apply abs_lt.mpr
  constructor <;> nlinarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem all_false_match_error {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (i p r a : ℕ)
    (hleft : ∀ k < r, mechanical alpha (i + k) ≠ true)
    (hright : ∀ k < r, mechanical alpha (i + p + k) ≠ true)
    (hshift : prefixA (mechanical alpha) (i + p) = prefixA (mechanical alpha) i + a) :
    |(p : ℝ) * alpha - a| < 1 - (r : ℝ) * alpha := by
  have hflat0 := prefixA_flat (mechanical alpha) i r hleft
  have hflat1 := prefixA_flat (mechanical alpha) (i + p) r hright
  have hfloor0 := prefixA_floor ha0 ha1 i
  have hfloor1 := prefixA_floor ha0 ha1 (i + p)
  have hfloor2 := prefixA_floor ha0 ha1 (i + r)
  have hfloor3 := prefixA_floor ha0 ha1 (i + p + r)
  rw [hflat0] at hfloor2
  rw [hflat1] at hfloor3
  have hlo0 := Int.floor_le (((i + 1 : ℕ) : ℝ) * alpha)
  have hlo1 := Int.floor_le (((i + p + 1 : ℕ) : ℝ) * alpha)
  have hhi0 := Int.lt_floor_add_one (((i + r + 1 : ℕ) : ℝ) * alpha)
  have hhi1 := Int.lt_floor_add_one (((i + p + r + 1 : ℕ) : ℝ) * alpha)
  rw [← hfloor0] at hlo0
  rw [← hfloor1] at hlo1
  rw [← hfloor2] at hhi0
  rw [← hfloor3] at hhi1
  have hsR : (prefixA (mechanical alpha) (i + p) : ℝ) =
      (prefixA (mechanical alpha) i : ℝ) + a := by exact_mod_cast hshift
  push_cast at hlo0 hlo1 hhi0 hhi1
  apply abs_lt.mpr
  constructor <;> nlinarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem true_gap_at_least_three {alpha : ℝ} (ha0 : 0 < alpha) (ha3 : alpha < 1 / 3)
    (i p : ℕ) (hp : 0 < p) (hi : mechanical alpha i = true) (hip : mechanical alpha (i + p) = true) :
    3 ≤ p := by
  have ha1 : alpha < 1 := by linarith
  let a := prefixA (mechanical alpha) (i + p) - prefixA (mechanical alpha) i
  have hmono := prefixA_mono (mechanical alpha) (show i + 1 ≤ i + p by omega)
  rw [prefixA_succ, if_pos hi] at hmono
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hshift : prefixA (mechanical alpha) (i + p) = prefixA (mechanical alpha) i + a := by
    dsimp [a]
    omega
  have herr := mechanical_match_error ha0 ha1 i p a hi hip hshift
  have hbound := (abs_lt.mp herr).1
  by_contra hnot
  have hp2 : p ≤ 2 := by omega
  have hpR : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hmul : (p : ℝ) * alpha ≤ 2 * alpha := mul_le_mul_of_nonneg_right hpR (le_of_lt ha0)
  nlinarith

end D7BalancedWord









-- Component: Hughes-three-gap
/-!
Selected generic mathematical lemma adapted from Tyler B. Hughes,
Balanced-Sequence Repetition Threshold Refutation: Exact RTB(7)=6/5,
RTB(9)=8/7, and RTB(10)=9/8 (2026-11-24, unrefereed), Apache-2.0.
Uses: https://github.com/mathdiscoveries/balanced-sequences-critical-exponent/blob/86129061c9ba84904cfdefb4b2e19e0b854eacaa/BalancedRepetitionThreshold/RotationEngine.lean#L254
Only the generic three-gap lemma and its two-line floor helper are used here.
This file is support for a different whole-root argument and is not a solution.
Copyright 2026 Tyler B. Hughes; licensed under Apache License, Version 2.0.
License: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace D7BalancedRotation
-- Same generic floor helper as Hughes, used solely by the selected lemma.
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fract_eq_of_int_add {x y : ℝ} (k : ℤ) (h : x = (k : ℝ) + y)
    (hy0 : 0 ≤ y) (hy1 : y < 1) : Int.fract x = y := by
  rw [Int.fract_eq_iff]
  exact ⟨hy0, hy1, k, by linarith⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem three_gap_run_bound {α : ℝ} (_hα0 : 0 < α) (hα2 : α < 1 / 2)
    {p i r a b : ℕ} {m pa pb : ℤ}
    (hr : 1 ≤ r)
    (hδ0 : 0 < |(p : ℝ) * α - (m : ℝ)|)
    (hδα : |(p : ℝ) * α - (m : ℝ)| < α)
    (ha : 0 < a) (hb : 0 < b)
    (he1 : 0 < (a : ℝ) * α - (pa : ℝ) ∧ (a : ℝ) * α - (pa : ℝ) < |(p : ℝ) * α - (m : ℝ)|)
    (he2 : 0 < (pb : ℝ) - (b : ℝ) * α ∧ (pb : ℝ) - (b : ℝ) * α < |(p : ℝ) * α - (m : ℝ)|)
    (hrun : ∀ k < r, mechanical α (i + k) = mechanical α (i + k + p)) :
    r + 2 ≤ a + b := by
  have hα1 : α < 1 := by linarith
  set ε : ℝ := (p : ℝ) * α - (m : ℝ)
  set δ : ℝ := |ε|
  set e₁ : ℝ := (a : ℝ) * α - (pa : ℝ)
  set e₂ : ℝ := (pb : ℝ) - (b : ℝ) * α
  let z : ℤ → ℝ := fun t => Int.fract ((t : ℝ) * α)
  let c : ℝ := if 0 < ε then 1 - α - δ else 1 - α
  have hc0 : 0 ≤ c := by
    dsimp only [c]; split_ifs <;> linarith
  have hc1 : c + δ ≤ 1 := by
    dsimp only [c]; split_ifs <;> linarith
  -- Step 1: No t ∈ [i, i + r] lands in J = [c, c + δ).
  have hmiss : ∀ t : ℤ, (i : ℤ) ≤ t → t ≤ (i + r : ℤ) → ¬ (c ≤ z t ∧ z t < c + δ) := by
    intro t ht1 ht2 ⟨hlo, hhi⟩
    by_cases hti : t = (i : ℤ)
    · -- t = i: then x_i = z (i + 1) lands in the shifted mismatch interval, contradicting match at k = 0.
      subst hti
      have hmatch0 : mechanical α i = mechanical α (i + p) := by
        simpa using hrun 0 (by omega)
      set Ki : ℤ := ⌊((i : ℤ) : ℝ) * α⌋
      have hzi_decom : ((i : ℤ) : ℝ) * α = (Ki : ℝ) + z (i : ℤ) := (Int.floor_add_fract _).symm
      by_cases hε : 0 < ε
      · have hδeq : δ = ε := abs_of_pos hε
        have hceq : c = 1 - α - δ := by simp only [c, hε, ↓reduceIte]
        rw [hceq] at hlo hhi
        -- x_i = z i + α ∈ [1 - δ, 1)
        have hxi : Int.fract (((i + 1 : ℕ) : ℝ) * α) = z (i : ℤ) + α := by
          apply fract_eq_of_int_add Ki
          · have h1 : ((i + 1 : ℕ) : ℝ) * α = ((i : ℤ) : ℝ) * α + α := by push_cast; ring
            rw [h1, hzi_decom]; ring
          · linarith
          · linarith
        have ht1 : mechanical α i = true := (mechanical_iff_fract hα1 i).mpr (by rw [hxi]; linarith)
        have hxip : Int.fract (((i + p + 1 : ℕ) : ℝ) * α) = z (i : ℤ) + α + ε - 1 := by
          apply fract_eq_of_int_add (Ki + m + 1)
          · have h1 : ((i + p + 1 : ℕ) : ℝ) * α = ((i : ℤ) : ℝ) * α + α + (p : ℝ) * α := by
              push_cast; ring
            rw [h1, hzi_decom]; push_cast; dsimp only [ε]; ring
          · linarith
          · linarith
        have ht2 : mechanical α (i + p) = true := by rw [← hmatch0, ht1]
        have h2 := (mechanical_iff_fract hα1 (i + p)).mp ht2
        rw [hxip] at h2
        linarith
      · have hε_neg : ε < 0 := by
          have hne : ε ≠ 0 := fun h0 => by simp [δ, h0] at hδ0
          exact lt_of_le_of_ne (not_lt.mp hε) hne
        have hδeq : δ = -ε := abs_of_neg hε_neg
        have hceq : c = 1 - α := by simp only [c, hε, ↓reduceIte]
        rw [hceq] at hlo hhi
        -- x_i = z i + α - 1 ∈ [0, δ)
        have hxi : Int.fract (((i + 1 : ℕ) : ℝ) * α) = z (i : ℤ) + α - 1 := by
          apply fract_eq_of_int_add (Ki + 1)
          · have h1 : ((i + 1 : ℕ) : ℝ) * α = ((i : ℤ) : ℝ) * α + α := by push_cast; ring
            rw [h1, hzi_decom]; push_cast; ring
          · linarith
          · linarith
        have hf1 : mechanical α i ≠ true := by
          intro ht1
          have h1 := (mechanical_iff_fract hα1 i).mp ht1
          rw [hxi] at h1; linarith
        have hxip : Int.fract (((i + p + 1 : ℕ) : ℝ) * α) = z (i : ℤ) + α + ε := by
          apply fract_eq_of_int_add (Ki + m)
          · have h1 : ((i + p + 1 : ℕ) : ℝ) * α = ((i : ℤ) : ℝ) * α + α + (p : ℝ) * α := by
              push_cast; ring
            rw [h1, hzi_decom]; push_cast; dsimp only [ε]; ring
          · linarith
          · linarith
        have ht2 : mechanical α (i + p) = true :=
          (mechanical_iff_fract hα1 (i + p)).mpr (by rw [hxip]; linarith)
        rw [← hmatch0] at ht2
        exact hf1 ht2
    · -- t = i + k + 1 with k < r: z t = x_{i+k} lands directly in J, contradicting match at k.
      let k : ℕ := (t - (i : ℤ) - 1).toNat
      have hk_lt : k < r := by omega
      have ht_eq : t = ((i + k + 1 : ℕ) : ℤ) := by omega
      have hmatchk := hrun k hk_lt
      have hzt_eq : z t = Int.fract (((i + k + 1 : ℕ) : ℝ) * α) := by
        dsimp only [z]; rw [ht_eq]; push_cast; rfl
      rw [hzt_eq] at hlo hhi
      set Kk : ℤ := ⌊((i + k + 1 : ℕ) : ℝ) * α⌋
      set xk := Int.fract (((i + k + 1 : ℕ) : ℝ) * α)
      have hxk_decom : ((i + k + 1 : ℕ) : ℝ) * α = (Kk : ℝ) + xk := (Int.floor_add_fract _).symm
      by_cases hε : 0 < ε
      · have hδeq : δ = ε := abs_of_pos hε
        have hceq : c = 1 - α - δ := by simp only [c, hε, ↓reduceIte]
        rw [hceq] at hlo hhi
        have hf1 : mechanical α (i + k) ≠ true := by
          intro ht1
          have h1 := (mechanical_iff_fract hα1 (i + k)).mp ht1
          linarith
        have hxkp : Int.fract (((i + k + p + 1 : ℕ) : ℝ) * α) = xk + ε := by
          apply fract_eq_of_int_add (Kk + m)
          · have h1 : ((i + k + p + 1 : ℕ) : ℝ) * α = ((i + k + 1 : ℕ) : ℝ) * α + (p : ℝ) * α := by
              push_cast; ring
            rw [h1, hxk_decom]; push_cast; dsimp only [ε]; ring
          · linarith
          · linarith
        have ht2 : mechanical α (i + k + p) = true :=
          (mechanical_iff_fract hα1 (i + k + p)).mpr (by rw [hxkp]; linarith)
        rw [← hmatchk] at ht2
        exact hf1 ht2
      · have hε_neg : ε < 0 := by
          have hne : ε ≠ 0 := fun h0 => by simp [δ, h0] at hδ0
          exact lt_of_le_of_ne (not_lt.mp hε) hne
        have hδeq : δ = -ε := abs_of_neg hε_neg
        have hceq : c = 1 - α := by simp only [c, hε, ↓reduceIte]
        rw [hceq] at hlo hhi
        have ht1 : mechanical α (i + k) = true :=
          (mechanical_iff_fract hα1 (i + k)).mpr (by linarith)
        have hxkp : Int.fract (((i + k + p + 1 : ℕ) : ℝ) * α) = xk + ε := by
          apply fract_eq_of_int_add (Kk + m)
          · have h1 : ((i + k + p + 1 : ℕ) : ℝ) * α = ((i + k + 1 : ℕ) : ℝ) * α + (p : ℝ) * α := by
              push_cast; ring
            rw [h1, hxk_decom]; push_cast; dsimp only [ε]; ring
          · linarith
          · linarith
        have ht2 : mechanical α (i + k + p) = true := by rw [← hmatchk, ht1]
        have h2 := (mechanical_iff_fract hα1 (i + k + p)).mp ht2
        rw [hxkp] at h2
        linarith
  -- Step 2: Explicit backward hit t₀ ≤ i with z t₀ ∈ [c, c + δ) using step -a (shift -e₁).
  have hhit_back : ∃ t₀ : ℤ, t₀ ≤ (i : ℤ) ∧ c ≤ z t₀ ∧ z t₀ < c + δ := by
    set zi := z (i : ℤ)
    have hzi0 : 0 ≤ zi := Int.fract_nonneg _
    have hzi1 : zi < 1 := Int.fract_lt_one _
    set d₀ : ℝ := if c ≤ zi then zi - c else zi + 1 - c
    have hd0_nonneg : 0 ≤ d₀ := by dsimp only [d₀]; split_ifs <;> linarith
    have hfl_nonneg : 0 ≤ ⌊d₀ / e₁⌋ := Int.floor_nonneg.mpr (div_nonneg hd0_nonneg (le_of_lt he1.1))
    let K : ℕ := ⌊d₀ / e₁⌋.toNat
    have hK_cast : (K : ℝ) = (⌊d₀ / e₁⌋ : ℝ) := by
      have : (K : ℤ) = ⌊d₀ / e₁⌋ := Int.toNat_of_nonneg hfl_nonneg
      exact_mod_cast this
    have hK_lo : (K : ℝ) * e₁ ≤ d₀ := by
      rw [hK_cast]
      exact (le_div_iff₀ he1.1).mp (Int.floor_le (d₀ / e₁))
    have hK_hi : d₀ < ((K : ℝ) + 1) * e₁ := by
      rw [hK_cast]
      exact (div_lt_iff₀ he1.1).mp (Int.lt_floor_add_one (d₀ / e₁))
    let t₀ : ℤ := (i : ℤ) - (K : ℤ) * (a : ℤ)
    have ht0_le : t₀ ≤ (i : ℤ) := by
      have : (0 : ℤ) ≤ (K : ℤ) * (a : ℤ) := by positivity
      omega
    have hzt0 : z t₀ = c + (d₀ - (K : ℝ) * e₁) := by
      set Ki : ℤ := ⌊((i : ℤ) : ℝ) * α⌋
      have hzi_decom : ((i : ℤ) : ℝ) * α = (Ki : ℝ) + zi := (Int.floor_add_fract _).symm
      by_cases hcz : c ≤ zi
      · have hd0_eq : d₀ = zi - c := by simp only [d₀, hcz, ↓reduceIte]
        apply fract_eq_of_int_add (Ki - (K : ℤ) * pa)
        · have h1 : (t₀ : ℝ) * α = ((i : ℤ) : ℝ) * α - (K : ℝ) * ((a : ℝ) * α) := by
            dsimp only [t₀]; push_cast; ring
          rw [h1, hzi_decom, hd0_eq]; push_cast; dsimp only [e₁]; ring
        · linarith
        · linarith [he1.2]
      · have hd0_eq : d₀ = zi + 1 - c := by simp only [d₀, hcz, ↓reduceIte]
        apply fract_eq_of_int_add (Ki - (K : ℤ) * pa - 1)
        · have h1 : (t₀ : ℝ) * α = ((i : ℤ) : ℝ) * α - (K : ℝ) * ((a : ℝ) * α) := by
            dsimp only [t₀]; push_cast; ring
          rw [h1, hzi_decom, hd0_eq]; push_cast; dsimp only [e₁]; ring
        · linarith
        · linarith [he1.2]
    exact ⟨t₀, ht0_le, by rw [hzt0]; linarith, by rw [hzt0]; linarith [he1.2]⟩
  -- Step 3: Maximize t_prev ∈ [t₀, i] with z t_prev ∈ [c, c + δ).
  obtain ⟨t₀, ht0_le, ht0_lo, ht0_hi⟩ := hhit_back
  classical
  let S : Finset ℤ := (Finset.Icc t₀ (i : ℤ)).filter (fun t => c ≤ z t ∧ z t < c + δ)
  have hS_ne : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl t₀, ht0_le⟩, ht0_lo, ht0_hi⟩⟩
  let tp : ℤ := S.max' hS_ne
  have htp_mem : tp ∈ S := Finset.max'_mem S hS_ne
  have htp_le_i : tp ≤ (i : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp htp_mem).1).2
  have htp_lo : c ≤ z tp := (Finset.mem_filter.mp htp_mem).2.1
  have htp_hi : z tp < c + δ := (Finset.mem_filter.mp htp_mem).2.2
  have htp_lt_i : tp < (i : ℤ) := by
    by_contra hge
    have heq : tp = (i : ℤ) := by omega
    rw [heq] at htp_lo htp_hi
    exact hmiss (i : ℤ) (le_refl _) (by omega) ⟨htp_lo, htp_hi⟩
  -- Step 4: Three-gap forward return step from tp: ∃ s ≤ a + b, 0 < s ∧ z (tp + s) ∈ [c, c + δ).
  have hstep : ∃ s : ℕ, 0 < s ∧ s ≤ a + b ∧ c ≤ z (tp + (s : ℤ)) ∧ z (tp + (s : ℤ)) < c + δ := by
    set y := z tp
    set Kp : ℤ := ⌊(tp : ℝ) * α⌋
    have hyp_decom : (tp : ℝ) * α = (Kp : ℝ) + y := (Int.floor_add_fract _).symm
    by_cases h1 : y < c + δ - e₁
    · refine ⟨a, ha, by omega, ?_, ?_⟩
      · have hza : z (tp + (a : ℤ)) = y + e₁ := by
          apply fract_eq_of_int_add (Kp + pa)
          · have hcast : ((tp + (a : ℤ) : ℤ) : ℝ) * α = (tp : ℝ) * α + (a : ℝ) * α := by
              push_cast; ring
            rw [hcast, hyp_decom]; push_cast; dsimp only [e₁]; ring
          · linarith [he1.1]
          · linarith
        rw [hza]; linarith [he1.1]
      · have hza : z (tp + (a : ℤ)) = y + e₁ := by
          apply fract_eq_of_int_add (Kp + pa)
          · have hcast : ((tp + (a : ℤ) : ℤ) : ℝ) * α = (tp : ℝ) * α + (a : ℝ) * α := by
              push_cast; ring
            rw [hcast, hyp_decom]; push_cast; dsimp only [e₁]; ring
          · linarith [he1.1]
          · linarith
        rw [hza]; linarith
    · by_cases h2 : c + e₂ ≤ y
      · refine ⟨b, hb, by omega, ?_, ?_⟩
        · have hzb : z (tp + (b : ℤ)) = y - e₂ := by
            apply fract_eq_of_int_add (Kp + pb)
            · have hcast : ((tp + (b : ℤ) : ℤ) : ℝ) * α = (tp : ℝ) * α + (b : ℝ) * α := by
                push_cast; ring
              rw [hcast, hyp_decom]; push_cast; dsimp only [e₂]; ring
            · linarith
            · linarith [he2.1]
          rw [hzb]; linarith
        · have hzb : z (tp + (b : ℤ)) = y - e₂ := by
            apply fract_eq_of_int_add (Kp + pb)
            · have hcast : ((tp + (b : ℤ) : ℤ) : ℝ) * α = (tp : ℝ) * α + (b : ℝ) * α := by
                push_cast; ring
              rw [hcast, hyp_decom]; push_cast; dsimp only [e₂]; ring
            · linarith
            · linarith [he2.1]
          rw [hzb]; linarith [he2.1]
      · push Not at h1 h2
        refine ⟨a + b, by omega, le_refl _, ?_, ?_⟩
        · have hzab : z (tp + ((a + b : ℕ) : ℤ)) = y + e₁ - e₂ := by
            apply fract_eq_of_int_add (Kp + pa + pb)
            · have hcast : ((tp + ((a + b : ℕ) : ℤ) : ℤ) : ℝ) * α =
                  (tp : ℝ) * α + (a : ℝ) * α + (b : ℝ) * α := by push_cast; ring
              rw [hcast, hyp_decom]; push_cast; dsimp only [e₁, e₂]; ring
            · linarith [he2.2]
            · linarith [he1.2]
          rw [hzab]; linarith [he2.2]
        · have hzab : z (tp + ((a + b : ℕ) : ℤ)) = y + e₁ - e₂ := by
            apply fract_eq_of_int_add (Kp + pa + pb)
            · have hcast : ((tp + ((a + b : ℕ) : ℤ) : ℤ) : ℝ) * α =
                  (tp : ℝ) * α + (a : ℝ) * α + (b : ℝ) * α := by push_cast; ring
              rw [hcast, hyp_decom]; push_cast; dsimp only [e₁, e₂]; ring
            · linarith [he2.2]
            · linarith [he1.2]
          rw [hzab]; linarith [he1.2]
  obtain ⟨s, hs_pos, hs_le, hs_lo, hs_hi⟩ := hstep
  -- Step 5: By maximality of tp in S, tp + s > i; by hmiss, tp + s > i + r.
  have hgt_i : (i : ℤ) < tp + (s : ℤ) := by
    by_contra hle
    push Not at hle
    have hmem : tp + (s : ℤ) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hle⟩, hs_lo, hs_hi⟩
      have htp_ge : t₀ ≤ tp := (Finset.mem_Icc.mp (Finset.mem_filter.mp htp_mem).1).1
      omega
    have hmax := Finset.le_max' S (tp + (s : ℤ)) hmem
    omega
  have hgt_ir : (i + r : ℤ) < tp + (s : ℤ) := by
    by_contra hle
    push Not at hle
    exact hmiss (tp + (s : ℤ)) (by omega) hle ⟨hs_lo, hs_hi⟩
  omega


end D7BalancedRotation

-- Component: BalancedCF-v1-draft.lean

/-!
Selected generic continued-fraction lemmas adapted from Tyler B. Hughes,
Balanced-Sequence Repetition Threshold Refutation: Exact RTB(7)=6/5,
RTB(9)=8/7, and RTB(10)=9/8 (2026-11-24, unrefereed), Apache-2.0.
Uses: https://github.com/mathdiscoveries/balanced-sequences-critical-exponent/blob/86129061c9ba84904cfdefb4b2e19e0b854eacaa/BalancedRepetitionThreshold/RotationEngine.lean#L560
Selected: convergent recurrences, determinant/positivity, error recurrence,
and the generic unimodular basis-decomposition lemma. No certificate engine
or proof of RTB(7), RTB(9), or RTB(10) is copied.
Copyright 2026 Tyler B. Hughes; licensed under Apache License, Version 2.0.
License: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace D7BalancedCF
def convPQ (a : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 1, 1, 0)
  | k + 1 =>
    let t := convPQ a k
    (a (k + 1) * t.1 + t.2.2.1, a (k + 1) * t.2.1 + t.2.2.2, t.1, t.2.1)

/- Numerator `p_k` of the `k`-th convergent. -/
def convP (a : ℕ → ℕ) (k : ℕ) : ℕ := (convPQ a k).1

/- Denominator `q_k` of the `k`-th convergent. -/
def convQ (a : ℕ → ℕ) (k : ℕ) : ℕ := (convPQ a k).2.1

/- Previous numerator `p_{k-1}` (with `p_{-1} = 1`). -/
def convPPrev (a : ℕ → ℕ) (k : ℕ) : ℕ := (convPQ a k).2.2.1

/- Previous denominator `q_{k-1}` (with `q_{-1} = 0`). -/
def convQPrev (a : ℕ → ℕ) (k : ℕ) : ℕ := (convPQ a k).2.2.2

/- Unsigned convergent approximation error `η_k = (-1)^k (q_k α - p_k)`. -/
noncomputable def eta (a : ℕ → ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((convQ a k : ℝ) * α - (convP a k : ℝ))

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem convP_succ (a : ℕ → ℕ) (k : ℕ) :
    convP a (k + 1) = a (k + 1) * convP a k + convPPrev a k := rfl

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem convQ_succ (a : ℕ → ℕ) (k : ℕ) :
    convQ a (k + 1) = a (k + 1) * convQ a k + convQPrev a k := rfl

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem convPPrev_succ (a : ℕ → ℕ) (k : ℕ) : convPPrev a (k + 1) = convP a k := rfl

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem convQPrev_succ (a : ℕ → ℕ) (k : ℕ) : convQPrev a (k + 1) = convQ a k := rfl

/- Unimodular determinant identity: `q_k p_{k-1} - p_k q_{k-1} = (-1)^k`. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem conv_det (a : ℕ → ℕ) (k : ℕ) :
    (convQ a k : ℤ) * (convPPrev a k : ℤ) - (convP a k : ℤ) * (convQPrev a k : ℤ) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [convP, convQ, convPPrev, convQPrev, convPQ]
  | succ k ih =>
    rw [convP_succ, convQ_succ, convPPrev_succ, convQPrev_succ]
    push_cast
    rw [pow_succ]
    linarith

/- `0 < q_k` for all `k` when `∀ j ≥ 1, 1 ≤ a j`. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem convQ_pos {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → 1 ≤ a j) (k : ℕ) : 0 < convQ a k := by
  induction k with
  | zero => simp [convQ, convPQ]
  | succ k ih =>
    rw [convQ_succ]
    have h1 : 1 ≤ a (k + 1) := ha (k + 1) (by omega)
    nlinarith

/- `0 < q_{k-1}` and `q_{k-1} ≤ q_k` for all `k ≥ 1`. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem convQPrev_bounds {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → 1 ≤ a j) {k : ℕ} (hk : 1 ≤ k) :
    0 < convQPrev a k ∧ convQPrev a k ≤ convQ a k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [convQPrev_succ, convQ_succ]
    have hpos := convQ_pos ha k
    have h1 : 1 ≤ a (k + 1) := ha (k + 1) (by omega)
    exact ⟨hpos, by nlinarith⟩

/- Exact recurrence for unsigned approximation errors: `η_{k+1} = η_{k-1} - a_{k+1} η_k` for `k ≥ 1`. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eta_recurrence (a : ℕ → ℕ) (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    eta a α (k + 1) = eta a α (k - 1) - (a (k + 1) : ℝ) * eta a α k := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    unfold eta
    rw [convQ_succ, convP_succ, convQPrev_succ, convPPrev_succ]
    push_cast
    have hp1 : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by rw [pow_succ, pow_succ]; ring
    have hp2 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    rw [hp1, hp2]
    ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem level_basis_decomp {a : ℕ → ℕ} {α : ℝ} (ha : ∀ j, 1 ≤ j → 1 ≤ a j) {k : ℕ} (hk : 1 ≤ k)
    (hηk : 0 < eta a α k) (hηk1 : 0 < eta a α (k - 1)) (hηlt : eta a α k < eta a α (k - 1))
    {p : ℕ} (hp : 0 < p) {m : ℤ} (hδ : |(p : ℝ) * α - (m : ℝ)| < eta a α (k - 1)) :
    ∃ c d : ℕ, 1 ≤ c ∧ d ≤ c ∧
      p = c * convQ a k + d * convQPrev a k ∧
      m = (c : ℤ) * (convP a k : ℤ) + (d : ℤ) * (convPPrev a k : ℤ) ∧
      |(p : ℝ) * α - (m : ℝ)| = |(c : ℝ) * eta a α k - (d : ℝ) * eta a α (k - 1)| := by
  have hdet := conv_det a k
  let s : ℤ := (-1 : ℤ) ^ k
  have hs2 : s * s = 1 := by
    dsimp only [s]; rw [← mul_pow]; norm_num
  let cZ : ℤ := s * ((p : ℤ) * (convPPrev a k : ℤ) - m * (convQPrev a k : ℤ))
  let dZ : ℤ := s * (m * (convQ a k : ℤ) - (p : ℤ) * (convP a k : ℤ))
  have hp_eq : (p : ℤ) = cZ * (convQ a k : ℤ) + dZ * (convQPrev a k : ℤ) := by
    have hlin : cZ * (convQ a k : ℤ) + dZ * (convQPrev a k : ℤ) =
        s * ((convQ a k : ℤ) * (convPPrev a k : ℤ) - (convP a k : ℤ) * (convQPrev a k : ℤ)) * (p : ℤ) := by
      dsimp only [cZ, dZ]; ring
    rw [hlin, hdet]
    change (p : ℤ) = s * s * (p : ℤ)
    rw [hs2, one_mul]
  have hm_eq : m = cZ * (convP a k : ℤ) + dZ * (convPPrev a k : ℤ) := by
    have hlin : cZ * (convP a k : ℤ) + dZ * (convPPrev a k : ℤ) =
        s * ((convQ a k : ℤ) * (convPPrev a k : ℤ) - (convP a k : ℤ) * (convQPrev a k : ℤ)) * m := by
      dsimp only [cZ, dZ]; ring
    rw [hlin, hdet]
    change m = s * s * m
    rw [hs2, one_mul]
  have hprev_p : convPPrev a k = convP a (k - 1) := by
    cases k with | zero => omega | succ k => rfl
  have hprev_q : convQPrev a k = convQ a (k - 1) := by
    cases k with | zero => omega | succ k => rfl
  have hdiff_eq : (p : ℝ) * α - (m : ℝ) =
      (-1 : ℝ) ^ k * ((cZ : ℝ) * eta a α k - (dZ : ℝ) * eta a α (k - 1)) := by
    have hpR : (p : ℝ) = (cZ : ℝ) * (convQ a k : ℝ) + (dZ : ℝ) * (convQ a (k - 1) : ℝ) := by
      rw [← hprev_q]; exact_mod_cast hp_eq
    have hmR : (m : ℝ) = (cZ : ℝ) * (convP a k : ℝ) + (dZ : ℝ) * (convP a (k - 1) : ℝ) := by
      rw [← hprev_p]; exact_mod_cast hm_eq
    rw [hpR, hmR]
    unfold eta
    have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hpow_prev : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1) = -1 := by
      cases k with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        have : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        linarith
    calc ((cZ : ℝ) * (convQ a k : ℝ) + (dZ : ℝ) * (convQ a (k - 1) : ℝ)) * α -
          ((cZ : ℝ) * (convP a k : ℝ) + (dZ : ℝ) * (convP a (k - 1) : ℝ))
        = (cZ : ℝ) * ((convQ a k : ℝ) * α - (convP a k : ℝ)) +
          (dZ : ℝ) * ((convQ a (k - 1) : ℝ) * α - (convP a (k - 1) : ℝ)) := by ring
      _ = (cZ : ℝ) * (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((convQ a k : ℝ) * α - (convP a k : ℝ))) -
          (dZ : ℝ) * (((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1)) * ((convQ a (k - 1) : ℝ) * α - (convP a (k - 1) : ℝ))) := by
          rw [hpow2, hpow_prev]; ring
      _ = (-1 : ℝ) ^ k * ((cZ : ℝ) * ((-1 : ℝ) ^ k * ((convQ a k : ℝ) * α - (convP a k : ℝ))) -
          (dZ : ℝ) * ((-1 : ℝ) ^ (k - 1) * ((convQ a (k - 1) : ℝ) * α - (convP a (k - 1) : ℝ)))) := by ring
  have habs : |(p : ℝ) * α - (m : ℝ)| = |(cZ : ℝ) * eta a α k - (dZ : ℝ) * eta a α (k - 1)| := by
    rw [hdiff_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs] at hδ
  have hqk_pos : 0 < convQ a k := convQ_pos ha k
  have hqk1_pos : 0 < convQPrev a k := (convQPrev_bounds ha hk).1
  have hc_pos : 1 ≤ cZ := by
    by_contra hle
    push Not at hle
    have hc0 : cZ ≤ 0 := by omega
    have hd_pos : 1 ≤ dZ := by
      by_contra hdle
      have hd0 : dZ ≤ 0 := by omega
      have : cZ * (convQ a k : ℤ) + dZ * (convQPrev a k : ℤ) ≤ 0 := by nlinarith
      omega
    have hcR : (cZ : ℝ) ≤ 0 := by exact_mod_cast hc0
    have hdR : (1 : ℝ) ≤ (dZ : ℝ) := by exact_mod_cast hd_pos
    have hge : eta a α (k - 1) ≤ (dZ : ℝ) * eta a α (k - 1) - (cZ : ℝ) * eta a α k := by nlinarith
    have hab := neg_le_abs ((cZ : ℝ) * eta a α k - (dZ : ℝ) * eta a α (k - 1))
    linarith
  have hd_nonneg : 0 ≤ dZ := by
    by_contra hlt
    push Not at hlt
    have hd1 : dZ ≤ -1 := by omega
    have hcR : (1 : ℝ) ≤ (cZ : ℝ) := by exact_mod_cast hc_pos
    have hdR : (dZ : ℝ) ≤ -1 := by exact_mod_cast hd1
    have hge : eta a α (k - 1) < (cZ : ℝ) * eta a α k - (dZ : ℝ) * eta a α (k - 1) := by nlinarith
    have hab := le_abs_self ((cZ : ℝ) * eta a α k - (dZ : ℝ) * eta a α (k - 1))
    linarith
  have hd_le_c : dZ ≤ cZ := by
    by_contra hgt
    push Not at hgt
    have hge1 : cZ + 1 ≤ dZ := by omega
    have hR : (cZ : ℝ) + 1 ≤ (dZ : ℝ) := by exact_mod_cast hge1
    have hcR : (1 : ℝ) ≤ (cZ : ℝ) := by exact_mod_cast hc_pos
    have hge : eta a α (k - 1) < (dZ : ℝ) * eta a α (k - 1) - (cZ : ℝ) * eta a α k := by nlinarith
    have hab := neg_le_abs ((cZ : ℝ) * eta a α k - (dZ : ℝ) * eta a α (k - 1))
    linarith
  let c : ℕ := cZ.toNat
  let d : ℕ := dZ.toNat
  have hc_cast : (c : ℤ) = cZ := Int.toNat_of_nonneg (by omega)
  have hd_cast : (d : ℤ) = dZ := Int.toNat_of_nonneg hd_nonneg
  have hcR : (c : ℝ) = (cZ : ℝ) := by exact_mod_cast hc_cast
  have hdR : (d : ℝ) = (dZ : ℝ) := by exact_mod_cast hd_cast
  refine ⟨c, d, by omega, by omega, ?_, ?_, ?_⟩
  · have : (p : ℤ) = ((c * convQ a k + d * convQPrev a k : ℕ) : ℤ) := by
      push_cast; rw [hc_cast, hd_cast]; exact hp_eq
    exact_mod_cast this
  · rw [hc_cast, hd_cast]; exact hm_eq
  · rw [habs, hcR, hdR]


end D7BalancedCF

-- Component: BalancedCFParameters-v1-extra.lean
namespace D7BalancedCF

/- Own generic level lemma: a geometrically contracting positive error sequence
crosses every positive scale. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem error_level {E R : ℕ → ℝ} {M delta : ℝ}
    (h0 : 0 < E 0) (hr : ∀ n, E (n + 1) = R n * E n)
    (hR : ∀ n, 0 < R n ∧ R n ≤ M) (hM : M < 1)
    (hd0 : 0 < delta) (hd : delta < E 0) :
    (∀ n, 0 < E n) ∧ ∃ k : ℕ, 1 ≤ k ∧ E k ≤ delta ∧ delta < E (k - 1) := by
  have hM0 : 0 ≤ M := le_trans (le_of_lt (hR 0).1) (hR 0).2
  have hpos : ∀ n, 0 < E n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hr]; exact mul_pos (hR n).1 ih
  have hbound : ∀ n, E n ≤ M ^ n * E 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hr, pow_succ']
      exact (mul_le_mul_of_nonneg_right (hR n).2 (le_of_lt (hpos n))).trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih hM0)
  have hex : ∃ n, E n ≤ delta := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hd0 h0) hM
    exact ⟨N, (hbound N).trans (le_of_lt ((lt_div_iff₀ h0).mp hN))⟩
  classical
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    change E k ≤ delta at hk
    rw [hk0] at hk
    linarith
  refine ⟨hpos, k, hk1, hk, ?_⟩
  have hprev := Nat.find_min hex (show k - 1 < k by omega)
  exact lt_of_not_ge hprev

noncomputable def epsilon (u : ℕ) : ℝ := (Real.sqrt ((u : ℝ) * (u + 2)) - u) / 2
noncomputable def tailInv (u : ℕ) : ℝ := 1 / ((u : ℝ) + epsilon u)
noncomputable def prefixInv (u : ℕ) : ℝ := 1 / ((u : ℝ) + 2 + tailInv u)
noncomputable def slope (u : ℕ) : ℝ := 1 / ((u : ℝ) + 4 + prefixInv u)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem epsilon_bounds {u : ℕ} (hu : 1 ≤ u) :
    0 < epsilon u ∧ epsilon u < 1 / 2 ∧
      2 * (u : ℝ) * epsilon u + 2 * epsilon u ^ 2 = u := by
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hp : 0 ≤ (u : ℝ) * (u + 2) := by positivity
  have hs := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg ((u : ℝ) * (u + 2))
  have hlo : (u : ℝ) < Real.sqrt ((u : ℝ) * (u + 2)) := by nlinarith
  have hhi : Real.sqrt ((u : ℝ) * (u + 2)) < (u : ℝ) + 1 := by nlinarith
  dsimp [epsilon]
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem epsilon_irrational {u : ℕ} (hu : 1 ≤ u) : Irrational (epsilon u) := by
  have hns : ¬IsSquare (u * (u + 2)) := by
    rintro ⟨x, hx⟩
    have hux : u < x := by nlinarith
    have hxu : x < u + 1 := by nlinarith
    omega
  have hi := irrational_sqrt_natCast_iff.mpr hns
  have h : Irrational ((Real.sqrt ((u * (u + 2) : ℕ) : ℝ) - (u : ℝ)) / (2 : ℕ)) :=
    (hi.sub_natCast u).div_natCast (by omega)
  simpa [epsilon, Nat.cast_mul, Nat.cast_add] using h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem parameters_irrational {u : ℕ} (hu : 1 ≤ u) :
    Irrational (tailInv u) ∧ Irrational (prefixInv u) ∧ Irrational (slope u) := by
  have he := epsilon_irrational hu
  have ht : Irrational (tailInv u) := by
    simpa only [tailInv, one_div] using (he.natCast_add u).inv
  have hq : Irrational (prefixInv u) := by
    have h := (ht.natCast_add (u + 2)).inv
    simpa [prefixInv, one_div, Nat.cast_add, add_assoc, add_comm, add_left_comm] using h
  have ha : Irrational (slope u) := by
    have h := (hq.natCast_add (u + 4)).inv
    simpa [slope, one_div, Nat.cast_add, add_assoc, add_comm, add_left_comm] using h
  exact ⟨ht, hq, ha⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem parameter_relations {u : ℕ} (hu : 4 ≤ u) :
    0 < tailInv u ∧ tailInv u < 1 / 4 ∧
    0 < prefixInv u ∧ prefixInv u < 1 / 2 ∧
    0 < slope u ∧ slope u < 1 / 2 ∧
    ((u : ℝ) + epsilon u) * tailInv u = 1 ∧
    (2 + tailInv u) * epsilon u = 1 ∧
    ((u : ℝ) + 2 + tailInv u) * prefixInv u = 1 ∧
    ((u : ℝ) + 4 + prefixInv u) * slope u = 1 := by
  obtain ⟨he0, he1, heq⟩ := epsilon_bounds (by omega : 1 ≤ u)
  have huR : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hd : 0 < (u : ℝ) + epsilon u := by positivity
  have ht0 : 0 < tailInv u := one_div_pos.mpr hd
  have ht1 : tailInv u < 1 / 4 := by
    dsimp [tailInv]
    apply (div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith
  have htrel : ((u : ℝ) + epsilon u) * tailInv u = 1 := by
    dsimp [tailInv]
    exact mul_one_div_cancel (ne_of_gt hd)
  have hext : ((u : ℝ) + epsilon u) * ((2 + tailInv u) * epsilon u - 1) = 0 := by
    linear_combination heq + epsilon u * htrel
  have herel : (2 + tailInv u) * epsilon u = 1 := by
    rcases mul_eq_zero.mp hext with h | h
    · exact False.elim ((ne_of_gt hd) h)
    · linarith
  have hqd : 0 < (u : ℝ) + 2 + tailInv u := by positivity
  have hq0 : 0 < prefixInv u := one_div_pos.mpr hqd
  have hq1 : prefixInv u < 1 / 2 := by
    dsimp [prefixInv]
    apply (div_lt_div_iff₀ hqd (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith
  have had : 0 < (u : ℝ) + 4 + prefixInv u := by positivity
  have ha0 : 0 < slope u := one_div_pos.mpr had
  have ha1 : slope u < 1 / 2 := by
    dsimp [slope]
    apply (div_lt_div_iff₀ had (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith
  refine ⟨ht0, ht1, hq0, hq1, ha0, ha1, htrel, herel, ?_, ?_⟩
  · exact mul_one_div_cancel (ne_of_gt hqd)
  · exact mul_one_div_cancel (ne_of_gt had)

def digits (u n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then u + 4 else if n = 2 then u + 2
    else if n % 2 = 0 then 2 else u

noncomputable def ratio (u n : ℕ) : ℝ :=
  if n = 0 then prefixInv u else if n = 1 then tailInv u
    else if n % 2 = 0 then epsilon u else tailInv u

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem digits_positive {u : ℕ} (hu : 4 ≤ u) : ∀ n, 1 ≤ n → 1 ≤ digits u n := by
  intro n hn
  simp only [digits]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem ratio_bounds {u : ℕ} (hu : 4 ≤ u) : ∀ n, 0 < ratio u n ∧ ratio u n ≤ 1 / 2 := by
  obtain ⟨ht0, ht1, hq0, hq1, ha0, ha1, hrest⟩ := parameter_relations hu
  obtain ⟨he0, he1, heq⟩ := epsilon_bounds (by omega : 1 ≤ u)
  intro n
  simp only [ratio]
  split_ifs <;> constructor <;> linarith

end D7BalancedCF

-- Component: BalancedCFRatios-v1-extra.lean
namespace D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem ratio_algebra {u : ℕ} (hu : 4 ≤ u) (n : ℕ) (hn : 1 ≤ n) :
    1 - (digits u (n + 1) : ℝ) * ratio u (n - 1) = ratio u (n - 1) * ratio u n := by
  obtain ⟨ht0, ht1, hq0, hq1, ha0, ha1, ht, he, hq, ha⟩ := parameter_relations hu
  by_cases h1 : n = 1
  · subst n
    norm_num [digits, ratio]
    nlinarith [hq]
  by_cases h2 : n = 2
  · subst n
    norm_num [digits, ratio]
    nlinarith [ht]
  have hn3 : 3 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hprev0 : n - 1 ≠ 0 := by omega
  have hprev1 : n - 1 ≠ 1 := by omega
  have hnext0 : n + 1 ≠ 0 := by omega
  have hnext1 : n + 1 ≠ 1 := by omega
  have hnext2 : n + 1 ≠ 2 := by omega
  by_cases hp : n % 2 = 0
  · have hprev : (n - 1) % 2 ≠ 0 := by omega
    have hnext : (n + 1) % 2 ≠ 0 := by omega
    simp only [digits, ratio, if_neg hnext0, if_neg hnext1, if_neg hnext2, if_neg hnext,
      if_neg hprev0, if_neg hprev1, if_neg hprev, if_neg hn0, if_neg h1, if_pos hp]
    nlinarith [ht]
  · have hprev : (n - 1) % 2 = 0 := by omega
    have hnext : (n + 1) % 2 = 0 := by omega
    simp only [digits, ratio, if_neg hnext0, if_neg hnext1, if_neg hnext2, if_pos hnext,
      if_neg hprev0, if_neg hprev1, if_pos hprev, if_neg hn0, if_neg h1, if_neg hp]
    norm_num only [Nat.cast_ofNat]
    nlinarith [he]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eta_ratio {u : ℕ} (hu : 4 ≤ u) :
    ∀ n, eta (digits u) (slope u) (n + 1) = ratio u n * eta (digits u) (slope u) n := by
  intro n
  induction n with
  | zero =>
    obtain ⟨ht0, ht1, hq0, hq1, ha0, ha1, ht, he, hq, ha⟩ := parameter_relations hu
    norm_num [eta, convP, convQ, convPQ, digits, ratio]
    nlinarith [ha]
  | succ n ih =>
    have hrec := eta_recurrence (digits u) (slope u) (k := n + 1) (by omega)
    rw [Nat.add_sub_cancel, ih] at hrec
    have halg := ratio_algebra hu (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at halg
    calc
      eta (digits u) (slope u) (n + 1 + 1) =
          (1 - (digits u (n + 1 + 1) : ℝ) * ratio u n) * eta (digits u) (slope u) n := by
        rw [hrec]; ring
      _ = ratio u (n + 1) * (ratio u n * eta (digits u) (slope u) n) := by rw [halg]; ring
      _ = ratio u (n + 1) * eta (digits u) (slope u) (n + 1) := by rw [ih]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eta_level {u : ℕ} (hu : 4 ≤ u) {delta : ℝ}
    (hd0 : 0 < delta) (hd : delta < slope u) :
    (∀ n, 0 < eta (digits u) (slope u) n) ∧
    ∃ k : ℕ, 1 ≤ k ∧ eta (digits u) (slope u) k ≤ delta ∧
      delta < eta (digits u) (slope u) (k - 1) := by
  have h0 : eta (digits u) (slope u) 0 = slope u := by simp [eta, convP, convQ, convPQ]
  apply error_level (E := eta (digits u) (slope u)) (R := ratio u) (M := 1 / 2)
  · rw [h0]
    exact (parameter_relations hu).2.2.2.2.1
  · exact eta_ratio hu
  · exact ratio_bounds hu
  · norm_num
  · exact hd0
  · rwa [h0]

end D7BalancedCF

-- Component: BalancedCFIndependence-v1-extra.lean
namespace D7BalancedCF

/- Integer linear independence of 1 and an irrational slope. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem integer_linear_zero {alpha : ℝ} (hi : Irrational alpha) (x y : ℤ)
    (h : (x : ℝ) * alpha = y) : x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · subst x
    have hy : (y : ℝ) = 0 := by simpa using h.symm
    exact ⟨rfl, by exact_mod_cast hy⟩
  · have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    have heq : alpha = (y : ℝ) / x := (eq_div_iff hxR).mpr (by simpa [mul_comm] using h)
    exact False.elim (hi.ne_rational y x heq)

/- Consecutive convergent errors are linearly independent over the integers. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eta_integer_independent (a : ℕ → ℕ) {alpha : ℝ} (hi : Irrational alpha)
    {n : ℕ} (hn : 1 ≤ n) (x y : ℤ)
    (h : (x : ℝ) * eta a alpha n + (y : ℝ) * eta a alpha (n - 1) = 0) :
    x = 0 ∧ y = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel] at h
    let s : ℝ := (-1 : ℝ) ^ n
    have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
    have hprod : s * (((-(x : ℝ) * (convQ a (n + 1) : ℝ) + (y : ℝ) * (convQ a n : ℝ)) * alpha) -
        (-(x : ℝ) * (convP a (n + 1) : ℝ) + (y : ℝ) * (convP a n : ℝ))) = 0 := by
      convert h using 1 <;> simp only [eta, pow_succ, s] <;> ring
    have hz := (mul_eq_zero.mp hprod).resolve_left hs
    have hlin : ((-x * (convQ a (n + 1) : ℤ) + y * (convQ a n : ℤ) : ℤ) : ℝ) * alpha =
        ((-x * (convP a (n + 1) : ℤ) + y * (convP a n : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    obtain ⟨hX, hY⟩ := integer_linear_zero hi _ _ hlin
    have hdet := conv_det a (n + 1)
    rw [convPPrev_succ, convQPrev_succ] at hdet
    have hxD : -x * (-1 : ℤ) ^ (n + 1) = 0 := by
      rw [← hdet]
      linear_combination (convP a n : ℤ) * hX - (convQ a n : ℤ) * hY
    have hyD : -y * (-1 : ℤ) ^ (n + 1) = 0 := by
      rw [← hdet]
      linear_combination (convP a (n + 1) : ℤ) * hX - (convQ a (n + 1) : ℤ) * hY
    have hnz : (-1 : ℤ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by omega)
    have hx0 := (mul_eq_zero.mp hxD).resolve_right hnz
    have hy0 := (mul_eq_zero.mp hyD).resolve_right hnz
    omega

/- A common divisor of both shift counts divides their unimodular coefficients. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem coefficients_divisible (a : ℕ → ℕ) (n r p c d : ℕ) (m : ℤ)
    (hp : p = c * convQ a n + d * convQPrev a n)
    (hm : m = (c : ℤ) * convP a n + (d : ℤ) * convPPrev a n)
    (hrp : (r : ℤ) ∣ (p : ℤ)) (hrm : (r : ℤ) ∣ m) :
    (r : ℤ) ∣ (c : ℤ) ∧ (r : ℤ) ∣ (d : ℤ) := by
  let s : ℤ := (-1 : ℤ) ^ n
  have hs2 : s * s = 1 := by dsimp [s]; rw [← mul_pow]; norm_num
  have hpZ : (p : ℤ) = (c : ℤ) * convQ a n + (d : ℤ) * convQPrev a n := by exact_mod_cast hp
  have hdet := conv_det a n
  have hcEq : (c : ℤ) * s = (p : ℤ) * convPPrev a n - m * convQPrev a n := by
    rw [hpZ, hm]
    dsimp [s]
    rw [← hdet]
    ring
  have hdEq : (d : ℤ) * s = m * convQ a n - (p : ℤ) * convP a n := by
    rw [hpZ, hm]
    dsimp [s]
    rw [← hdet]
    ring
  have hcD : (r : ℤ) ∣ (c : ℤ) * s := by
    rw [hcEq]
    exact dvd_sub (dvd_mul_of_dvd_left hrp _) (dvd_mul_of_dvd_left hrm _)
  have hdD : (r : ℤ) ∣ (d : ℤ) * s := by
    rw [hdEq]
    exact dvd_sub (dvd_mul_of_dvd_left hrm _) (dvd_mul_of_dvd_left hrp _)
  have hcI : (c : ℤ) = ((c : ℤ) * s) * s := by rw [mul_assoc, hs2, mul_one]
  have hdI : (d : ℤ) = ((d : ℤ) * s) * s := by rw [mul_assoc, hs2, mul_one]
  constructor
  · rw [hcI]
    exact dvd_mul_of_dvd_left hcD _
  · rw [hdI]
    exact dvd_mul_of_dvd_left hdD _

end D7BalancedCF

-- Component: BalancedCFBranches-v1-extra.lean
namespace D7BalancedCF

/- Independence excludes a primitive semiconvergent error when the second
coefficient is even. This also handles all endpoints of branch selection. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem error_ne_cut (eta E delta : ℝ) (c d : ℕ)
    (hind : ∀ x y : ℤ, (x : ℝ) * eta + (y : ℝ) * E = 0 → x = 0 ∧ y = 0)
    (hd : d ≠ 1) (herr : delta = |(c : ℝ) * eta - (d : ℝ) * E|) (j : ℤ) :
    delta ≠ E - (j : ℝ) * eta := by
  intro hcut
  by_cases hz : 0 ≤ (c : ℝ) * eta - (d : ℝ) * E
  · rw [abs_of_nonneg hz] at herr
    have h := hind ((c : ℤ) + j) (-(d : ℤ) - 1) (by push_cast; nlinarith)
    omega
  · have hz' : (c : ℝ) * eta - (d : ℝ) * E ≤ 0 := le_of_lt (lt_of_not_ge hz)
    rw [abs_of_nonpos hz'] at herr
    have h := hind (-(c : ℤ) + j) ((d : ℤ) - 1) (by push_cast; nlinarith)
    omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem error_ne_current (eta E delta : ℝ) (c d : ℕ)
    (hind : ∀ x y : ℤ, (x : ℝ) * eta + (y : ℝ) * E = 0 → x = 0 ∧ y = 0)
    (hc : c ≠ 1) (herr : delta = |(c : ℝ) * eta - (d : ℝ) * E|) : delta ≠ eta := by
  intro hcur
  by_cases hz : 0 ≤ (c : ℝ) * eta - (d : ℝ) * E
  · rw [abs_of_nonneg hz] at herr
    have h := hind ((c : ℤ) - 1) (-(d : ℤ)) (by push_cast; nlinarith)
    omega
  · have hz' : (c : ℝ) * eta - (d : ℝ) * E ≤ 0 := le_of_lt (lt_of_not_ge hz)
    rw [abs_of_nonpos hz'] at herr
    have h := hind ((c : ℤ) + 1) (-(d : ℤ)) (by push_cast; nlinarith)
    omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem select_branch (eta E delta : ℝ) (A c d : ℕ)
    (heta : 0 < eta) (hA : 1 ≤ A)
    (hElo : (A : ℝ) * eta < E) (hEhi : E < ((A : ℝ) + 1) * eta)
    (hdlo : eta < delta) (hdhi : delta < E)
    (hind : ∀ x y : ℤ, (x : ℝ) * eta + (y : ℝ) * E = 0 → x = 0 ∧ y = 0)
    (hd : d ≠ 1) (herr : delta = |(c : ℝ) * eta - (d : ℝ) * E|) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ A ∧ 0 < E - (j : ℝ) * eta ∧
      E - (j : ℝ) * eta < delta ∧ delta < E - ((j : ℝ) - 1) * eta := by
  let T : ℝ := (E - delta) / eta
  have hT0 : 0 ≤ T := le_of_lt (div_pos (sub_pos.mpr hdhi) heta)
  have hTA : T < A := by
    apply (div_lt_iff₀ heta).mpr
    nlinarith
  let q : ℕ := ⌊T⌋₊
  have hqle : (q : ℝ) ≤ T := Nat.floor_le hT0
  have hqhi : T < (q : ℝ) + 1 := Nat.lt_floor_add_one T
  have hqA : q < A := by exact_mod_cast (lt_of_le_of_lt hqle hTA)
  have hlow : E - delta < ((q : ℝ) + 1) * eta := (div_lt_iff₀ heta).mp hqhi
  have hupp : (q : ℝ) * eta ≤ E - delta := (le_div_iff₀ heta).mp hqle
  have hne : delta ≠ E - (q : ℝ) * eta := by
    exact_mod_cast error_ne_cut eta E delta c d hind hd herr (q : ℤ)
  refine ⟨q + 1, by omega, by omega, ?_, ?_, ?_⟩
  · have hqAR : ((q + 1 : ℕ) : ℝ) ≤ A := by exact_mod_cast (show q + 1 ≤ A by omega)
    nlinarith
  · push_cast
    linarith
  · push_cast
    have hstrict : delta < E - (q : ℝ) * eta := lt_of_le_of_ne (by linarith) hne
    linarith

/- Nonnegative return coefficients after passing to a semiconvergent basis. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem nonnegative_branch_coefficient (eta E delta : ℝ) (c d j : ℕ)
    (heta : 0 < eta) (hc : 1 ≤ c) (hd : d ≠ 1)
    (hnu : 0 < E - (j : ℝ) * eta)
    (herr : delta = |(c : ℝ) * eta - (d : ℝ) * E|)
    (hcut : delta < E - ((j : ℝ) - 1) * eta) : j * d ≤ c := by
  by_contra hnot
  have hcj : c + 1 ≤ j * d := by omega
  have hdpos : 0 < d := by nlinarith
  have hd2 : 2 ≤ d := by omega
  have hcR : (c : ℝ) + 1 ≤ (j : ℝ) * d := by exact_mod_cast hcj
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hmul : 0 ≤ ((d : ℝ) - 1) * (E - (j : ℝ) * eta) :=
    mul_nonneg (by linarith) (le_of_lt hnu)
  have habs := neg_le_abs ((c : ℝ) * eta - (d : ℝ) * E)
  have hsmall : (c : ℝ) * eta ≤ ((j : ℝ) * d - 1) * eta :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt heta)
  nlinarith

end D7BalancedCF

-- Component: BalancedCFGap-v1-extra.lean
namespace D7BalancedCF

open D7BalancedRotation

/- The already proved generic three-gap principle, exposed as a parameter so
this arithmetic module can be checked without rechecking the rotation proof. -/
def GapPrinciple (alpha : ℝ) : Prop :=
  ∀ p i R a b : ℕ, ∀ m pa pb : ℤ,
    1 ≤ R → 0 < |(p : ℝ) * alpha - m| → |(p : ℝ) * alpha - m| < alpha →
    0 < a → 0 < b →
    (0 < (a : ℝ) * alpha - pa ∧ (a : ℝ) * alpha - pa < |(p : ℝ) * alpha - m|) →
    (0 < (pb : ℝ) - (b : ℝ) * alpha ∧ (pb : ℝ) - (b : ℝ) * alpha < |(p : ℝ) * alpha - m|) →
    (∀ k < R, mechanical alpha (i + k) = mechanical alpha (i + k + p)) → R + 2 ≤ a + b

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem convergent_run_bound {a : ℕ → ℕ} {alpha : ℝ}
    (ha : ∀ j, 1 ≤ j → 1 ≤ a j) (hGap : GapPrinciple alpha)
    {n j i p R : ℕ} {m : ℤ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hdelta0 : 0 < |(p : ℝ) * alpha - m|) (hdeltaA : |(p : ℝ) * alpha - m| < alpha)
    (he0 : 0 < eta a alpha n) (helt : eta a alpha n < |(p : ℝ) * alpha - m|)
    (hcut0 : 0 < eta a alpha (n - 1) - (j : ℝ) * eta a alpha n)
    (hcutlt : eta a alpha (n - 1) - (j : ℝ) * eta a alpha n < |(p : ℝ) * alpha - m|)
    (hmatch : ∀ k < R, mechanical alpha (i + k) = mechanical alpha (i + k + p)) :
    R + 2 ≤ (j + 1) * convQ a n + convQPrev a n := by
  let s : ℝ := (-1 : ℝ) ^ n
  have hs2 : s * s = 1 := by dsimp [s]; rw [← mul_pow]; norm_num
  have hprevpow : (-1 : ℝ) ^ (n - 1) = -s := by
    cases n with
    | zero => omega
    | succ n => dsimp [s]; simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hcur : (convQ a n : ℝ) * alpha - convP a n = s * eta a alpha n := by
    unfold eta
    change (convQ a n : ℝ) * alpha - convP a n = s * (s * ((convQ a n : ℝ) * alpha - convP a n))
    rw [← mul_assoc, hs2, one_mul]
  have hprev : (convQPrev a n : ℝ) * alpha - convPPrev a n = -s * eta a alpha (n - 1) := by
    have hP : convPPrev a n = convP a (n - 1) := by cases n with
      | zero => omega
      | succ n => rfl
    have hQ : convQPrev a n = convQ a (n - 1) := by cases n with
      | zero => omega
      | succ n => rfl
    rw [hP, hQ]
    unfold eta
    rw [hprevpow]
    have hsneg : (-s) * (-s) = 1 := by nlinarith [hs2]
    rw [← mul_assoc, hsneg, one_mul]
  have hsem : (((convQPrev a n + j * convQ a n : ℕ) : ℝ) * alpha -
      ((convPPrev a n + j * convP a n : ℕ) : ℝ)) =
      -s * (eta a alpha (n - 1) - (j : ℝ) * eta a alpha n) := by
    push_cast
    linear_combination hprev + (j : ℝ) * hcur
  have hQpos := convQ_pos ha n
  have hQprev := (convQPrev_bounds ha hn).1
  have hsempos : 0 < convQPrev a n + j * convQ a n := by omega
  have hsum : convQ a n + (convQPrev a n + j * convQ a n) =
      (j + 1) * convQ a n + convQPrev a n := by ring
  have hfactor : (s - 1) * (s + 1) = 0 := by nlinarith [hs2]
  have hscases : s = 1 ∨ s = -1 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hscases with hs | hs
  · rw [hs] at hcur hsem
    norm_num at hcur hsem
    have h := hGap p i R (convQ a n) (convQPrev a n + j * convQ a n)
      m (convP a n) (convPPrev a n + j * convP a n) hR hdelta0 hdeltaA hQpos hsempos
      (by constructor <;> push_cast <;> linarith only [hcur, he0, helt])
      (by constructor <;> push_cast <;> linarith only [hsem, hcut0, hcutlt]) hmatch
    rwa [hsum] at h
  · rw [hs] at hcur hsem
    norm_num at hcur hsem
    have h := hGap p i R (convQPrev a n + j * convQ a n) (convQ a n)
      m (convPPrev a n + j * convP a n) (convP a n) hR hdelta0 hdeltaA hsempos hQpos
      (by constructor <;> push_cast <;> linarith only [hsem, hcut0, hcutlt])
      (by constructor <;> push_cast <;> linarith only [hcur, he0, helt]) hmatch
    have hsum' : convQPrev a n + j * convQ a n + convQ a n =
        (j + 1) * convQ a n + convQPrev a n := by ring
    rwa [hsum'] at h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem branch_derived_condition (eta E delta : ℝ) (c d j k : ℕ)
    (heta : 0 < eta) (hcoef : c = k + j * d)
    (herr : delta = |(c : ℝ) * eta - (d : ℝ) * E|)
    (hcut : delta < E - ((j : ℝ) - 1) * eta) :
    ((d : ℝ) - 1) * (E / eta - j) - 1 < k ∧
      (k : ℝ) < ((d : ℝ) + 1) * (E / eta - j) + 1 := by
  let nu := E / eta - j
  have hnu : nu * eta = E - (j : ℝ) * eta := by dsimp [nu]; field_simp [ne_of_gt heta]
  have hc : (c : ℝ) = (k : ℝ) + (j : ℝ) * d := by exact_mod_cast hcoef
  have hscale : ((k : ℝ) - (d : ℝ) * nu) * eta = (c : ℝ) * eta - (d : ℝ) * E := by
    linear_combination -(d : ℝ) * hnu - eta * hc
  have habs : |(k : ℝ) - (d : ℝ) * nu| * eta = delta := by
    rw [← abs_of_pos heta, ← abs_mul, hscale, ← herr]
  have hsmall : |(k : ℝ) - (d : ℝ) * nu| < nu + 1 := by
    by_contra hnot
    have hmul : 0 ≤ (|(k : ℝ) - (d : ℝ) * nu| - (nu + 1)) * eta :=
      mul_nonneg (by linarith) (le_of_lt heta)
    nlinarith
  have h := abs_lt.mp hsmall
  change ((d : ℝ) - 1) * nu - 1 < k ∧ (k : ℝ) < ((d : ℝ) + 1) * nu + 1
  constructor <;> linarith

end D7BalancedCF

-- Component: BalancedCFEngine-v1-extra.lean
namespace D7BalancedCF

open D7BalancedRotation

structure ErrorScales (a : ℕ → ℕ) (alpha : ℝ) : Prop where
  positive : ∀ n, 0 < eta a alpha n
  decreasing : ∀ n, eta a alpha (n + 1) < eta a alpha n
  crosses : ∀ delta : ℝ, 0 < delta → delta < alpha →
    ∃ n : ℕ, 1 ≤ n ∧ eta a alpha n ≤ delta ∧ delta < eta a alpha (n - 1)

def SemiconvergentBound (a : ℕ → ℕ) (alpha : ℝ) (D ma mb : ℕ) : Prop :=
  ∀ n j c d : ℕ, 1 ≤ n → 1 ≤ j → j ≤ a (n + 1) → 1 ≤ c →
    (ma : ℤ) ∣ ((c : ℤ) * convP a n + (d : ℤ) * convPPrev a n) →
    (mb : ℤ) ∣ ((c : ℤ) * ((convQ a n : ℤ) - convP a n) +
      (d : ℤ) * ((convQPrev a n : ℤ) - convPPrev a n)) →
    j * d ≤ c →
    (((d : ℝ) - 1) * (eta a alpha (n - 1) / eta a alpha n - j) - 1 < (c - j * d : ℕ)) →
    (((c - j * d : ℕ) : ℝ) < ((d : ℝ) + 1) * (eta a alpha (n - 1) / eta a alpha n - j) + 1) →
    D * ((j + 1) * convQ a n + convQPrev a n - 2) ≤ c * convQ a n + d * convQPrev a n

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem ne_one_of_divisor (r c : ℕ) (hr : 2 ≤ r) (hc : (r : ℤ) ∣ (c : ℤ)) : c ≠ 1 := by
  intro h
  subst c
  have hdiv : r ∣ 1 := by exact_mod_cast hc
  have hle := Nat.le_of_dvd (by omega : 0 < 1) hdiv
  omega

/- Direct conversion from a proved semiconvergent lattice bound to a bound on
any matched run. No bispecial-factor classification is assumed. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem run_bound_of_semiconvergents {a : ℕ → ℕ} {alpha : ℝ}
    (ha : ∀ j, 1 ≤ j → 1 ≤ a j) (hi : Irrational alpha)
    (hsc : ErrorScales a alpha) (hGap : GapPrinciple alpha)
    (D ma mb : ℕ) (hma : 2 ≤ ma) (hmab : ma ∣ mb)
    (hbound : SemiconvergentBound a alpha D ma mb)
    (p i R : ℕ) (m : ℤ) (hp : 0 < p) (hR : 1 ≤ R)
    (hA : (ma : ℤ) ∣ m) (hB : (mb : ℤ) ∣ (p : ℤ) - m)
    (hd0 : 0 < |(p : ℝ) * alpha - m|) (hdA : |(p : ℝ) * alpha - m| < alpha)
    (hmatch : ∀ k < R, mechanical alpha (i + k) = mechanical alpha (i + k + p)) :
    D * R ≤ p := by
  let delta : ℝ := |(p : ℝ) * alpha - m|
  obtain ⟨n, hn, hnde, hdprev⟩ := hsc.crosses delta hd0 hdA
  have hidx : n - 1 + 1 = n := by omega
  have hdec := hsc.decreasing (n - 1)
  rw [hidx] at hdec
  obtain ⟨c, d, hc, hdc, hpEq, hmEq, hdEq⟩ :=
    level_basis_decomp ha hn (hsc.positive n) (hsc.positive (n - 1)) hdec hp hdprev
  have hmabZ : (ma : ℤ) ∣ (mb : ℤ) := by exact_mod_cast hmab
  have hpMinus : (ma : ℤ) ∣ (p : ℤ) - m := dvd_trans hmabZ hB
  have hpDiv : (ma : ℤ) ∣ (p : ℤ) := by
    simpa only [sub_add_cancel] using dvd_add hpMinus hA
  have hcd := coefficients_divisible a n ma p c d m hpEq hmEq hpDiv hA
  have hc1 : c ≠ 1 := ne_one_of_divisor ma c hma hcd.1
  have hd1 : d ≠ 1 := ne_one_of_divisor ma d hma hcd.2
  have hind : ∀ x y : ℤ, (x : ℝ) * eta a alpha n + (y : ℝ) * eta a alpha (n - 1) = 0 →
      x = 0 ∧ y = 0 := fun x y h => eta_integer_independent a hi hn x y h
  have hne := error_ne_current (eta a alpha n) (eta a alpha (n - 1)) delta c d hind hc1 hdEq
  have held : eta a alpha n < delta := lt_of_le_of_ne hnde hne.symm
  have hrec := eta_recurrence a alpha hn
  have hnextpos := hsc.positive (n + 1)
  have hnextlt := hsc.decreasing n
  have hElo : (a (n + 1) : ℝ) * eta a alpha n < eta a alpha (n - 1) := by linarith
  have hEhi : eta a alpha (n - 1) < ((a (n + 1) : ℝ) + 1) * eta a alpha n := by nlinarith
  obtain ⟨j, hj, hjA, hjpos, hjcut, hdj⟩ :=
    select_branch (eta a alpha n) (eta a alpha (n - 1)) delta (a (n + 1)) c d
      (hsc.positive n) (ha _ (by omega)) hElo hEhi held hdprev hind hd1 hdEq
  have hjd : j * d ≤ c := nonnegative_branch_coefficient (eta a alpha n)
    (eta a alpha (n - 1)) delta c d j (hsc.positive n) hc hd1 hjpos hdEq hdj
  have hcEq : c = (c - j * d) + j * d := (Nat.sub_add_cancel hjd).symm
  have hder := branch_derived_condition (eta a alpha n) (eta a alpha (n - 1)) delta c d j
    (c - j * d) (hsc.positive n) hcEq hdEq hdj
  have hAd : (ma : ℤ) ∣ ((c : ℤ) * convP a n + (d : ℤ) * convPPrev a n) := by
    rwa [← hmEq]
  have hpZ : (p : ℤ) = (c : ℤ) * convQ a n + (d : ℤ) * convQPrev a n := by exact_mod_cast hpEq
  have hBd : (mb : ℤ) ∣ ((c : ℤ) * ((convQ a n : ℤ) - convP a n) +
      (d : ℤ) * ((convQPrev a n : ℤ) - convPPrev a n)) := by
    convert hB using 1
    rw [hpZ, hmEq]
    ring
  have hperiod := hbound n j c d hn hj hjA hc hAd hBd hjd hder.1 hder.2
  rw [← hpEq] at hperiod
  have hrun := convergent_run_bound ha hGap hn hR hd0 hdA (hsc.positive n) held hjpos hjcut hmatch
  exact (Nat.mul_le_mul_left D (show R ≤ (j + 1) * convQ a n + convQPrev a n - 2 by omega)).trans hperiod

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem family_error_scales {u : ℕ} (hu : 4 ≤ u) : ErrorScales (digits u) (slope u) := by
  have hpos : ∀ n, 0 < eta (digits u) (slope u) n := by
    have ha0 := (parameter_relations hu).2.2.2.2.1
    have h := eta_level hu (delta := slope u / 2) (by positivity) (by linarith)
    exact h.1
  refine ⟨hpos, ?_, ?_⟩
  · intro n
    rw [eta_ratio hu]
    have hr := ratio_bounds hu n
    have hp := hpos n
    nlinarith
  · intro delta hd0 hdA
    exact (eta_level hu hd0 hdA).2

end D7BalancedCF

-- Component: BalancedCFLatticeConversion-v1-extra.lean
namespace D7BalancedCF

def LatticeBound (a : ℕ → ℕ) (alpha : ℝ) (D ma mb : ℕ) : Prop :=
  ∀ n m k l : ℕ, 1 ≤ n → m < a (n + 1) → 1 ≤ k + l →
    (ma : ℤ) ∣ ((k : ℤ) * convP a n + (l : ℤ) * ((m : ℤ) * convP a n + convPPrev a n)) →
    (mb : ℤ) ∣ ((k : ℤ) * ((convQ a n : ℤ) - convP a n) +
      (l : ℤ) * ((m : ℤ) * ((convQ a n : ℤ) - convP a n) + ((convQPrev a n : ℤ) - convPPrev a n))) →
    (((l : ℝ) - 1) * (eta a alpha (n - 1) / eta a alpha n - m) - 1 < k) →
    ((k : ℝ) < ((l : ℝ) + 1) * (eta a alpha (n - 1) / eta a alpha n - m) + 1) →
    D * ((m + 1) * convQ a n + convQPrev a n - 2) ≤
      k * convQ a n + l * (m * convQ a n + convQPrev a n)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem swap_derived (v : ℝ) (k l : ℕ) (hv : 0 < v)
    (hlo : ((l : ℝ) - 1) * v - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * v + 1) :
    ((k : ℝ) - 1) * (1 / v) - 1 < l ∧
      (l : ℝ) < ((k : ℝ) + 1) * (1 / v) + 1 := by
  have h0 : ((k : ℝ) - 1) / v < (l : ℝ) + 1 := (div_lt_iff₀ hv).mpr (by linarith)
  have h1 : (l : ℝ) - 1 < ((k : ℝ) + 1) / v := (lt_div_iff₀ hv).mpr (by linarith)
  simp only [div_eq_mul_inv, one_mul] at h0 h1 ⊢
  constructor <;> linarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem semiconvergentBound_of_lattice {a : ℕ → ℕ} {alpha : ℝ} {D ma mb : ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (hsc : ErrorScales a alpha)
    (hB : LatticeBound a alpha D ma mb) : SemiconvergentBound a alpha D ma mb := by
  intro n j c d hn hj hjA hc hA hBdiv hjd hlo hhi
  let k := c - j * d
  have hcoef : c = k + j * d := (Nat.sub_add_cancel hjd).symm
  have hcoefR : (c : ℤ) = (k : ℤ) + (j : ℤ) * d := by exact_mod_cast hcoef
  have hsum : 1 ≤ k + d := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    have hd0 : d = 0 := by omega
    rw [hk0, hd0] at hcoef
    simp only [Nat.mul_zero, Nat.zero_add] at hcoef
    omega
  by_cases hjlt : j < a (n + 1)
  · have hAd : (ma : ℤ) ∣ ((k : ℤ) * convP a n + (d : ℤ) * ((j : ℤ) * convP a n + convPPrev a n)) := by
      convert hA using 1
      rw [hcoefR]
      ring
    have hBd : (mb : ℤ) ∣ ((k : ℤ) * ((convQ a n : ℤ) - convP a n) +
        (d : ℤ) * ((j : ℤ) * ((convQ a n : ℤ) - convP a n) + ((convQPrev a n : ℤ) - convPPrev a n))) := by
      convert hBdiv using 1
      rw [hcoefR]
      ring
    have hper : k * convQ a n + d * (j * convQ a n + convQPrev a n) =
        c * convQ a n + d * convQPrev a n := by rw [hcoef]; ring
    have h := hB n j k d hn hjlt hsum hAd hBd hlo hhi
    rwa [hper] at h
  · have hjeq : j = a (n + 1) := by omega
    subst j
    have hAd : (ma : ℤ) ∣ ((d : ℤ) * convP a (n + 1) +
        (k : ℤ) * ((0 : ℤ) * convP a (n + 1) + convPPrev a (n + 1))) := by
      convert hA using 1
      simp only [zero_mul, zero_add, convPPrev_succ, convP_succ]
      push_cast
      rw [hcoefR]
      ring
    have hBd : (mb : ℤ) ∣ ((d : ℤ) * ((convQ a (n + 1) : ℤ) - convP a (n + 1)) +
        (k : ℤ) * ((0 : ℤ) * ((convQ a (n + 1) : ℤ) - convP a (n + 1)) +
          ((convQPrev a (n + 1) : ℤ) - convPPrev a (n + 1)))) := by
      convert hBdiv using 1
      simp only [zero_mul, zero_add, convPPrev_succ, convQPrev_succ, convP_succ, convQ_succ]
      push_cast
      rw [hcoefR]
      ring
    have hnu : eta a alpha (n - 1) / eta a alpha n - (a (n + 1) : ℝ) =
        eta a alpha (n + 1) / eta a alpha n := by
      apply (eq_div_iff (ne_of_gt (hsc.positive n))).mpr
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt (hsc.positive n))]
      have hrec := eta_recurrence a alpha hn
      linarith
    have hlo' : ((d : ℝ) - 1) * (eta a alpha (n + 1) / eta a alpha n) - 1 < k := by
      rwa [hnu] at hlo
    have hhi' : (k : ℝ) < ((d : ℝ) + 1) * (eta a alpha (n + 1) / eta a alpha n) + 1 := by
      rwa [hnu] at hhi
    have hswap := swap_derived (eta a alpha (n + 1) / eta a alpha n) k d
      (div_pos (hsc.positive (n + 1)) (hsc.positive n)) hlo' hhi'
    have hT : 1 / (eta a alpha (n + 1) / eta a alpha n) = eta a alpha n / eta a alpha (n + 1) := by
      rw [one_div_div]
    rw [hT] at hswap
    have hlow : ((k : ℝ) - 1) * (eta a alpha (n + 1 - 1) / eta a alpha (n + 1) - (0 : ℕ)) - 1 < d := by
      simpa only [Nat.add_sub_cancel, Nat.cast_zero, sub_zero] using hswap.1
    have hupp : (d : ℝ) < ((k : ℝ) + 1) *
        (eta a alpha (n + 1 - 1) / eta a alpha (n + 1) - (0 : ℕ)) + 1 := by
      simpa only [Nat.add_sub_cancel, Nat.cast_zero, sub_zero] using hswap.2
    have h := hB (n + 1) 0 d k (by omega) (by have := ha (n + 1 + 1) (by omega); omega)
      (by omega) hAd hBd hlow hupp
    have hper : d * convQ a (n + 1) + k * (0 * convQ a (n + 1) + convQPrev a (n + 1)) =
        c * convQ a n + d * convQPrev a n := by
      rw [hcoef, convQ_succ, convQPrev_succ]
      ring
    have hlen : (a (n + 1) + 1) * convQ a n + convQPrev a n =
        (0 + 1) * convQ a (n + 1) + convQPrev a (n + 1) := by
      rw [convQ_succ, convQPrev_succ]
      ring
    rw [hper] at h
    rwa [hlen]

end D7BalancedCF

-- Component: BalancedLatticeUtilities-v1-extra.lean
namespace D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem return_coefficients_divisible (a : ℕ → ℕ) (n m k l ma mb : ℕ) (hmab : ma ∣ mb)
    (hA : (ma : ℤ) ∣ ((k : ℤ) * convP a n + (l : ℤ) * ((m : ℤ) * convP a n + convPPrev a n)))
    (hB : (mb : ℤ) ∣ ((k : ℤ) * ((convQ a n : ℤ) - convP a n) +
      (l : ℤ) * ((m : ℤ) * ((convQ a n : ℤ) - convP a n) + ((convQPrev a n : ℤ) - convPPrev a n)))) :
    ma ∣ k ∧ ma ∣ l := by
  let C := k + m * l
  let p := C * convQ a n + l * convQPrev a n
  let z : ℤ := (C : ℤ) * convP a n + (l : ℤ) * convPPrev a n
  have hz : z = (k : ℤ) * convP a n + (l : ℤ) * ((m : ℤ) * convP a n + convPPrev a n) := by
    dsimp [z, C]
    push_cast
    ring
  have hbEq : (p : ℤ) - z = (k : ℤ) * ((convQ a n : ℤ) - convP a n) +
      (l : ℤ) * ((m : ℤ) * ((convQ a n : ℤ) - convP a n) + ((convQPrev a n : ℤ) - convPPrev a n)) := by
    dsimp [p, z, C]
    push_cast
    ring
  have hzDiv : (ma : ℤ) ∣ z := by rw [hz]; exact hA
  have hmabZ : (ma : ℤ) ∣ (mb : ℤ) := by exact_mod_cast hmab
  have hsubDiv : (ma : ℤ) ∣ (p : ℤ) - z := dvd_trans hmabZ (by rw [hbEq]; exact hB)
  have hpDiv : (ma : ℤ) ∣ (p : ℤ) := by simpa only [sub_add_cancel] using dvd_add hsubDiv hzDiv
  have hCDiv := coefficients_divisible a n ma p C l z rfl rfl hpDiv hzDiv
  have hkEq : (k : ℤ) = (C : ℤ) - (m : ℤ) * l := by dsimp [C]; push_cast; ring
  have hkDiv : (ma : ℤ) ∣ (k : ℤ) := by
    rw [hkEq]
    exact dvd_sub hCDiv.1 (dvd_mul_of_dvd_right hCDiv.2 (m : ℤ))
  constructor
  · exact_mod_cast hkDiv
  · exact_mod_cast hCDiv.2

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem factor_bound_of_normalized (D m k l Q P : ℕ) (hQ : 0 < Q)
    (h : (D : ℝ) * ((m : ℝ) + 1 + (P : ℝ) / Q) ≤
      (k : ℝ) + (l : ℝ) * ((m : ℝ) + (P : ℝ) / Q)) :
    D * ((m + 1) * Q + P - 2) ≤ k * Q + l * (m * Q + P) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hPQ : ((P : ℝ) / Q) * Q = P := div_mul_cancel₀ _ (ne_of_gt hQR)
  have hScaled := mul_le_mul_of_nonneg_right h (le_of_lt hQR)
  have hfull : D * ((m + 1) * Q + P) ≤ k * Q + l * (m * Q + P) := by
    have hR : ((D * ((m + 1) * Q + P) : ℕ) : ℝ) ≤ ((k * Q + l * (m * Q + P) : ℕ) : ℝ) := by
      push_cast
      linear_combination hScaled + ((l : ℝ) - D) * hPQ
    exact_mod_cast hR
  exact (Nat.mul_le_mul_left D (Nat.sub_le _ 2)).trans hfull

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem complete_quotient_of_step {a : ℕ → ℕ} {alpha : ℝ} {R : ℕ → ℝ}
    (hstep : ∀ n, eta a alpha (n + 1) = R n * eta a alpha n)
    {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < eta a alpha n) :
    eta a alpha (n - 1) / eta a alpha n = (a (n + 1) : ℝ) + R n := by
  apply (div_eq_iff (ne_of_gt hpos)).mpr
  have hrec := eta_recurrence a alpha hn
  rw [hstep] at hrec
  nlinarith

end D7BalancedCF

-- Component: BalancedEvenParameters-v1-extra.lean
namespace D7BalancedCF

/- Generic ratio-to-error bridge for an eventually periodic continued fraction. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scales_of_ratio_algebra (a : ℕ → ℕ) (alpha : ℝ) (R : ℕ → ℝ) (M : ℝ)
    (ha0 : 0 < alpha) (hbase : ((a 1 : ℝ) + R 0) * alpha = 1)
    (halg : ∀ n, 1 ≤ n → 1 - (a (n + 1) : ℝ) * R (n - 1) = R (n - 1) * R n)
    (hR : ∀ n, 0 < R n ∧ R n ≤ M) (hM : M < 1) : ErrorScales a alpha := by
  have hstep : ∀ n, eta a alpha (n + 1) = R n * eta a alpha n := by
    intro n
    induction n with
    | zero =>
      norm_num [eta, convP, convQ, convPQ]
      nlinarith [hbase]
    | succ n ih =>
      have hrec := eta_recurrence a alpha (k := n + 1) (by omega)
      rw [Nat.add_sub_cancel, ih] at hrec
      have hid := halg (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hid
      calc
        eta a alpha (n + 1 + 1) = (1 - (a (n + 1 + 1) : ℝ) * R n) * eta a alpha n := by rw [hrec]; ring
        _ = R (n + 1) * (R n * eta a alpha n) := by rw [hid]; ring
        _ = R (n + 1) * eta a alpha (n + 1) := by rw [ih]
  have hzero : eta a alpha 0 = alpha := by simp [eta, convP, convQ, convPQ]
  have hpos : ∀ n, 0 < eta a alpha n := by
    intro n
    induction n with
    | zero => rwa [hzero]
    | succ n ih => rw [hstep]; exact mul_pos (hR n).1 ih
  refine ⟨hpos, ?_, ?_⟩
  · intro n
    rw [hstep]
    have h := mul_lt_mul_of_pos_right (lt_of_le_of_lt (hR n).2 hM) (hpos n)
    simpa only [one_mul] using h
  · intro delta hd0 hdA
    exact (error_level (by rwa [hzero]) hstep hR hM hd0 (by rwa [hzero])).2

noncomputable def fibSlope : ℝ := (Real.sqrt 5 - 1) / 2

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fibSlope_facts : 3 / 5 < fibSlope ∧ fibSlope < 5 / 8 ∧ fibSlope ^ 2 + fibSlope = 1 := by
  have hs : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  dsimp [fibSlope]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fibSlope_irrational : Irrational fibSlope := by
  have hi := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  have h := (hi.sub_ratCast 1).div_ratCast (show (2 : ℚ) ≠ 0 by norm_num)
  simpa [fibSlope] using h

noncomputable def evenQ (h : ℕ) : ℝ := 1 / ((h : ℝ) + fibSlope)
noncomputable def evenAlpha (h : ℕ) : ℝ := 1 / (2 + evenQ h)

def evenDigits (h n : ℕ) : ℕ := if n = 0 then 0 else if n = 1 then 2 else if n = 2 then h else 1
noncomputable def evenRatio (h n : ℕ) : ℝ := if n = 0 then evenQ h else fibSlope

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_parameter_facts {h : ℕ} (hh : 3 ≤ h) :
    0 < evenQ h ∧ evenQ h < 1 / 2 ∧ 1 / 3 < evenAlpha h ∧ evenAlpha h < 1 / 2 ∧
      ((h : ℝ) + fibSlope) * evenQ h = 1 ∧ (2 + evenQ h) * evenAlpha h = 1 := by
  obtain ⟨hp0, hp1, hpoly⟩ := fibSlope_facts
  have hhR : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hd : 0 < (h : ℝ) + fibSlope := by linarith
  have hq0 : 0 < evenQ h := one_div_pos.mpr hd
  have hqrel : ((h : ℝ) + fibSlope) * evenQ h = 1 := mul_one_div_cancel (ne_of_gt hd)
  have hq1 : evenQ h < 1 / 2 := by
    dsimp [evenQ]
    apply (div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith
  have hda : 0 < 2 + evenQ h := by linarith
  have ha0 : 0 < evenAlpha h := one_div_pos.mpr hda
  have harel : (2 + evenQ h) * evenAlpha h = 1 := mul_one_div_cancel (ne_of_gt hda)
  have hprod0 : 0 < evenQ h * evenAlpha h := mul_pos hq0 ha0
  have ha1 : evenAlpha h < 1 / 2 := by nlinarith
  have hprod1 : 0 < (1 - evenQ h) * evenAlpha h := mul_pos (by linarith) ha0
  have ha3 : 1 / 3 < evenAlpha h := by nlinarith
  exact ⟨hq0, hq1, ha3, ha1, hqrel, harel⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_irrational (h : ℕ) : Irrational (evenAlpha h) := by
  have hq : Irrational (evenQ h) := by simpa only [evenQ, one_div] using (fibSlope_irrational.natCast_add h).inv
  simpa only [evenAlpha, one_div, Nat.cast_ofNat] using (hq.natCast_add 2).inv

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_digits_positive {h : ℕ} (hh : 3 ≤ h) : ∀ n, 1 ≤ n → 1 ≤ evenDigits h n := by
  intro n hn
  simp only [evenDigits]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_error_scales {h : ℕ} (hh : 3 ≤ h) : ErrorScales (evenDigits h) (evenAlpha h) := by
  obtain ⟨hq0, hq1, ha3, ha1, hqrel, harel⟩ := even_parameter_facts hh
  obtain ⟨hp0, hp1, hpoly⟩ := fibSlope_facts
  apply scales_of_ratio_algebra (evenDigits h) (evenAlpha h) (evenRatio h) (5 / 8) (by linarith)
  · simpa [evenDigits, evenRatio] using harel
  · intro n hn
    by_cases hn1 : n = 1
    · subst n
      norm_num [evenDigits, evenRatio]
      nlinarith [hqrel]
    · have hn2 : 2 ≤ n := by omega
      have hn0 : n ≠ 0 := by omega
      have hprev0 : n - 1 ≠ 0 := by omega
      have hnext0 : n + 1 ≠ 0 := by omega
      have hnext1 : n + 1 ≠ 1 := by omega
      have hnext2 : n + 1 ≠ 2 := by omega
      simp only [evenDigits, evenRatio, if_neg hnext0, if_neg hnext1, if_neg hnext2,
        if_neg hprev0, if_neg hn0, Nat.cast_one, one_mul]
      nlinarith [hpoly]
  · intro n
    simp only [evenRatio]
    split_ifs <;> constructor <;> linarith
  · norm_num

end D7BalancedCF

-- Component: BalancedEvenEta-v1-extra.lean
namespace D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eta_step_of_algebra (a : ℕ → ℕ) (alpha : ℝ) (R : ℕ → ℝ)
    (hbase : ((a 1 : ℝ) + R 0) * alpha = 1)
    (halg : ∀ n, 1 ≤ n → 1 - (a (n + 1) : ℝ) * R (n - 1) = R (n - 1) * R n) :
    ∀ n, eta a alpha (n + 1) = R n * eta a alpha n := by
  intro n
  induction n with
  | zero =>
    norm_num [eta, convP, convQ, convPQ]
    nlinarith [hbase]
  | succ n ih =>
    have hrec := eta_recurrence a alpha (k := n + 1) (by omega)
    rw [Nat.add_sub_cancel, ih] at hrec
    have hid := halg (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hid
    calc
      eta a alpha (n + 1 + 1) = (1 - (a (n + 1 + 1) : ℝ) * R n) * eta a alpha n := by rw [hrec]; ring
      _ = R (n + 1) * (R n * eta a alpha n) := by rw [hid]; ring
      _ = R (n + 1) * eta a alpha (n + 1) := by rw [ih]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_ratio_algebra {h : ℕ} (hh : 3 ≤ h) (n : ℕ) (hn : 1 ≤ n) :
    1 - (evenDigits h (n + 1) : ℝ) * evenRatio h (n - 1) =
      evenRatio h (n - 1) * evenRatio h n := by
  obtain ⟨hq0, hq1, ha3, ha1, hqrel, harel⟩ := even_parameter_facts hh
  obtain ⟨hp0, hp1, hpoly⟩ := fibSlope_facts
  by_cases hn1 : n = 1
  · subst n
    norm_num [evenDigits, evenRatio]
    nlinarith [hqrel]
  · have hn2 : 2 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    have hprev0 : n - 1 ≠ 0 := by omega
    have hnext0 : n + 1 ≠ 0 := by omega
    have hnext1 : n + 1 ≠ 1 := by omega
    have hnext2 : n + 1 ≠ 2 := by omega
    simp only [evenDigits, evenRatio, if_neg hnext0, if_neg hnext1, if_neg hnext2,
      if_neg hprev0, if_neg hn0, Nat.cast_one, one_mul]
    nlinarith [hpoly]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_eta_step {h : ℕ} (hh : 3 ≤ h) :
    ∀ n, eta (evenDigits h) (evenAlpha h) (n + 1) = evenRatio h n * eta (evenDigits h) (evenAlpha h) n := by
  apply eta_step_of_algebra
  · obtain ⟨hq0, hq1, ha3, ha1, hqrel, harel⟩ := even_parameter_facts hh
    simpa [evenDigits, evenRatio] using harel
  · exact even_ratio_algebra hh

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_complete_quotient {h n : ℕ} (hh : 3 ≤ h) (hn : 1 ≤ n) :
    eta (evenDigits h) (evenAlpha h) (n - 1) / eta (evenDigits h) (evenAlpha h) n =
      (evenDigits h (n + 1) : ℝ) + evenRatio h n :=
  complete_quotient_of_step (even_eta_step hh) hn ((even_error_scales hh).positive n)

end D7BalancedCF

-- Component: BalancedArithmetic-v53.lean
namespace D7BalancedArithmetic



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem branch_half_index (u m h k j : ℕ) (e : ℝ)
    (hu : 4 ≤ u) (hm : m < u) (hh : 0 < h) (hhb : h ≤ u + 1)
    (he : 0 < e) (heb : e < 1 / 2)
    (heq : 2 * (u : ℝ) * e + 2 * e ^ 2 = u)
    (hindex : (k : ℝ) + ((m : ℝ) + 1) * (2 * h) =
      2 * ((u : ℝ) + 2) * j)
    (hlower : ((2 * h : ℝ) - 1) * ((u : ℝ) - m + e) - 1 < k)
    (hupper : (k : ℝ) < ((2 * h : ℝ) + 1) * ((u : ℝ) - m + e) + 1) :
    j = h := by
  have huR : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hmR : (0 : ℝ) ≤ m := by positivity
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhbR : (h : ℝ) ≤ u + 1 := by exact_mod_cast hhb
  have he1 : 0 < 1 - e := by linarith
  have hepoly : 2 * e ^ 2 - e < 0 := by
    nlinarith only [mul_pos he (sub_pos.mpr heb)]
  have hprod : 0 ≤ ((u : ℝ) + 1 - h) * (1 - e) :=
    mul_nonneg (by linarith) (le_of_lt he1)
  have hprod' : 0 ≤ (2 * h : ℝ) * (1 - e) :=
    mul_nonneg (by positivity) (le_of_lt he1)
  have hconst1 : (0 : ℝ) < 1 := by norm_num
  have hconst13 : (0 : ℝ) < 13 / 2 := by norm_num
  have hlo : 2 * ((u : ℝ) + 2) * ((h : ℝ) - 1) <
      2 * ((u : ℝ) + 2) * j := by
    linear_combination hlower + hindex + 2 * hprod + hmR + hepoly - heq + hconst1
  have hhi : 2 * ((u : ℝ) + 2) * (j : ℝ) <
      2 * ((u : ℝ) + 2) * ((h : ℝ) + 1) := by
    linear_combination hupper - hindex + hprod' + huR + hmR + heb + hconst13
  have hscale : (0 : ℝ) < 2 * ((u : ℝ) + 2) := by positivity
  have hlo' : (h : ℝ) < (j : ℝ) + 1 := by
    by_contra hnot
    have hnon : 0 ≤ 2 * ((u : ℝ) + 2) * ((h : ℝ) - j - 1) :=
      mul_nonneg (le_of_lt hscale) (by push Not at hnot; linarith)
    nlinarith only [hlo, hnon]
  have hhi' : (j : ℝ) < (h : ℝ) + 1 := by
    by_contra hnot
    have hnon : 0 ≤ 2 * ((u : ℝ) + 2) * ((j : ℝ) - h - 1) :=
      mul_nonneg (le_of_lt hscale) (by push Not at hnot; linarith)
    nlinarith only [hhi, hnon]
  have hjh : j < h + 1 := by exact_mod_cast hhi'
  have hhj : h < j + 1 := by exact_mod_cast hlo'
  omega








set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_large_return (u m k l : ℕ) (e rho : ℝ)
    (hu : 4 ≤ u) (hm : m < u) (hl : 2 * u + 4 ≤ l)
    (he : 0 < e) (hrho : 0 ≤ rho)
    (hlo : ((l : ℝ) - 1) * ((u : ℝ) - m + e) - 1 < k) :
    ((2 * u + 3 : ℕ) : ℝ) * ((m : ℝ) + 1 + rho) ≤
      (k : ℝ) + l * ((m : ℝ) + rho) := by
  have huR : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hmR : (m : ℝ) + 1 ≤ u := by exact_mod_cast hm
  have hlR : 2 * (u : ℝ) + 4 ≤ l := by exact_mod_cast hl
  have hp : 0 ≤ ((l : ℝ) - (2 * u + 4)) * (u + e + rho) :=
    mul_nonneg (by linarith) (by positivity)
  have hq : 0 ≤ (2 * (u : ℝ) + 2) * (u - 1 - m) :=
    mul_nonneg (by positivity) (by linarith)
  have he' : 0 ≤ (2 * (u : ℝ) + 3) * e := by positivity
  push_cast
  nlinarith



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_boundary_return (u m k : ℕ) (rho : ℝ)
    (hu : 4 ≤ u) (hm : m < u) (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hk : k + (m + 1) * (2 * u + 2) = 2 * (u + 2) * (u + 1)) :
    ((2 * u + 3 : ℕ) : ℝ) * ((m : ℝ) + 1 + rho) ≤
      (k : ℝ) + (2 * u + 2) * ((m : ℝ) + rho) := by
  have huR : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hmR : (m : ℝ) + 1 ≤ u := by exact_mod_cast hm
  have hkR : (k : ℝ) + ((m : ℝ) + 1) * (2 * u + 2) =
      2 * ((u : ℝ) + 2) * (u + 1) := by exact_mod_cast hk
  have hq : 0 ≤ (2 * (u : ℝ) + 3) * (u - 1 - m) :=
    mul_nonneg (by positivity) (by linarith)
  push_cast
  nlinarith



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_large_return (n m k l : ℕ) (e rho : ℝ)
    (hn : 4 ≤ n) (hm : m + 2 < n) (hl : 8 * n ≤ l)
    (he : 2 / 3 ≤ e) (hrho : 0 ≤ rho)
    (hlo : ((l : ℝ) - 1) * ((n : ℝ) - 2 - m + e) - 1 < k) :
    ((4 * n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1 + rho) ≤
      (k : ℝ) + l * ((m : ℝ) + rho) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (m : ℝ) + 3 ≤ n := by exact_mod_cast hm
  have hlR : 8 * (n : ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 ≤ ((l : ℝ) - 8 * n) * (n - 2 + e + rho) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ (4 * (n : ℝ) - 2) * (n - 3 - m) :=
    mul_nonneg (by linarith) (by linarith)
  have he' : 0 ≤ (8 * (n : ℝ) - 1) * (e - 2 / 3) :=
    mul_nonneg (by linarith) (by linarith)
  have hr' : 0 ≤ (4 * (n : ℝ) - 1) * rho :=
    mul_nonneg (by linarith) hrho
  have hn' : 0 ≤ (n : ℝ) * (n - 4) := mul_nonneg (by positivity) (by linarith)
  push_cast
  nlinarith




set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_residue_divisor (g h l K : ℕ) (hodd : Odd g)
    (hl : l = 2 * h) (hK : K = g * l)
    (hmod : ((g : ℤ) ∣ 3 * (K : ℤ) + 2 * l) ∨ ((g : ℤ) ∣ (K : ℤ) - l)) : g ∣ h := by
  have hKg : g ∣ K := ⟨l, hK⟩
  have hKgZ : (g : ℤ) ∣ (K : ℤ) := by exact_mod_cast hKg
  have hg2 : Nat.Coprime g 2 := hodd.coprime_two_right
  rcases hmod with hmod | hmod
  · have h2l : (g : ℤ) ∣ 2 * (l : ℤ) := by
      simpa [add_comm, add_left_comm, add_assoc] using dvd_sub hmod (dvd_mul_of_dvd_right hKgZ (3 : ℤ))
    have h2lN : g ∣ 2 * l := by exact_mod_cast h2l
    rw [hl] at h2lN
    exact hg2.dvd_of_dvd_mul_left (hg2.dvd_of_dvd_mul_left h2lN)
  · have hlZ : (g : ℤ) ∣ (l : ℤ) := by
      simpa only [sub_sub_cancel] using dvd_sub hKgZ hmod
    have hlN : g ∣ l := by exact_mod_cast hlZ
    rw [hl] at hlN
    exact hg2.dvd_of_dvd_mul_left hlN



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_even_phase_return (u m k l : ℕ) (e rho : ℝ)
    (hu : 4 ≤ u) (hodd : Odd (u + 1)) (hm : m < u)
    (hl2 : 2 ≤ l) (hlEven : Even l)
    (he : 0 < e) (heb : e < 1 / 2)
    (heq : 2 * (u : ℝ) * e + 2 * e ^ 2 = u)
    (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hindex : 2 * (u + 2) ∣ k + (m + 1) * l)
    (hmod : (((u + 1 : ℕ) : ℤ) ∣ 3 * ((k : ℤ) + m * l) + 2 * l) ∨
      (((u + 1 : ℕ) : ℤ) ∣ ((k : ℤ) + m * l) - l))
    (hlower : ((l : ℝ) - 1) * ((u : ℝ) - m + e) - 1 < k)
    (hupper : (k : ℝ) < ((l : ℝ) + 1) * ((u : ℝ) - m + e) + 1) :
    ((2 * u + 3 : ℕ) : ℝ) * ((m : ℝ) + 1 + rho) ≤
      (k : ℝ) + l * ((m : ℝ) + rho) := by
  obtain ⟨h, hh⟩ := hlEven
  have hl : l = 2 * h := by omega
  have hh0 : 0 < h := by omega
  by_cases hhsmall : h ≤ u + 1
  · obtain ⟨j, hj⟩ := hindex
    have hjR : (k : ℝ) + ((m : ℝ) + 1) * (2 * h) = 2 * ((u : ℝ) + 2) * j := by
      rw [hl] at hj
      exact_mod_cast hj
    have hjh := branch_half_index u m h k j e hu hm hh0 hhsmall he heb heq hjR
      (by simpa only [hl, Nat.cast_mul, Nat.cast_ofNat] using hlower)
      (by simpa only [hl, Nat.cast_mul, Nat.cast_ofNat] using hupper)
    subst j
    have hK : k + m * l = (u + 1) * l := by rw [hl]; nlinarith [hj]
    have hmod' : (((u + 1 : ℕ) : ℤ) ∣ 3 * ((k + m * l : ℕ) : ℤ) + 2 * l) ∨
        (((u + 1 : ℕ) : ℤ) ∣ ((k + m * l : ℕ) : ℤ) - l) := by
      push_cast
      exact hmod
    have hdvd : u + 1 ∣ h := half_residue_divisor (u + 1) h l (k + m * l) hodd hl hK hmod'
    have hhbig : u + 1 ≤ h := Nat.le_of_dvd hh0 hdvd
    have hheq : h = u + 1 := by omega
    have hleq : l = 2 * u + 2 := by omega
    have hkbound : k + (m + 1) * (2 * u + 2) = 2 * (u + 2) * (u + 1) := by
      rw [hheq] at hj
      nlinarith [hj]
    rw [hleq]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using half_boundary_return u m k rho hu hm hrho hrho1 hkbound
  · have hlbig : 2 * u + 4 ≤ l := by omega
    exact half_large_return u m k l e rho hu hm hlbig he hrho hlower





set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem multiple_two_le {r x : ℕ} (hr : 0 < r) (hx : 0 < x) (hd : r ∣ x) (hne : x ≠ r) : 2 * r ≤ x := by
  obtain ⟨q, hq⟩ := hd
  have hq2 : 2 ≤ q := by
    by_contra h
    have hqcases : q = 0 ∨ q = 1 := by omega
    rcases hqcases with rfl | rfl <;> simp_all
  have h := Nat.mul_le_mul_left r hq2
  omega


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem multiple_three_le {r x : ℕ} (hr : 0 < r) (hx : 0 < x) (hd : r ∣ x)
    (hne : x ≠ r) (hne2 : x ≠ 2 * r) : 3 * r ≤ x := by
  obtain ⟨q, hq⟩ := hd
  have hq3 : 3 ≤ q := by
    by_contra h
    have hqcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hqcases with rfl | rfl | rfl <;> simp_all [Nat.mul_comm]
  have h := Nat.mul_le_mul_left r hq3
  omega


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem return_k_ge_l {delta k l : ℕ} {T : ℝ} (hd : 3 ≤ delta) (hl : 1 ≤ l)
    (hdk : delta ∣ k) (hdl : delta ∣ l) (hT : 1 ≤ T)
    (hlo : ((l : ℝ) - 1) * T - 1 < k) : l ≤ k := by
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hprod : 0 ≤ ((l : ℝ) - 1) * (T - 1) := mul_nonneg (by linarith) (by linarith)
  have hkl : l < k + 2 := by exact_mod_cast (show (l : ℝ) < k + 2 by nlinarith)
  by_contra hnot
  have hsub : 0 < l - k := by omega
  have hdiv : delta ∣ l - k := Nat.dvd_sub hdl hdk
  have hbig := Nat.le_of_dvd hsub hdiv
  omega



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_tail_return (delta k l : ℕ) (T rho : ℝ)
    (hd : 7 ≤ delta) (hpos : 1 ≤ k + l) (hdk : delta ∣ k) (hdl : delta ∣ l)
    (hT0 : 8 / 5 ≤ T) (hT1 : T ≤ 13 / 8) (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1)
    (hlo : ((l : ℝ) - 1) * T - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * T + 1) :
    (2 * (delta : ℝ) - 2) * (1 + rho) ≤ (k : ℝ) + l * rho := by
  have hdR : (7 : ℝ) ≤ delta := by exact_mod_cast hd
  have hlpos : 0 < l := by
    by_contra h
    have hl0 : l = 0 := by omega
    rw [hl0] at hhi
    have hkpos : 0 < k := by omega
    have hkbig := Nat.le_of_dvd hkpos hdk
    have hkR : (delta : ℝ) ≤ k := by exact_mod_cast hkbig
    norm_num at hhi
    linarith
  have hlbig : delta ≤ l := Nat.le_of_dvd hlpos hdl
  have hkbig : l ≤ k := return_k_ge_l (by omega) (by omega) hdk hdl (by linarith) hlo
  by_cases hlEq : l = delta
  · have hkpos : 0 < k := by omega
    have hkNe : k ≠ delta := by
      intro hk
      rw [hk, hlEq] at hlo
      have hprod : 0 ≤ ((delta : ℝ) - 1) * (T - 8 / 5) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hkNe2 : k ≠ 2 * delta := by
      intro hk
      rw [hk, hlEq] at hhi
      have hprod : 0 ≤ ((delta : ℝ) + 1) * (13 / 8 - T) := mul_nonneg (by positivity) (by linarith)
      push_cast at hhi
      nlinarith
    have hk3 := multiple_three_le (by omega : 0 < delta) hkpos hdk hkNe hkNe2
    have hk3R : 3 * (delta : ℝ) ≤ k := by exact_mod_cast hk3
    have hprod : 0 ≤ ((delta : ℝ) - 2) * (1 - rho) := mul_nonneg (by linarith) (by linarith)
    rw [hlEq]
    nlinarith
  · have hl2 := multiple_two_le (by omega : 0 < delta) hlpos hdl hlEq
    have hk2R : 2 * (delta : ℝ) ≤ k := by exact_mod_cast (show 2 * delta ≤ k by omega)
    have hl2R : 2 * (delta : ℝ) ≤ l := by exact_mod_cast hl2
    have hprod : 0 ≤ ((l : ℝ) - 2 * delta) * rho := mul_nonneg (by linarith) hr0
    nlinarith



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_prefix_return (delta h m k l : ℕ) (phi : ℝ)
    (hd : 7 ≤ delta) (hh : h = delta / 2) (hm0 : 1 ≤ m) (hm : m < h)
    (hpos : 1 ≤ k + l) (hdk : delta ∣ k) (hdl : delta ∣ l)
    (hp0 : 3 / 5 ≤ phi) (hp1 : phi ≤ 5 / 8)
    (hlo : ((l : ℝ) - 1) * ((h : ℝ) - m + phi) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * ((h : ℝ) - m + phi) + 1) :
    (2 * (delta : ℝ) - 2) * (2 * m + 1) ≤ 2 * (k : ℝ) + (2 * m + 1) * l := by
  have hhalf : 2 * h ≤ delta ∧ delta ≤ 2 * h + 1 := by omega
  have hdR : (7 : ℝ) ≤ delta := by exact_mod_cast hd
  have hhR : 2 * (h : ℝ) ≤ delta ∧ (delta : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hhalf
  have hmR : (m : ℝ) + 1 ≤ h := by exact_mod_cast hm
  have hm0R : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hlpos : 0 < l := by
    by_contra hnot
    have hl0 : l = 0 := by omega
    have hkbig := Nat.le_of_dvd (show 0 < k by omega) hdk
    have hkR : (delta : ℝ) ≤ k := by exact_mod_cast hkbig
    rw [hl0] at hhi
    norm_num at hhi
    linarith
  have hlbig : delta ≤ l := Nat.le_of_dvd hlpos hdl
  have hkbig : l ≤ k := return_k_ge_l (by omega) (by omega) hdk hdl (by linarith) hlo
  by_cases hlEq : l = delta
  · obtain ⟨K, hK⟩ := hdk
    have hKR : (k : ℝ) = (delta : ℝ) * K := by exact_mod_cast hK
    rw [hlEq] at hlo hhi ⊢
    have hprodLo : 0 ≤ ((delta : ℝ) - 1) * (phi - 3 / 5) := mul_nonneg (by linarith) (by linarith)
    have hprodHi : 0 ≤ ((delta : ℝ) + 1) * (5 / 8 - phi) := mul_nonneg (by positivity) (by linarith)
    have hKlo : (h : ℝ) - m < K := by
      by_contra hnot
      have hprod : 0 ≤ ((h : ℝ) - m - K) * delta := mul_nonneg (by linarith) (by positivity)
      have hbad : (1 / 10 : ℝ) < 0 := by
        linear_combination hlo + hKR + hprod + hprodLo + (1 / 2 : ℝ) * hhR.1 + (1 / 10 : ℝ) * hdR + hm0R
      norm_num at hbad
    have hKhi : (K : ℝ) < (h : ℝ) - m + 2 := by
      by_contra hnot
      have hprod : 0 ≤ ((K : ℝ) - h + m - 2) * delta := mul_nonneg (by linarith) (by positivity)
      have hbad : (11 / 2 : ℝ) < 0 := by
        linear_combination hhi - hKR + hprod + hprodHi + (1 / 2 : ℝ) * hhR.1 + (7 / 8 : ℝ) * hdR + hm0R
      norm_num at hbad
    have hKloN : h < K + m := by exact_mod_cast (show (h : ℝ) < K + m by linarith)
    have hKhiN : K + m < h + 2 := by exact_mod_cast (show (K : ℝ) + m < h + 2 by linarith)
    have hKeq : K + m = h + 1 := by omega
    have hKeqR : (K : ℝ) + m = h + 1 := by exact_mod_cast hKeq
    have hprodK := congrArg (fun x : ℝ => (delta : ℝ) * x) hKeqR
    have hmBoundR : 8 * (m : ℝ) < 8 * h + 13 - 3 * delta := by
      linear_combination 8 * hhi - 8 * hKR - 8 * hprodK + 8 * hprodHi
    have hmBound : 8 * m + 3 * delta < 8 * h + 13 := by exact_mod_cast (show 8 * (m : ℝ) + 3 * delta < 8 * h + 13 by linarith)
    have hperiod : 2 * (k : ℝ) + (2 * m + 1) * delta = (delta : ℝ) * (2 * h + 3) := by linear_combination 2 * hKR + 2 * hprodK
    rw [hperiod]
    by_cases hd11 : 11 ≤ delta
    · have hm4 : 4 * m ≤ delta := by omega
      have hm4R : 4 * (m : ℝ) ≤ delta := by exact_mod_cast hm4
      have hprod0 : 0 ≤ (delta : ℝ) * (2 * h - delta + 1) := mul_nonneg (by positivity) (by linarith)
      have hprod1 : 0 ≤ ((delta : ℝ) - 1) * (delta - 4 * m) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [hprod0, hprod1, hdR]
    · have hd10 : delta ≤ 10 := by omega
      have hm2 : m ≤ 2 := by omega
      interval_cases delta <;> norm_num at hh <;> subst h <;> interval_cases m
      all_goals norm_num at hmBound
      all_goals norm_num
  · have hl2 := multiple_two_le (by omega : 0 < delta) hlpos hdl hlEq
    have hk2R : 2 * (delta : ℝ) ≤ k := by exact_mod_cast (show 2 * delta ≤ k by omega)
    have hl2R : 2 * (delta : ℝ) ≤ l := by exact_mod_cast hl2
    have hprod : 0 ≤ ((l : ℝ) - 2 * delta) * (2 * m + 1) := mul_nonneg (by linarith) (by positivity)
    nlinarith





set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem period_lower_from_count (P g p b : ℕ) (beta : ℝ) (hb : 0 < beta)
    (hg : g ≤ b) (hdensity : (P : ℝ) * beta < g)
    (herr : |(p : ℝ) * beta - b| < beta) : P ≤ p := by
  by_contra hnot
  have hp : p + 1 ≤ P := by omega
  have hpR : (p : ℝ) + 1 ≤ P := by exact_mod_cast hp
  have hgR : (g : ℝ) ≤ b := by exact_mod_cast hg
  have hmul : ((p : ℝ) + 1) * beta ≤ (P : ℝ) * beta := mul_le_mul_of_nonneg_right hpR (le_of_lt hb)
  have hlo := (abs_lt.mp herr).1
  nlinarith



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem no_uniform_BB_half_period (delta a : ℕ) (q : ℝ)
    (hd : 3 ≤ delta) (hq0 : 0 < q)
    (hqlo : 1 < ((delta : ℝ) - 2) * q) (hqhi : ((delta : ℝ) - 1) * q < 2) :
    ¬ |(delta : ℝ) - (a : ℝ) * (1 + q)| < q := by
  intro herr
  have hab := abs_lt.mp herr
  by_cases ha : a ≤ delta - 2
  · have haR : (a : ℝ) ≤ (delta : ℝ) - 2 := by
      have h := (show (a : ℝ) ≤ (delta - 2 : ℕ) by exact_mod_cast ha)
      rw [Nat.cast_sub (by omega)] at h
      norm_num at h
      linarith
    have hprod : 0 ≤ ((delta : ℝ) - 2 - a) * (1 + q) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have haN : delta - 1 ≤ a := by omega
    have haR : (delta : ℝ) - 1 ≤ a := by
      have h := (show ((delta - 1 : ℕ) : ℝ) ≤ a by exact_mod_cast haN)
      rw [Nat.cast_sub (by omega)] at h
      norm_num at h
      linarith
    have hprod : 0 ≤ ((a : ℝ) - delta + 1) * (1 + q) := mul_nonneg (by linarith) (by linarith)
    nlinarith



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_densities (delta : ℕ) (alpha q : ℝ) (hd : 3 ≤ delta)
    (ha0 : 0 < alpha) (ha2 : alpha < 1 / 2) (hq0 : 0 < q)
    (hrel : (2 + q) * alpha = 1) (hupper : ((delta : ℝ) - 1) * q < 2) :
    (2 * (delta : ℝ) - 2) * alpha < delta ∧
      (2 * (delta : ℝ) - 2) * (1 - alpha) < delta := by
  have hdR : (3 : ℝ) ≤ delta := by exact_mod_cast hd
  constructor
  · have hprod : 0 < (delta : ℝ) * (1 / 2 - alpha) := mul_pos (by linarith) (by linarith)
    nlinarith
  · let diff : ℝ := (delta : ℝ) - (2 * delta - 2) * (1 - alpha)
    have hid : (2 + q) * diff = 2 - ((delta : ℝ) - 2) * q := by
      dsimp [diff]
      linear_combination (2 * (delta : ℝ) - 2) * hrel
    have hright : 0 < 2 - ((delta : ℝ) - 2) * q := by nlinarith
    have hdiff : 0 < diff := by
      by_contra hnot
      have hprod : (2 + q) * diff ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    dsimp [diff] at hdiff
    linarith




set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem BB_error_to_q (delta p a : ℕ) (alpha q : ℝ) (hq : 0 < q)
    (hrel : (2 + q) * alpha = 1) (hp : p = a + delta)
    (herr : |(p : ℝ) * alpha - a| < 1 - 2 * alpha) :
    |(delta : ℝ) - (a : ℝ) * (1 + q)| < q := by
  have hs : 0 < 2 + q := by linarith
  have hid : (2 + q) * ((p : ℝ) * alpha - a) = (delta : ℝ) - (a : ℝ) * (1 + q) := by
    rw [hp]
    push_cast
    linear_combination ((a : ℝ) + delta) * hrel
  have habs : |(delta : ℝ) - (a : ℝ) * (1 + q)| = (2 + q) * |(p : ℝ) * alpha - a| := by
    rw [← hid, abs_mul, abs_of_pos hs]
  have hrhs : (2 + q) * (1 - 2 * alpha) = q := by linear_combination -2 * hrel
  have hmul := mul_lt_mul_of_pos_left herr hs
  rwa [← habs, hrhs] at hmul


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_prefix_short_parameters (delta h : ℕ) (phi q : ℝ)
    (hd : 6 ≤ delta) (hh : h = delta / 2) (hp0 : 0 < phi) (hp1 : phi < 1)
    (hq0 : 0 < q) (hrel : ((h : ℝ) + phi) * q = 1) :
    1 < ((delta : ℝ) - 2) * q ∧ ((delta : ℝ) - 1) * q < 2 := by
  have hh3 : 3 ≤ h := by omega
  have hhalf : 2 * h ≤ delta ∧ delta ≤ 2 * h + 1 := by omega
  have hhR : (3 : ℝ) ≤ h := by exact_mod_cast hh3
  have hhalfR : 2 * (h : ℝ) ≤ delta ∧ (delta : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hhalf
  have hgap0 : 0 < (delta : ℝ) - 2 - h - phi := by linarith
  have hgap1 : 0 < 2 * ((h : ℝ) + phi) - (delta - 1) := by linarith
  have hmul0 := mul_pos hgap0 hq0
  have hmul1 := mul_pos hgap1 hq0
  constructor <;> nlinarith





set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_half_index (n m h k j : ℕ) (e : ℝ)
    (hn : 4 ≤ n) (hm : m + 2 < n) (hh : 0 < h) (hhb : h ≤ 2 * n - 1)
    (he : 2 / 3 ≤ e) (he1 : e < 1)
    (hindex : (k : ℝ) + ((m : ℝ) + 1) * (4 * h) = 4 * (n : ℝ) * j)
    (hlower : ((4 * h : ℝ) - 1) * ((n : ℝ) - 2 - m + e) - 1 < k)
    (hupper : (k : ℝ) < ((4 * h : ℝ) + 1) * ((n : ℝ) - 2 - m + e) + 1) :
    j = h := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (0 : ℝ) ≤ m := by positivity
  have hhbR : (h : ℝ) ≤ 2 * n - 1 := by
    have ht : h + 1 ≤ 2 * n := by omega
    have htR : (h : ℝ) + 1 ≤ 2 * n := by exact_mod_cast ht
    linarith
  have hp : 0 ≤ (2 * (n : ℝ) - 1 - h) * (1 - e) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ (8 * (n : ℝ) - 5) * (e - 2 / 3) :=
    mul_nonneg (by linarith) (by linarith)
  have hc3 : (0 : ℝ) < 3 := by norm_num
  have hc12 : (0 : ℝ) < 12 := by norm_num
  have hlo : 4 * (n : ℝ) * ((h : ℝ) - 1) < 4 * (n : ℝ) * j := by
    linear_combination hlower + hindex + 4 * hp + hq + (1 / 3 : ℝ) * hnR + hmR + hc3
  have hp' : 0 ≤ (4 * h : ℝ) * (1 - e) := mul_nonneg (by positivity) (by linarith)
  have hhi : 4 * (n : ℝ) * (j : ℝ) < 4 * (n : ℝ) * ((h : ℝ) + 1) := by
    linear_combination hupper - hindex + hp' + 3 * hnR + hmR + he1 + hc12
  have hn0 : (0 : ℝ) < 4 * n := by positivity
  have hhj : (h : ℝ) - 1 < j := by
    by_contra hz
    have hp : 0 ≤ 4 * (n : ℝ) * ((h : ℝ) - 1 - j) := mul_nonneg (le_of_lt hn0) (by linarith)
    nlinarith only [hp, hlo]
  have hjh : (j : ℝ) < (h : ℝ) + 1 := by
    by_contra hz
    have hp : 0 ≤ 4 * (n : ℝ) * ((j : ℝ) - h - 1) := mul_nonneg (le_of_lt hn0) (by linarith)
    nlinarith only [hp, hhi]
  have hhjN : h < j + 1 := by exact_mod_cast (show (h : ℝ) < j + 1 by linarith)
  have hjhN : j < h + 1 := by exact_mod_cast hjh
  omega


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_boundary_return (n m k : ℕ) (rho : ℝ)
    (hn : 4 ≤ n) (hm : m + 2 < n) (hrho : 0 ≤ rho)
    (hindex : k + (m + 1) * (8 * n - 4) = 4 * n * (2 * n - 1)) :
    ((4 * n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1 + rho) ≤
      (k : ℝ) + (8 * n - 4 : ℝ) * ((m : ℝ) + rho) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (m : ℝ) + 3 ≤ n := by exact_mod_cast hm
  have hindexR : (k : ℝ) + ((m : ℝ) + 1) * (8 * n - 4) =
      4 * (n : ℝ) * (2 * n - 1) := by
    have h : (k : ℝ) + ((m : ℝ) + 1) * ((8 * n - 4 : ℕ) : ℝ) =
        4 * (n : ℝ) * ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast hindex
    simpa only [Nat.cast_sub (by omega : 4 ≤ 8 * n), Nat.cast_sub (by omega : 1 ≤ 2 * n),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  have hp : 0 ≤ (4 * (n : ℝ) + 1) * (n - 3 - m) :=
    mul_nonneg (by positivity) (by linarith)
  have hq : 0 ≤ (n : ℝ) * (n - 4) := mul_nonneg (by positivity) (by linarith)
  have hr : 0 ≤ (4 * (n : ℝ) - 5) * rho := mul_nonneg (by linarith) hrho
  push_cast
  nlinarith



set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_residue_divisor (n h l K : ℕ) (hn : 1 ≤ n)
    (hl : l = 4 * h) (hK : K = (n - 1) * l)
    (hmod : (((2 * n - 1 : ℕ) : ℤ) ∣ 3 * (K : ℤ) + ((n : ℤ) + 2) * l) ∨
      (((2 * n - 1 : ℕ) : ℤ) ∣ (K : ℤ))) : 2 * n - 1 ∣ h := by
  let g := 2 * n - 1
  have hgn : 2 * n = g + 1 := by dsimp [g]; omega
  have hgodd : Odd g := by
    refine ⟨n - 1, ?_⟩
    dsimp [g]
    omega
  have hg2 : Nat.Coprime g 2 := hgodd.coprime_two_right
  have hncast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hgcast : (g : ℤ) = 2 * (n : ℤ) - 1 := by omega
  have hKZ : (K : ℤ) = ((n : ℤ) - 1) * l := by
    have hc : (K : ℤ) = ((n - 1 : ℕ) : ℤ) * l := by exact_mod_cast hK
    rwa [hncast] at hc
  have hlZ : (g : ℤ) ∣ (l : ℤ) := by
    rcases hmod with hmod | hmod
    · change (g : ℤ) ∣ 3 * (K : ℤ) + ((n : ℤ) + 2) * l at hmod
      have hgterm : (g : ℤ) ∣ 2 * (g : ℤ) * l := ⟨2 * l, by ring⟩
      have hsub := dvd_sub hmod hgterm
      have heq : 3 * (K : ℤ) + ((n : ℤ) + 2) * l - 2 * (g : ℤ) * l = l := by
        rw [hKZ, hgcast]
        ring
      rwa [heq] at hsub
    · change (g : ℤ) ∣ (K : ℤ) at hmod
      have htwok := dvd_mul_of_dvd_right hmod (2 : ℤ)
      have hgterm : (g : ℤ) ∣ (g : ℤ) * l := ⟨l, rfl⟩
      have hsub := dvd_sub hgterm htwok
      have heq : (g : ℤ) * l - 2 * (K : ℤ) = l := by
        rw [hKZ, hgcast]
        ring
      rwa [heq] at hsub
  have hlN : g ∣ l := by exact_mod_cast hlZ
  rw [hl] at hlN
  have htwotwo : 4 * h = 2 * (2 * h) := by omega
  rw [htwotwo] at hlN
  exact hg2.dvd_of_dvd_mul_left (hg2.dvd_of_dvd_mul_left hlN)


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_large_phase_return (n m k l : ℕ) (e rho : ℝ)
    (hn : 4 ≤ n) (hm : m + 2 < n) (hpos : 1 ≤ k + l) (hl4 : 4 ∣ l)
    (he : 2 / 3 ≤ e) (he1 : e < 1) (hrho : 0 ≤ rho)
    (hindex : 4 * n ∣ k + (m + 1) * l)
    (hmod : (((2 * n - 1 : ℕ) : ℤ) ∣ 3 * ((k : ℤ) + m * l) + ((n : ℤ) + 2) * l) ∨
      (((2 * n - 1 : ℕ) : ℤ) ∣ ((k : ℤ) + m * l)))
    (hlo : ((l : ℝ) - 1) * ((n : ℝ) - 2 - m + e) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * ((n : ℝ) - 2 - m + e) + 1) :
    ((4 * n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1 + rho) ≤
      (k : ℝ) + l * ((m : ℝ) + rho) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (0 : ℝ) ≤ m := by positivity
  have hlpos : 0 < l := by
    by_contra hz
    have hl0 : l = 0 := by omega
    rw [hl0] at hindex hhi
    norm_num at hindex hhi
    have hkpos : 0 < k := by omega
    have hbig := Nat.le_of_dvd hkpos hindex
    have hbigR : 4 * (n : ℝ) ≤ k := by exact_mod_cast hbig
    linarith
  obtain ⟨h, hh⟩ := hl4
  have hl : l = 4 * h := hh
  have hhpos : 0 < h := by omega
  by_cases hsmall : h ≤ 2 * n - 1
  · obtain ⟨j, hj⟩ := hindex
    have hjR : (k : ℝ) + ((m : ℝ) + 1) * (4 * h) = 4 * (n : ℝ) * j := by
      rw [hl] at hj
      exact_mod_cast hj
    have hjh := scaled_half_index n m h k j e hn hm hhpos hsmall he he1 hjR
      (by simpa only [hl, Nat.cast_mul, Nat.cast_ofNat] using hlo)
      (by simpa only [hl, Nat.cast_mul, Nat.cast_ofNat] using hhi)
    subst j
    have hK : k + m * l = (n - 1) * l := by
      have hn1 : 1 ≤ n := by omega
      rw [hl]
      have hnmul : (n - 1) * (4 * h) + 4 * h = n * (4 * h) := by
        calc
          _ = ((n - 1) + 1) * (4 * h) := by ring
          _ = n * (4 * h) := by congr 1; omega
      nlinarith [hj]
    have hmod' : (((2 * n - 1 : ℕ) : ℤ) ∣ 3 * ((k + m * l : ℕ) : ℤ) + ((n : ℤ) + 2) * l) ∨
        (((2 * n - 1 : ℕ) : ℤ) ∣ ((k + m * l : ℕ) : ℤ)) := by
      push_cast
      exact hmod
    have hdvd := scaled_residue_divisor n h l (k + m * l) (by omega) hl hK hmod'
    have hbig := Nat.le_of_dvd hhpos hdvd
    have heq : h = 2 * n - 1 := by omega
    have hleq : l = 8 * n - 4 := by omega
    have hindex' : k + (m + 1) * (8 * n - 4) = 4 * n * (2 * n - 1) := by
      simpa only [hleq, heq] using hj
    rw [hleq]
    have hcast : ((8 * n - 4 : ℕ) : ℝ) = 8 * (n : ℝ) - 4 := by
      have hnat : 4 ≤ 8 * n := by omega
      rw [Nat.cast_sub hnat]
      norm_num
    rw [hcast]
    exact scaled_boundary_return n m k rho hn hm hrho hindex'
  · have hbig : 8 * n ≤ l := by omega
    exact scaled_large_return n m k l e rho hn hm hbig he hrho hlo




set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem odd_ge_five_not_dvd_small (g : ℕ) (hg : 5 ≤ g) (hodd : Odd g) :
    ¬g ∣ 2 ∧ ¬g ∣ 4 ∧ ¬g ∣ 6 := by
  have hn2 : ¬g ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by norm_num : 0 < 2) h
    omega
  have hn4 : ¬g ∣ 4 := by
    intro h
    have := Nat.le_of_dvd (by norm_num : 0 < 4) h
    omega
  have hn6 : ¬g ∣ 6 := by
    intro h
    have hle := Nat.le_of_dvd (by norm_num : 0 < 6) h
    obtain ⟨j, hj⟩ := hodd
    have heq : g = 5 := by omega
    rw [heq] at h
    norm_num at h
  exact ⟨hn2, hn4, hn6⟩


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_odd_j_one_impossible (u k l : ℕ) (t : ℝ)
    (hu : 4 ≤ u) (hodd : Odd (u + 1)) (hlEven : Even l)
    (ht0 : 0 < t) (ht1 : (u : ℝ) * t < 1)
    (hk : k = 2 * (u + 2))
    (hmod : (((u + 1 : ℕ) : ℤ) ∣ -((k : ℤ) + l) + 3 * l) ∨
      (((u + 1 : ℕ) : ℤ) ∣ -2 * ((k : ℤ) + l) + l))
    (hlo : ((l : ℝ) - 1) * (1 + t) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * (1 + t) + 1) : False := by
  have huR : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hkR : (k : ℝ) = 2 * ((u : ℝ) + 2) := by exact_mod_cast hk
  have hloN : 2 * u ≤ l := by
    by_contra hnot
    have hlR : (l : ℝ) + 1 ≤ 2 * u := by exact_mod_cast (show l + 1 ≤ 2 * u by omega)
    have hprod : 0 ≤ (2 * (u : ℝ) - l - 1) * (1 + t) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hhiN : l ≤ 2 * u + 4 := by
    obtain ⟨h, hh⟩ := hlEven
    by_contra hnot
    have hlR : 2 * (u : ℝ) + 6 ≤ l := by exact_mod_cast (show 2 * u + 6 ≤ l by omega)
    have hprod : 0 ≤ ((l : ℝ) - 1) * t := mul_nonneg (by linarith) (le_of_lt ht0)
    nlinarith
  have hcases : l = 2 * u ∨ l = 2 * u + 2 ∨ l = 2 * u + 4 := by
    obtain ⟨h, hh⟩ := hlEven
    omega
  obtain ⟨hn2, hn4, hn6⟩ := odd_ge_five_not_dvd_small (u + 1) (by omega) hodd
  have hsmall : ∀ z : ℤ, z = 2 ∨ z = -2 ∨ z = 4 ∨ z = -4 ∨ z = 6 ∨ z = -6 →
      ¬ ((u + 1 : ℕ) : ℤ) ∣ z := by
    intro z hz hd
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn2 (by exact_mod_cast hd)
    · have hd' : (((u + 1 : ℕ) : ℤ) ∣ (2 : ℤ)) := by simpa only [dvd_neg] using hd
      exact hn2 (by exact_mod_cast hd')
    · exact hn4 (by exact_mod_cast hd)
    · have hd' : (((u + 1 : ℕ) : ℤ) ∣ (4 : ℤ)) := by simpa only [dvd_neg] using hd
      exact hn4 (by exact_mod_cast hd')
    · exact hn6 (by exact_mod_cast hd)
    · have hd' : (((u + 1 : ℕ) : ℤ) ∣ (6 : ℤ)) := by simpa only [dvd_neg] using hd
      exact hn6 (by exact_mod_cast hd')
  rcases hcases with hl | hl | hl <;> rcases hmod with hmod | hmod
  all_goals
    rw [hk, hl] at hmod
    push_cast at hmod
  · have hd := dvd_sub hmod (show (((u + 1 : ℕ) : ℤ) ∣ 2 * ((u : ℤ) + 1)) from ⟨2, by push_cast; ring⟩)
    have hd' : (((u + 1 : ℕ) : ℤ) ∣ (-6 : ℤ)) := by
      ring_nf at hd
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using hd
    exact hsmall (-6) (by simp) hd'
  · have hd := dvd_add hmod (show (((u + 1 : ℕ) : ℤ) ∣ 6 * ((u : ℤ) + 1)) from ⟨6, by push_cast; ring⟩)
    have hd' : (((u + 1 : ℕ) : ℤ) ∣ (-2 : ℤ)) := by
      ring_nf at hd
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using hd
    exact hsmall (-2) (by simp) hd'
  · have hd := dvd_sub hmod (show (((u + 1 : ℕ) : ℤ) ∣ 2 * ((u : ℤ) + 1)) from ⟨2, by push_cast; ring⟩)
    have hd' : (((u + 1 : ℕ) : ℤ) ∣ (-2 : ℤ)) := by
      ring_nf at hd
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using hd
    exact hsmall (-2) (by simp) hd'
  · have hd := dvd_add hmod (show (((u + 1 : ℕ) : ℤ) ∣ 6 * ((u : ℤ) + 1)) from ⟨6, by push_cast; ring⟩)
    have hd' : (((u + 1 : ℕ) : ℤ) ∣ (-4 : ℤ)) := by
      ring_nf at hd
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using hd
    exact hsmall (-4) (by simp) hd'
  · have hd := dvd_sub hmod (show (((u + 1 : ℕ) : ℤ) ∣ 2 * ((u : ℤ) + 1)) from ⟨2, by push_cast; ring⟩)
    have hd' : (((u + 1 : ℕ) : ℤ) ∣ (2 : ℤ)) := by
      ring_nf at hd
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using hd
    exact hsmall 2 (by simp) hd'
  · have hd := dvd_add hmod (show (((u + 1 : ℕ) : ℤ) ∣ 6 * ((u : ℤ) + 1)) from ⟨6, by push_cast; ring⟩)
    have hd' : (((u + 1 : ℕ) : ℤ) ∣ (-6 : ℤ)) := by
      ring_nf at hd
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using hd
    exact hsmall (-6) (by simp) hd'


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_odd_phase_return (u m k l : ℕ) (t rho : ℝ)
    (hu : 4 ≤ u) (hodd : Odd (u + 1)) (hm : m < 2)
    (hpos : 1 ≤ k + l) (hlEven : Even l)
    (ht0 : 0 < t) (ht1 : (u : ℝ) * t < 1)
    (hr0 : 0 ≤ rho) (hr1 : (u : ℝ) * rho ≤ 1)
    (hindex : (((2 * (u + 2) : ℕ) : ℤ) ∣ ((k : ℤ) + m * l) - l))
    (hmod : (((u + 1 : ℕ) : ℤ) ∣ -((k : ℤ) + m * l) + 3 * l) ∨
      (((u + 1 : ℕ) : ℤ) ∣ -2 * ((k : ℤ) + m * l) + l))
    (hlo : ((l : ℝ) - 1) * (2 - (m : ℝ) + t) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * (2 - (m : ℝ) + t) + 1) :
    ((2 * u + 3 : ℕ) : ℝ) * ((m : ℝ) + 1 + rho) ≤
      (k : ℝ) + l * ((m : ℝ) + rho) := by
  have huR : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hmR : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
  have htlt : t < 1 := by nlinarith
  have hrlt : rho ≤ 1 / 4 := by nlinarith
  have hlpos : 0 < l := by
    by_contra hz
    have hl0 : l = 0 := by omega
    rw [hl0] at hindex hhi
    norm_num at hindex hhi
    have hdvd : 2 * (u + 2) ∣ k := by exact_mod_cast hindex
    have hkbig := Nat.le_of_dvd (by omega : 0 < k) hdvd
    have hkR : 2 * ((u : ℝ) + 2) ≤ k := by exact_mod_cast hkbig
    have hm0 : (0 : ℝ) ≤ m := by positivity
    linarith
  have hl2 : 2 ≤ l := by obtain ⟨h, hh⟩ := hlEven; omega
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  let K := k + m * l
  have hKR : (K : ℝ) = (k : ℝ) + m * l := by dsimp [K]; push_cast; rfl
  have hKl : l ≤ K := by
    have heprod : 0 ≤ ((l : ℝ) - 1) * t := mul_nonneg (by linarith) (le_of_lt ht0)
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hlin : (l : ℝ) - 1 < K := by nlinarith
    have hsuccR : (l : ℝ) < (K : ℝ) + 1 := by linarith
    have hsuccN : l < K + 1 := by exact_mod_cast hsuccR
    omega
  have hdiv : 2 * (u + 2) ∣ K - l := by
    have hcast : ((K - l : ℕ) : ℤ) = (k : ℤ) + m * l - l := by
      rw [Nat.cast_sub hKl]
      dsimp [K]
    have hdivZ : (((2 * (u + 2) : ℕ) : ℤ) ∣ ((K - l : ℕ) : ℤ)) := by rwa [hcast]
    exact_mod_cast hdivZ
  obtain ⟨j, hj⟩ := hdiv
  have hKJ : K = l + 2 * (u + 2) * j := by omega
  have hKJR : (K : ℝ) = l + 2 * ((u : ℝ) + 2) * j := by exact_mod_cast hKJ
  have hjpos : 1 ≤ j := by
    by_contra hz
    have hj0 : j = 0 := by omega
    have hKeq : K = l := by simpa only [hj0, Nat.mul_zero, Nat.add_zero] using hKJ
    have hKeqN : k + m * l = l := hKeq
    have hKeqZ : (k : ℤ) + m * l = l := by exact_mod_cast hKeqN
    have hldiv : u + 1 ∣ l := by
      rcases hmod with hd | hd
      · rw [hKeqZ] at hd
        have hd' : (((u + 1 : ℕ) : ℤ) ∣ 2 * (l : ℤ)) := by convert hd using 1 <;> ring
        have hdN : u + 1 ∣ 2 * l := by exact_mod_cast hd'
        exact hodd.coprime_two_right.dvd_of_dvd_mul_left hdN
      · rw [hKeqZ] at hd
        have hd' : (((u + 1 : ℕ) : ℤ) ∣ -(l : ℤ)) := by convert hd using 1 <;> ring
        have hd'' : (((u + 1 : ℕ) : ℤ) ∣ (l : ℤ)) := by simpa only [dvd_neg] using hd'
        exact_mod_cast hd''
    have hlbig := Nat.le_of_dvd hlpos hldiv
    have hlbigR : (u : ℝ) + 1 ≤ l := by exact_mod_cast hlbig
    have hKeqR : (k : ℝ) + m * l = l := by exact_mod_cast hKeqN
    have heprod : 0 ≤ ((l : ℝ) - 1) * t := mul_nonneg (by linarith) (le_of_lt ht0)
    have hm0 : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
  have hsmall : rho ≤ 1 := by linarith
  by_cases hm0 : m = 0
  · subst m
    have hp : 0 ≤ ((l : ℝ) - 2) * (1 + rho) := mul_nonneg (by linarith) (by linarith)
    have hq : 0 ≤ 2 * ((u : ℝ) + 2) * (j - 1) := mul_nonneg (by positivity) (by linarith)
    have hr : 0 ≤ ((u : ℝ) - 1) * rho := mul_nonneg (by linarith) hr0
    have hkR : (K : ℝ) = k := by simpa only [Nat.cast_zero, zero_mul, add_zero] using hKR
    rw [hkR] at hKJR
    norm_num only [Nat.cast_zero, zero_add, zero_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at ⊢
    nlinarith only [hKJR, hp, hq, hr1, hrlt]
  · have hm1 : m = 1 := by omega
    subst m
    have hjne : j ≠ 1 := by
      intro heq
      have hk : k = 2 * (u + 2) := by dsimp [K] at hKJ; rw [heq] at hKJ; omega
      exact half_odd_j_one_impossible u k l t hu hodd hlEven ht0 ht1 hk
        (by simpa using hmod) (by norm_num at hlo ⊢; exact hlo) (by norm_num at hhi ⊢; exact hhi)
    have hj2R : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have hp : 0 ≤ ((l : ℝ) - 2) * (1 + rho) := mul_nonneg (by linarith) (by linarith)
    have hq : 0 ≤ 2 * ((u : ℝ) + 2) * (j - 2) := mul_nonneg (by positivity) (by linarith)
    have hr : 0 ≤ ((u : ℝ) - 1) * rho := mul_nonneg (by linarith) hr0
    have hkR : (K : ℝ) = k + l := by simpa only [Nat.cast_one, one_mul] using hKR
    rw [hkR] at hKJR
    norm_num only [Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at ⊢
    nlinarith only [hKJR, hp, hq, hr1, hrlt]




set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem six_return_multiples (k l : ℕ) (T : ℝ)
    (hpos : 1 ≤ k + l) (hk : 6 ∣ k) (hl : 6 ∣ l)
    (hT0 : 7 / 5 < T) (hT1 : T ≤ 9 / 2)
    (hlo : ((l : ℝ) - 1) * T - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * T + 1) : 12 ≤ k ∧ 6 ≤ l := by
  have hlpos : 0 < l := by
    by_contra hz
    have hl0 : l = 0 := by omega
    rw [hl0] at hhi
    norm_num at hhi
    have hkbig := Nat.le_of_dvd (by omega : 0 < k) hk
    have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hkbig
    linarith
  have hlbig : 6 ≤ l := Nat.le_of_dvd hlpos hl
  have hkbig : l ≤ k := return_k_ge_l (by omega : 3 ≤ 6) (by omega) hk hl (by linarith) hlo
  have hkpos : 0 < k := by omega
  have hkne : k ≠ 6 := by
    intro heq
    rw [heq] at hlo
    norm_num at hlo
    have hlR : (6 : ℝ) ≤ l := by exact_mod_cast hlbig
    have hprod : 0 ≤ ((l : ℝ) - 6) * T := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact ⟨multiple_two_le (by norm_num : 0 < 6) hkpos hk hkne, hlbig⟩


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_tail_return (m k l : ℕ) (phi rho : ℝ)
    (hm : m < 2) (hpos : 1 ≤ k + l) (hk : 6 ∣ k) (hl : 6 ∣ l)
    (hp0 : 2 / 5 < phi) (hp1 : phi < 1 / 2) (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1 / 2)
    (hlo : ((l : ℝ) - 1) * (2 - (m : ℝ) + phi) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * (2 - (m : ℝ) + phi) + 1) :
    10 * ((m : ℝ) + 1 + rho) ≤ (k : ℝ) + l * ((m : ℝ) + rho) := by
  have hm1 : m ≤ 1 := by omega
  have hmR : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
  have hm0R : (0 : ℝ) ≤ m := by positivity
  obtain ⟨hkbig, hlbig⟩ := six_return_multiples k l (2 - (m : ℝ) + phi)
    hpos hk hl (by linarith) (by linarith) hlo hhi
  have hkR : (12 : ℝ) ≤ k := by exact_mod_cast hkbig
  have hlR : (6 : ℝ) ≤ l := by exact_mod_cast hlbig
  by_cases hm0 : m = 0
  · subst m
    have hprod : 0 ≤ ((l : ℝ) - 6) * rho := mul_nonneg (by linarith) hr0
    norm_num
    nlinarith
  · have hmone : m = 1 := by omega
    subst m
    have hlne : l ≠ 6 := by
      intro heq
      rw [heq] at hhi
      norm_num at hhi
      linarith
    have hl12 := multiple_two_le (by norm_num : 0 < 6) (by omega : 0 < l) hl hlne
    have hl12R : (12 : ℝ) ≤ l := by exact_mod_cast hl12
    have hprod : 0 ≤ ((l : ℝ) - 12) * (1 + rho) :=
      mul_nonneg (by linarith) (by linarith)
    norm_num
    nlinarith


set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_prefix_return (m k l : ℕ) (phi : ℝ)
    (hm : m < 3) (hpos : 1 ≤ k + l) (hk : 6 ∣ k) (hl : 6 ∣ l)
    (hp0 : 2 / 5 < phi) (hp1 : phi < 1 / 2)
    (hlo : ((l : ℝ) - 1) * (3 - (m : ℝ) + phi) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * (3 - (m : ℝ) + phi) + 1) :
    10 * (2 * (m : ℝ) + 1) ≤ 2 * (k : ℝ) + l * (2 * m + 1) := by
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨hkbig, hlbig⟩ := six_return_multiples k l (3 - (m : ℝ) + phi)
    hpos hk hl (by linarith) (by linarith) hlo hhi
  have hkR : (12 : ℝ) ≤ k := by exact_mod_cast hkbig
  have hlR : (6 : ℝ) ≤ l := by exact_mod_cast hlbig
  have hprod : 0 ≤ ((l : ℝ) - 6) * (2 * m + 1) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith



end D7BalancedArithmetic

-- Component: BalancedFamilyResidues-v1-extra.lean

namespace D7BalancedCF

def tableEight (R : Type*) [Ring R] (n : ℕ) : R × R :=
  match n % 8 with
  | 0 => (3, 2)
  | 1 => (-1, 3)
  | 2 => (1, -1)
  | 3 => (-2, 1)
  | 4 => (-3, -2)
  | 5 => (1, -3)
  | 6 => (-1, 1)
  | _ => (2, -1)

def tableFour (R : Type*) [Ring R] (n : ℕ) : R × R :=
  match n % 4 with
  | 0 => (1, 1)
  | 1 => (-1, 1)
  | 2 => (-1, -1)
  | _ => (1, -1)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem tableEight_step (R : Type*) [Ring R] (n : ℕ) :
    tableEight R (n + 1) =
      ((if n % 2 = 0 then -1 else 2) * (tableEight R n).1 + (tableEight R n).2,
        (tableEight R n).1) := by
  have hnext : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
  have hpar : n % 2 = (n % 8) % 2 := by omega
  generalize hr : n % 8 = r at hnext hpar ⊢
  have hrlt : r < 8 := by omega
  interval_cases r
  all_goals
    norm_num at hnext hpar
    norm_num [tableEight, hr, hnext, hpar]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem tableFour_step (R : Type*) [Ring R] (n : ℕ) :
    tableFour R (n + 1) =
      ((if n % 2 = 0 then -2 else 2) * (tableFour R n).1 + (tableFour R n).2,
        (tableFour R n).1) := by
  have hnext : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  have hpar : n % 2 = (n % 4) % 2 := by omega
  generalize hr : n % 4 = r at hnext hpar ⊢
  have hrlt : r < 4 := by omega
  interval_cases r
  all_goals
    norm_num at hnext hpar
    norm_num [tableFour, hr, hnext, hpar]

def Bval (u n : ℕ) : ℤ := (convQ (digits u) n : ℤ) - convP (digits u) n

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem Bval_one (u : ℕ) : Bval u 1 = (u : ℤ) + 3 := by
  norm_num [Bval, convQ, convP, convPQ, digits]
  ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem Bval_two (u : ℕ) : Bval u 2 = ((u : ℤ) + 2) * ((u : ℤ) + 3) + 1 := by
  norm_num [Bval, convQ, convP, convPQ, digits]
  ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem Bval_recurrence (u n : ℕ) :
    Bval u (n + 2) = (digits u (n + 2) : ℤ) * Bval u (n + 1) + Bval u n := by
  unfold Bval
  rw [convQ_succ, convP_succ, convQPrev_succ, convPPrev_succ]
  push_cast
  ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem tail_digit_cast {R : Type*} [Ring R] (u n : ℕ) :
    (digits u (n + 3) : R) = if n % 2 = 0 then (u : R) else 2 := by
  have hn0 : n + 3 ≠ 0 := by omega
  have hn1 : n + 3 ≠ 1 := by omega
  have hn2 : n + 3 ≠ 2 := by omega
  by_cases hp : n % 2 = 0
  · have hp' : (n + 3) % 2 ≠ 0 := by omega
    simp [digits, hn0, hn1, hn2, hp, hp']
  · have hp' : (n + 3) % 2 = 0 := by omega
    simp [digits, hn0, hn1, hn2, hp, hp']

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem family_B_mod_g (u n : ℕ) :
    ((Bval u (n + 2) : ZMod (u + 1)), (Bval u (n + 1) : ZMod (u + 1))) =
      tableEight (ZMod (u + 1)) n := by
  have hU : (u : ZMod (u + 1)) = -1 := by
    have h0 := ZMod.natCast_self (u + 1)
    push_cast at h0
    linear_combination h0
  induction n with
  | zero =>
    rw [Bval_two, Bval_one]
    push_cast
    rw [hU]
    norm_num [tableEight]
  | succ n ih =>
    rw [tableEight_step]
    apply Prod.ext
    · have hrec := congrArg (fun z : ℤ => (z : ZMod (u + 1))) (Bval_recurrence u (n + 1))
      push_cast at hrec
      have hcoef := tail_digit_cast (R := ZMod (u + 1)) u n
      rw [hU] at hcoef
      have hfst := congrArg Prod.fst ih
      have hsnd := congrArg Prod.snd ih
      simp only [Prod.fst, Prod.snd] at hfst hsnd
      rw [hcoef, hfst, hsnd] at hrec
      exact hrec
    · exact congrArg Prod.fst ih

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem family_B_mod_delta (u n : ℕ) :
    ((Bval u (n + 2) : ZMod (u + 2)), (Bval u (n + 1) : ZMod (u + 2))) =
      tableFour (ZMod (u + 2)) n := by
  have hU : (u : ZMod (u + 2)) = -2 := by
    have h0 := ZMod.natCast_self (u + 2)
    push_cast at h0
    linear_combination h0
  induction n with
  | zero =>
    rw [Bval_two, Bval_one]
    push_cast
    rw [hU]
    norm_num [tableFour]
  | succ n ih =>
    rw [tableFour_step]
    apply Prod.ext
    · have hrec := congrArg (fun z : ℤ => (z : ZMod (u + 2))) (Bval_recurrence u (n + 1))
      push_cast at hrec
      have hcoef := tail_digit_cast (R := ZMod (u + 2)) u n
      rw [hU] at hcoef
      have hfst := congrArg Prod.fst ih
      have hsnd := congrArg Prod.snd ih
      simp only [Prod.fst, Prod.snd] at hfst hsnd
      rw [hcoef, hfst, hsnd] at hrec
      exact hrec
    · exact congrArg Prod.fst ih

end D7BalancedCF

-- Component: BalancedPrefixReturn-v39-extra.lean
namespace D7BalancedArithmetic

/- Prefix return inequality for the two-colour family. K is the coefficient
after absorbing the branch multiple, and n indexes the B-period. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_prefix_return (d m K l n : ℕ) (t : ℝ)
    (hd : 6 ≤ d) (hm : m < d) (hn : 1 ≤ n) (hKeven : Even K) (hleven : Even l)
    (ht0 : 0 < t) (ht1 : ((d : ℝ) - 2) * t < 1)
    (hB : ((d : ℝ) + 1) * K + l = 2 * d * (d - 1) * n)
    (hlo : t * l - d + m - t - 1 < (K : ℝ) - d * l)
    (hhi : (K : ℝ) - d * l < t * ((l : ℝ) + 1) + d - m + 1) :
    (2 * (d : ℝ) - 1) * (((m : ℝ) + 1) * (d + 2) - 1) ≤
      (K : ℝ) + 2 * d * (d - 1) * n := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hdMinus : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hdTwo : (0 : ℝ) ≤ 2 * (d : ℝ) - 1 := by linarith
  have hmR : (m : ℝ) + 1 ≤ d := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpt : 0 ≤ ((d : ℝ) - 6) * t := mul_nonneg (by linarith) (le_of_lt ht0)
  have htquarter : t < 1 / 4 := by nlinarith only [ht1, hpt]
  by_cases hnbig : d + 3 ≤ n
  · have hnBigR : (d : ℝ) + 3 ≤ n := by exact_mod_cast hnbig
    have hp : 0 ≤ 2 * (d : ℝ) * (d - 1) * (n - d - 3) :=
      mul_nonneg (by positivity) (by linarith)
    have hq : 0 ≤ (2 * (d : ℝ) - 1) * (d + 2) * (d - m - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have hr : 0 ≤ ((d : ℝ) - 3) * (d + 1) := mul_nonneg (by linarith) (by positivity)
    have hK0 : (0 : ℝ) ≤ K := by positivity
    nlinarith only [hp, hq, hr, hK0]
  · have hnsmall : n ≤ d + 2 := by omega
    have hnSmallR : (n : ℝ) ≤ d + 2 := by exact_mod_cast hnsmall
    have hlpos : 0 < l := by
      by_contra hz
      have hl0 : l = 0 := by omega
      rw [hl0] at hB hhi
      norm_num at hB hhi
      have hKup : (K : ℝ) < d + 2 := by linarith
      have hp : 0 ≤ 2 * (d : ℝ) * (d - 1) * (n - 1) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : 0 < ((d : ℝ) + 1) * (d + 2 - K) :=
        mul_pos (by positivity) (by linarith)
      have hr : 0 ≤ (d : ℝ) * (d - 6) := mul_nonneg (by positivity) (by linarith)
      nlinarith only [hB, hp, hq, hr, hdR]
    have hl2 : 2 ≤ l := by obtain ⟨q, hq⟩ := hleven; omega
    have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    have hKlo : (d : ℝ) * (l - 1) - 1 < K := by
      have hp : 0 ≤ ((l : ℝ) - 1) * t := mul_nonneg (by linarith) (le_of_lt ht0)
      nlinarith only [hlo, hp, hm0]
    have hl4 : l < 4 * n := by
      by_contra hz
      have hl4R : 4 * (n : ℝ) ≤ l := by exact_mod_cast (show 4 * n ≤ l by omega)
      have hp : 0 ≤ ((l : ℝ) - 4 * n) * (((d : ℝ) + 1) * d + 1) :=
        mul_nonneg (by linarith) (by positivity)
      have hq : 0 ≤ ((n : ℝ) - 1) * (2 * (d : ℝ) ^ 2 + 6 * d + 4) :=
        mul_nonneg (by linarith) (by positivity)
      have hbad : (d : ℝ) ^ 2 + 4 * d + 3 < 0 := by
        linear_combination ((d : ℝ) + 1) * hKlo + hB + hp + hq
      nlinarith only [hbad, sq_nonneg (d : ℝ), hdR]
    have hl4R : (l : ℝ) < 4 * n := by exact_mod_cast hl4
    have hKbase : 2 * ((d : ℝ) - 2) * n < K := by
      by_contra hz
      have hp : 0 ≤ ((d : ℝ) + 1) * (2 * (d - 2) * n - K) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith only [hB, hp, hl4R]
    obtain ⟨H, hH⟩ := hKeven
    have hKbaseNat : 2 * ((d - 2) * n) < K := by
      have hcast : ((2 * ((d - 2) * n) : ℕ) : ℝ) = 2 * ((d : ℝ) - 2) * n := by
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
        ring
      exact_mod_cast (show ((2 * ((d - 2) * n) : ℕ) : ℝ) < K by rwa [hcast])
    have hHbase : (d - 2) * n < H := by omega
    let j := H - (d - 2) * n
    have hjpos : 1 ≤ j := by dsimp [j]; omega
    have hjadd : j + (d - 2) * n = H := Nat.sub_add_cancel (by omega)
    have hKnat : K = 2 * ((d - 2) * n) + 2 * j := by omega
    have hKJ : (K : ℝ) = 2 * ((d : ℝ) - 2) * n + 2 * j := by
      have hcast : (K : ℝ) = 2 * (((d - 2 : ℕ) : ℝ) * n) + 2 * j := by exact_mod_cast hKnat
      simpa only [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat, mul_assoc] using hcast
    have hJ : (l : ℝ) + 2 * ((d : ℝ) + 1) * j = 4 * n := by
      linear_combination hB - ((d : ℝ) + 1) * hKJ
    have hJNat : l + 2 * (d + 1) * j = 4 * n := by exact_mod_cast hJ
    have hjle : j ≤ 2 := by
      by_contra hz
      have hj3 : 3 ≤ j := by omega
      have hp := Nat.mul_le_mul_left (2 * (d + 1)) hj3
      nlinarith only [hp, hJNat, hnsmall, hd, hl2]
    have hjcases : j = 1 ∨ j = 2 := by omega
    rcases hjcases with hj1 | hj2
    · have hK1 : (K : ℝ) = 2 * ((d : ℝ) - 2) * n + 2 := by
        simpa only [hj1, Nat.cast_one, mul_one] using hKJ
      have hJ1 : (l : ℝ) + 2 * ((d : ℝ) + 1) = 4 * n := by
        simpa only [hj1, Nat.cast_one, mul_one] using hJ
      have hF : (K : ℝ) - d * l = 2 * (d : ℝ) ^ 2 + 2 * d + 2 - 2 * (d + 2) * n := by
        linear_combination hK1 - (d : ℝ) * hJ1
      have hnlow : d - 1 ≤ n := by
        by_contra hz
        have hnN : n + 2 ≤ d := by omega
        have hnR' : (n : ℝ) + 2 ≤ d := by exact_mod_cast hnN
        have hp : 0 ≤ ((d : ℝ) + 2) * (d - 2 - n) := mul_nonneg (by positivity) (by linarith)
        have hFlo : 2 * (d : ℝ) + 10 ≤ (K : ℝ) - d * l := by nlinarith only [hF, hp]
        have hllim : (l : ℝ) + 1 ≤ 2 * ((d : ℝ) - 2) := by nlinarith only [hJ1, hnR']
        have htp : 0 ≤ (2 * ((d : ℝ) - 2) - (l + 1)) * t :=
          mul_nonneg (by linarith) (le_of_lt ht0)
        nlinarith only [hFlo, hhi, htp, ht1, hm0, hdR]
      have hnupper : n < d := by
        by_contra hz
        have hnN : d ≤ n := by omega
        have hnR' : (d : ℝ) ≤ n := by exact_mod_cast hnN
        have hp : 0 ≤ ((d : ℝ) + 2) * (n - d) := mul_nonneg (by positivity) (by linarith)
        have hFup : (K : ℝ) - d * l ≤ -2 * (d : ℝ) + 2 := by nlinarith only [hF, hp]
        have htp : 0 ≤ t * (l : ℝ) := mul_nonneg (le_of_lt ht0) (by positivity)
        nlinarith only [hFup, hlo, htp, htquarter, hm0, hdR]
      have hneq : n + 1 = d := by omega
      have hnEqR : (n : ℝ) = d - 1 := by
        have hc : (n : ℝ) + 1 = d := by exact_mod_cast hneq
        linarith
      rw [hnEqR] at hF hK1 hJ1 ⊢
      have hFeq : (K : ℝ) - d * l = 6 := by nlinarith only [hF]
      have hllim : (l : ℝ) + 1 ≤ 2 * ((d : ℝ) - 2) := by nlinarith only [hJ1]
      have htp : 0 ≤ (2 * ((d : ℝ) - 2) - (l + 1)) * t :=
        mul_nonneg (by linarith) (le_of_lt ht0)
      have hmStrict : (m : ℝ) + 3 < d := by nlinarith only [hhi, hFeq, htp, ht1]
      have hmNat : m + 4 ≤ d := by
        have hN : m + 3 < d := by exact_mod_cast hmStrict
        omega
      have hmR' : (m : ℝ) + 4 ≤ d := by exact_mod_cast hmNat
      have hp : 0 ≤ (2 * (d : ℝ) - 1) * (d + 2) * (d - 4 - m) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : 0 ≤ (d : ℝ) * (d - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith only [hK1, hp, hq, hdR]
    · have hJ2Nat : l + 4 * (d + 1) = 4 * n := by
        calc
          l + 4 * (d + 1) = l + 2 * (d + 1) * 2 := by ring
          _ = 4 * n := by simpa only [hj2] using hJNat
      have hnEq : n = d + 2 := by omega
      have hlEq : l = 4 := by omega
      have hK2 : (K : ℝ) = 2 * ((d : ℝ) - 2) * (d + 2) + 4 := by
        norm_num only [hnEq, hj2, Nat.cast_add, Nat.cast_ofNat, mul_one] at hKJ
        exact hKJ
      rw [hlEq] at hhi
      norm_num at hhi
      have hp : 0 ≤ (d : ℝ) * (d - 6) := mul_nonneg (by positivity) (by linarith)
      nlinarith only [hK2, hhi, hp, htquarter, hm0, hdR]

end D7BalancedArithmetic

-- Component: BalancedFirstResidues-v47-extra.lean
namespace D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem divided_B_lattice (r d g k l m a b : ℕ) (B Bp : ℤ) (hr : 0 < r)
    (hk : k = r * a) (hl : l = r * b)
    (hdiv : (((r * d * g : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) * B + (l : ℤ) * Bp) :
    (((d * g : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) * B + (b : ℤ) * Bp := by
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨z, ?_⟩
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hzero : (r : ℤ) * ((((a : ℤ) + m * b) * B + (b : ℤ) * Bp) - ((d * g : ℕ) : ℤ) * z) = 0 := by
    rw [hk, hl] at hz
    push_cast at hz ⊢
    linear_combination hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hrZ)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem residue_linear_map (d : ℕ) (A L B Bp x y : ℤ)
    (hdiv : (d : ℤ) ∣ A * B + L * Bp)
    (hB : (B : ZMod d) = x) (hBp : (Bp : ZMod d) = y) : (d : ℤ) ∣ A * x + L * y := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdiv
  push_cast at hz ⊢
  rw [← hB, ← hBp]
  exact hz

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem doubled_divisor (d : ℕ) (X : ℤ) (h : (d : ℤ) ∣ X) :
    (((2 * d : ℕ) : ℤ)) ∣ 2 * X := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [hz]
  push_cast
  ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem family_return_residues (u s m k l : ℕ) (hk2 : 2 ∣ k) (hl2 : 2 ∣ l)
    (hdiv : (((2 * (u + 2) * (u + 1) : ℕ) : ℤ)) ∣
      ((k : ℤ) + m * l) * Bval u (s + 2) + (l : ℤ) * Bval u (s + 1)) :
    if s % 2 = 0 then
      ((((2 * (u + 2) : ℕ) : ℤ)) ∣ (k : ℤ) + ((m : ℤ) + 1) * l) ∧
        ((((u + 1 : ℕ) : ℤ)) ∣ 3 * ((k : ℤ) + m * l) + 2 * l ∨
         (((u + 1 : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) - l)
    else
      ((((2 * (u + 2) : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) - l) ∧
        ((((u + 1 : ℕ) : ℤ)) ∣ -((k : ℤ) + m * l) + 3 * l ∨
         (((u + 1 : ℕ) : ℤ)) ∣ -2 * ((k : ℤ) + m * l) + l) := by
  obtain ⟨a, hka⟩ := hk2
  obtain ⟨b, hlb⟩ := hl2
  have hsmall := divided_B_lattice 2 (u + 2) (u + 1) k l m a b (Bval u (s + 2)) (Bval u (s + 1))
    (by norm_num) hka hlb hdiv
  have hd : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) * Bval u (s + 2) + (b : ℤ) * Bval u (s + 1) :=
    dvd_trans (show (((u + 2 : ℕ) : ℤ)) ∣ (((u + 2) * (u + 1) : ℕ) : ℤ) from
      ⟨u + 1, by push_cast <;> ring⟩) hsmall
  have hg : (((u + 1 : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) * Bval u (s + 2) + (l : ℤ) * Bval u (s + 1) :=
    dvd_trans (show (((u + 1 : ℕ) : ℤ)) ∣ (((2 * (u + 2) * (u + 1) : ℕ) : ℤ)) from
      ⟨2 * (u + 2), by push_cast <;> ring⟩) hdiv
  have hdPair := family_B_mod_delta u s
  have hgPair := family_B_mod_g u s
  have hdC := congrArg Prod.fst hdPair
  have hdP := congrArg Prod.snd hdPair
  have hgC := congrArg Prod.fst hgPair
  have hgP := congrArg Prod.snd hgPair
  simp only [Prod.fst, Prod.snd] at hdC hdP hgC hgP
  have hfour : s % 4 = (s % 8) % 4 := by omega
  have hslt : s % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize hres : s % 8 = t at hslt hfour
  interval_cases t

  · norm_num at hfour
    norm_num [tableFour, tableEight, hfour, hres] at hdC hdP hgC hgP
    rw [if_pos (by omega)]
    have hdMap := residue_linear_map (u + 2) ((a : ℤ) + m * b) b
      (Bval u (s + 2)) (Bval u (s + 1)) (1) (1) hd (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdP)
    have hdEq : (((a : ℤ) + m * b) * (1) + (b : ℤ) * (1)) = ((a : ℤ) + m * b) + b := by ring
    rw [hdEq] at hdMap
    have hdPos : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) + b := hdMap
    have hIndex := doubled_divisor (u + 2) (((a : ℤ) + m * b) + b) hdPos
    have hIndexEq : 2 * (((a : ℤ) + m * b) + b) = (k : ℤ) + ((m : ℤ) + 1) * l := by
      rw [hka, hlb]
      push_cast
      ring
    rw [hIndexEq] at hIndex
    have hgMap := residue_linear_map (u + 1) ((k : ℤ) + m * l) l
      (Bval u (s + 2)) (Bval u (s + 1)) (3) (2) hg (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgP)
    have hgEq : (((k : ℤ) + m * l) * (3) + (l : ℤ) * (2)) = 3 * ((k : ℤ) + m * l) + 2 * l := by ring
    rw [hgEq] at hgMap
    exact ⟨hIndex, Or.inl hgMap⟩
  · norm_num at hfour
    norm_num [tableFour, tableEight, hfour, hres] at hdC hdP hgC hgP
    rw [if_neg (by omega)]
    have hdMap := residue_linear_map (u + 2) ((a : ℤ) + m * b) b
      (Bval u (s + 2)) (Bval u (s + 1)) (-1) (1) hd (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdP)
    have hdEq : (((a : ℤ) + m * b) * (-1) + (b : ℤ) * (1)) = -(((a : ℤ) + m * b) - b) := by ring
    rw [hdEq] at hdMap
    have hdPos : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) - b := (dvd_neg.mp hdMap)
    have hIndex := doubled_divisor (u + 2) (((a : ℤ) + m * b) - b) hdPos
    have hIndexEq : 2 * (((a : ℤ) + m * b) - b) = ((k : ℤ) + m * l) - l := by
      rw [hka, hlb]
      push_cast
      ring
    rw [hIndexEq] at hIndex
    have hgMap := residue_linear_map (u + 1) ((k : ℤ) + m * l) l
      (Bval u (s + 2)) (Bval u (s + 1)) (-1) (3) hg (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgP)
    have hgEq : (((k : ℤ) + m * l) * (-1) + (l : ℤ) * (3)) = -((k : ℤ) + m * l) + 3 * l := by ring
    rw [hgEq] at hgMap
    exact ⟨hIndex, Or.inl hgMap⟩
  · norm_num at hfour
    norm_num [tableFour, tableEight, hfour, hres] at hdC hdP hgC hgP
    rw [if_pos (by omega)]
    have hdMap := residue_linear_map (u + 2) ((a : ℤ) + m * b) b
      (Bval u (s + 2)) (Bval u (s + 1)) (-1) (-1) hd (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdP)
    have hdEq : (((a : ℤ) + m * b) * (-1) + (b : ℤ) * (-1)) = -(((a : ℤ) + m * b) + b) := by ring
    rw [hdEq] at hdMap
    have hdPos : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) + b := (dvd_neg.mp hdMap)
    have hIndex := doubled_divisor (u + 2) (((a : ℤ) + m * b) + b) hdPos
    have hIndexEq : 2 * (((a : ℤ) + m * b) + b) = (k : ℤ) + ((m : ℤ) + 1) * l := by
      rw [hka, hlb]
      push_cast
      ring
    rw [hIndexEq] at hIndex
    have hgMap := residue_linear_map (u + 1) ((k : ℤ) + m * l) l
      (Bval u (s + 2)) (Bval u (s + 1)) (1) (-1) hg (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgP)
    have hgEq : (((k : ℤ) + m * l) * (1) + (l : ℤ) * (-1)) = ((k : ℤ) + m * l) - l := by ring
    rw [hgEq] at hgMap
    exact ⟨hIndex, Or.inr hgMap⟩
  · norm_num at hfour
    norm_num [tableFour, tableEight, hfour, hres] at hdC hdP hgC hgP
    rw [if_neg (by omega)]
    have hdMap := residue_linear_map (u + 2) ((a : ℤ) + m * b) b
      (Bval u (s + 2)) (Bval u (s + 1)) (1) (-1) hd (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdP)
    have hdEq : (((a : ℤ) + m * b) * (1) + (b : ℤ) * (-1)) = ((a : ℤ) + m * b) - b := by ring
    rw [hdEq] at hdMap
    have hdPos : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) - b := hdMap
    have hIndex := doubled_divisor (u + 2) (((a : ℤ) + m * b) - b) hdPos
    have hIndexEq : 2 * (((a : ℤ) + m * b) - b) = ((k : ℤ) + m * l) - l := by
      rw [hka, hlb]
      push_cast
      ring
    rw [hIndexEq] at hIndex
    have hgMap := residue_linear_map (u + 1) ((k : ℤ) + m * l) l
      (Bval u (s + 2)) (Bval u (s + 1)) (-2) (1) hg (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgP)
    have hgEq : (((k : ℤ) + m * l) * (-2) + (l : ℤ) * (1)) = -2 * ((k : ℤ) + m * l) + l := by ring
    rw [hgEq] at hgMap
    exact ⟨hIndex, Or.inr hgMap⟩
  · norm_num at hfour
    norm_num [tableFour, tableEight, hfour, hres] at hdC hdP hgC hgP
    rw [if_pos (by omega)]
    have hdMap := residue_linear_map (u + 2) ((a : ℤ) + m * b) b
      (Bval u (s + 2)) (Bval u (s + 1)) (1) (1) hd (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdP)
    have hdEq : (((a : ℤ) + m * b) * (1) + (b : ℤ) * (1)) = ((a : ℤ) + m * b) + b := by ring
    rw [hdEq] at hdMap
    have hdPos : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) + b := hdMap
    have hIndex := doubled_divisor (u + 2) (((a : ℤ) + m * b) + b) hdPos
    have hIndexEq : 2 * (((a : ℤ) + m * b) + b) = (k : ℤ) + ((m : ℤ) + 1) * l := by
      rw [hka, hlb]
      push_cast
      ring
    rw [hIndexEq] at hIndex
    have hgMap := residue_linear_map (u + 1) ((k : ℤ) + m * l) l
      (Bval u (s + 2)) (Bval u (s + 1)) (-3) (-2) hg (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgP)
    have hgEq : (((k : ℤ) + m * l) * (-3) + (l : ℤ) * (-2)) = -(3 * ((k : ℤ) + m * l) + 2 * l) := by ring
    rw [hgEq] at hgMap
    exact ⟨hIndex, Or.inl (dvd_neg.mp hgMap)⟩
  · norm_num at hfour
    norm_num [tableFour, tableEight, hfour, hres] at hdC hdP hgC hgP
    rw [if_neg (by omega)]
    have hdMap := residue_linear_map (u + 2) ((a : ℤ) + m * b) b
      (Bval u (s + 2)) (Bval u (s + 1)) (-1) (1) hd (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdP)
    have hdEq : (((a : ℤ) + m * b) * (-1) + (b : ℤ) * (1)) = -(((a : ℤ) + m * b) - b) := by ring
    rw [hdEq] at hdMap
    have hdPos : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) - b := (dvd_neg.mp hdMap)
    have hIndex := doubled_divisor (u + 2) (((a : ℤ) + m * b) - b) hdPos
    have hIndexEq : 2 * (((a : ℤ) + m * b) - b) = ((k : ℤ) + m * l) - l := by
      rw [hka, hlb]
      push_cast
      ring
    rw [hIndexEq] at hIndex
    have hgMap := residue_linear_map (u + 1) ((k : ℤ) + m * l) l
      (Bval u (s + 2)) (Bval u (s + 1)) (1) (-3) hg (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgP)
    have hgEq : (((k : ℤ) + m * l) * (1) + (l : ℤ) * (-3)) = -(-((k : ℤ) + m * l) + 3 * l) := by ring
    rw [hgEq] at hgMap
    exact ⟨hIndex, Or.inl (dvd_neg.mp hgMap)⟩
  · norm_num at hfour
    norm_num [tableFour, tableEight, hfour, hres] at hdC hdP hgC hgP
    rw [if_pos (by omega)]
    have hdMap := residue_linear_map (u + 2) ((a : ℤ) + m * b) b
      (Bval u (s + 2)) (Bval u (s + 1)) (-1) (-1) hd (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdP)
    have hdEq : (((a : ℤ) + m * b) * (-1) + (b : ℤ) * (-1)) = -(((a : ℤ) + m * b) + b) := by ring
    rw [hdEq] at hdMap
    have hdPos : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) + b := (dvd_neg.mp hdMap)
    have hIndex := doubled_divisor (u + 2) (((a : ℤ) + m * b) + b) hdPos
    have hIndexEq : 2 * (((a : ℤ) + m * b) + b) = (k : ℤ) + ((m : ℤ) + 1) * l := by
      rw [hka, hlb]
      push_cast
      ring
    rw [hIndexEq] at hIndex
    have hgMap := residue_linear_map (u + 1) ((k : ℤ) + m * l) l
      (Bval u (s + 2)) (Bval u (s + 1)) (-1) (1) hg (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgP)
    have hgEq : (((k : ℤ) + m * l) * (-1) + (l : ℤ) * (1)) = -(((k : ℤ) + m * l) - l) := by ring
    rw [hgEq] at hgMap
    exact ⟨hIndex, Or.inr (dvd_neg.mp hgMap)⟩
  · norm_num at hfour
    norm_num [tableFour, tableEight, hfour, hres] at hdC hdP hgC hgP
    rw [if_neg (by omega)]
    have hdMap := residue_linear_map (u + 2) ((a : ℤ) + m * b) b
      (Bval u (s + 2)) (Bval u (s + 1)) (1) (-1) hd (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hdP)
    have hdEq : (((a : ℤ) + m * b) * (1) + (b : ℤ) * (-1)) = ((a : ℤ) + m * b) - b := by ring
    rw [hdEq] at hdMap
    have hdPos : (((u + 2 : ℕ) : ℤ)) ∣ ((a : ℤ) + m * b) - b := hdMap
    have hIndex := doubled_divisor (u + 2) (((a : ℤ) + m * b) - b) hdPos
    have hIndexEq : 2 * (((a : ℤ) + m * b) - b) = ((k : ℤ) + m * l) - l := by
      rw [hka, hlb]
      push_cast
      ring
    rw [hIndexEq] at hIndex
    have hgMap := residue_linear_map (u + 1) ((k : ℤ) + m * l) l
      (Bval u (s + 2)) (Bval u (s + 1)) (2) (-1) hg (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgC) (by simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using hgP)
    have hgEq : (((k : ℤ) + m * l) * (2) + (l : ℤ) * (-1)) = -(-2 * ((k : ℤ) + m * l) + l) := by ring
    rw [hgEq] at hgMap
    exact ⟨hIndex, Or.inr (dvd_neg.mp hgMap)⟩
end D7BalancedCF

-- Component: BalancedFirstLattice-v48-extra.lean
namespace D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem convQ_digit_lower (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    a n * convQPrev a n ≤ convQ a n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [convQPrev_succ, convQ_succ]
    omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem family_complete_quotient {u n : ℕ} (hu : 4 ≤ u) (hn : 1 ≤ n) :
    eta (digits u) (slope u) (n - 1) / eta (digits u) (slope u) n =
      (digits u (n + 1) : ℝ) + ratio u n :=
  complete_quotient_of_step (eta_ratio hu) hn ((family_error_scales hu).positive n)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem family_tail_product {u : ℕ} (hu : 4 ≤ u) : (u : ℝ) * tailInv u < 1 := by
  obtain ⟨ht0, ht1, hq0, hq1, ha0, ha1, ht, he, hq, ha⟩ := parameter_relations hu
  have he0 := (epsilon_bounds (by omega : 1 ≤ u)).1
  have hp : 0 < epsilon u * tailInv u := mul_pos he0 ht0
  nlinarith only [ht, hp]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem family_lattice_bound (u : ℕ) (hu : 4 ≤ u) (hodd : Odd (u + 1)) :
    LatticeBound (digits u) (slope u) (2 * u + 3) 2 (2 * (u + 2) * (u + 1)) := by
  intro n m k l hn hm hpos hA hB hlo hhi
  have haCF := digits_positive hu
  have hdiv := return_coefficients_divisible (digits u) n m k l 2 (2 * (u + 2) * (u + 1))
    ⟨(u + 2) * (u + 1), by ring⟩ hA hB
  have hQpos := convQ_pos haCF n
  have hQR : (0 : ℝ) < convQ (digits u) n := by exact_mod_cast hQpos
  have hr0 : 0 ≤ (convQPrev (digits u) n : ℝ) / convQ (digits u) n := div_nonneg (by positivity) (le_of_lt hQR)
  have hr1 : (convQPrev (digits u) n : ℝ) / convQ (digits u) n ≤ 1 := by
    apply (div_le_iff₀ hQR).mpr
    have h := (convQPrev_bounds haCF hn).2
    simpa only [one_mul] using (show (convQPrev (digits u) n : ℝ) ≤ convQ (digits u) n from by exact_mod_cast h)
  have hprev : (convQPrev (digits u) n : ℤ) - convPPrev (digits u) n = Bval u (n - 1) := by
    cases n with
    | zero => omega
    | succ n => rfl
  have hBgroup : (((2 * (u + 2) * (u + 1) : ℕ) : ℤ)) ∣
      ((k : ℤ) + m * l) * Bval u n + (l : ℤ) * Bval u (n - 1) := by
    have heq : (k : ℤ) * ((convQ (digits u) n : ℤ) - convP (digits u) n) +
        (l : ℤ) * ((m : ℤ) * ((convQ (digits u) n : ℤ) - convP (digits u) n) +
          ((convQPrev (digits u) n : ℤ) - convPPrev (digits u) n)) =
        ((k : ℤ) + m * l) * Bval u n + (l : ℤ) * Bval u (n - 1) := by
      rw [hprev]
      unfold Bval
      ring
    rwa [heq] at hB
  have hCQ := family_complete_quotient hu hn
  by_cases hn1 : n = 1
  · subst n
    let d := u + 2
    let K := k + m * l
    have hd : 6 ≤ d := by dsimp [d]; omega
    have hmD : m < d := by simpa [digits, d] using hm
    have hQ : convQ (digits u) 1 = u + 4 := by norm_num [convQ, convPQ, digits]
    have hP : convQPrev (digits u) 1 = 1 := rfl
    have hCQ' : eta (digits u) (slope u) (1 - 1) / eta (digits u) (slope u) 1 = (d : ℝ) + tailInv u := by
      simpa [digits, ratio, d] using hCQ
    rw [hCQ'] at hlo hhi
    have hBzero : Bval u 0 = 1 := by norm_num [Bval, convP, convQ, convPQ]
    rw [Bval_one, hBzero] at hBgroup
    have hBNat : 2 * d * (d - 1) ∣ (d + 1) * K + l := by
      have hd1 : d - 1 = u + 1 := by dsimp [d]
      rw [hd1]
      have heq : ((k : ℤ) + m * l) * ((u : ℤ) + 3) + (l : ℤ) * 1 = (((d + 1) * K + l : ℕ) : ℤ) := by
        dsimp [K, d]
        push_cast
        ring
      rw [heq] at hBgroup
      exact_mod_cast hBgroup
    obtain ⟨v, hv⟩ := hBNat
    have hvpos : 1 ≤ v := by
      by_contra hz
      have hv0 : v = 0 := by omega
      rw [hv0] at hv
      simp only [Nat.mul_zero] at hv
      have hl0 : l = 0 := by omega
      rw [hl0, Nat.add_zero] at hv
      have hK0 : K = 0 := (Nat.mul_eq_zero.mp hv).resolve_left (by omega : d + 1 ≠ 0)
      dsimp [K] at hK0
      simp only [hl0, Nat.mul_zero, Nat.add_zero] at hK0
      omega
    have hKR : (K : ℝ) = (k : ℝ) + m * l := by simp [K]
    obtain ⟨a, hka⟩ := hdiv.1
    obtain ⟨b, hlb⟩ := hdiv.2
    have hKeven : Even K := by
      refine ⟨a + m * b, ?_⟩
      dsimp [K]
      rw [hka, hlb]
      ring
    have hleven : Even l := ⟨b, by omega⟩
    have hBR : ((d : ℝ) + 1) * K + l = 2 * d * (d - 1) * v := by
      have h := congrArg (fun z : ℕ => (z : ℝ)) hv
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_ofNat] using h
    have hFLo : tailInv u * l - d + m - tailInv u - 1 < (K : ℝ) - d * l := by
      linear_combination hlo - hKR
    have hFHi : (K : ℝ) - d * l < tailInv u * ((l : ℝ) + 1) + d - m + 1 := by
      linear_combination hhi + hKR
    have htprod : ((d : ℝ) - 2) * tailInv u < 1 := by
      simpa [d] using family_tail_product hu
    have hret := D7BalancedArithmetic.half_prefix_return d m K l v (tailInv u) hd hmD hvpos
      hKeven hleven (parameter_relations hu).1 htprod hBR hFLo hFHi
    rw [hQ, hP]
    have hlenPos : 2 ≤ (m + 1) * (u + 4) + 1 := by
      have hp : 0 < (m + 1) * (u + 4) := Nat.mul_pos (by omega) (by omega)
      omega
    have hlen : (((m + 1) * (u + 4) + 1 - 2 : ℕ) : ℝ) = ((m : ℝ) + 1) * ((d : ℝ) + 2) - 1 := by
      rw [Nat.cast_sub hlenPos]
      dsimp [d]
      push_cast
      ring
    have hperiod : ((k * (u + 4) + l * (m * (u + 4) + 1) : ℕ) : ℝ) =
        (K : ℝ) + 2 * d * (d - 1) * v := by
      push_cast
      have hUQ : (u : ℝ) + 4 = (d : ℝ) + 2 := by dsimp [d]; push_cast; ring
      rw [hUQ]
      linear_combination hBR - ((d : ℝ) + 2) * hKR
    have hD : ((2 * u + 3 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by dsimp [d]; push_cast; ring
    have hret' : (((2 * u + 3) * ((m + 1) * (u + 4) + 1 - 2) : ℕ) : ℝ) ≤
        ((k * (u + 4) + l * (m * (u + 4) + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hlen, hperiod, hD]
      exact hret
    exact_mod_cast hret'
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨s, hs⟩ : ∃ s : ℕ, n = s + 2 := ⟨n - 2, by omega⟩
    subst n
    have hprevIdx : s + 2 - 1 = s + 1 := by omega
    rw [hprevIdx] at hBgroup
    have hres := family_return_residues u s m k l hdiv.1 hdiv.2 hBgroup
    by_cases hsEven : s % 2 = 0
    · rw [if_pos hsEven] at hres
      have hnext : digits u (s + 2 + 1) = u := by
        have h0 : s + 3 ≠ 0 := by omega
        have h1 : s + 3 ≠ 1 := by omega
        have h2 : s + 3 ≠ 2 := by omega
        have hp : (s + 3) % 2 ≠ 0 := by omega
        simpa [digits, h0, h1, h2, hp]
      have hratio : ratio u (s + 2) = epsilon u := by
        have h0 : s + 2 ≠ 0 := by omega
        have h1 : s + 2 ≠ 1 := by omega
        have hp : (s + 2) % 2 = 0 := by omega
        simp only [ratio, if_neg h0, if_neg h1, if_pos hp]
      rw [hnext, hratio] at hCQ
      rw [hCQ] at hlo hhi
      have hmU : m < u := by simpa only [hnext] using hm
      have hindex : 2 * (u + 2) ∣ k + (m + 1) * l := by exact_mod_cast hres.1
      have hlpos : 0 < l := by
        by_contra hz
        have hl0 : l = 0 := by omega
        rw [hl0] at hindex hhi
        norm_num at hindex hhi
        have hkbig := Nat.le_of_dvd (by omega : 0 < k) hindex
        have hkR : 2 * ((u : ℝ) + 2) ≤ k := by exact_mod_cast hkbig
        have he := (epsilon_bounds (by omega : 1 ≤ u)).2.1
        have hm0 : (0 : ℝ) ≤ m := by positivity
        linarith
      have hleven : Even l := by obtain ⟨b, hb⟩ := hdiv.2; exact ⟨b, by omega⟩
      obtain ⟨he0, he1, heq⟩ := epsilon_bounds (by omega : 1 ≤ u)
      have hret := D7BalancedArithmetic.half_even_phase_return u m k l (epsilon u)
        ((convQPrev (digits u) (s + 2) : ℝ) / convQ (digits u) (s + 2)) hu hodd hmU
        (by obtain ⟨b, hb⟩ := hdiv.2; omega) hleven he0 he1 heq hr0 hr1 hindex hres.2 (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      exact factor_bound_of_normalized (2 * u + 3) m k l (convQ (digits u) (s + 2))
        (convQPrev (digits u) (s + 2)) hQpos hret
    · rw [if_neg hsEven] at hres
      have hnext : digits u (s + 2 + 1) = 2 := by
        have h0 : s + 3 ≠ 0 := by omega
        have h1 : s + 3 ≠ 1 := by omega
        have h2 : s + 3 ≠ 2 := by omega
        have hp : (s + 3) % 2 = 0 := by omega
        simpa [digits, h0, h1, h2, hp]
      have hratio : ratio u (s + 2) = tailInv u := by
        have h0 : s + 2 ≠ 0 := by omega
        have h1 : s + 2 ≠ 1 := by omega
        have hp : (s + 2) % 2 ≠ 0 := by omega
        simp only [ratio, if_neg h0, if_neg h1, if_neg hp]
      rw [hnext, hratio] at hCQ
      rw [hCQ] at hlo hhi
      have hmTwo : m < 2 := by simpa only [hnext] using hm
      have hcur : digits u (s + 2) = u := by
        have h0 : s + 2 ≠ 0 := by omega
        have h1 : s + 2 ≠ 1 := by omega
        have h2 : s + 2 ≠ 2 := by omega
        have hp : (s + 2) % 2 ≠ 0 := by omega
        simp only [digits, if_neg h0, if_neg h1, if_neg h2, if_neg hp]
      have hQbound := convQ_digit_lower (digits u) (n := s + 2) (by omega)
      rw [hcur] at hQbound
      have hRhoU : (u : ℝ) * ((convQPrev (digits u) (s + 2) : ℝ) / convQ (digits u) (s + 2)) ≤ 1 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hQR).mpr
        simpa only [one_mul] using (show (u : ℝ) * convQPrev (digits u) (s + 2) ≤ convQ (digits u) (s + 2) from by exact_mod_cast hQbound)
      have hleven : Even l := by obtain ⟨b, hb⟩ := hdiv.2; exact ⟨b, by omega⟩
      have hret := D7BalancedArithmetic.half_odd_phase_return u m k l (tailInv u)
        ((convQPrev (digits u) (s + 2) : ℝ) / convQ (digits u) (s + 2)) hu hodd hmTwo hpos hleven
        (parameter_relations hu).1 (family_tail_product hu) hr0 hRhoU hres.1 hres.2 (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      exact factor_bound_of_normalized (2 * u + 3) m k l (convQ (digits u) (s + 2))
        (convQPrev (digits u) (s + 2)) hQpos hret

end D7BalancedCF

-- Component: BalancedFixedCertificate-v27-extra.lean
namespace D7BalancedCertificate

def den : ℕ := 1000000

def LowerExcluded (lo : ℤ) (k l m : ℕ) : Prop :=
  1 ≤ l ∧ (den : ℤ) * k ≤ ((l : ℤ) - 1) * (lo - (den : ℤ) * m) - den

def UpperExcluded (hi : ℤ) (k l m : ℕ) : Prop :=
  ((l : ℤ) + 1) * (hi - (den : ℤ) * m) + den ≤ (den : ℤ) * k

def SmallOK (D M Q P b bp digit : ℕ) (lo hi : ℤ) (k l m : ℕ) : Prop :=
  m < digit → 0 < k + l → ((k + m * l) * b + l * bp) % M = 0 →
    LowerExcluded lo k l m ∨ UpperExcluded hi k l m ∨
      D * ((m + 1) * Q + P - 2) ≤ k * Q + l * (m * Q + P)

def LargeOK (D M b bp digit : ℕ) (lo hi rlo rhi : ℤ) (k l m : ℕ) : Prop :=
  m < digit → 0 < k + l → ((k + m * l) * b + l * bp) % M = 0 →
    LowerExcluded lo k l m ∨ UpperExcluded hi k l m ∨
      0 ≤ (den : ℤ) * ((k : ℤ) + ((l : ℤ) - D) * m - D) +
        ((l : ℤ) - D) * (if D ≤ l then rlo else rhi)

instance (lo : ℤ) (k l m : ℕ) : Decidable (LowerExcluded lo k l m) := by
  unfold LowerExcluded
  infer_instance

instance (hi : ℤ) (k l m : ℕ) : Decidable (UpperExcluded hi k l m) := by
  unfold UpperExcluded
  infer_instance

instance (D M Q P b bp digit : ℕ) (lo hi : ℤ) (k l m : ℕ) :
    Decidable (SmallOK D M Q P b bp digit lo hi k l m) := by
  unfold SmallOK
  infer_instance

instance (D M b bp digit : ℕ) (lo hi rlo rhi : ℤ) (k l m : ℕ) :
    Decidable (LargeOK D M b bp digit lo hi rlo rhi k l m) := by
  unfold LargeOK
  infer_instance

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem lower_excluded_false (lo : ℤ) (k l m : ℕ) (T : ℝ)
    (hT : (lo : ℝ) ≤ (den : ℝ) * T)
    (hlo : ((l : ℝ) - 1) * (T - m) - 1 < k)
    (hc : LowerExcluded lo k l m) : False := by
  obtain ⟨hl, hc⟩ := hc
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hcR : (den : ℝ) * k ≤ ((l : ℝ) - 1) * ((lo : ℝ) - (den : ℝ) * m) - den := by
    exact_mod_cast hc
  have hprod : 0 ≤ ((l : ℝ) - 1) * ((den : ℝ) * T - lo) :=
    mul_nonneg (by linarith) (by linarith)
  have hscale := mul_lt_mul_of_pos_left hlo (show (0 : ℝ) < den by norm_num [den])
  nlinarith only [hcR, hprod, hscale]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem upper_excluded_false (hi : ℤ) (k l m : ℕ) (T : ℝ)
    (hT : (den : ℝ) * T ≤ hi)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * (T - m) + 1)
    (hc : UpperExcluded hi k l m) : False := by
  have hcR : ((l : ℝ) + 1) * ((hi : ℝ) - (den : ℝ) * m) + den ≤ (den : ℝ) * k := by
    exact_mod_cast hc
  have hprod : 0 ≤ ((l : ℝ) + 1) * ((hi : ℝ) - (den : ℝ) * T) :=
    mul_nonneg (by positivity) (by linarith)
  have hscale := mul_lt_mul_of_pos_left hhi (show (0 : ℝ) < den by norm_num [den])
  nlinarith only [hcR, hprod, hscale]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem small_sound (D M Q P b bp digit : ℕ) (lo hi : ℤ) (k l m : ℕ) (T : ℝ)
    (hcert : SmallOK D M Q P b bp digit lo hi k l m)
    (hm : m < digit) (hpos : 0 < k + l) (hmod : ((k + m * l) * b + l * bp) % M = 0)
    (hTlo : (lo : ℝ) ≤ (den : ℝ) * T) (hThi : (den : ℝ) * T ≤ hi)
    (hlo : ((l : ℝ) - 1) * (T - m) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * (T - m) + 1) :
    D * ((m + 1) * Q + P - 2) ≤ k * Q + l * (m * Q + P) := by
  rcases hcert hm hpos hmod with h | h | h
  · exact False.elim (lower_excluded_false lo k l m T hTlo hlo h)
  · exact False.elim (upper_excluded_false hi k l m T hThi hhi h)
  · exact h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem large_sound (D M b bp digit : ℕ) (lo hi rlo rhi : ℤ) (k l m : ℕ) (T rho : ℝ)
    (hcert : LargeOK D M b bp digit lo hi rlo rhi k l m)
    (hm : m < digit) (hpos : 0 < k + l) (hmod : ((k + m * l) * b + l * bp) % M = 0)
    (hTlo : (lo : ℝ) ≤ (den : ℝ) * T) (hThi : (den : ℝ) * T ≤ hi)
    (hrlo : (rlo : ℝ) ≤ (den : ℝ) * rho) (hrhi : (den : ℝ) * rho ≤ rhi)
    (hlo : ((l : ℝ) - 1) * (T - m) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * (T - m) + 1) :
    (D : ℝ) * ((m : ℝ) + 1 + rho) ≤ (k : ℝ) + l * ((m : ℝ) + rho) := by
  rcases hcert hm hpos hmod with h | h | h
  · exact False.elim (lower_excluded_false lo k l m T hTlo hlo h)
  · exact False.elim (upper_excluded_false hi k l m T hThi hhi h)
  · by_cases hDl : D ≤ l
    · rw [if_pos hDl] at h
      have hcR : 0 ≤ (den : ℝ) * ((k : ℝ) + ((l : ℝ) - D) * m - D) + ((l : ℝ) - D) * rlo := by
        exact_mod_cast h
      have hDlR : (D : ℝ) ≤ l := by exact_mod_cast hDl
      have hprod : 0 ≤ ((l : ℝ) - D) * ((den : ℝ) * rho - rlo) :=
        mul_nonneg (by linarith) (by linarith)
      norm_num [den] at hcR hprod
      nlinarith only [hcR, hprod]
    · rw [if_neg hDl] at h
      have hcR : 0 ≤ (den : ℝ) * ((k : ℝ) + ((l : ℝ) - D) * m - D) + ((l : ℝ) - D) * rhi := by
        exact_mod_cast h
      have hDlR : (l : ℝ) ≤ D := by exact_mod_cast (show l ≤ D by omega)
      have hprod : 0 ≤ ((D : ℝ) - l) * ((rhi : ℝ) - (den : ℝ) * rho) :=
        mul_nonneg (by linarith) (by linarith)
      norm_num [den] at hcR hprod
      nlinarith only [hcR, hprod]

/- Pure integer interval propagation for denominator ratios. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem rho_interval_step (Q P a lo hi lo' hi' : ℕ)
    (hlo : lo * Q ≤ den * P) (hhi : den * P ≤ hi * Q)
    (hc0 : lo' * (a * den + hi) ≤ den ^ 2)
    (hc1 : den ^ 2 ≤ hi' * (a * den + lo)) :
    lo' * (a * Q + P) ≤ den * Q ∧ den * Q ≤ hi' * (a * Q + P) := by
  have hp0 := Nat.mul_le_mul_left lo' hhi
  have hp1 := Nat.mul_le_mul_left hi' hlo
  have hq0 := Nat.mul_le_mul_right Q hc0
  have hq1 := Nat.mul_le_mul_right Q hc1
  norm_num [den] at *
  constructor <;> nlinarith only [hp0, hp1, hq0, hq1]

end D7BalancedCertificate

-- Component: BalancedFixedData-v27-extra.lean
namespace D7BalancedCertificate
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_1 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 6 1 5 1 1 1632991 1632996 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_2 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 7 6 6 5 1 1579793 1579798 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_3 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 13 7 11 6 1 1724742 1724747 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_4 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 20 13 17 11 1 1379793 1379798 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_5 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 33 20 28 17 2 2632991 2632996 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_6 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 86 33 33 28 1 1579793 1579798 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_7 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 119 86 21 33 1 1724742 1724747 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_8 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 205 119 14 21 1 1379793 1379798 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_9 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 324 205 35 14 2 2632991 2632996 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_10 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 853 324 4 35 1 1579793 1579798 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_11 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 1177 853 39 4 1 1724742 1724747 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_12 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 2030 1177 3 39 1 1379793 1379798 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_13 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 3207 2030 2 3 2 2632991 2632996 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_14 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 8444 3207 7 2 1 1579793 1579798 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_small_15 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    SmallOK 9 40 11651 8444 9 7 1 1724742 1724747 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_0 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 16 9 1 1379793 1379798 579785 579806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_1 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 25 16 2 2632991 2632996 632983 633004 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_2 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 26 25 1 1579793 1579798 379785 379806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_3 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 11 26 1 1724742 1724747 724734 724755 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_4 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 37 11 1 1379793 1379798 579785 579806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_5 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 8 37 2 2632991 2632996 632983 633004 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_6 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 13 8 1 1579793 1579798 379785 379806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_7 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 21 13 1 1724742 1724747 724734 724755 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_8 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 34 21 1 1379793 1379798 579785 579806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_9 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 15 34 2 2632991 2632996 632983 633004 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_10 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 24 15 1 1579793 1579798 379785 379806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_11 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 39 24 1 1724742 1724747 724734 724755 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_12 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 23 39 1 1379793 1379798 579785 579806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_13 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 22 23 2 2632991 2632996 632983 633004 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_14 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 27 22 1 1579793 1579798 379785 379806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_15 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 9 27 1 1724742 1724747 724734 724755 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_16 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 36 9 1 1379793 1379798 579785 579806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_17 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 5 36 2 2632991 2632996 632983 633004 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_18 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 6 5 1 1579793 1579798 379785 379806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_19 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 11 6 1 1724742 1724747 724734 724755 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_20 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 17 11 1 1379793 1379798 579785 579806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_21 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 28 17 2 2632991 2632996 632983 633004 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_22 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 33 28 1 1579793 1579798 379785 379806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_23 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 21 33 1 1724742 1724747 724734 724755 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_24 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 14 21 1 1379793 1379798 579785 579806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_25 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 35 14 2 2632991 2632996 632983 633004 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_26 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 4 35 1 1579793 1579798 379785 379806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_27 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 39 4 1 1724742 1724747 724734 724755 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_28 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 3 39 1 1379793 1379798 579785 579806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_29 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 2 3 2 2632991 2632996 632983 633004 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_30 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 7 2 1 1579793 1579798 379785 379806 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_large_31 : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    LargeOK 9 40 9 7 1 1724742 1724747 724734 724755 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_1 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 8 1 7 1 1 1366023 1366028 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_2 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 9 8 8 7 2 2732048 2732053 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_3 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 26 9 23 8 1 1366023 1366028 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_4 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 35 26 31 23 2 2732048 2732053 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_5 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 96 35 1 31 1 1366023 1366028 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_6 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 131 96 32 1 2 2732048 2732053 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_7 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 358 131 65 32 1 1366023 1366028 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_8 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 489 358 13 65 2 2732048 2732053 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_9 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 1336 489 7 13 1 1366023 1366028 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_10 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 1825 1336 20 7 2 2732048 2732053 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_11 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 4986 1825 47 20 1 1366023 1366028 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_12 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 6811 4986 67 47 2 2732048 2732053 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_13 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 18608 6811 13 67 1 1366023 1366028 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_14 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 25419 18608 80 13 2 2732048 2732053 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_small_15 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    SmallOK 13 84 69446 25419 5 80 1 1366023 1366028 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_0 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 1 5 2 2732048 2732053 732040 732061 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_1 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 7 1 1 1366023 1366028 366015 366036 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_2 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 8 7 2 2732048 2732053 732040 732061 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_3 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 23 8 1 1366023 1366028 366015 366036 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_4 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 31 23 2 2732048 2732053 732040 732061 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_5 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 1 31 1 1366023 1366028 366015 366036 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_6 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 32 1 2 2732048 2732053 732040 732061 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_7 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 65 32 1 1366023 1366028 366015 366036 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_8 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 13 65 2 2732048 2732053 732040 732061 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_9 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 7 13 1 1366023 1366028 366015 366036 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_10 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 20 7 2 2732048 2732053 732040 732061 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_11 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 47 20 1 1366023 1366028 366015 366036 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_12 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 67 47 2 2732048 2732053 732040 732061 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_13 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 13 67 1 1366023 1366028 366015 366036 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_14 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 80 13 2 2732048 2732053 732040 732061 (2 * i.val) (2 * j.val) m.val := by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_large_15 : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    LargeOK 13 84 5 80 1 1366023 1366028 366015 366036 (2 * i.val) (2 * j.val) m.val := by decide
end D7BalancedCertificate

-- Component: BalancedFixedStates-v30-extra.lean
namespace D7BalancedCertificate
structure State where
  b : ℕ
  bp : ℕ
  digit : ℕ
  lo : ℤ
  hi : ℤ
  rlo : ℕ
  rhi : ℕ
  deriving DecidableEq, Inhabited
structure SmallState where
  q : ℕ
  qp : ℕ
  b : ℕ
  bp : ℕ
  digit : ℕ
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Inhabited
def state9 (s : ℕ) : State := match s % 32 with
  | 0 => ⟨16, 9, 1, 1379793, 1379798, 579785, 579806⟩
  | 1 => ⟨25, 16, 2, 2632991, 2632996, 632983, 633004⟩
  | 2 => ⟨26, 25, 1, 1579793, 1579798, 379785, 379806⟩
  | 3 => ⟨11, 26, 1, 1724742, 1724747, 724734, 724755⟩
  | 4 => ⟨37, 11, 1, 1379793, 1379798, 579785, 579806⟩
  | 5 => ⟨8, 37, 2, 2632991, 2632996, 632983, 633004⟩
  | 6 => ⟨13, 8, 1, 1579793, 1579798, 379785, 379806⟩
  | 7 => ⟨21, 13, 1, 1724742, 1724747, 724734, 724755⟩
  | 8 => ⟨34, 21, 1, 1379793, 1379798, 579785, 579806⟩
  | 9 => ⟨15, 34, 2, 2632991, 2632996, 632983, 633004⟩
  | 10 => ⟨24, 15, 1, 1579793, 1579798, 379785, 379806⟩
  | 11 => ⟨39, 24, 1, 1724742, 1724747, 724734, 724755⟩
  | 12 => ⟨23, 39, 1, 1379793, 1379798, 579785, 579806⟩
  | 13 => ⟨22, 23, 2, 2632991, 2632996, 632983, 633004⟩
  | 14 => ⟨27, 22, 1, 1579793, 1579798, 379785, 379806⟩
  | 15 => ⟨9, 27, 1, 1724742, 1724747, 724734, 724755⟩
  | 16 => ⟨36, 9, 1, 1379793, 1379798, 579785, 579806⟩
  | 17 => ⟨5, 36, 2, 2632991, 2632996, 632983, 633004⟩
  | 18 => ⟨6, 5, 1, 1579793, 1579798, 379785, 379806⟩
  | 19 => ⟨11, 6, 1, 1724742, 1724747, 724734, 724755⟩
  | 20 => ⟨17, 11, 1, 1379793, 1379798, 579785, 579806⟩
  | 21 => ⟨28, 17, 2, 2632991, 2632996, 632983, 633004⟩
  | 22 => ⟨33, 28, 1, 1579793, 1579798, 379785, 379806⟩
  | 23 => ⟨21, 33, 1, 1724742, 1724747, 724734, 724755⟩
  | 24 => ⟨14, 21, 1, 1379793, 1379798, 579785, 579806⟩
  | 25 => ⟨35, 14, 2, 2632991, 2632996, 632983, 633004⟩
  | 26 => ⟨4, 35, 1, 1579793, 1579798, 379785, 379806⟩
  | 27 => ⟨39, 4, 1, 1724742, 1724747, 724734, 724755⟩
  | 28 => ⟨3, 39, 1, 1379793, 1379798, 579785, 579806⟩
  | 29 => ⟨2, 3, 2, 2632991, 2632996, 632983, 633004⟩
  | 30 => ⟨7, 2, 1, 1579793, 1579798, 379785, 379806⟩
  | _ => ⟨9, 7, 1, 1724742, 1724747, 724734, 724755⟩
def small9 (n : ℕ) : SmallState := match n with
  | 1 => ⟨6, 1, 5, 1, 1, 1632991, 1632996⟩
  | 2 => ⟨7, 6, 6, 5, 1, 1579793, 1579798⟩
  | 3 => ⟨13, 7, 11, 6, 1, 1724742, 1724747⟩
  | 4 => ⟨20, 13, 17, 11, 1, 1379793, 1379798⟩
  | 5 => ⟨33, 20, 28, 17, 2, 2632991, 2632996⟩
  | 6 => ⟨86, 33, 33, 28, 1, 1579793, 1579798⟩
  | 7 => ⟨119, 86, 21, 33, 1, 1724742, 1724747⟩
  | 8 => ⟨205, 119, 14, 21, 1, 1379793, 1379798⟩
  | 9 => ⟨324, 205, 35, 14, 2, 2632991, 2632996⟩
  | 10 => ⟨853, 324, 4, 35, 1, 1579793, 1579798⟩
  | 11 => ⟨1177, 853, 39, 4, 1, 1724742, 1724747⟩
  | 12 => ⟨2030, 1177, 3, 39, 1, 1379793, 1379798⟩
  | 13 => ⟨3207, 2030, 2, 3, 2, 2632991, 2632996⟩
  | 14 => ⟨8444, 3207, 7, 2, 1, 1579793, 1579798⟩
  | 15 => ⟨11651, 8444, 9, 7, 1, 1724742, 1724747⟩
  | _ => default
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem state9_mod (s : ℕ) : state9 (s % 32) = state9 s := by simp [state9]
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem state9_succ_mod (s : ℕ) : state9 ((s % 32 + 1) % 32) = state9 (s + 1) := by
  have heq : ((s % 32 + 1) % 32) % 32 = (s + 1) % 32 := by omega
  simp only [state9, heq]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem state9_step_finite : ∀ s : Fin 32,
    let c := state9 s.val
    let z := state9 ((s.val + 1) % 32)
    ((z.b : ZMod 40), (z.bp : ZMod 40)) =
      ((c.digit : ZMod 40) * c.b + c.bp, (c.b : ZMod 40)) ∧
    z.rlo * (c.digit * den + c.rhi) ≤ den ^ 2 ∧
      den ^ 2 ≤ z.rhi * (c.digit * den + c.rlo) := by decide
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem large9_all (s : ℕ) : ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
    let c := state9 s
    LargeOK 9 40 c.b c.bp c.digit c.lo c.hi c.rlo c.rhi (2 * i.val) (2 * j.val) m.val := by
  have hs : s % 32 < 32 := Nat.mod_lt _ (by norm_num)
  generalize heq : s % 32 = t at hs
  unfold state9
  rw [heq]
  interval_cases t
  · exact fixed9_large_0
  · exact fixed9_large_1
  · exact fixed9_large_2
  · exact fixed9_large_3
  · exact fixed9_large_4
  · exact fixed9_large_5
  · exact fixed9_large_6
  · exact fixed9_large_7
  · exact fixed9_large_8
  · exact fixed9_large_9
  · exact fixed9_large_10
  · exact fixed9_large_11
  · exact fixed9_large_12
  · exact fixed9_large_13
  · exact fixed9_large_14
  · exact fixed9_large_15
  · exact fixed9_large_16
  · exact fixed9_large_17
  · exact fixed9_large_18
  · exact fixed9_large_19
  · exact fixed9_large_20
  · exact fixed9_large_21
  · exact fixed9_large_22
  · exact fixed9_large_23
  · exact fixed9_large_24
  · exact fixed9_large_25
  · exact fixed9_large_26
  · exact fixed9_large_27
  · exact fixed9_large_28
  · exact fixed9_large_29
  · exact fixed9_large_30
  · exact fixed9_large_31
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem small9_all (n : ℕ) (hn0 : 1 ≤ n) (hn1 : n < 16) :
    ∀ i : Fin 14, ∀ j : Fin 15, ∀ m : Fin 2,
      let c := small9 n
      SmallOK 9 40 c.q c.qp c.b c.bp c.digit c.lo c.hi (2 * i.val) (2 * j.val) m.val := by
  interval_cases n
  · exact fixed9_small_1
  · exact fixed9_small_2
  · exact fixed9_small_3
  · exact fixed9_small_4
  · exact fixed9_small_5
  · exact fixed9_small_6
  · exact fixed9_small_7
  · exact fixed9_small_8
  · exact fixed9_small_9
  · exact fixed9_small_10
  · exact fixed9_small_11
  · exact fixed9_small_12
  · exact fixed9_small_13
  · exact fixed9_small_14
  · exact fixed9_small_15
def state13 (s : ℕ) : State := match s % 16 with
  | 0 => ⟨1, 5, 2, 2732048, 2732053, 732040, 732061⟩
  | 1 => ⟨7, 1, 1, 1366023, 1366028, 366015, 366036⟩
  | 2 => ⟨8, 7, 2, 2732048, 2732053, 732040, 732061⟩
  | 3 => ⟨23, 8, 1, 1366023, 1366028, 366015, 366036⟩
  | 4 => ⟨31, 23, 2, 2732048, 2732053, 732040, 732061⟩
  | 5 => ⟨1, 31, 1, 1366023, 1366028, 366015, 366036⟩
  | 6 => ⟨32, 1, 2, 2732048, 2732053, 732040, 732061⟩
  | 7 => ⟨65, 32, 1, 1366023, 1366028, 366015, 366036⟩
  | 8 => ⟨13, 65, 2, 2732048, 2732053, 732040, 732061⟩
  | 9 => ⟨7, 13, 1, 1366023, 1366028, 366015, 366036⟩
  | 10 => ⟨20, 7, 2, 2732048, 2732053, 732040, 732061⟩
  | 11 => ⟨47, 20, 1, 1366023, 1366028, 366015, 366036⟩
  | 12 => ⟨67, 47, 2, 2732048, 2732053, 732040, 732061⟩
  | 13 => ⟨13, 67, 1, 1366023, 1366028, 366015, 366036⟩
  | 14 => ⟨80, 13, 2, 2732048, 2732053, 732040, 732061⟩
  | _ => ⟨5, 80, 1, 1366023, 1366028, 366015, 366036⟩
def small13 (n : ℕ) : SmallState := match n with
  | 1 => ⟨8, 1, 7, 1, 1, 1366023, 1366028⟩
  | 2 => ⟨9, 8, 8, 7, 2, 2732048, 2732053⟩
  | 3 => ⟨26, 9, 23, 8, 1, 1366023, 1366028⟩
  | 4 => ⟨35, 26, 31, 23, 2, 2732048, 2732053⟩
  | 5 => ⟨96, 35, 1, 31, 1, 1366023, 1366028⟩
  | 6 => ⟨131, 96, 32, 1, 2, 2732048, 2732053⟩
  | 7 => ⟨358, 131, 65, 32, 1, 1366023, 1366028⟩
  | 8 => ⟨489, 358, 13, 65, 2, 2732048, 2732053⟩
  | 9 => ⟨1336, 489, 7, 13, 1, 1366023, 1366028⟩
  | 10 => ⟨1825, 1336, 20, 7, 2, 2732048, 2732053⟩
  | 11 => ⟨4986, 1825, 47, 20, 1, 1366023, 1366028⟩
  | 12 => ⟨6811, 4986, 67, 47, 2, 2732048, 2732053⟩
  | 13 => ⟨18608, 6811, 13, 67, 1, 1366023, 1366028⟩
  | 14 => ⟨25419, 18608, 80, 13, 2, 2732048, 2732053⟩
  | 15 => ⟨69446, 25419, 5, 80, 1, 1366023, 1366028⟩
  | _ => default
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem state13_mod (s : ℕ) : state13 (s % 16) = state13 s := by simp [state13]
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem state13_succ_mod (s : ℕ) : state13 ((s % 16 + 1) % 16) = state13 (s + 1) := by
  have heq : ((s % 16 + 1) % 16) % 16 = (s + 1) % 16 := by omega
  simp only [state13, heq]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem state13_step_finite : ∀ s : Fin 16,
    let c := state13 s.val
    let z := state13 ((s.val + 1) % 16)
    ((z.b : ZMod 84), (z.bp : ZMod 84)) =
      ((c.digit : ZMod 84) * c.b + c.bp, (c.b : ZMod 84)) ∧
    z.rlo * (c.digit * den + c.rhi) ≤ den ^ 2 ∧
      den ^ 2 ≤ z.rhi * (c.digit * den + c.rlo) := by decide
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem large13_all (s : ℕ) : ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
    let c := state13 s
    LargeOK 13 84 c.b c.bp c.digit c.lo c.hi c.rlo c.rhi (2 * i.val) (2 * j.val) m.val := by
  have hs : s % 16 < 16 := Nat.mod_lt _ (by norm_num)
  generalize heq : s % 16 = t at hs
  unfold state13
  rw [heq]
  interval_cases t
  · exact fixed13_large_0
  · exact fixed13_large_1
  · exact fixed13_large_2
  · exact fixed13_large_3
  · exact fixed13_large_4
  · exact fixed13_large_5
  · exact fixed13_large_6
  · exact fixed13_large_7
  · exact fixed13_large_8
  · exact fixed13_large_9
  · exact fixed13_large_10
  · exact fixed13_large_11
  · exact fixed13_large_12
  · exact fixed13_large_13
  · exact fixed13_large_14
  · exact fixed13_large_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem small13_all (n : ℕ) (hn0 : 1 ≤ n) (hn1 : n < 16) :
    ∀ i : Fin 20, ∀ j : Fin 21, ∀ m : Fin 2,
      let c := small13 n
      SmallOK 13 84 c.q c.qp c.b c.bp c.digit c.lo c.hi (2 * i.val) (2 * j.val) m.val := by
  interval_cases n
  · exact fixed13_small_1
  · exact fixed13_small_2
  · exact fixed13_small_3
  · exact fixed13_small_4
  · exact fixed13_small_5
  · exact fixed13_small_6
  · exact fixed13_small_7
  · exact fixed13_small_8
  · exact fixed13_small_9
  · exact fixed13_small_10
  · exact fixed13_small_11
  · exact fixed13_small_12
  · exact fixed13_small_13
  · exact fixed13_small_14
  · exact fixed13_small_15
end D7BalancedCertificate

-- Component: BalancedFixedParameters-v29-extra.lean
namespace D7BalancedCF

noncomputable def elevenR : ℝ := 2 * Real.sqrt 6 / 3 - 1
noncomputable def fifteenR : ℝ := (Real.sqrt 3 - 1) / 2
noncomputable def elevenR0 : ℝ := (3 * elevenR + 3) / 8
noncomputable def elevenAlpha : ℝ := 1 / (6 + elevenR0)
noncomputable def fifteenAlpha : ℝ := 1 / (8 + 2 * fifteenR)

def elevenDigits (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then 6 else if j = 2 then 1 else
    if j % 4 = 2 then 2 else 1

def fifteenDigits (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then 8 else if j = 2 then 1 else
    if j % 2 = 1 then 2 else 1

noncomputable def elevenRatio (j : ℕ) : ℝ :=
  if j = 0 then elevenR0 else match j % 4 with
  | 0 => 3 * elevenR / 5
  | 1 => elevenR
  | 2 => (3 * elevenR + 1) / 5
  | _ => (3 * elevenR + 1) / 4

noncomputable def fifteenRatio (j : ℕ) : ℝ :=
  if j % 2 = 0 then 2 * fifteenR else fifteenR

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_r_facts :
    632993 / 1000000 < elevenR ∧ elevenR < 632994 / 1000000 ∧
      3 * elevenR ^ 2 + 6 * elevenR - 5 = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hs0 := Real.sqrt_nonneg (6 : ℝ)
  dsimp [elevenR]
  constructor
  · nlinarith
  constructor <;> nlinarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_r_facts :
    366025 / 1000000 < fifteenR ∧ fifteenR < 366026 / 1000000 ∧
      2 * fifteenR ^ 2 + 2 * fifteenR - 1 = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs0 := Real.sqrt_nonneg (3 : ℝ)
  dsimp [fifteenR]
  constructor
  · nlinarith
  constructor <;> nlinarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_r_irrational : Irrational elevenR := by
  have hs : ¬IsSquare (6 : ℕ) := by
    rintro ⟨x, hx⟩
    have hlo : 2 < x := by nlinarith
    have hhi : x < 3 := by nlinarith
    omega
  have hi := irrational_sqrt_natCast_iff.mpr hs
  have h := ((hi.mul_natCast (show (2 : ℕ) ≠ 0 by norm_num)).div_natCast
    (show (3 : ℕ) ≠ 0 by norm_num)).sub_natCast 1
  simpa only [elevenR, Nat.cast_ofNat, Nat.cast_one, mul_comm] using h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_r_irrational : Irrational fifteenR := by
  have hi := Nat.Prime.irrational_sqrt (show Nat.Prime 3 by norm_num)
  simpa only [fifteenR, Nat.cast_ofNat, Nat.cast_one] using
    (hi.sub_natCast 1).div_natCast (show (2 : ℕ) ≠ 0 by norm_num)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_irrational : Irrational elevenAlpha := by
  have hr0 : Irrational elevenR0 := by
    have h := ((eleven_r_irrational.mul_natCast (show (3 : ℕ) ≠ 0 by norm_num)).add_natCast 3).div_natCast
      (show (8 : ℕ) ≠ 0 by norm_num)
    simpa only [elevenR0, Nat.cast_ofNat, mul_comm] using h
  simpa only [elevenAlpha, one_div, Nat.cast_ofNat] using (hr0.natCast_add 6).inv

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_irrational : Irrational fifteenAlpha := by
  have hr0 : Irrational (2 * fifteenR) := by
    simpa only [Nat.cast_ofNat, mul_comm] using
      fifteen_r_irrational.mul_natCast (show (2 : ℕ) ≠ 0 by norm_num)
  simpa only [fifteenAlpha, one_div, Nat.cast_ofNat] using (hr0.natCast_add 8).inv

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_parameter_facts :
    0 < elevenAlpha ∧ elevenAlpha < 1 / 3 ∧ (6 + elevenR0) * elevenAlpha = 1 := by
  obtain ⟨hr0, hr1, hpoly⟩ := eleven_r_facts
  have hr : 0 < elevenR0 := by dsimp [elevenR0]; linarith
  have hd : 0 < 6 + elevenR0 := by linarith
  have ha0 : 0 < elevenAlpha := one_div_pos.mpr hd
  have hrel : (6 + elevenR0) * elevenAlpha = 1 := mul_one_div_cancel (ne_of_gt hd)
  have hprod := mul_pos hr ha0
  exact ⟨ha0, by nlinarith, hrel⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_parameter_facts :
    0 < fifteenAlpha ∧ fifteenAlpha < 1 / 3 ∧ (8 + 2 * fifteenR) * fifteenAlpha = 1 := by
  obtain ⟨hr0, hr1, hpoly⟩ := fifteen_r_facts
  have hr : 0 < fifteenR := by linarith
  have hd : 0 < 8 + 2 * fifteenR := by linarith
  have ha0 : 0 < fifteenAlpha := one_div_pos.mpr hd
  have hrel : (8 + 2 * fifteenR) * fifteenAlpha = 1 := mul_one_div_cancel (ne_of_gt hd)
  have hprod := mul_pos hr ha0
  exact ⟨ha0, by nlinarith, hrel⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_digits_positive : ∀ j, 1 ≤ j → 1 ≤ elevenDigits j := by
  intro j hj
  simp only [elevenDigits]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_digits_positive : ∀ j, 1 ≤ j → 1 ≤ fifteenDigits j := by
  intro j hj
  simp only [fifteenDigits]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_digits_le_two {j : ℕ} (hj : 2 ≤ j) : elevenDigits j ≤ 2 := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : j ≠ 1 := by omega
  simp only [elevenDigits, if_neg hj0, if_neg hj1]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_digits_le_two {j : ℕ} (hj : 2 ≤ j) : fifteenDigits j ≤ 2 := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : j ≠ 1 := by omega
  simp only [fifteenDigits, if_neg hj0, if_neg hj1]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_ratio_algebra (j : ℕ) (hj : 1 ≤ j) :
    1 - (elevenDigits (j + 1) : ℝ) * elevenRatio (j - 1) =
      elevenRatio (j - 1) * elevenRatio j := by
  obtain ⟨hr0, hr1, hpoly⟩ := eleven_r_facts
  by_cases hj1 : j = 1
  · subst j
    norm_num [elevenDigits, elevenRatio, elevenR0]
    nlinarith only [hpoly]
  · have hj2 : 2 ≤ j := by omega
    have hj0 : j ≠ 0 := by omega
    have hprev0 : j - 1 ≠ 0 := by omega
    have hnext0 : j + 1 ≠ 0 := by omega
    have hnext1 : j + 1 ≠ 1 := by omega
    have hnext2 : j + 1 ≠ 2 := by omega
    have hp : (j - 1) % 4 = (j % 4 + 3) % 4 := by omega
    have hn : (j + 1) % 4 = (j % 4 + 1) % 4 := by omega
    generalize heq : j % 4 = s at hp hn ⊢
    have hs : s < 4 := by omega
    interval_cases s
    all_goals
      norm_num at hp hn
      norm_num [elevenDigits, elevenRatio, hj0, hprev0, hnext0, hnext1, hnext2, heq, hp, hn]
      nlinarith only [hpoly]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_ratio_algebra (j : ℕ) (hj : 1 ≤ j) :
    1 - (fifteenDigits (j + 1) : ℝ) * fifteenRatio (j - 1) =
      fifteenRatio (j - 1) * fifteenRatio j := by
  obtain ⟨hr0, hr1, hpoly⟩ := fifteen_r_facts
  by_cases hj1 : j = 1
  · subst j
    norm_num [fifteenDigits, fifteenRatio]
    nlinarith only [hpoly]
  · have hj2 : 2 ≤ j := by omega
    have hj0 : j ≠ 0 := by omega
    have hnext0 : j + 1 ≠ 0 := by omega
    have hnext1 : j + 1 ≠ 1 := by omega
    have hnext2 : j + 1 ≠ 2 := by omega
    have hp : (j - 1) % 2 = (j % 2 + 1) % 2 := by omega
    have hn : (j + 1) % 2 = (j % 2 + 1) % 2 := by omega
    generalize heq : j % 2 = s at hp hn ⊢
    have hs : s < 2 := by omega
    interval_cases s
    all_goals
      norm_num at hp hn
      norm_num [fifteenDigits, fifteenRatio, hnext0, hnext1, hnext2, hj0, heq, hp, hn]
      nlinarith only [hpoly]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_ratio_bounds (j : ℕ) : 0 < elevenRatio j ∧ elevenRatio j ≤ 4 / 5 := by
  obtain ⟨hr0, hr1, hpoly⟩ := eleven_r_facts
  unfold elevenRatio
  split_ifs
  · dsimp [elevenR0]
    constructor <;> linarith
  · split <;> constructor <;> linarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_ratio_bounds (j : ℕ) : 0 < fifteenRatio j ∧ fifteenRatio j ≤ 4 / 5 := by
  obtain ⟨hr0, hr1, hpoly⟩ := fifteen_r_facts
  unfold fifteenRatio
  split_ifs <;> constructor <;> linarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_error_scales : ErrorScales elevenDigits elevenAlpha := by
  apply scales_of_ratio_algebra elevenDigits elevenAlpha elevenRatio (4 / 5) eleven_parameter_facts.1
  · simpa [elevenDigits, elevenRatio] using eleven_parameter_facts.2.2
  · exact eleven_ratio_algebra
  · exact eleven_ratio_bounds
  · norm_num

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_error_scales : ErrorScales fifteenDigits fifteenAlpha := by
  apply scales_of_ratio_algebra fifteenDigits fifteenAlpha fifteenRatio (4 / 5) fifteen_parameter_facts.1
  · simpa [fifteenDigits, fifteenRatio] using fifteen_parameter_facts.2.2
  · exact fifteen_ratio_algebra
  · exact fifteen_ratio_bounds
  · norm_num

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_eta_step :
    ∀ j, eta elevenDigits elevenAlpha (j + 1) = elevenRatio j * eta elevenDigits elevenAlpha j := by
  apply eta_step_of_algebra
  · simpa [elevenDigits, elevenRatio] using eleven_parameter_facts.2.2
  · exact eleven_ratio_algebra

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_eta_step :
    ∀ j, eta fifteenDigits fifteenAlpha (j + 1) = fifteenRatio j * eta fifteenDigits fifteenAlpha j := by
  apply eta_step_of_algebra
  · simpa [fifteenDigits, fifteenRatio] using fifteen_parameter_facts.2.2
  · exact fifteen_ratio_algebra

end D7BalancedCF

-- Component: BalancedFixedPrefix-v50-extra.lean
namespace D7BalancedCF
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_0 : convPQ elevenDigits 0 = (0, 1, 1, 0) := rfl
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_0 : convP elevenDigits 0 = 0 :=
  congrArg (Prod.fst) eleven_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_0 : convQ elevenDigits 0 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_0 : convPPrev elevenDigits 0 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_0 : convQPrev elevenDigits 0 = 0 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_1 : convPQ elevenDigits 1 = (1, 6, 0, 1) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (6 * t.1 + t.2.2.1, 6 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_1 : convP elevenDigits 1 = 1 :=
  congrArg (Prod.fst) eleven_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_1 : convQ elevenDigits 1 = 6 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_1 : convPPrev elevenDigits 1 = 0 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_1 : convQPrev elevenDigits 1 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_2 : convPQ elevenDigits 2 = (1, 7, 1, 6) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_2 : convP elevenDigits 2 = 1 :=
  congrArg (Prod.fst) eleven_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_2 : convQ elevenDigits 2 = 7 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_2 : convPPrev elevenDigits 2 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_2 : convQPrev elevenDigits 2 = 6 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_3 : convPQ elevenDigits 3 = (2, 13, 1, 7) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_3 : convP elevenDigits 3 = 2 :=
  congrArg (Prod.fst) eleven_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_3 : convQ elevenDigits 3 = 13 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_3 : convPPrev elevenDigits 3 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_3 : convQPrev elevenDigits 3 = 7 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_4 : convPQ elevenDigits 4 = (3, 20, 2, 13) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_4 : convP elevenDigits 4 = 3 :=
  congrArg (Prod.fst) eleven_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_4 : convQ elevenDigits 4 = 20 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_4 : convPPrev elevenDigits 4 = 2 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_4 : convQPrev elevenDigits 4 = 13 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_5 : convPQ elevenDigits 5 = (5, 33, 3, 20) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_5 : convP elevenDigits 5 = 5 :=
  congrArg (Prod.fst) eleven_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_5 : convQ elevenDigits 5 = 33 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_5 : convPPrev elevenDigits 5 = 3 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_5 : convQPrev elevenDigits 5 = 20 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_6 : convPQ elevenDigits 6 = (13, 86, 5, 33) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_6 : convP elevenDigits 6 = 13 :=
  congrArg (Prod.fst) eleven_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_6 : convQ elevenDigits 6 = 86 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_6 : convPPrev elevenDigits 6 = 5 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_6 : convQPrev elevenDigits 6 = 33 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_7 : convPQ elevenDigits 7 = (18, 119, 13, 86) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_7 : convP elevenDigits 7 = 18 :=
  congrArg (Prod.fst) eleven_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_7 : convQ elevenDigits 7 = 119 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_7 : convPPrev elevenDigits 7 = 13 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_7 : convQPrev elevenDigits 7 = 86 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_8 : convPQ elevenDigits 8 = (31, 205, 18, 119) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_8 : convP elevenDigits 8 = 31 :=
  congrArg (Prod.fst) eleven_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_8 : convQ elevenDigits 8 = 205 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_8 : convPPrev elevenDigits 8 = 18 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_8 : convQPrev elevenDigits 8 = 119 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_9 : convPQ elevenDigits 9 = (49, 324, 31, 205) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_9 : convP elevenDigits 9 = 49 :=
  congrArg (Prod.fst) eleven_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_9 : convQ elevenDigits 9 = 324 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_9 : convPPrev elevenDigits 9 = 31 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_9 : convQPrev elevenDigits 9 = 205 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_10 : convPQ elevenDigits 10 = (129, 853, 49, 324) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_10 : convP elevenDigits 10 = 129 :=
  congrArg (Prod.fst) eleven_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_10 : convQ elevenDigits 10 = 853 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_10 : convPPrev elevenDigits 10 = 49 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_10 : convQPrev elevenDigits 10 = 324 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_11 : convPQ elevenDigits 11 = (178, 1177, 129, 853) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_11 : convP elevenDigits 11 = 178 :=
  congrArg (Prod.fst) eleven_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_11 : convQ elevenDigits 11 = 1177 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_11 : convPPrev elevenDigits 11 = 129 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_11 : convQPrev elevenDigits 11 = 853 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_12 : convPQ elevenDigits 12 = (307, 2030, 178, 1177) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_12 : convP elevenDigits 12 = 307 :=
  congrArg (Prod.fst) eleven_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_12 : convQ elevenDigits 12 = 2030 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_12 : convPPrev elevenDigits 12 = 178 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_12 : convQPrev elevenDigits 12 = 1177 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_13 : convPQ elevenDigits 13 = (485, 3207, 307, 2030) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_13 : convP elevenDigits 13 = 485 :=
  congrArg (Prod.fst) eleven_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_13 : convQ elevenDigits 13 = 3207 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_13 : convPPrev elevenDigits 13 = 307 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_13 : convQPrev elevenDigits 13 = 2030 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_14 : convPQ elevenDigits 14 = (1277, 8444, 485, 3207) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_14 : convP elevenDigits 14 = 1277 :=
  congrArg (Prod.fst) eleven_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_14 : convQ elevenDigits 14 = 8444 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_14 : convPPrev elevenDigits 14 = 485 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_14 : convQPrev elevenDigits 14 = 3207 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_15 : convPQ elevenDigits 15 = (1762, 11651, 1277, 8444) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_15 : convP elevenDigits 15 = 1762 :=
  congrArg (Prod.fst) eleven_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_15 : convQ elevenDigits 15 = 11651 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_15 : convPPrev elevenDigits 15 = 1277 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_15 : convQPrev elevenDigits 15 = 8444 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_conv_16 : convPQ elevenDigits 16 = (3039, 20095, 1762, 11651) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) eleven_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convP_16 : convP elevenDigits 16 = 3039 :=
  congrArg (Prod.fst) eleven_conv_16
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQ_16 : convQ elevenDigits 16 = 20095 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) eleven_conv_16
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convPPrev_16 : convPPrev elevenDigits 16 = 1762 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) eleven_conv_16
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_convQPrev_16 : convQPrev elevenDigits 16 = 11651 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) eleven_conv_16
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_0 : convPQ fifteenDigits 0 = (0, 1, 1, 0) := rfl
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_0 : convP fifteenDigits 0 = 0 :=
  congrArg (Prod.fst) fifteen_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_0 : convQ fifteenDigits 0 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_0 : convPPrev fifteenDigits 0 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_0 : convQPrev fifteenDigits 0 = 0 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_1 : convPQ fifteenDigits 1 = (1, 8, 0, 1) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (8 * t.1 + t.2.2.1, 8 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_0
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_1 : convP fifteenDigits 1 = 1 :=
  congrArg (Prod.fst) fifteen_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_1 : convQ fifteenDigits 1 = 8 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_1 : convPPrev fifteenDigits 1 = 0 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_1 : convQPrev fifteenDigits 1 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_2 : convPQ fifteenDigits 2 = (1, 9, 1, 8) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_2 : convP fifteenDigits 2 = 1 :=
  congrArg (Prod.fst) fifteen_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_2 : convQ fifteenDigits 2 = 9 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_2 : convPPrev fifteenDigits 2 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_2 : convQPrev fifteenDigits 2 = 8 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_3 : convPQ fifteenDigits 3 = (3, 26, 1, 9) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_3 : convP fifteenDigits 3 = 3 :=
  congrArg (Prod.fst) fifteen_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_3 : convQ fifteenDigits 3 = 26 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_3 : convPPrev fifteenDigits 3 = 1 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_3 : convQPrev fifteenDigits 3 = 9 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_4 : convPQ fifteenDigits 4 = (4, 35, 3, 26) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_4 : convP fifteenDigits 4 = 4 :=
  congrArg (Prod.fst) fifteen_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_4 : convQ fifteenDigits 4 = 35 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_4 : convPPrev fifteenDigits 4 = 3 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_4 : convQPrev fifteenDigits 4 = 26 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_5 : convPQ fifteenDigits 5 = (11, 96, 4, 35) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_4
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_5 : convP fifteenDigits 5 = 11 :=
  congrArg (Prod.fst) fifteen_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_5 : convQ fifteenDigits 5 = 96 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_5 : convPPrev fifteenDigits 5 = 4 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_5 : convQPrev fifteenDigits 5 = 35 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_6 : convPQ fifteenDigits 6 = (15, 131, 11, 96) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_5
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_6 : convP fifteenDigits 6 = 15 :=
  congrArg (Prod.fst) fifteen_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_6 : convQ fifteenDigits 6 = 131 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_6 : convPPrev fifteenDigits 6 = 11 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_6 : convQPrev fifteenDigits 6 = 96 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_7 : convPQ fifteenDigits 7 = (41, 358, 15, 131) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_6
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_7 : convP fifteenDigits 7 = 41 :=
  congrArg (Prod.fst) fifteen_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_7 : convQ fifteenDigits 7 = 358 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_7 : convPPrev fifteenDigits 7 = 15 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_7 : convQPrev fifteenDigits 7 = 131 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_8 : convPQ fifteenDigits 8 = (56, 489, 41, 358) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_7
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_8 : convP fifteenDigits 8 = 56 :=
  congrArg (Prod.fst) fifteen_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_8 : convQ fifteenDigits 8 = 489 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_8 : convPPrev fifteenDigits 8 = 41 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_8 : convQPrev fifteenDigits 8 = 358 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_9 : convPQ fifteenDigits 9 = (153, 1336, 56, 489) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_8
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_9 : convP fifteenDigits 9 = 153 :=
  congrArg (Prod.fst) fifteen_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_9 : convQ fifteenDigits 9 = 1336 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_9 : convPPrev fifteenDigits 9 = 56 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_9 : convQPrev fifteenDigits 9 = 489 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_10 : convPQ fifteenDigits 10 = (209, 1825, 153, 1336) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_9
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_10 : convP fifteenDigits 10 = 209 :=
  congrArg (Prod.fst) fifteen_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_10 : convQ fifteenDigits 10 = 1825 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_10 : convPPrev fifteenDigits 10 = 153 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_10 : convQPrev fifteenDigits 10 = 1336 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_11 : convPQ fifteenDigits 11 = (571, 4986, 209, 1825) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_10
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_11 : convP fifteenDigits 11 = 571 :=
  congrArg (Prod.fst) fifteen_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_11 : convQ fifteenDigits 11 = 4986 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_11 : convPPrev fifteenDigits 11 = 209 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_11 : convQPrev fifteenDigits 11 = 1825 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_12 : convPQ fifteenDigits 12 = (780, 6811, 571, 4986) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_11
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_12 : convP fifteenDigits 12 = 780 :=
  congrArg (Prod.fst) fifteen_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_12 : convQ fifteenDigits 12 = 6811 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_12 : convPPrev fifteenDigits 12 = 571 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_12 : convQPrev fifteenDigits 12 = 4986 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_13 : convPQ fifteenDigits 13 = (2131, 18608, 780, 6811) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_12
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_13 : convP fifteenDigits 13 = 2131 :=
  congrArg (Prod.fst) fifteen_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_13 : convQ fifteenDigits 13 = 18608 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_13 : convPPrev fifteenDigits 13 = 780 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_13 : convQPrev fifteenDigits 13 = 6811 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_14 : convPQ fifteenDigits 14 = (2911, 25419, 2131, 18608) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_13
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_14 : convP fifteenDigits 14 = 2911 :=
  congrArg (Prod.fst) fifteen_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_14 : convQ fifteenDigits 14 = 25419 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_14 : convPPrev fifteenDigits 14 = 2131 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_14 : convQPrev fifteenDigits 14 = 18608 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_15 : convPQ fifteenDigits 15 = (7953, 69446, 2911, 25419) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (2 * t.1 + t.2.2.1, 2 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_14
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_15 : convP fifteenDigits 15 = 7953 :=
  congrArg (Prod.fst) fifteen_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_15 : convQ fifteenDigits 15 = 69446 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_15 : convPPrev fifteenDigits 15 = 2911 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_15 : convQPrev fifteenDigits 15 = 25419 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_conv_16 : convPQ fifteenDigits 16 = (10864, 94865, 7953, 69446) := by
  exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ =>
    (1 * t.1 + t.2.2.1, 1 * t.2.1 + t.2.2.2, t.1, t.2.1)) fifteen_conv_15
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convP_16 : convP fifteenDigits 16 = 10864 :=
  congrArg (Prod.fst) fifteen_conv_16
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQ_16 : convQ fifteenDigits 16 = 94865 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) fifteen_conv_16
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convPPrev_16 : convPPrev fifteenDigits 16 = 7953 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) fifteen_conv_16
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_convQPrev_16 : convQPrev fifteenDigits 16 = 69446 :=
  congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) fifteen_conv_16
end D7BalancedCF

-- Component: BalancedFixedInfinite-v31-extra.lean
namespace D7BalancedCF

open D7BalancedCertificate

def Bdata (a : ℕ → ℕ) (n : ℕ) : ℤ := (convQ a n : ℤ) - convP a n

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem Bdata_recurrence (a : ℕ → ℕ) (n : ℕ) :
    Bdata a (n + 2) = (a (n + 2) : ℤ) * Bdata a (n + 1) + Bdata a n := by
  unfold Bdata
  rw [convQ_succ, convP_succ, convQPrev_succ, convPPrev_succ]
  push_cast
  ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem Bdata_prev (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (convQPrev a n : ℤ) - convPPrev a n = Bdata a (n - 1) := by
  cases n with
  | zero => omega
  | succ n => rfl

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem Bdata_mod_condition (M k l m b bp : ℕ) (B Bp : ℤ)
    (hB : (M : ℤ) ∣ (k : ℤ) * B + (l : ℤ) * ((m : ℤ) * B + Bp))
    (hcur : (B : ZMod M) = b) (hprev : (Bp : ZMod M) = bp) :
    ((k + m * l) * b + l * bp) % M = 0 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hB
  push_cast at hz
  have hz' : (((k + m * l) * b + l * bp : ℕ) : ZMod M) = 0 := by
    push_cast
    rw [← hcur, ← hprev]
    linear_combination hz
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ M).mp hz')

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_state_digit (s : ℕ) : elevenDigits (s + 17) = (state9 s).digit := by
  have hperiod : elevenDigits (s + 17) = elevenDigits (s % 32 + 17) := by
    have hp : (s + 17) % 4 = (s % 32 + 17) % 4 := by omega
    simp only [elevenDigits]
    split_ifs <;> omega
  have hfinite : ∀ t : Fin 32, elevenDigits (t.val + 17) = (state9 t.val).digit := by decide
  rw [hperiod]
  simpa only [state9_mod] using hfinite ⟨s % 32, Nat.mod_lt _ (by norm_num)⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_state_step (s : ℕ) :
    (( (state9 (s + 1)).b : ZMod 40), ((state9 (s + 1)).bp : ZMod 40)) =
      (((state9 s).digit : ZMod 40) * (state9 s).b + (state9 s).bp,
        ((state9 s).b : ZMod 40)) ∧
    (state9 (s + 1)).rlo * ((state9 s).digit * den + (state9 s).rhi) ≤ den ^ 2 ∧
      den ^ 2 ≤ (state9 (s + 1)).rhi * ((state9 s).digit * den + (state9 s).rlo) := by
  have ht := state9_step_finite ⟨s % 32, Nat.mod_lt _ (by norm_num)⟩
  dsimp only at ht
  simp only [state9_succ_mod] at ht
  simpa only [state9_mod] using ht

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_B_state (s : ℕ) :
    ((Bdata elevenDigits (s + 16) : ZMod 40), (Bdata elevenDigits (s + 15) : ZMod 40)) =
      (((state9 s).b : ZMod 40), ((state9 s).bp : ZMod 40)) := by
  induction s with
  | zero => simp only [Bdata, eleven_convP_15, eleven_convQ_15, eleven_convPPrev_15, eleven_convQPrev_15, eleven_convP_16, eleven_convQ_16, eleven_convPPrev_16, eleven_convQPrev_16] <;> decide
  | succ s ih =>
    have hrec := congrArg (fun z : ℤ => (z : ZMod 40)) (Bdata_recurrence elevenDigits (s + 15))
    push_cast at hrec
    have hfst := congrArg Prod.fst ih
    have hsnd := congrArg Prod.snd ih
    simp only [Prod.fst, Prod.snd] at hfst hsnd
    rw [eleven_state_digit, hfst, hsnd] at hrec
    have hstep := (eleven_state_step s).1
    apply Prod.ext
    · have ht := congrArg Prod.fst hstep
      simp only [Prod.fst] at ht
      exact hrec.trans ht.symm
    · have ht := congrArg Prod.snd hstep
      simp only [Prod.snd] at ht
      exact hfst.trans ht.symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_rho_state (s : ℕ) :
    (state9 s).rlo * convQ elevenDigits (s + 16) ≤ den * convQPrev elevenDigits (s + 16) ∧
      den * convQPrev elevenDigits (s + 16) ≤ (state9 s).rhi * convQ elevenDigits (s + 16) := by
  induction s with
  | zero => simp only [Nat.zero_add, Bdata, eleven_convP_15, eleven_convQ_15, eleven_convPPrev_15, eleven_convQPrev_15, eleven_convP_16, eleven_convQ_16, eleven_convPPrev_16, eleven_convQPrev_16] <;> decide
  | succ s ih =>
    have hstep := (eleven_state_step s).2
    have h := rho_interval_step (convQ elevenDigits (s + 16)) (convQPrev elevenDigits (s + 16))
      (state9 s).digit (state9 s).rlo (state9 s).rhi
      (state9 (s + 1)).rlo (state9 (s + 1)).rhi ih.1 ih.2 hstep.1 hstep.2
    have hQ : convQ elevenDigits (s + 17) = (state9 s).digit * convQ elevenDigits (s + 16) +
        convQPrev elevenDigits (s + 16) := by rw [convQ_succ, eleven_state_digit]
    have hP : convQPrev elevenDigits (s + 17) = convQ elevenDigits (s + 16) := rfl
    change (state9 (s + 1)).rlo * convQ elevenDigits (s + 17) ≤ den * convQPrev elevenDigits (s + 17) ∧
      den * convQPrev elevenDigits (s + 17) ≤ (state9 (s + 1)).rhi * convQ elevenDigits (s + 17)
    rw [hQ, hP]
    exact h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_small_data : ∀ i : Fin 15,
    let n := i.val + 1
    let c := small9 n
    convQ elevenDigits n = c.q ∧ convQPrev elevenDigits n = c.qp ∧
      (Bdata elevenDigits n : ZMod 40) = c.b ∧ (Bdata elevenDigits (n - 1) : ZMod 40) = c.bp ∧
        elevenDigits (n + 1) = c.digit := by
  intro i
  fin_cases i <;> simp only [Bdata, eleven_convP_0, eleven_convQ_0, eleven_convPPrev_0, eleven_convQPrev_0, eleven_convP_1, eleven_convQ_1, eleven_convPPrev_1, eleven_convQPrev_1, eleven_convP_2, eleven_convQ_2, eleven_convPPrev_2, eleven_convQPrev_2, eleven_convP_3, eleven_convQ_3, eleven_convPPrev_3, eleven_convQPrev_3, eleven_convP_4, eleven_convQ_4, eleven_convPPrev_4, eleven_convQPrev_4, eleven_convP_5, eleven_convQ_5, eleven_convPPrev_5, eleven_convQPrev_5, eleven_convP_6, eleven_convQ_6, eleven_convPPrev_6, eleven_convQPrev_6, eleven_convP_7, eleven_convQ_7, eleven_convPPrev_7, eleven_convQPrev_7, eleven_convP_8, eleven_convQ_8, eleven_convPPrev_8, eleven_convQPrev_8, eleven_convP_9, eleven_convQ_9, eleven_convPPrev_9, eleven_convQPrev_9, eleven_convP_10, eleven_convQ_10, eleven_convPPrev_10, eleven_convQPrev_10, eleven_convP_11, eleven_convQ_11, eleven_convPPrev_11, eleven_convQPrev_11, eleven_convP_12, eleven_convQ_12, eleven_convPPrev_12, eleven_convQPrev_12, eleven_convP_13, eleven_convQ_13, eleven_convPPrev_13, eleven_convQPrev_13, eleven_convP_14, eleven_convQ_14, eleven_convPPrev_14, eleven_convQPrev_14, eleven_convP_15, eleven_convQ_15, eleven_convPPrev_15, eleven_convQPrev_15, eleven_convP_16, eleven_convQ_16, eleven_convPPrev_16, eleven_convQPrev_16] <;> decide

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_complete_quotient {n : ℕ} (hn : 1 ≤ n) :
    eta elevenDigits elevenAlpha (n - 1) / eta elevenDigits elevenAlpha n =
      (elevenDigits (n + 1) : ℝ) + elevenRatio n :=
  complete_quotient_of_step eleven_eta_step hn (eleven_error_scales.positive n)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_small_T (n : ℕ) (hn : 1 ≤ n) (hn16 : n < 16) :
    ((small9 n).lo : ℝ) ≤ (den : ℝ) * (eta elevenDigits elevenAlpha (n - 1) / eta elevenDigits elevenAlpha n) ∧
      (den : ℝ) * (eta elevenDigits elevenAlpha (n - 1) / eta elevenDigits elevenAlpha n) ≤ (small9 n).hi := by
  rw [eleven_complete_quotient hn]
  obtain ⟨hr0, hr1, hpoly⟩ := eleven_r_facts
  interval_cases n
  all_goals
    norm_num [small9, elevenDigits, elevenRatio, den]
    constructor <;> linarith only [hr0, hr1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_large_T_finite (s : Fin 32) :
    ((state9 s.val).lo : ℝ) ≤ (den : ℝ) * ((elevenDigits (s.val + 17) : ℝ) + elevenRatio (s.val + 16)) ∧
      (den : ℝ) * ((elevenDigits (s.val + 17) : ℝ) + elevenRatio (s.val + 16)) ≤ (state9 s.val).hi := by
  obtain ⟨hr0, hr1, hpoly⟩ := eleven_r_facts
  fin_cases s
  all_goals
    norm_num [state9, elevenDigits, elevenRatio, den]
    constructor <;> linarith only [hr0, hr1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_large_T (s : ℕ) :
    ((state9 s).lo : ℝ) ≤ (den : ℝ) * (eta elevenDigits elevenAlpha (s + 16 - 1) / eta elevenDigits elevenAlpha (s + 16)) ∧
      (den : ℝ) * (eta elevenDigits elevenAlpha (s + 16 - 1) / eta elevenDigits elevenAlpha (s + 16)) ≤ (state9 s).hi := by
  have hperiodD : elevenDigits (s + 17) = elevenDigits (s % 32 + 17) := by
    have hp : (s + 17) % 4 = (s % 32 + 17) % 4 := by omega
    simp only [elevenDigits]
    split_ifs <;> omega
  have hperiodR : elevenRatio (s + 16) = elevenRatio (s % 32 + 16) := by
    have hp : (s + 16) % 4 = (s % 32 + 16) % 4 := by omega
    have h0 : s + 16 ≠ 0 := by omega
    have h1 : s % 32 + 16 ≠ 0 := by omega
    simp only [elevenRatio, if_neg h0, if_neg h1, hp]
  rw [eleven_complete_quotient (by omega), hperiodD, hperiodR]
  simpa only [state9_mod] using eleven_large_T_finite ⟨s % 32, Nat.mod_lt _ (by norm_num)⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_state_digit (s : ℕ) : fifteenDigits (s + 17) = (state13 s).digit := by
  have hperiod : fifteenDigits (s + 17) = fifteenDigits (s % 16 + 17) := by
    have hp : (s + 17) % 2 = (s % 16 + 17) % 2 := by omega
    simp only [fifteenDigits]
    split_ifs <;> omega
  have hfinite : ∀ t : Fin 16, fifteenDigits (t.val + 17) = (state13 t.val).digit := by decide
  rw [hperiod]
  simpa only [state13_mod] using hfinite ⟨s % 16, Nat.mod_lt _ (by norm_num)⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_state_step (s : ℕ) :
    (( (state13 (s + 1)).b : ZMod 84), ((state13 (s + 1)).bp : ZMod 84)) =
      (((state13 s).digit : ZMod 84) * (state13 s).b + (state13 s).bp,
        ((state13 s).b : ZMod 84)) ∧
    (state13 (s + 1)).rlo * ((state13 s).digit * den + (state13 s).rhi) ≤ den ^ 2 ∧
      den ^ 2 ≤ (state13 (s + 1)).rhi * ((state13 s).digit * den + (state13 s).rlo) := by
  have ht := state13_step_finite ⟨s % 16, Nat.mod_lt _ (by norm_num)⟩
  dsimp only at ht
  simp only [state13_succ_mod] at ht
  simpa only [state13_mod] using ht

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_B_state (s : ℕ) :
    ((Bdata fifteenDigits (s + 16) : ZMod 84), (Bdata fifteenDigits (s + 15) : ZMod 84)) =
      (((state13 s).b : ZMod 84), ((state13 s).bp : ZMod 84)) := by
  induction s with
  | zero => simp only [Bdata, fifteen_convP_15, fifteen_convQ_15, fifteen_convPPrev_15, fifteen_convQPrev_15, fifteen_convP_16, fifteen_convQ_16, fifteen_convPPrev_16, fifteen_convQPrev_16] <;> decide
  | succ s ih =>
    have hrec := congrArg (fun z : ℤ => (z : ZMod 84)) (Bdata_recurrence fifteenDigits (s + 15))
    push_cast at hrec
    have hfst := congrArg Prod.fst ih
    have hsnd := congrArg Prod.snd ih
    simp only [Prod.fst, Prod.snd] at hfst hsnd
    rw [fifteen_state_digit, hfst, hsnd] at hrec
    have hstep := (fifteen_state_step s).1
    apply Prod.ext
    · have ht := congrArg Prod.fst hstep
      simp only [Prod.fst] at ht
      exact hrec.trans ht.symm
    · have ht := congrArg Prod.snd hstep
      simp only [Prod.snd] at ht
      exact hfst.trans ht.symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_rho_state (s : ℕ) :
    (state13 s).rlo * convQ fifteenDigits (s + 16) ≤ den * convQPrev fifteenDigits (s + 16) ∧
      den * convQPrev fifteenDigits (s + 16) ≤ (state13 s).rhi * convQ fifteenDigits (s + 16) := by
  induction s with
  | zero => simp only [Nat.zero_add, Bdata, fifteen_convP_15, fifteen_convQ_15, fifteen_convPPrev_15, fifteen_convQPrev_15, fifteen_convP_16, fifteen_convQ_16, fifteen_convPPrev_16, fifteen_convQPrev_16] <;> decide
  | succ s ih =>
    have hstep := (fifteen_state_step s).2
    have h := rho_interval_step (convQ fifteenDigits (s + 16)) (convQPrev fifteenDigits (s + 16))
      (state13 s).digit (state13 s).rlo (state13 s).rhi
      (state13 (s + 1)).rlo (state13 (s + 1)).rhi ih.1 ih.2 hstep.1 hstep.2
    have hQ : convQ fifteenDigits (s + 17) = (state13 s).digit * convQ fifteenDigits (s + 16) +
        convQPrev fifteenDigits (s + 16) := by rw [convQ_succ, fifteen_state_digit]
    have hP : convQPrev fifteenDigits (s + 17) = convQ fifteenDigits (s + 16) := rfl
    change (state13 (s + 1)).rlo * convQ fifteenDigits (s + 17) ≤ den * convQPrev fifteenDigits (s + 17) ∧
      den * convQPrev fifteenDigits (s + 17) ≤ (state13 (s + 1)).rhi * convQ fifteenDigits (s + 17)
    rw [hQ, hP]
    exact h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_small_data : ∀ i : Fin 15,
    let n := i.val + 1
    let c := small13 n
    convQ fifteenDigits n = c.q ∧ convQPrev fifteenDigits n = c.qp ∧
      (Bdata fifteenDigits n : ZMod 84) = c.b ∧ (Bdata fifteenDigits (n - 1) : ZMod 84) = c.bp ∧
        fifteenDigits (n + 1) = c.digit := by
  intro i
  fin_cases i <;> simp only [Bdata, fifteen_convP_0, fifteen_convQ_0, fifteen_convPPrev_0, fifteen_convQPrev_0, fifteen_convP_1, fifteen_convQ_1, fifteen_convPPrev_1, fifteen_convQPrev_1, fifteen_convP_2, fifteen_convQ_2, fifteen_convPPrev_2, fifteen_convQPrev_2, fifteen_convP_3, fifteen_convQ_3, fifteen_convPPrev_3, fifteen_convQPrev_3, fifteen_convP_4, fifteen_convQ_4, fifteen_convPPrev_4, fifteen_convQPrev_4, fifteen_convP_5, fifteen_convQ_5, fifteen_convPPrev_5, fifteen_convQPrev_5, fifteen_convP_6, fifteen_convQ_6, fifteen_convPPrev_6, fifteen_convQPrev_6, fifteen_convP_7, fifteen_convQ_7, fifteen_convPPrev_7, fifteen_convQPrev_7, fifteen_convP_8, fifteen_convQ_8, fifteen_convPPrev_8, fifteen_convQPrev_8, fifteen_convP_9, fifteen_convQ_9, fifteen_convPPrev_9, fifteen_convQPrev_9, fifteen_convP_10, fifteen_convQ_10, fifteen_convPPrev_10, fifteen_convQPrev_10, fifteen_convP_11, fifteen_convQ_11, fifteen_convPPrev_11, fifteen_convQPrev_11, fifteen_convP_12, fifteen_convQ_12, fifteen_convPPrev_12, fifteen_convQPrev_12, fifteen_convP_13, fifteen_convQ_13, fifteen_convPPrev_13, fifteen_convQPrev_13, fifteen_convP_14, fifteen_convQ_14, fifteen_convPPrev_14, fifteen_convQPrev_14, fifteen_convP_15, fifteen_convQ_15, fifteen_convPPrev_15, fifteen_convQPrev_15, fifteen_convP_16, fifteen_convQ_16, fifteen_convPPrev_16, fifteen_convQPrev_16] <;> decide

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_complete_quotient {n : ℕ} (hn : 1 ≤ n) :
    eta fifteenDigits fifteenAlpha (n - 1) / eta fifteenDigits fifteenAlpha n =
      (fifteenDigits (n + 1) : ℝ) + fifteenRatio n :=
  complete_quotient_of_step fifteen_eta_step hn (fifteen_error_scales.positive n)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_small_T (n : ℕ) (hn : 1 ≤ n) (hn16 : n < 16) :
    ((small13 n).lo : ℝ) ≤ (den : ℝ) * (eta fifteenDigits fifteenAlpha (n - 1) / eta fifteenDigits fifteenAlpha n) ∧
      (den : ℝ) * (eta fifteenDigits fifteenAlpha (n - 1) / eta fifteenDigits fifteenAlpha n) ≤ (small13 n).hi := by
  rw [fifteen_complete_quotient hn]
  obtain ⟨hr0, hr1, hpoly⟩ := fifteen_r_facts
  interval_cases n
  all_goals
    norm_num [small13, fifteenDigits, fifteenRatio, den]
    constructor <;> linarith only [hr0, hr1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_large_T_finite (s : Fin 16) :
    ((state13 s.val).lo : ℝ) ≤ (den : ℝ) * ((fifteenDigits (s.val + 17) : ℝ) + fifteenRatio (s.val + 16)) ∧
      (den : ℝ) * ((fifteenDigits (s.val + 17) : ℝ) + fifteenRatio (s.val + 16)) ≤ (state13 s.val).hi := by
  obtain ⟨hr0, hr1, hpoly⟩ := fifteen_r_facts
  fin_cases s
  all_goals
    norm_num [state13, fifteenDigits, fifteenRatio, den]
    constructor <;> linarith only [hr0, hr1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_large_T (s : ℕ) :
    ((state13 s).lo : ℝ) ≤ (den : ℝ) * (eta fifteenDigits fifteenAlpha (s + 16 - 1) / eta fifteenDigits fifteenAlpha (s + 16)) ∧
      (den : ℝ) * (eta fifteenDigits fifteenAlpha (s + 16 - 1) / eta fifteenDigits fifteenAlpha (s + 16)) ≤ (state13 s).hi := by
  have hperiodD : fifteenDigits (s + 17) = fifteenDigits (s % 16 + 17) := by
    have hp : (s + 17) % 2 = (s % 16 + 17) % 2 := by omega
    simp only [fifteenDigits]
    split_ifs <;> omega
  have hperiodR : fifteenRatio (s + 16) = fifteenRatio (s % 16 + 16) := by
    have hp : (s + 16) % 2 = (s % 16 + 16) % 2 := by omega
    simp only [fifteenRatio]
    rw [hp]
  rw [fifteen_complete_quotient (by omega), hperiodD, hperiodR]
  simpa only [state13_mod] using fifteen_large_T_finite ⟨s % 16, Nat.mod_lt _ (by norm_num)⟩
end D7BalancedCF

-- Component: BalancedFixedLattice-v33-extra.lean
namespace D7BalancedCF

open D7BalancedCertificate

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fixed_lattice_reduction (a : ℕ → ℕ) (alpha : ℝ) (D M : ℕ)
    (hD : 0 < D) (hM : 2 ∣ M) (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (ha2 : ∀ n, 2 ≤ n → a n ≤ 2)
    (hnu : ∀ n m : ℕ, 1 ≤ n → m < a (n + 1) →
      1 < eta a alpha (n - 1) / eta a alpha n - m)
    (hbounded : ∀ n m k l : ℕ, 1 ≤ n → m < a (n + 1) → 1 ≤ k + l →
      2 ∣ k → 2 ∣ l → k < 3 * D → l < 3 * D + 2 →
      (M : ℤ) ∣ (k : ℤ) * ((convQ a n : ℤ) - convP a n) +
        (l : ℤ) * ((m : ℤ) * ((convQ a n : ℤ) - convP a n) +
          ((convQPrev a n : ℤ) - convPPrev a n)) →
      ((l : ℝ) - 1) * (eta a alpha (n - 1) / eta a alpha n - m) - 1 < k →
      (k : ℝ) < ((l : ℝ) + 1) * (eta a alpha (n - 1) / eta a alpha n - m) + 1 →
      D * ((m + 1) * convQ a n + convQPrev a n - 2) ≤
        k * convQ a n + l * (m * convQ a n + convQPrev a n)) :
    LatticeBound a alpha D 2 M := by
  intro n m k l hn hm hpos hA hB hlo hhi
  have hdiv := return_coefficients_divisible a n m k l 2 M hM hA hB
  have hm2 : m < 2 := lt_of_lt_of_le hm (ha2 (n + 1) (by omega))
  have hmR : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
  have hQpos := convQ_pos ha n
  have hQR : (0 : ℝ) < convQ a n := by exact_mod_cast hQpos
  have hr0 : 0 ≤ (convQPrev a n : ℝ) / convQ a n := div_nonneg (by positivity) (le_of_lt hQR)
  have hr1 : (convQPrev a n : ℝ) / convQ a n ≤ 1 := by
    apply (div_le_iff₀ hQR).mpr
    have h := (convQPrev_bounds ha hn).2
    simpa only [one_mul] using (show (convQPrev a n : ℝ) ≤ convQ a n from by exact_mod_cast h)
  by_cases hkbig : 3 * D ≤ k
  · have hkR : 3 * (D : ℝ) ≤ k := by exact_mod_cast hkbig
    have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hprod : 0 ≤ (D : ℝ) * (2 - m - (convQPrev a n : ℝ) / convQ a n) :=
      mul_nonneg (by positivity) (by linarith)
    have hprod2 : 0 ≤ (l : ℝ) * ((m : ℝ) + (convQPrev a n : ℝ) / convQ a n) :=
      mul_nonneg (by positivity) (by positivity)
    apply factor_bound_of_normalized D m k l (convQ a n) (convQPrev a n) hQpos
    nlinarith only [hkR, hprod, hprod2]
  · have hksmall : k < 3 * D := by omega
    have hlsmall : l < 3 * D + 2 := by
      by_contra hz
      have hlbig : 3 * D + 2 ≤ l := by omega
      have hlR : 3 * (D : ℝ) + 2 ≤ l := by exact_mod_cast hlbig
      have hkR : (k : ℝ) < 3 * D := by exact_mod_cast hksmall
      have hN := hnu n m hn hm
      have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
      have hp : 0 ≤ ((l : ℝ) - 1) * (eta a alpha (n - 1) / eta a alpha n - m - 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hlo, hp, hlR, hkR]
    exact hbounded n m k l hn hm hpos hdiv.1 hdiv.2 hksmall hlsmall hB hlo hhi

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_lattice_bound : LatticeBound elevenDigits elevenAlpha 9 2 40 := by
  apply fixed_lattice_reduction elevenDigits elevenAlpha 9 40 (by norm_num) (by norm_num)
    eleven_digits_positive (fun n hn => eleven_digits_le_two hn)
  · intro n m hn hm
    rw [eleven_complete_quotient hn]
    have hr := (eleven_ratio_bounds n).1
    have hNat : m + 1 ≤ elevenDigits (n + 1) := by omega
    have hReal : (m : ℝ) + 1 ≤ elevenDigits (n + 1) := by exact_mod_cast hNat
    linarith
  · intro n m k l hn hm hpos hk2 hl2 hkbound hlbound hB hlo hhi
    obtain ⟨i, rfl⟩ := hk2
    obtain ⟨j, rfl⟩ := hl2
    let ii : Fin 14 := ⟨i, by omega⟩
    let jj : Fin 15 := ⟨j, by omega⟩
    have hm2 : m < 2 := lt_of_lt_of_le hm (eleven_digits_le_two (by omega))
    let mm : Fin 2 := ⟨m, hm2⟩
    have hB' : (40 : ℤ) ∣ ((2 * i : ℕ) : ℤ) * Bdata elevenDigits n +
        ((2 * j : ℕ) : ℤ) * ((m : ℤ) * Bdata elevenDigits n + Bdata elevenDigits (n - 1)) := by
      rw [← Bdata_prev elevenDigits hn]
      exact hB
    by_cases hn16 : n < 16
    · have hdata := eleven_small_data ⟨n - 1, by omega⟩
      have hidx : n - 1 + 1 = n := by omega
      simp only [hidx] at hdata
      obtain ⟨hQ, hP, hcur, hprev, hdig⟩ := hdata
      have hmod := Bdata_mod_condition 40 (2 * i) (2 * j) m (small9 n).b (small9 n).bp
        (Bdata elevenDigits n) (Bdata elevenDigits (n - 1)) hB' hcur hprev
      have hc := small9_all n hn hn16 ii jj mm
      have hm' : m < (small9 n).digit := by rwa [← hdig]
      have ht := eleven_small_T n hn hn16
      have hret := small_sound 9 40 (small9 n).q (small9 n).qp
        (small9 n).b (small9 n).bp (small9 n).digit (small9 n).lo (small9 n).hi
        (2 * i) (2 * j) m (eta elevenDigits elevenAlpha (n - 1) / eta elevenDigits elevenAlpha n)
        hc hm' (by omega) hmod ht.1 ht.2 hlo hhi
      rwa [← hQ, ← hP] at hret
    · have hn16' : 16 ≤ n := by omega
      obtain ⟨s, hs⟩ : ∃ s : ℕ, n = s + 16 := ⟨n - 16, by omega⟩
      subst n
      have hdata := eleven_B_state s
      have hcur := congrArg Prod.fst hdata
      have hprev := congrArg Prod.snd hdata
      simp only [Prod.fst, Prod.snd] at hcur hprev
      have hidx : s + 16 - 1 = s + 15 := by omega
      rw [hidx] at hB'
      have hmod := Bdata_mod_condition 40 (2 * i) (2 * j) m (state9 s).b (state9 s).bp
        (Bdata elevenDigits (s + 16)) (Bdata elevenDigits (s + 15)) hB' hcur hprev
      have hc := large9_all s ii jj mm
      have hm' : m < (state9 s).digit := by rwa [← eleven_state_digit]
      have ht := eleven_large_T s
      have hR := eleven_rho_state s
      have hQpos := convQ_pos eleven_digits_positive (s + 16)
      have hQR : (0 : ℝ) < convQ elevenDigits (s + 16) := by exact_mod_cast hQpos
      have hrlo : ((state9 s).rlo : ℝ) ≤ (den : ℝ) *
          ((convQPrev elevenDigits (s + 16) : ℝ) / convQ elevenDigits (s + 16)) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hQR).mpr
        exact_mod_cast hR.1
      have hrhi : (den : ℝ) * ((convQPrev elevenDigits (s + 16) : ℝ) /
          convQ elevenDigits (s + 16)) ≤ (state9 s).rhi := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hQR).mpr
        exact_mod_cast hR.2
      have hret := large_sound 9 40 (state9 s).b (state9 s).bp (state9 s).digit
        (state9 s).lo (state9 s).hi (state9 s).rlo (state9 s).rhi (2 * i) (2 * j) m
        (eta elevenDigits elevenAlpha (s + 16 - 1) / eta elevenDigits elevenAlpha (s + 16))
        ((convQPrev elevenDigits (s + 16) : ℝ) / convQ elevenDigits (s + 16))
        hc hm' (by omega) hmod ht.1 ht.2 hrlo hrhi hlo hhi
      exact factor_bound_of_normalized 9 m (2 * i) (2 * j) (convQ elevenDigits (s + 16))
        (convQPrev elevenDigits (s + 16)) hQpos hret

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_lattice_bound : LatticeBound fifteenDigits fifteenAlpha 13 2 84 := by
  apply fixed_lattice_reduction fifteenDigits fifteenAlpha 13 84 (by norm_num) (by norm_num)
    fifteen_digits_positive (fun n hn => fifteen_digits_le_two hn)
  · intro n m hn hm
    rw [fifteen_complete_quotient hn]
    have hr := (fifteen_ratio_bounds n).1
    have hNat : m + 1 ≤ fifteenDigits (n + 1) := by omega
    have hReal : (m : ℝ) + 1 ≤ fifteenDigits (n + 1) := by exact_mod_cast hNat
    linarith
  · intro n m k l hn hm hpos hk2 hl2 hkbound hlbound hB hlo hhi
    obtain ⟨i, rfl⟩ := hk2
    obtain ⟨j, rfl⟩ := hl2
    let ii : Fin 20 := ⟨i, by omega⟩
    let jj : Fin 21 := ⟨j, by omega⟩
    have hm2 : m < 2 := lt_of_lt_of_le hm (fifteen_digits_le_two (by omega))
    let mm : Fin 2 := ⟨m, hm2⟩
    have hB' : (84 : ℤ) ∣ ((2 * i : ℕ) : ℤ) * Bdata fifteenDigits n +
        ((2 * j : ℕ) : ℤ) * ((m : ℤ) * Bdata fifteenDigits n + Bdata fifteenDigits (n - 1)) := by
      rw [← Bdata_prev fifteenDigits hn]
      exact hB
    by_cases hn16 : n < 16
    · have hdata := fifteen_small_data ⟨n - 1, by omega⟩
      have hidx : n - 1 + 1 = n := by omega
      simp only [hidx] at hdata
      obtain ⟨hQ, hP, hcur, hprev, hdig⟩ := hdata
      have hmod := Bdata_mod_condition 84 (2 * i) (2 * j) m (small13 n).b (small13 n).bp
        (Bdata fifteenDigits n) (Bdata fifteenDigits (n - 1)) hB' hcur hprev
      have hc := small13_all n hn hn16 ii jj mm
      have hm' : m < (small13 n).digit := by rwa [← hdig]
      have ht := fifteen_small_T n hn hn16
      have hret := small_sound 13 84 (small13 n).q (small13 n).qp
        (small13 n).b (small13 n).bp (small13 n).digit (small13 n).lo (small13 n).hi
        (2 * i) (2 * j) m (eta fifteenDigits fifteenAlpha (n - 1) / eta fifteenDigits fifteenAlpha n)
        hc hm' (by omega) hmod ht.1 ht.2 hlo hhi
      rwa [← hQ, ← hP] at hret
    · have hn16' : 16 ≤ n := by omega
      obtain ⟨s, hs⟩ : ∃ s : ℕ, n = s + 16 := ⟨n - 16, by omega⟩
      subst n
      have hdata := fifteen_B_state s
      have hcur := congrArg Prod.fst hdata
      have hprev := congrArg Prod.snd hdata
      simp only [Prod.fst, Prod.snd] at hcur hprev
      have hidx : s + 16 - 1 = s + 15 := by omega
      rw [hidx] at hB'
      have hmod := Bdata_mod_condition 84 (2 * i) (2 * j) m (state13 s).b (state13 s).bp
        (Bdata fifteenDigits (s + 16)) (Bdata fifteenDigits (s + 15)) hB' hcur hprev
      have hc := large13_all s ii jj mm
      have hm' : m < (state13 s).digit := by rwa [← fifteen_state_digit]
      have ht := fifteen_large_T s
      have hR := fifteen_rho_state s
      have hQpos := convQ_pos fifteen_digits_positive (s + 16)
      have hQR : (0 : ℝ) < convQ fifteenDigits (s + 16) := by exact_mod_cast hQpos
      have hrlo : ((state13 s).rlo : ℝ) ≤ (den : ℝ) *
          ((convQPrev fifteenDigits (s + 16) : ℝ) / convQ fifteenDigits (s + 16)) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hQR).mpr
        exact_mod_cast hR.1
      have hrhi : (den : ℝ) * ((convQPrev fifteenDigits (s + 16) : ℝ) /
          convQ fifteenDigits (s + 16)) ≤ (state13 s).rhi := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hQR).mpr
        exact_mod_cast hR.2
      have hret := large_sound 13 84 (state13 s).b (state13 s).bp (state13 s).digit
        (state13 s).lo (state13 s).hi (state13 s).rlo (state13 s).rhi (2 * i) (2 * j) m
        (eta fifteenDigits fifteenAlpha (s + 16 - 1) / eta fifteenDigits fifteenAlpha (s + 16))
        ((convQPrev fifteenDigits (s + 16) : ℝ) / convQ fifteenDigits (s + 16))
        hc hm' (by omega) hmod ht.1 ht.2 hrlo hrhi hlo hhi
      exact factor_bound_of_normalized 13 m (2 * i) (2 * j) (convQ fifteenDigits (s + 16))
        (convQPrev fifteenDigits (s + 16)) hQpos hret
end D7BalancedCF

-- Component: BalancedFixedShort-v34-extra.lean
namespace D7BalancedCertificate

def MixedShortOK (D m : ℕ) (lo hi : ℤ) (a b : ℕ) : Prop :=
  0 < a → 0 < b → 2 ∣ a → (2 * (m - 1) ∣ b ∨ 2 * m ∣ b) → a + b < 2 * D →
    (den : ℤ) * a ≤ ((a + b : ℕ) - 1 : ℤ) * lo ∨
      ((a + b : ℕ) + 1 : ℤ) * hi ≤ (den : ℤ) * a

def AllBShortOK (D M : ℕ) (lo hi : ℤ) (R a : ℕ) : Prop :=
  a + M < D * R →
    ((a : ℤ) + 1) * den ≤ ((a + M + R : ℕ) : ℤ) * lo ∨
      ((a + M : ℕ) : ℤ) * hi - (R : ℤ) * hi ≤ ((a : ℤ) - 1) * den

instance (D m : ℕ) (lo hi : ℤ) (a b : ℕ) : Decidable (MixedShortOK D m lo hi a b) := by
  unfold MixedShortOK
  infer_instance

instance (D M : ℕ) (lo hi : ℤ) (R a : ℕ) : Decidable (AllBShortOK D M lo hi R a) := by
  unfold AllBShortOK
  infer_instance

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem mixed_short_sound (D m a b : ℕ) (lo hi : ℤ) (alpha : ℝ)
    (hc : MixedShortOK D m lo hi a b) (ha : 0 < a) (hb : 0 < b)
    (had : 2 ∣ a) (hbd : 2 * (m - 1) ∣ b ∨ 2 * m ∣ b)
    (hlo : (lo : ℝ) ≤ (den : ℝ) * alpha) (hhi : (den : ℝ) * alpha ≤ hi)
    (herr : |((a + b : ℕ) : ℝ) * alpha - a| < alpha) : 2 * D ≤ a + b := by
  by_contra hz
  have hsmall : a + b < 2 * D := by omega
  have h := hc ha hb had hbd hsmall
  have hP : (1 : ℝ) ≤ a + b := by exact_mod_cast (show 1 ≤ a + b by omega)
  have he := abs_lt.mp herr
  rcases h with h | h
  · have hR : (den : ℝ) * a ≤ ((a : ℝ) + b - 1) * lo := by exact_mod_cast h
    have hp : 0 ≤ ((a : ℝ) + b - 1) * ((den : ℝ) * alpha - lo) :=
      mul_nonneg (by linarith) (by linarith)
    have hs := mul_lt_mul_of_pos_left he.2 (show (0 : ℝ) < den by norm_num [den])
    push_cast at hs
    nlinarith only [hR, hp, hs]
  · have hR : ((a : ℝ) + b + 1) * hi ≤ (den : ℝ) * a := by exact_mod_cast h
    have hp : 0 ≤ ((a : ℝ) + b + 1) * ((hi : ℝ) - (den : ℝ) * alpha) :=
      mul_nonneg (by positivity) (by linarith)
    have hs := mul_lt_mul_of_pos_left he.1 (show (0 : ℝ) < den by norm_num [den])
    push_cast at hs
    nlinarith only [hR, hp, hs]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem allB_short_sound (D M R a : ℕ) (lo hi : ℤ) (alpha : ℝ)
    (hc : AllBShortOK D M lo hi R a) (hR : R ≤ a + M)
    (hlo : (lo : ℝ) ≤ (den : ℝ) * alpha) (hhi : (den : ℝ) * alpha ≤ hi)
    (herr : |((a + M : ℕ) : ℝ) * alpha - a| < 1 - (R : ℝ) * alpha) : D * R ≤ a + M := by
  by_contra hz
  have hsmall : a + M < D * R := by omega
  have h := hc hsmall
  have he := abs_lt.mp herr
  have hRR : (R : ℝ) ≤ (a : ℝ) + M := by exact_mod_cast hR
  rcases h with h | h
  · have hnum : ((a : ℝ) + 1) * den ≤ ((a : ℝ) + M + R) * lo := by exact_mod_cast h
    have hp : 0 ≤ ((a : ℝ) + M + R) * ((den : ℝ) * alpha - lo) :=
      mul_nonneg (by positivity) (by linarith)
    have hs := mul_lt_mul_of_pos_left he.2 (show (0 : ℝ) < den by norm_num [den])
    push_cast at hs
    nlinarith only [hnum, hp, hs]
  · have hnum : ((a : ℝ) + M) * hi - (R : ℝ) * hi ≤ ((a : ℝ) - 1) * den := by exact_mod_cast h
    have hp : 0 ≤ ((a : ℝ) + M - R) * ((hi : ℝ) - (den : ℝ) * alpha) :=
      mul_nonneg (by linarith) (by linarith)
    have hs := mul_lt_mul_of_pos_left he.1 (show (0 : ℝ) < den by norm_num [den])
    push_cast at hs
    nlinarith only [hnum, hp, hs]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_mixed_short : ∀ a b : Fin 18, MixedShortOK 9 5 151230 151233 a.val b.val := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_mixed_short : ∀ a b : Fin 26, MixedShortOK 13 7 114519 114522 a.val b.val := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed9_allB_short : ∀ R : Fin 7, ∀ a : Fin 54, AllBShortOK 9 40 151230 151233 R.val a.val := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem fixed13_allB_short : ∀ R : Fin 9, ∀ a : Fin 104, AllBShortOK 13 84 114519 114522 R.val a.val := by decide

end D7BalancedCertificate

namespace D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_alpha_bounds :
    (151230 : ℝ) ≤ 1000000 * elevenAlpha ∧ 1000000 * elevenAlpha ≤ 151233 := by
  obtain ⟨hr0, hr1, hpoly⟩ := eleven_r_facts
  obtain ⟨ha0, ha3, harel⟩ := eleven_parameter_facts
  have hrel : (51 + 3 * elevenR) * elevenAlpha = 8 := by
    dsimp [elevenR0] at harel
    nlinarith only [harel]
  have hp0 : 0 ≤ (632994 / 1000000 - elevenR) * elevenAlpha :=
    mul_nonneg (by linarith) (le_of_lt ha0)
  have hp1 : 0 ≤ (elevenR - 632993 / 1000000) * elevenAlpha :=
    mul_nonneg (by linarith) (le_of_lt ha0)
  constructor <;> nlinarith only [hrel, hp0, hp1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_alpha_bounds :
    (114519 : ℝ) ≤ 1000000 * fifteenAlpha ∧ 1000000 * fifteenAlpha ≤ 114522 := by
  obtain ⟨hr0, hr1, hpoly⟩ := fifteen_r_facts
  obtain ⟨ha0, ha3, hrel⟩ := fifteen_parameter_facts
  have hp0 : 0 ≤ (366026 / 1000000 - fifteenR) * fifteenAlpha :=
    mul_nonneg (by linarith) (le_of_lt ha0)
  have hp1 : 0 ≤ (fifteenR - 366025 / 1000000) * fifteenAlpha :=
    mul_nonneg (by linarith) (le_of_lt ha0)
  constructor <;> nlinarith only [hrel, hp0, hp1]

end D7BalancedCF

-- Component: BalancedScaledParameters-v24-extra.lean
namespace D7BalancedCF

noncomputable def scaledX (n : ℕ) : ℝ := (2 * Real.sqrt ((n : ℝ) * (n - 1)) - n) / n
noncomputable def scaledT3 (n : ℕ) : ℝ := 1 / (2 + scaledX n)
noncomputable def scaledT2 (n : ℕ) : ℝ := 1 / (1 + scaledT3 n)
noncomputable def scaledT1 (n : ℕ) : ℝ := 1 / ((n : ℝ) - 2 + scaledT2 n)
noncomputable def scaledP3 (n : ℕ) : ℝ := 1 / (1 + scaledX n)
noncomputable def scaledP2 (n : ℕ) : ℝ := 1 / ((n : ℝ) - 1 + scaledP3 n)
noncomputable def scaledP1 (n : ℕ) : ℝ := 1 / (1 + scaledP2 n)
noncomputable def scaledP0 (n : ℕ) : ℝ := 1 / (1 + scaledP1 n)
noncomputable def scaledAlpha (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1 + scaledP0 n)
noncomputable def scaledQ (n : ℕ) : ℝ := 2 * scaledP0 n - 1

def scaledDigits (n j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then n + 1 else if j = 2 then 1 else
  if j = 3 then 1 else if j = 4 then n - 1 else if j = 5 then 1 else
  match (j - 6) % 4 with
  | 0 => 1
  | 1 => n - 2
  | 2 => 1
  | _ => 2

noncomputable def scaledRatio (n j : ℕ) : ℝ :=
  if j = 0 then scaledP0 n else if j = 1 then scaledP1 n else
  if j = 2 then scaledP2 n else if j = 3 then scaledP3 n else
  match (j - 4) % 4 with
  | 0 => scaledX n
  | 1 => scaledT1 n
  | 2 => scaledT2 n
  | _ => scaledT3 n

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_x_facts {n : ℕ} (hn : 4 ≤ n) :
    2 / 3 < scaledX n ∧ scaledX n < 1 - 1 / (n : ℝ) ∧
      (n : ℝ) * scaledX n ^ 2 + 2 * n * scaledX n - 3 * n + 4 = 0 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hs := Real.sq_sqrt (mul_nonneg (by positivity : (0 : ℝ) ≤ n) hn1)
  have hs0 := Real.sqrt_nonneg ((n : ℝ) * (n - 1))
  have hid : (n : ℝ) * scaledX n = 2 * Real.sqrt ((n : ℝ) * (n - 1)) - n := by
    dsimp [scaledX]
    field_simp
  have hnprod : 0 ≤ (n : ℝ) * (n - 4) := mul_nonneg (by positivity) (by linarith)
  have hlo : 5 * (n : ℝ) / 6 < Real.sqrt ((n : ℝ) * (n - 1)) := by nlinarith
  have hhi : Real.sqrt ((n : ℝ) * (n - 1)) < (n : ℝ) - 1 / 2 := by nlinarith
  have hinv : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn0
  constructor
  · nlinarith
  constructor
  · by_contra hnot
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) (show 0 ≤ (n : ℝ) by positivity)
    nlinarith
  · have hpoly : (n : ℝ) * (n * scaledX n ^ 2 + 2 * n * scaledX n - 3 * n + 4) = 0 := by
      linear_combination ((n : ℝ) * scaledX n + n + 2 * Real.sqrt ((n : ℝ) * (n - 1))) * hid + 4 * hs
    exact (mul_eq_zero.mp hpoly).resolve_left hn0

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_x_irrational {n : ℕ} (hn : 4 ≤ n) : Irrational (scaledX n) := by
  have hnm : n - 1 + 1 = n := by omega
  have hns : ¬IsSquare (n * (n - 1)) := by
    rintro ⟨a, ha⟩
    have hlow : n - 1 < a := by nlinarith
    have hhigh : a < n := by nlinarith
    omega
  have hi := irrational_sqrt_natCast_iff.mpr hns
  have hreal : Irrational (Real.sqrt ((n : ℝ) * (n - 1))) := by
    simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hi
  have h := ((hreal.mul_natCast (show (2 : ℕ) ≠ 0 by norm_num)).sub_natCast n).div_natCast
    (show n ≠ 0 by omega)
  simpa only [scaledX, Nat.cast_ofNat, mul_comm] using h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_tail_facts {n : ℕ} (hn : 4 ≤ n) :
    1 / 3 < scaledT3 n ∧ scaledT3 n < 3 / 8 ∧
      2 / 3 < scaledT2 n ∧ scaledT2 n < 3 / 4 ∧
      0 < scaledT1 n ∧ scaledT1 n < 1 / 2 ∧
      (2 + scaledX n) * scaledT3 n = 1 ∧
      (1 + scaledT3 n) * scaledT2 n = 1 ∧
      ((n : ℝ) - 2 + scaledT2 n) * scaledT1 n = 1 ∧
      (1 + scaledT1 n) * scaledX n = 1 := by
  obtain ⟨hx0, hx1, hpoly⟩ := scaled_x_facts hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 0 < 1 / (n : ℝ) := by positivity
  have hxlt : scaledX n < 1 := by linarith
  have hd3 : 0 < 2 + scaledX n := by linarith
  have ht30 : 0 < scaledT3 n := one_div_pos.mpr hd3
  have ht3eq : (2 + scaledX n) * scaledT3 n = 1 := mul_one_div_cancel (ne_of_gt hd3)
  have ht31 : 1 / 3 < scaledT3 n := by nlinarith only [ht3eq, ht30, hxlt]
  have ht32 : scaledT3 n < 3 / 8 := by nlinarith only [ht3eq, ht30, hx0]
  have hd2 : 0 < 1 + scaledT3 n := by linarith
  have ht20 : 0 < scaledT2 n := one_div_pos.mpr hd2
  have ht2eq : (1 + scaledT3 n) * scaledT2 n = 1 := mul_one_div_cancel (ne_of_gt hd2)
  have ht21 : 2 / 3 < scaledT2 n := by nlinarith only [ht2eq, ht20, ht32]
  have ht22 : scaledT2 n < 3 / 4 := by nlinarith only [ht2eq, ht20, ht31]
  have hd1 : 0 < (n : ℝ) - 2 + scaledT2 n := by linarith
  have ht10 : 0 < scaledT1 n := one_div_pos.mpr hd1
  have ht1eq : ((n : ℝ) - 2 + scaledT2 n) * scaledT1 n = 1 := mul_one_div_cancel (ne_of_gt hd1)
  have ht11 : scaledT1 n < 1 / 2 := by nlinarith only [ht1eq, ht10, hnR, ht21]
  have hxrel : (1 + scaledT1 n) * scaledX n = 1 := by
    have hthree : 0 < 3 + scaledX n := by linarith
    have hnm : 0 < (n : ℝ) - 2 := by linarith
    have hden : 0 < ((n : ℝ) - 2) * (3 + scaledX n) + (2 + scaledX n) :=
      add_pos (mul_pos hnm hthree) hd3
    have ht2 : scaledT2 n = (2 + scaledX n) / (3 + scaledX n) := by
      dsimp [scaledT2, scaledT3]
      field_simp [ne_of_gt hd3, show (3 + scaledX n) ≠ 0 by linarith]
      <;> ring
    have ht1 : scaledT1 n = (3 + scaledX n) /
        (((n : ℝ) - 2) * (3 + scaledX n) + (2 + scaledX n)) := by
      dsimp only [scaledT1]
      rw [ht2]
      field_simp [ne_of_gt hden, show (3 + scaledX n) ≠ 0 by linarith]
      <;> ring
    rw [ht1]
    field_simp [ne_of_gt hden]
    linear_combination hpoly
  exact ⟨ht31, ht32, ht21, ht22, ht10, ht11, ht3eq, ht2eq, ht1eq, hxrel⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_prefix_facts {n : ℕ} (hn : 4 ≤ n) :
    1 / 2 < scaledP3 n ∧ scaledP3 n < 3 / 5 ∧
      0 < scaledP2 n ∧ scaledP2 n < 1 / 3 ∧
      3 / 4 < scaledP1 n ∧ scaledP1 n < 1 ∧
      1 / 2 < scaledP0 n ∧ scaledP0 n < 4 / 7 ∧
      (1 + scaledX n) * scaledP3 n = 1 ∧
      ((n : ℝ) - 1 + scaledP3 n) * scaledP2 n = 1 ∧
      (1 + scaledP2 n) * scaledP1 n = 1 ∧
      (1 + scaledP1 n) * scaledP0 n = 1 := by
  obtain ⟨hx0, hx1, hpoly⟩ := scaled_x_facts hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 0 < 1 / (n : ℝ) := by positivity
  have hxlt : scaledX n < 1 := by linarith
  have hd3 : 0 < 1 + scaledX n := by linarith
  have hp30 : 0 < scaledP3 n := one_div_pos.mpr hd3
  have hp3eq : (1 + scaledX n) * scaledP3 n = 1 := mul_one_div_cancel (ne_of_gt hd3)
  have hp31 : 1 / 2 < scaledP3 n := by nlinarith only [hp3eq, hp30, hxlt]
  have hp32 : scaledP3 n < 3 / 5 := by nlinarith only [hp3eq, hp30, hx0]
  have hd2 : 0 < (n : ℝ) - 1 + scaledP3 n := by linarith
  have hp20 : 0 < scaledP2 n := one_div_pos.mpr hd2
  have hp2eq : ((n : ℝ) - 1 + scaledP3 n) * scaledP2 n = 1 := mul_one_div_cancel (ne_of_gt hd2)
  have hp21 : scaledP2 n < 1 / 3 := by nlinarith only [hp2eq, hp20, hp31, hnR]
  have hd1 : 0 < 1 + scaledP2 n := by linarith
  have hp10 : 0 < scaledP1 n := one_div_pos.mpr hd1
  have hp1eq : (1 + scaledP2 n) * scaledP1 n = 1 := mul_one_div_cancel (ne_of_gt hd1)
  have hp11 : 3 / 4 < scaledP1 n := by nlinarith only [hp1eq, hp10, hp21]
  have hp12 : scaledP1 n < 1 := by nlinarith only [hp1eq, hp10, hp20]
  have hd0 : 0 < 1 + scaledP1 n := by linarith
  have hp00 : 0 < scaledP0 n := one_div_pos.mpr hd0
  have hp0eq : (1 + scaledP1 n) * scaledP0 n = 1 := mul_one_div_cancel (ne_of_gt hd0)
  have hp01 : 1 / 2 < scaledP0 n := by nlinarith only [hp0eq, hp00, hp12]
  have hp02 : scaledP0 n < 4 / 7 := by nlinarith only [hp0eq, hp00, hp11]
  exact ⟨hp31, hp32, hp20, hp21, hp11, hp12, hp01, hp02, hp3eq, hp2eq, hp1eq, hp0eq⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_irrational {n : ℕ} (hn : 4 ≤ n) : Irrational (scaledAlpha n) := by
  have hx := scaled_x_irrational hn
  have hp3 : Irrational (scaledP3 n) := by
    simpa only [scaledP3, one_div, Nat.cast_ofNat, Nat.cast_one] using (hx.natCast_add 1).inv
  have hp2 : Irrational (scaledP2 n) := by
    have h := (hp3.natCast_add (n - 1)).inv
    simpa only [scaledP2, one_div, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using h
  have hp1 : Irrational (scaledP1 n) := by
    simpa only [scaledP1, one_div, Nat.cast_ofNat, Nat.cast_one] using (hp2.natCast_add 1).inv
  have hp0 : Irrational (scaledP0 n) := by
    simpa only [scaledP0, one_div, Nat.cast_ofNat, Nat.cast_one] using (hp1.natCast_add 1).inv
  have ha := (hp0.natCast_add (n + 1)).inv
  simpa only [scaledAlpha, one_div, Nat.cast_add, Nat.cast_one] using ha

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_digits_positive {n : ℕ} (hn : 4 ≤ n) : ∀ j, 1 ≤ j → 1 ≤ scaledDigits n j := by
  intro j hj
  simp only [scaledDigits]
  split_ifs <;> try omega
  all_goals split <;> omega

end D7BalancedCF

-- Component: BalancedScaledResidues-v41-extra.lean
namespace D7BalancedCF
def scaledTableN (R : Type*) [Ring R] (s : ℕ) : R := match s % 8 with
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => 0
  | 4 => -1
  | 5 => -1
  | 6 => 1
  | _ => 0
def scaledTableG (R : Type*) [Ring R] (n s : ℕ) : R := match s % 16 with
  | 0 => (n : R) + 2
  | 1 => 3
  | 2 => -2
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => (n : R) - 2
  | 7 => (n : R) - 1
  | 8 => (n : R) - 3
  | 9 => -3
  | 10 => 2
  | 11 => -1
  | 12 => 0
  | 13 => -1
  | 14 => -(n : R) + 2
  | _ => -(n : R) + 1
def scaledCoeff (R : Type*) [Ring R] (n s : ℕ) : R :=
  if s % 4 = 1 then (n : R) - 2 else if s % 4 = 3 then 2 else 1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_digit_cast (R : Type*) [Ring R] (n s : ℕ) (hn : 4 ≤ n) :
    (scaledDigits n (s + 6) : R) = scaledCoeff R n s := by
  have h0 : s + 6 ≠ 0 := by omega
  have h1 : s + 6 ≠ 1 := by omega
  have h2 : s + 6 ≠ 2 := by omega
  have h3 : s + 6 ≠ 3 := by omega
  have h4 : s + 6 ≠ 4 := by omega
  have h5 : s + 6 ≠ 5 := by omega
  have hn2 : 2 ≤ n := by omega
  have hs : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize heq : s % 4 = r at hs
  interval_cases r <;> norm_num [scaledDigits, scaledCoeff, h0, h1, h2, h3, h4, h5, Nat.add_sub_cancel, heq, Nat.cast_sub hn2]
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_tableN_step (R : Type*) [CommRing R] (n s : ℕ) (hN : (n : R) = 0) :
    scaledTableN R (s + 1) = scaledCoeff R n s * scaledTableN R s + scaledTableN R (s + 7) := by
  have hnext : (s + 1) % 8 = (s % 8 + 1) % 8 := by omega
  have hprev : (s + 7) % 8 = (s % 8 + 7) % 8 := by omega
  have hphase : s % 4 = (s % 8) % 4 := by omega
  generalize heq : s % 8 = r at hnext hprev hphase ⊢
  have hr : r < 8 := by omega
  interval_cases r
  · norm_num at hnext hprev hphase
    norm_num [scaledTableN, scaledCoeff, heq, hnext, hprev, hphase, hN]
  · norm_num at hnext hprev hphase
    norm_num [scaledTableN, scaledCoeff, heq, hnext, hprev, hphase, hN]
  · norm_num at hnext hprev hphase
    norm_num [scaledTableN, scaledCoeff, heq, hnext, hprev, hphase, hN]
  · norm_num at hnext hprev hphase
    norm_num [scaledTableN, scaledCoeff, heq, hnext, hprev, hphase, hN]
  · norm_num at hnext hprev hphase
    norm_num [scaledTableN, scaledCoeff, heq, hnext, hprev, hphase, hN]
  · norm_num at hnext hprev hphase
    norm_num [scaledTableN, scaledCoeff, heq, hnext, hprev, hphase, hN]
  · norm_num at hnext hprev hphase
    norm_num [scaledTableN, scaledCoeff, heq, hnext, hprev, hphase, hN]
  · norm_num at hnext hprev hphase
    norm_num [scaledTableN, scaledCoeff, heq, hnext, hprev, hphase, hN]
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_tableG_step (R : Type*) [CommRing R] (n s : ℕ) (hG : 2 * (n : R) = 1) :
    scaledTableG R n (s + 1) = scaledCoeff R n s * scaledTableG R n s + scaledTableG R n (s + 15) := by
  have hnext : (s + 1) % 16 = (s % 16 + 1) % 16 := by omega
  have hprev : (s + 15) % 16 = (s % 16 + 15) % 16 := by omega
  have hphase : s % 4 = (s % 16) % 4 := by omega
  generalize heq : s % 16 = r at hnext hprev hphase ⊢
  have hr : r < 16 := by omega
  interval_cases r
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (-2 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (-1 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (-1 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (1 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (0 : R) * hG
  · norm_num at hnext hprev hphase
    norm_num [scaledTableG, scaledCoeff, heq, hnext, hprev, hphase] <;> linear_combination (2 : R) * hG
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_B_four (n : ℕ) (hn : 4 ≤ n) : Bdata (scaledDigits n) 4 = 2 * (n : ℤ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  norm_num [Bdata, convP, convQ, convPQ, scaledDigits, Nat.cast_sub hn1] <;> ring
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_B_five (n : ℕ) (hn : 4 ≤ n) : Bdata (scaledDigits n) 5 = 2 * (n : ℤ) ^ 2 + 2 * n + 1 := by
  have hn1 : 1 ≤ n := by omega
  norm_num [Bdata, convP, convQ, convPQ, scaledDigits, Nat.cast_sub hn1] <;> ring
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_B_mod_N (n s : ℕ) (hn : 4 ≤ n) :
    (Bdata (scaledDigits n) (s + 5) : ZMod n) = scaledTableN (ZMod n) s ∧
      (Bdata (scaledDigits n) (s + 4) : ZMod n) = scaledTableN (ZMod n) (s + 7) := by
  have hN : (n : ZMod n) = 0 := ZMod.natCast_self n
  induction s with
  | zero =>
    rw [scaled_B_five n hn, scaled_B_four n hn]
    push_cast
    simp [scaledTableN, hN]
  | succ s ih =>
    have hrec := congrArg (fun z : ℤ => (z : ZMod n)) (Bdata_recurrence (scaledDigits n) (s + 4))
    push_cast at hrec
    rw [scaled_digit_cast (ZMod n) n s hn, ih.1, ih.2] at hrec
    constructor
    · rw [scaled_tableN_step (ZMod n) n s hN]
      exact hrec
    · have hp : scaledTableN (ZMod n) (s + 1 + 7) = scaledTableN (ZMod n) s := by
        have heq : (s + 1 + 7) % 8 = s % 8 := by omega
        simp only [scaledTableN, heq]
      rw [hp]
      exact ih.1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_B_mod_G (n s : ℕ) (hn : 4 ≤ n) :
    (Bdata (scaledDigits n) (s + 5) : ZMod (2 * n - 1)) = scaledTableG (ZMod (2 * n - 1)) n s ∧
      (Bdata (scaledDigits n) (s + 4) : ZMod (2 * n - 1)) = scaledTableG (ZMod (2 * n - 1)) n (s + 15) := by
  have hG : 2 * (n : ZMod (2 * n - 1)) = 1 := by
    have hs := ZMod.natCast_self (2 * n - 1)
    have hn1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub hn1] at hs
    push_cast at hs
    linear_combination hs
  induction s with
  | zero =>
    rw [scaled_B_five n hn, scaled_B_four n hn]
    push_cast
    constructor
    · norm_num [scaledTableG]
      linear_combination ((n : ZMod (2 * n - 1)) + 1) * hG
    · norm_num [scaledTableG]
      linear_combination ((n : ZMod (2 * n - 1)) + 1) * hG
  | succ s ih =>
    have hrec := congrArg (fun z : ℤ => (z : ZMod (2 * n - 1))) (Bdata_recurrence (scaledDigits n) (s + 4))
    push_cast at hrec
    rw [scaled_digit_cast (ZMod (2 * n - 1)) n s hn, ih.1, ih.2] at hrec
    constructor
    · rw [scaled_tableG_step (ZMod (2 * n - 1)) n s hG]
      exact hrec
    · have hp : scaledTableG (ZMod (2 * n - 1)) n (s + 1 + 15) = scaledTableG (ZMod (2 * n - 1)) n s := by
        have heq : (s + 1 + 15) % 16 = s % 16 := by omega
        simp only [scaledTableG, heq]
      rw [hp]
      exact ih.1
end D7BalancedCF

-- Component: BalancedScaledRatios-v43-extra.lean
namespace D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_ratio_tail (n j : ℕ) (hj : 4 ≤ j) :
    scaledRatio n j = match j % 4 with
      | 0 => scaledX n
      | 1 => scaledT1 n
      | 2 => scaledT2 n
      | _ => scaledT3 n := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 2 := by omega
  have h3 : j ≠ 3 := by omega
  have hp : (j - 4) % 4 = j % 4 := by omega
  simp only [scaledRatio, if_neg h0, if_neg h1, if_neg h2, if_neg h3, hp]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_ratio_algebra {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (hj : 1 ≤ j) :
    1 - (scaledDigits n (j + 1) : ℝ) * scaledRatio n (j - 1) =
      scaledRatio n (j - 1) * scaledRatio n j := by
  obtain ⟨ht31, ht32, ht21, ht22, ht10, ht11, ht3eq, ht2eq, ht1eq, hxrel⟩ := scaled_tail_facts hn
  obtain ⟨hp31, hp32, hp20, hp21, hp11, hp12, hp01, hp02, hp3eq, hp2eq, hp1eq, hp0eq⟩ := scaled_prefix_facts hn
  by_cases hj4 : j ≤ 4
  · interval_cases j
    all_goals
      norm_num [scaledDigits, scaledRatio, Nat.cast_sub (by omega : 1 ≤ n)]
      nlinarith only [hp0eq, hp1eq, hp2eq, hp3eq]
  · have hj5 : 5 ≤ j := by omega
    rw [scaled_ratio_tail n (j - 1) (by omega), scaled_ratio_tail n j (by omega)]
    obtain ⟨s, hs⟩ : ∃ s : ℕ, j + 1 = s + 6 := ⟨j - 5, by omega⟩
    have hprev : (j - 1) % 4 = (j % 4 + 3) % 4 := by omega
    have hsmod : s % 4 = (j % 4 + 3) % 4 := by omega
    rw [hs, scaled_digit_cast ℝ n s hn]
    have hjmod : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize heq : j % 4 = r at hprev hsmod ⊢
    have hr : r < 4 := by omega
    interval_cases r
    all_goals
      norm_num at hprev hsmod
      norm_num [scaledCoeff, heq, hprev, hsmod]
      nlinarith only [ht3eq, ht2eq, ht1eq, hxrel]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_ratio_bounds {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    0 < scaledRatio n j ∧ scaledRatio n j ≤ ((n : ℝ) + 1) / (n + 2) := by
  obtain ⟨hx0, hx1, hpoly⟩ := scaled_x_facts hn
  obtain ⟨ht31, ht32, ht21, ht22, ht10, ht11, ht3eq, ht2eq, ht1eq, hxrel⟩ := scaled_tail_facts hn
  obtain ⟨hp31, hp32, hp20, hp21, hp11, hp12, hp01, hp02, hp3eq, hp2eq, hp1eq, hp0eq⟩ := scaled_prefix_facts hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hM : (4 / 5 : ℝ) ≤ ((n : ℝ) + 1) / (n + 2) := by
    apply (le_div_iff₀ hden).mpr
    linarith
  have hinv : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel (by positivity)
  have hxM : scaledX n ≤ ((n : ℝ) + 1) / (n + 2) := by
    apply (le_div_iff₀ hden).mpr
    have hp : 0 ≤ ((n : ℝ) + 2) * (1 - 1 / (n : ℝ) - scaledX n) :=
      mul_nonneg (by positivity) (by linarith)
    have hi : 0 ≤ 1 / (n : ℝ) := by positivity
    nlinarith only [hp, hinv, hi]
  have hp2lower : 1 < (n : ℝ) * scaledP2 n := by
    have hp : 0 < (1 - scaledP3 n) * scaledP2 n := mul_pos (by linarith) hp20
    nlinarith only [hp2eq, hp]
  have hp1M : scaledP1 n ≤ ((n : ℝ) + 1) / (n + 2) := by
    apply (le_div_iff₀ hden).mpr
    have hp : 0 < ((n : ℝ) * scaledP2 n - 1) * scaledP1 n :=
      mul_pos (by linarith) (by linarith)
    have heq := congrArg (fun z : ℝ => (n : ℝ) * z) hp1eq
    nlinarith only [hp, heq, hp12]
  unfold scaledRatio
  split_ifs
  · exact ⟨by linarith, (by linarith : scaledP0 n ≤ 4 / 5).trans hM⟩
  · exact ⟨by linarith, hp1M⟩
  · exact ⟨hp20, (by linarith : scaledP2 n ≤ 4 / 5).trans hM⟩
  · exact ⟨by linarith, (by linarith : scaledP3 n ≤ 4 / 5).trans hM⟩
  · split
    · exact ⟨by linarith, hxM⟩
    · exact ⟨ht10, (by linarith : scaledT1 n ≤ 4 / 5).trans hM⟩
    · exact ⟨by linarith, (by linarith : scaledT2 n ≤ 4 / 5).trans hM⟩
    · exact ⟨by linarith, (by linarith : scaledT3 n ≤ 4 / 5).trans hM⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_alpha_q_facts {n : ℕ} (hn : 4 ≤ n) :
    0 < scaledAlpha n ∧ scaledAlpha n < 1 / 3 ∧
      0 < scaledQ n ∧ 2 * (n : ℝ) * scaledQ n < 1 ∧
      (2 * (n : ℝ) + 3 + scaledQ n) * scaledAlpha n = 2 := by
  obtain ⟨hp31, hp32, hp20, hp21, hp11, hp12, hp01, hp02, hp3eq, hp2eq, hp1eq, hp0eq⟩ := scaled_prefix_facts hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < scaledQ n := by dsimp [scaledQ]; linarith
  have hP0 : scaledP0 n * (2 + scaledP2 n) = 1 + scaledP2 n := by
    linear_combination (1 + scaledP2 n) * hp0eq - scaledP0 n * hp1eq
  have hQ : scaledQ n * (2 + scaledP2 n) = scaledP2 n := by
    dsimp [scaledQ]
    linear_combination 2 * hP0
  have hQrel : (2 * (n : ℝ) - 1 + 2 * scaledP3 n) * scaledQ n = 1 := by
    linear_combination ((n : ℝ) - 1 + scaledP3 n) * hQ + (1 - scaledQ n) * hp2eq
  have hprod : 0 < (2 * scaledP3 n - 1) * scaledQ n := mul_pos (by linarith) hq0
  have hq1 : 2 * (n : ℝ) * scaledQ n < 1 := by nlinarith only [hQrel, hprod]
  have hden : 0 < (n : ℝ) + 1 + scaledP0 n := by linarith
  have ha0 : 0 < scaledAlpha n := one_div_pos.mpr hden
  have harel : ((n : ℝ) + 1 + scaledP0 n) * scaledAlpha n = 1 := mul_one_div_cancel (ne_of_gt hden)
  have hnp : 0 ≤ ((n : ℝ) - 4) * scaledAlpha n := mul_nonneg (by linarith) (le_of_lt ha0)
  have hpp : 0 < scaledP0 n * scaledAlpha n := mul_pos (by linarith) ha0
  have ha3 : scaledAlpha n < 1 / 3 := by nlinarith only [harel, hnp, hpp]
  refine ⟨ha0, ha3, hq0, hq1, ?_⟩
  dsimp [scaledQ]
  linear_combination 2 * harel

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_error_scales {n : ℕ} (hn : 4 ≤ n) :
    ErrorScales (scaledDigits n) (scaledAlpha n) := by
  obtain ⟨ha0, ha3, hq0, hq1, hrel⟩ := scaled_alpha_q_facts hn
  apply scales_of_ratio_algebra (scaledDigits n) (scaledAlpha n) (scaledRatio n)
    (((n : ℝ) + 1) / (n + 2)) ha0
  · have hden : (n : ℝ) + 1 + scaledP0 n ≠ 0 := by
      have h := scaled_prefix_facts hn
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [h.2.2.2.2.2.2.1]
    norm_num [scaledDigits, scaledRatio, scaledAlpha]
    field_simp
  · exact scaled_ratio_algebra hn
  · exact scaled_ratio_bounds hn
  · apply (div_lt_iff₀ (show (0 : ℝ) < (n : ℝ) + 2 by positivity)).mpr
    linarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_eta_step {n : ℕ} (hn : 4 ≤ n) :
    ∀ j, eta (scaledDigits n) (scaledAlpha n) (j + 1) =
      scaledRatio n j * eta (scaledDigits n) (scaledAlpha n) j := by
  apply eta_step_of_algebra
  · have hp0 := (scaled_ratio_bounds hn 0).1
    have hden : (n : ℝ) + 1 + scaledP0 n ≠ 0 := by
      have hp : 0 < scaledP0 n := by simpa [scaledRatio] using hp0
      positivity
    norm_num [scaledDigits, scaledRatio, scaledAlpha]
    field_simp
  · exact scaled_ratio_algebra hn

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_complete_quotient {n j : ℕ} (hn : 4 ≤ n) (hj : 1 ≤ j) :
    eta (scaledDigits n) (scaledAlpha n) (j - 1) / eta (scaledDigits n) (scaledAlpha n) j =
      (scaledDigits n (j + 1) : ℝ) + scaledRatio n j :=
  complete_quotient_of_step (scaled_eta_step hn) hj ((scaled_error_scales hn).positive j)

end D7BalancedCF

-- Component: BalancedScaledSmall-v38-extra.lean
namespace D7BalancedArithmetic

/- In a small-quotient phase, a return with first index 4n has its other
coefficient within one four-unit interval of the complete quotient bound. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_near_index (n t l : ℕ) (T : ℝ)
    (hn : 4 ≤ n) (ht : 2 ≤ t) (htn : t < n) (hl4 : 4 ∣ l)
    (hT0 : 1 < T) (hT1 : (t : ℝ) * (T - 1) < 1)
    (hlo : ((l : ℝ) - 1) * T - 1 < 4 * n)
    (hhi : (4 * n : ℝ) < ((l : ℝ) + 1) * T + 1) :
    4 * t ≤ l ∧ l ≤ 4 * n := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have htnR : (t : ℝ) + 1 ≤ n := by exact_mod_cast (show t + 1 ≤ n by omega)
  have hlup : l ≤ 4 * n := by
    by_contra hz
    obtain ⟨q, hq⟩ := hl4
    have hlR : 4 * (n : ℝ) + 4 ≤ l := by exact_mod_cast (show 4 * n + 4 ≤ l by omega)
    have hp : 0 ≤ ((l : ℝ) - 1) * (T - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hlo, hp, hlR]
  have hllow : 4 * t ≤ l := by
    by_contra hz
    obtain ⟨q, hq⟩ := hl4
    have hlN : l + 4 ≤ 4 * t := by omega
    have hlR : (l : ℝ) + 4 ≤ 4 * t := by exact_mod_cast hlN
    have hp : 0 ≤ (4 * (t : ℝ) - 4 - l) * (t + 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hq : 0 ≤ ((l : ℝ) + 1) * ((t : ℝ) + 1 - t * T) :=
      mul_nonneg (by positivity) (by linarith)
    have hs := mul_lt_mul_of_pos_left hhi (show (0 : ℝ) < t by linarith)
    have hnprod : 0 ≤ (t : ℝ) * ((n : ℝ) - t - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith only [hp, hq, hs, hnprod, htR]
  exact ⟨hllow, hlup⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_first_phase_easy (n k l : ℕ) (rho : ℝ)
    (hn : 4 ≤ n) (hk : 8 * n ≤ k) (hl : 4 ≤ l)
    (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1) :
    (4 * (n : ℝ) + 1) * (1 + rho) ≤ (k : ℝ) + l * rho := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : 8 * (n : ℝ) ≤ k := by exact_mod_cast hk
  have hlR : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 ≤ ((l : ℝ) - 4) * rho := mul_nonneg (by linarith) hr0
  have hq : 0 ≤ (4 * (n : ℝ) - 3) * (1 - rho) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hkR, hp, hq]

/- The third tail phase has a small denominator ratio because its preceding
partial quotient is n-2. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_third_phase_easy (n k l : ℕ) (rho : ℝ)
    (hn : 4 ≤ n) (hkl : 4 * n + l ≤ k) (hl : 8 ≤ l)
    (hr0 : 0 ≤ rho) (hr1 : ((n : ℝ) - 2) * rho ≤ 1) :
    (4 * (n : ℝ) + 1) * (1 + rho) ≤ (k : ℝ) + l * rho := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : 4 * (n : ℝ) + l ≤ k := by exact_mod_cast hkl
  have hlR : (8 : ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 ≤ ((l : ℝ) - 8) * (1 + rho) := mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ ((n : ℝ) - 4) * rho := mul_nonneg (by linarith) hr0
  have hrhalf : rho ≤ 1 / 2 := by nlinarith only [hr1, hq]
  nlinarith only [hkR, hp, hr1, hrhalf]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_zero_phase_return (n m k l : ℕ) (e rho : ℝ)
    (hn : 4 ≤ n) (hm : m < 2) (hl : 4 * n ≤ l)
    (he : 2 / 3 ≤ e) (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1)
    (hlo : ((l : ℝ) - 1) * (2 - (m : ℝ) + e) - 1 < k) :
    (4 * (n : ℝ) + 1) * ((m : ℝ) + 1 + rho) ≤ (k : ℝ) + l * ((m : ℝ) + rho) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
  have hlR : 4 * (n : ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 ≤ ((l : ℝ) - 4 * n) * (2 + e + rho) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ (4 * (n : ℝ)) * (1 - m) := mul_nonneg (by positivity) (by linarith)
  have heprod : 0 ≤ (4 * (n : ℝ) - 1) * (e - 2 / 3) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hlo, hp, hq, heprod, hnR, hr1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_prefix_third_return (n m k l : ℕ) (e rho : ℝ)
    (hn : 4 ≤ n) (hm : m + 1 < n) (hl : 8 * n - 12 ≤ l)
    (he : 1 / 2 ≤ e) (hr0 : 0 ≤ rho)
    (hlo : ((l : ℝ) - 1) * ((n : ℝ) - 1 - m + e) - 1 < k) :
    (4 * (n : ℝ) + 1) * ((m : ℝ) + 1 + rho) ≤ (k : ℝ) + l * ((m : ℝ) + rho) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm
  have hlN : 8 * n ≤ l + 12 := by omega
  have hlR : 8 * (n : ℝ) - 12 ≤ l := by
    have hc : 8 * (n : ℝ) ≤ l + 12 := by exact_mod_cast hlN
    linarith
  have hp : 0 ≤ ((l : ℝ) - (8 * n - 12)) * (n - 1 + e + rho) :=
    mul_nonneg (by linarith) (by linarith)
  have hmprod : 0 ≤ (4 * (n : ℝ)) * (n - 2 - m) := mul_nonneg (by positivity) (by linarith)
  have heprod : 0 ≤ (8 * (n : ℝ) - 13) * (e - 1 / 2) := mul_nonneg (by linarith) (by linarith)
  have hrprod : 0 ≤ (4 * (n : ℝ) - 13) * rho := mul_nonneg (by linarith) hr0
  have hnprod : 0 ≤ ((n : ℝ) - 4) * (4 * n - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hlo, hp, hmprod, heprod, hrprod, hnprod, hnR]

end D7BalancedArithmetic

-- Component: BalancedScaledFirst-v44-extra.lean
namespace D7BalancedArithmetic

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem int_remainder_dvd (g a q r : ℤ) (h : g ∣ a) (heq : a = g * q + r) : g ∣ r := by
  have hq : g ∣ g * q := ⟨q, rfl⟩
  have hs := dvd_sub h hq
  rw [heq] at hs
  simpa only [add_sub_cancel_left] using hs

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem small_remainder_false (g r : ℕ) (hg : 7 ≤ g) (hr : 0 < r) (hr6 : r ≤ 6)
    (hd : (g : ℤ) ∣ (r : ℤ)) : False := by
  have hdN : g ∣ r := by exact_mod_cast hd
  have hle := Nat.le_of_dvd hr hdN
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_tail_first_index_false (n k l : ℕ) (hn : 4 ≤ n)
    (hk : k = 4 * n) (hl0 : 4 * n - 8 ≤ l) (hl1 : l ≤ 4 * n) (hl4 : 4 ∣ l)
    (hmod : (((2 * n - 1 : ℕ) : ℤ) ∣ ((n : ℤ) + 2) * k + (1 - (n : ℤ)) * l) ∨
      (((2 * n - 1 : ℕ) : ℤ) ∣ (l : ℤ))) : False := by
  have hg : 7 ≤ 2 * n - 1 := by omega
  have hgZ : (((2 * n - 1 : ℕ) : ℤ)) = 2 * (n : ℤ) - 1 := by omega
  have hkZ : (k : ℤ) = 4 * (n : ℤ) := by exact_mod_cast hk
  have hcases : l = 4 * n - 8 ∨ l = 4 * n - 4 ∨ l = 4 * n := by
    obtain ⟨j, hj⟩ := hl4
    omega
  rcases hcases with h0 | h1 | h2
  · have hlZ : (l : ℤ) = 4 * (n : ℤ) - 8 := by
      have hN : l + 8 = 4 * n := by omega
      have hZ : (l : ℤ) + 8 = 4 * n := by exact_mod_cast hN
      linarith
    rcases hmod with hmod | hmod
    · have heq : ((n : ℤ) + 2) * k + (1 - (n : ℤ)) * l = (((2 * n - 1 : ℕ) : ℤ)) * (10) + (2) := by
        rw [hkZ, hlZ, hgZ]
        ring
      have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (10) (2) hmod heq
      exact small_remainder_false (2 * n - 1) 2 hg (by norm_num) (by norm_num) hd
    · have heq : (l : ℤ) = (((2 * n - 1 : ℕ) : ℤ)) * (2) + (-6) := by
        rw [hlZ, hgZ]
        ring
      have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (2) (-6) hmod heq
      have hdpos : (((2 * n - 1 : ℕ) : ℤ)) ∣ (6 : ℤ) := by simpa only [dvd_neg] using hd
      exact small_remainder_false (2 * n - 1) 6 hg (by norm_num) (by norm_num) hdpos
  · have hlZ : (l : ℤ) = 4 * (n : ℤ) - 4 := by
      have hN : l + 4 = 4 * n := by omega
      have hZ : (l : ℤ) + 4 = 4 * n := by exact_mod_cast hN
      linarith
    rcases hmod with hmod | hmod
    · have heq : ((n : ℤ) + 2) * k + (1 - (n : ℤ)) * l = (((2 * n - 1 : ℕ) : ℤ)) * (8) + (4) := by
        rw [hkZ, hlZ, hgZ]
        ring
      have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (8) (4) hmod heq
      exact small_remainder_false (2 * n - 1) 4 hg (by norm_num) (by norm_num) hd
    · have heq : (l : ℤ) = (((2 * n - 1 : ℕ) : ℤ)) * (2) + (-2) := by
        rw [hlZ, hgZ]
        ring
      have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (2) (-2) hmod heq
      have hdpos : (((2 * n - 1 : ℕ) : ℤ)) ∣ (2 : ℤ) := by simpa only [dvd_neg] using hd
      exact small_remainder_false (2 * n - 1) 2 hg (by norm_num) (by norm_num) hdpos
  · have hlZ : (l : ℤ) = 4 * (n : ℤ) - 0 := by
      have hN : l + 0 = 4 * n := by omega
      have hZ : (l : ℤ) + 0 = 4 * n := by exact_mod_cast hN
      linarith
    rcases hmod with hmod | hmod
    · have heq : ((n : ℤ) + 2) * k + (1 - (n : ℤ)) * l = (((2 * n - 1 : ℕ) : ℤ)) * (6) + (6) := by
        rw [hkZ, hlZ, hgZ]
        ring
      have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (6) (6) hmod heq
      exact small_remainder_false (2 * n - 1) 6 hg (by norm_num) (by norm_num) hd
    · have heq : (l : ℤ) = (((2 * n - 1 : ℕ) : ℤ)) * (2) + (2) := by
        rw [hlZ, hgZ]
        ring
      have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (2) (2) hmod heq
      exact small_remainder_false (2 * n - 1) 2 hg (by norm_num) (by norm_num) hd
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_prefix_first_index_false (n k l : ℕ) (hn : 4 ≤ n)
    (hk : k = 4 * n) (hl0 : 4 * n - 4 ≤ l) (hl1 : l ≤ 4 * n) (hl4 : 4 ∣ l)
    (hmod : (((2 * n - 1 : ℕ) : ℤ) ∣ ((n : ℤ) + 1) * k + (n : ℤ) * l)) : False := by
  have hg : 7 ≤ 2 * n - 1 := by omega
  have hgZ : (((2 * n - 1 : ℕ) : ℤ)) = 2 * (n : ℤ) - 1 := by omega
  have hkZ : (k : ℤ) = 4 * (n : ℤ) := by exact_mod_cast hk
  have hcases : l = 4 * n - 4 ∨ l = 4 * n := by
    obtain ⟨j, hj⟩ := hl4
    omega
  rcases hcases with h0 | h1
  · have hlZ : (l : ℤ) = 4 * (n : ℤ) - 4 := by
      have hN : l + 4 = 4 * n := by omega
      have hZ : (l : ℤ) + 4 = 4 * n := by exact_mod_cast hN
      linarith
    have heq : ((n : ℤ) + 1) * k + (n : ℤ) * l = (((2 * n - 1 : ℕ) : ℤ)) * (4 * (n : ℤ) + 2) + (2) := by
      rw [hkZ, hlZ, hgZ]
      ring
    have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (4 * (n : ℤ) + 2) (2) hmod heq
    exact small_remainder_false (2 * n - 1) 2 hg (by norm_num) (by norm_num) hd
  · have hlZ : (l : ℤ) = 4 * (n : ℤ) - 0 := by
      have hN : l + 0 = 4 * n := by omega
      have hZ : (l : ℤ) + 0 = 4 * n := by exact_mod_cast hN
      linarith
    have heq : ((n : ℤ) + 1) * k + (n : ℤ) * l = (((2 * n - 1 : ℕ) : ℤ)) * (4 * (n : ℤ) + 4) + (4) := by
      rw [hkZ, hlZ, hgZ]
      ring
    have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (4 * (n : ℤ) + 4) (4) hmod heq
    exact small_remainder_false (2 * n - 1) 4 hg (by norm_num) (by norm_num) hd

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_first_phase_reduce (n k l : ℕ) (T rho : ℝ)
    (hn : 4 ≤ n) (hpos : 1 ≤ k + l) (hk : 4 * n ∣ k) (hl : 4 ∣ l)
    (hT0 : 1 < T) (hT1 : T < 3 / 2) (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1)
    (hlo : ((l : ℝ) - 1) * T - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * T + 1) (hkne : k ≠ 4 * n) :
    (4 * (n : ℝ) + 1) * (1 + rho) ≤ (k : ℝ) + l * rho := by
  have hlpos : 0 < l := by
    by_contra hz
    have hl0 : l = 0 := by omega
    have hkpos : 0 < k := by omega
    have hkbig := Nat.le_of_dvd hkpos hk
    have hkR : 4 * (n : ℝ) ≤ k := by exact_mod_cast hkbig
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hl0] at hhi
    norm_num at hhi
    linarith
  have hlbig : 4 ≤ l := Nat.le_of_dvd hlpos hl
  have hkbig : l ≤ k := return_k_ge_l (by norm_num : 3 ≤ 4) (by omega)
    (dvd_trans (show 4 ∣ 4 * n from ⟨n, rfl⟩) hk) hl (le_of_lt hT0) hlo
  have hkpos : 0 < k := by omega
  have hk2 := multiple_two_le (by omega : 0 < 4 * n) hkpos hk hkne
  have hk8 : 8 * n ≤ k := by omega
  exact scaled_first_phase_easy n k l rho hn hk8 hlbig hr0 hr1

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_tail_first_return (n k l : ℕ) (T rho : ℝ)
    (hn : 4 ≤ n) (hpos : 1 ≤ k + l) (hk : 4 * n ∣ k) (hl : 4 ∣ l)
    (hT0 : 1 < T) (hT1 : ((n : ℝ) - 2) * (T - 1) < 1)
    (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1) (hmod : (((2 * n - 1 : ℕ) : ℤ) ∣ ((n : ℤ) + 2) * k + (1 - (n : ℤ)) * l) ∨
      (((2 * n - 1 : ℕ) : ℤ) ∣ (l : ℤ)))
    (hlo : ((l : ℝ) - 1) * T - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * T + 1) :
    (4 * (n : ℝ) + 1) * (1 + rho) ≤ (k : ℝ) + l * rho := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hTMax : T < 3 / 2 := by
    have hp : 0 ≤ ((n : ℝ) - 4) * (T - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hT1, hp]
  apply scaled_first_phase_reduce n k l T rho hn hpos hk hl hT0 hTMax hr0 hr1 hlo hhi
  intro hkEq
  have htNat : 2 ≤ n - 2 := by omega
  have htReal : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    norm_num only [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, Nat.cast_one]
  have hnear := scaled_near_index n (n - 2) l T hn htNat (by omega) hl hT0
    (by simpa only [htReal] using hT1) (by simpa only [hkEq, Nat.cast_mul, Nat.cast_ofNat] using hlo)
    (by simpa only [hkEq, Nat.cast_mul, Nat.cast_ofNat] using hhi)
  apply scaled_tail_first_index_false n k l hn hkEq _ hnear.2 hl hmod
  omega
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_prefix_first_return (n k l : ℕ) (T rho : ℝ)
    (hn : 4 ≤ n) (hpos : 1 ≤ k + l) (hk : 4 * n ∣ k) (hl : 4 ∣ l)
    (hT0 : 1 < T) (hT1 : ((n : ℝ) - 1) * (T - 1) < 1)
    (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1) (hmod : (((2 * n - 1 : ℕ) : ℤ) ∣ ((n : ℤ) + 1) * k + (n : ℤ) * l))
    (hlo : ((l : ℝ) - 1) * T - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * T + 1) :
    (4 * (n : ℝ) + 1) * (1 + rho) ≤ (k : ℝ) + l * rho := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hTMax : T < 3 / 2 := by
    have hp : 0 ≤ ((n : ℝ) - 3) * (T - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hT1, hp]
  apply scaled_first_phase_reduce n k l T rho hn hpos hk hl hT0 hTMax hr0 hr1 hlo hhi
  intro hkEq
  have htNat : 2 ≤ n - 1 := by omega
  have htReal : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    norm_num only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_ofNat, Nat.cast_one]
  have hnear := scaled_near_index n (n - 1) l T hn htNat (by omega) hl hT0
    (by simpa only [htReal] using hT1) (by simpa only [hkEq, Nat.cast_mul, Nat.cast_ofNat] using hlo)
    (by simpa only [hkEq, Nat.cast_mul, Nat.cast_ofNat] using hhi)
  apply scaled_prefix_first_index_false n k l hn hkEq _ hnear.2 hl hmod
  omega
end D7BalancedArithmetic

-- Component: BalancedScaledOther-v45-extra.lean
namespace D7BalancedArithmetic

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_l_positive (k l : ℕ) (T : ℝ) (hpos : 1 ≤ k + l) (hk4 : 4 ∣ k)
    (hT : T < 3) (hhi : (k : ℝ) < ((l : ℝ) + 1) * T + 1) : 0 < l := by
  by_contra hz
  have hl0 : l = 0 := by omega
  have hkbig := Nat.le_of_dvd (by omega : 0 < k) hk4
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hkbig
  rw [hl0] at hhi
  norm_num at hhi
  linarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_third_phase_return (n k l : ℕ) (T rho : ℝ)
    (hn : 4 ≤ n) (hpos : 1 ≤ k + l) (hk4 : 4 ∣ k) (hl4 : 4 ∣ l)
    (hT0 : 4 / 3 < T) (hT1 : T < 3 / 2)
    (hr0 : 0 ≤ rho) (hr1 : ((n : ℝ) - 2) * rho ≤ 1)
    (hindex : (((4 * n : ℕ) : ℤ) ∣ (k : ℤ) - l))
    (hmod : (((2 * n - 1 : ℕ) : ℤ) ∣ -2 * (k : ℤ) + 3 * l) ∨
      (((2 * n - 1 : ℕ) : ℤ) ∣ ((n : ℤ) - 2) * k + l))
    (hlo : ((l : ℝ) - 1) * T - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * T + 1) :
    (4 * (n : ℝ) + 1) * (1 + rho) ≤ (k : ℝ) + l * rho := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlpos := scaled_l_positive k l T hpos hk4 (by linarith) hhi
  have hlbig : 4 ≤ l := Nat.le_of_dvd hlpos hl4
  have hkl : l ≤ k := return_k_ge_l (by norm_num : 3 ≤ 4) (by omega) hk4 hl4 (by linarith) hlo
  have hsub : 4 * n ∣ k - l := by
    have hcast : ((k - l : ℕ) : ℤ) = (k : ℤ) - l := by rw [Nat.cast_sub hkl]
    have hZ : (((4 * n : ℕ) : ℤ) ∣ ((k - l : ℕ) : ℤ)) := by rwa [hcast]
    exact_mod_cast hZ
  obtain ⟨j, hj⟩ := hsub
  have hkJ : k = l + 4 * n * j := by omega
  have hjpos : 1 ≤ j := by
    by_contra hz
    have hj0 : j = 0 := by omega
    have hkEq : k = l := by simpa only [hj0, Nat.mul_zero, Nat.add_zero] using hkJ
    have hgZ : (((2 * n - 1 : ℕ) : ℤ)) = 2 * (n : ℤ) - 1 := by omega
    have hldiv : 2 * n - 1 ∣ l := by
      rcases hmod with hd | hd
      · rw [hkEq] at hd
        have heq : -2 * (l : ℤ) + 3 * l = l := by ring
        rw [heq] at hd
        exact_mod_cast hd
      · rw [hkEq] at hd
        have hterm : (((2 * n - 1 : ℕ) : ℤ)) ∣ (((2 * n - 1 : ℕ) : ℤ)) * l := ⟨l, rfl⟩
        have htwo := dvd_mul_of_dvd_right hd (2 : ℤ)
        have hs := dvd_sub hterm htwo
        have heq : (((2 * n - 1 : ℕ) : ℤ)) * l - 2 * (((n : ℤ) - 2) * l + l) = l := by
          rw [hgZ]
          ring
        rw [heq] at hs
        exact_mod_cast hs
    have hlge := Nat.le_of_dvd hlpos hldiv
    have hl7 : 7 ≤ l := by omega
    have hl7R : (7 : ℝ) ≤ l := by exact_mod_cast hl7
    have hp : 0 ≤ ((l : ℝ) - 7) * (T - 1) := mul_nonneg (by linarith) (by linarith)
    rw [hkEq] at hlo
    nlinarith only [hlo, hp, hT0]
  have hklarge : 4 * n + l ≤ k := by
    have hp := Nat.mul_le_mul_left (4 * n) hjpos
    omega
  have hlne : l ≠ 4 := by
    intro hlEq
    have hkR : 4 * (n : ℝ) + 4 ≤ k := by exact_mod_cast (show 4 * n + 4 ≤ k by omega)
    rw [hlEq] at hhi
    norm_num at hhi
    linarith
  have hl8 := multiple_two_le (by norm_num : 0 < 4) hlpos hl4 hlne
  exact scaled_third_phase_easy n k l rho hn hklarge hl8 hr0 hr1

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_single_large_return (n k l : ℕ) (e rho : ℝ)
    (hn : 4 ≤ n) (hl : 4 * n ≤ l) (he : 2 / 3 ≤ e) (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1)
    (hlo : ((l : ℝ) - 1) * (1 + e) - 1 < k) :
    (4 * (n : ℝ) + 1) * (1 + rho) ≤ (k : ℝ) + l * rho := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlR : 4 * (n : ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 ≤ ((l : ℝ) - 4 * n) * (1 + e + rho) := mul_nonneg (by linarith) (by linarith)
  have heprod : 0 ≤ (4 * (n : ℝ) - 1) * (e - 2 / 3) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hlo, hp, heprod, hnR, hr1]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_prefix_initial_return (n k l : ℕ) (T : ℝ)
    (hn : 4 ≤ n) (hpos : 1 ≤ k + l) (hk4 : 4 ∣ k) (hl4 : 4 ∣ l)
    (hlN : 4 * n ∣ l) (hT0 : 1 < T) (hT1 : T < 2)
    (hlo : ((l : ℝ) - 1) * T - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * T + 1) :
    (4 * n + 1) * n ≤ k * (n + 1) + l := by
  have hlpos := scaled_l_positive k l T hpos hk4 (by linarith) hhi
  have hlbig := Nat.le_of_dvd hlpos hlN
  have hkbig : l ≤ k := return_k_ge_l (by norm_num : 3 ≤ 4) (by omega) hk4 hl4 (le_of_lt hT0) hlo
  have hp := Nat.mul_le_mul_right (n + 1) hkbig
  have hq := Nat.mul_le_mul_right (n + 2) hlbig
  nlinarith only [hp, hq]

end D7BalancedArithmetic

-- Component: BalancedScaledInputs-v54-extra.lean
namespace D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem multiple_divisor (r d : ℕ) (X : ℤ) (h : (d : ℤ) ∣ X) :
    (((r * d : ℕ) : ℤ)) ∣ (r : ℤ) * X := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [hz]
  push_cast
  ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem residue_lift (r d g m k l : ℕ) (B Bp x y : ℤ) (hr : 0 < r)
    (hkr : r ∣ k) (hlr : r ∣ l)
    (hdiv : (((r * d * g : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) * B + (l : ℤ) * Bp)
    (hB : (B : ZMod d) = x) (hBp : (Bp : ZMod d) = y) :
    (((r * d : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) * x + (l : ℤ) * y := by
  obtain ⟨a, hka⟩ := hkr
  obtain ⟨b, hlb⟩ := hlr
  have hsmall := divided_B_lattice r d g k l m a b B Bp hr hka hlb hdiv
  have hd : (d : ℤ) ∣ ((a : ℤ) + m * b) * B + (b : ℤ) * Bp :=
    dvd_trans (show (d : ℤ) ∣ ((d * g : ℕ) : ℤ) from ⟨g, by push_cast <;> rfl⟩) hsmall
  have hmap := residue_linear_map d ((a : ℤ) + m * b) b B Bp x y hd hB hBp
  have hmult := multiple_divisor r d _ hmap
  have heq : (r : ℤ) * (((a : ℤ) + m * b) * x + (b : ℤ) * y) =
      ((k : ℤ) + m * l) * x + (l : ℤ) * y := by
    rw [hka, hlb]
    push_cast
    ring
  rwa [heq] at hmult

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_return_residues (n s m k l : ℕ) (hn : 4 ≤ n) (hk4 : 4 ∣ k) (hl4 : 4 ∣ l)
    (hdiv : (((4 * n * (2 * n - 1) : ℕ) : ℤ)) ∣
      ((k : ℤ) + m * l) * Bdata (scaledDigits n) (s + 5) +
        (l : ℤ) * Bdata (scaledDigits n) (s + 4)) :
    match s % 4 with
    | 0 =>
      ((((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l)) ∧
        ((((2 * n - 1 : ℕ) : ℤ)) ∣ ((n : ℤ) + 2) * ((k : ℤ) + m * l) + (1 - (n : ℤ)) * l ∨
         (((2 * n - 1 : ℕ) : ℤ)) ∣ (l : ℤ))
    | 1 =>
      ((((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) + l) ∧
        ((((2 * n - 1 : ℕ) : ℤ)) ∣ 3 * ((k : ℤ) + m * l) + ((n : ℤ) + 2) * l ∨
         (((2 * n - 1 : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l))
    | 2 =>
      ((((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) - l) ∧
        ((((2 * n - 1 : ℕ) : ℤ)) ∣ -2 * ((k : ℤ) + m * l) + 3 * l ∨
         (((2 * n - 1 : ℕ) : ℤ)) ∣ ((n : ℤ) - 2) * ((k : ℤ) + m * l) + l)
    | _ => (((4 * n : ℕ) : ℤ)) ∣ (l : ℤ) := by
  have hN := scaled_B_mod_N n s hn
  have hG := scaled_B_mod_G n s hn
  have hg : (((2 * n - 1 : ℕ) : ℤ)) ∣
      ((k : ℤ) + m * l) * Bdata (scaledDigits n) (s + 5) +
        (l : ℤ) * Bdata (scaledDigits n) (s + 4) :=
    dvd_trans (show (((2 * n - 1 : ℕ) : ℤ)) ∣ (((4 * n * (2 * n - 1) : ℕ) : ℤ)) from
      ⟨4 * n, by push_cast <;> ring⟩) hdiv
  have hgZ : (((2 * n - 1 : ℕ) : ℤ)) = 2 * (n : ℤ) - 1 := by omega
  have h8 : s % 8 = (s % 16) % 8 := by omega
  have hp8 : (s + 7) % 8 = ((s % 16) + 7) % 8 := by omega
  have hp16 : (s + 15) % 16 = ((s % 16) + 15) % 16 := by omega
  have h4 : s % 4 = (s % 16) % 4 := by omega
  have hs : s % 16 < 16 := Nat.mod_lt _ (by norm_num)
  generalize hres : s % 16 = t at h8 hp8 hp16 h4 hs
  interval_cases t

  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (1) (0)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (1) + (l : ℤ) * (0) = ((k : ℤ) + m * l) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) := hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) ((n : ℤ) + 2) (-(n : ℤ) + 1)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * ((n : ℤ) + 2) + (l : ℤ) * (-(n : ℤ) + 1) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + (((n : ℤ) + 2) * ((k : ℤ) + m * l) + (1 - (n : ℤ)) * l) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inl hsmall⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (1) (1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (1) + (l : ℤ) * (1) = ((k : ℤ) + m * l) + l := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) + l := hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (3) ((n : ℤ) + 2)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (3) + (l : ℤ) * ((n : ℤ) + 2) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + (3 * ((k : ℤ) + m * l) + ((n : ℤ) + 2) * l) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inl hsmall⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-1) (1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (-1) + (l : ℤ) * (1) = -(((k : ℤ) + m * l) - l) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) - l := dvd_neg.mp hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-2) (3)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (-2) + (l : ℤ) * (3) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + (-2 * ((k : ℤ) + m * l) + 3 * l) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inl hsmall⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (0) (-1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (0) + (l : ℤ) * (-1) = -((l : ℤ)) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ (l : ℤ) := dvd_neg.mp hIndex
    exact hIdx
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-1) (0)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (-1) + (l : ℤ) * (0) = -(((k : ℤ) + m * l)) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) := dvd_neg.mp hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (0) (1)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (0) + (l : ℤ) * (1) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + ((l : ℤ)) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inr hsmall⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-1) (-1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (-1) + (l : ℤ) * (-1) = -(((k : ℤ) + m * l) + l) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) + l := dvd_neg.mp hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (1) (0)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (1) + (l : ℤ) * (0) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + (((k : ℤ) + m * l)) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inr hsmall⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (1) (-1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (1) + (l : ℤ) * (-1) = ((k : ℤ) + m * l) - l := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) - l := hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) ((n : ℤ) - 2) (1)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * ((n : ℤ) - 2) + (l : ℤ) * (1) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + (((n : ℤ) - 2) * ((k : ℤ) + m * l) + l) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inr hsmall⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (0) (1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (0) + (l : ℤ) * (1) = (l : ℤ) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ (l : ℤ) := hIndex
    exact hIdx
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (1) (0)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (1) + (l : ℤ) * (0) = ((k : ℤ) + m * l) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) := hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) ((n : ℤ) - 3) ((n : ℤ) - 1)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * ((n : ℤ) - 3) + (l : ℤ) * ((n : ℤ) - 1) =
        (((2 * n - 1 : ℕ) : ℤ)) * (((k : ℤ) + m * l)) + -(((n : ℤ) + 2) * ((k : ℤ) + m * l) + (1 - (n : ℤ)) * l) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (((k : ℤ) + m * l)) _ hmap hrem
    exact ⟨hIdx, Or.inl (dvd_neg.mp hsmall)⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (1) (1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (1) + (l : ℤ) * (1) = ((k : ℤ) + m * l) + l := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) + l := hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-3) ((n : ℤ) - 3)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (-3) + (l : ℤ) * ((n : ℤ) - 3) =
        (((2 * n - 1 : ℕ) : ℤ)) * ((l : ℤ)) + -(3 * ((k : ℤ) + m * l) + ((n : ℤ) + 2) * l) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ ((l : ℤ)) _ hmap hrem
    exact ⟨hIdx, Or.inl (dvd_neg.mp hsmall)⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-1) (1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (-1) + (l : ℤ) * (1) = -(((k : ℤ) + m * l) - l) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) - l := dvd_neg.mp hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (2) (-3)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (2) + (l : ℤ) * (-3) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + -(-2 * ((k : ℤ) + m * l) + 3 * l) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inl (dvd_neg.mp hsmall)⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (0) (-1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (0) + (l : ℤ) * (-1) = -((l : ℤ)) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ (l : ℤ) := dvd_neg.mp hIndex
    exact hIdx
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-1) (0)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (-1) + (l : ℤ) * (0) = -(((k : ℤ) + m * l)) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) := dvd_neg.mp hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (0) (-1)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (0) + (l : ℤ) * (-1) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + -((l : ℤ)) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inr (dvd_neg.mp hsmall)⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-1) (-1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (-1) + (l : ℤ) * (-1) = -(((k : ℤ) + m * l) + l) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) + l := dvd_neg.mp hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-1) (0)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (-1) + (l : ℤ) * (0) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + -(((k : ℤ) + m * l)) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inr (dvd_neg.mp hsmall)⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (1) (-1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (1) + (l : ℤ) * (-1) = ((k : ℤ) + m * l) - l := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ ((k : ℤ) + m * l) - l := hIndex
    have hmap := residue_linear_map (2 * n - 1) ((k : ℤ) + m * l) l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (-(n : ℤ) + 2) (-1)
      hg (by simpa using hGC) (by simpa using hGP)
    have hrem : ((k : ℤ) + m * l) * (-(n : ℤ) + 2) + (l : ℤ) * (-1) =
        (((2 * n - 1 : ℕ) : ℤ)) * (0) + -(((n : ℤ) - 2) * ((k : ℤ) + m * l) + l) := by
      rw [hgZ]
      ring
    have hsmall := D7BalancedArithmetic.int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ (0) _ hmap hrem
    exact ⟨hIdx, Or.inr (dvd_neg.mp hsmall)⟩
  · norm_num at h8 hp8 hp16 h4
    simp only [h4]
    have hNC := hN.1
    have hNP := hN.2
    have hGC := hG.1
    have hGP := hG.2
    norm_num [scaledTableN, scaledTableG, h8, hp8, hp16, hres] at hNC hNP hGC hGP
    have hIndex := residue_lift 4 n (2 * n - 1) m k l
      (Bdata (scaledDigits n) (s + 5)) (Bdata (scaledDigits n) (s + 4)) (0) (1)
      (by norm_num) hk4 hl4 hdiv (by simpa using hNC) (by simpa using hNP)
    have heq : ((k : ℤ) + m * l) * (0) + (l : ℤ) * (1) = (l : ℤ) := by ring
    rw [heq] at hIndex
    have hIdx : (((4 * n : ℕ) : ℤ)) ∣ (l : ℤ) := hIndex
    exact hIdx
end D7BalancedCF

-- Component: BalancedScaledPrefix-v55-extra.lean
namespace D7BalancedArithmetic

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_prefix_index (n m h k j : ℕ) (e : ℝ)
    (hn : 4 ≤ n) (hh : 0 < h) (hh1 : h + 2 ≤ 2 * n)
    (he0 : 1 / 2 ≤ e) (he1 : e ≤ 3 / 5)
    (hindex : (k : ℝ) + ((m : ℝ) + 1) * (4 * h) = 4 * (n : ℝ) * j)
    (hlo : ((4 * h : ℝ) - 1) * ((n : ℝ) - 1 - m + e) - 1 < k)
    (hhi : (k : ℝ) < ((4 * h : ℝ) + 1) * ((n : ℝ) - 1 - m + e) + 1) :
    h ≤ j ∧ j ≤ h + 1 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hhR : (h : ℝ) + 2 ≤ 2 * n := by exact_mod_cast hh1
  have heU : e < 1 := by linarith
  have hp : 0 ≤ (4 * h : ℝ) * e := mul_nonneg (by positivity) (by linarith)
  have hc11 : (0 : ℝ) < 11 := by norm_num
  have hc13 : (0 : ℝ) < 13 := by norm_num
  have hlo' : 4 * (n : ℝ) * ((h : ℝ) - 1) < 4 * (n : ℝ) * j := by
    linear_combination hlo + hindex + hp + 3 * hnR + hm0 + heU + hc11
  have hp' : 0 ≤ (2 * (n : ℝ) - 2 - h) * e := mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ (8 * (n : ℝ) - 7) * (3 / 5 - e) := mul_nonneg (by linarith) (by linarith)
  have hhi' : 4 * (n : ℝ) * (j : ℝ) < 4 * (n : ℝ) * ((h : ℝ) + 2) := by
    linear_combination hhi - hindex + 4 * hp' + hq + (11 / 5 : ℝ) * hnR + hm0 + hc13
  have hscale : (0 : ℝ) < 4 * n := by positivity
  have hJLo : (h : ℝ) - 1 < j := by
    by_contra hz
    have hp : 0 ≤ 4 * (n : ℝ) * ((h : ℝ) - 1 - j) := mul_nonneg (le_of_lt hscale) (by linarith)
    nlinarith only [hp, hlo']
  have hJHi : (j : ℝ) < (h : ℝ) + 2 := by
    by_contra hz
    have hp : 0 ≤ 4 * (n : ℝ) * ((j : ℝ) - h - 2) := mul_nonneg (le_of_lt hscale) (by linarith)
    nlinarith only [hp, hhi']
  have hJLoN : h < j + 1 := by exact_mod_cast (show (h : ℝ) < j + 1 by linarith)
  have hJHiN : j < h + 2 := by exact_mod_cast hJHi
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_prefix_third_full (n m k l : ℕ) (e rho : ℝ)
    (hn : 4 ≤ n) (hm : m + 1 < n) (hpos : 1 ≤ k + l) (hl4 : 4 ∣ l)
    (he0 : 1 / 2 ≤ e) (he1 : e ≤ 3 / 5) (hr0 : 0 ≤ rho)
    (hindex : 4 * n ∣ k + (m + 1) * l)
    (hmod : (((2 * n - 1 : ℕ) : ℤ)) ∣
      (2 * (n : ℤ) + 1) * ((k : ℤ) + m * l) + ((n : ℤ) + 1) * l)
    (hlo : ((l : ℝ) - 1) * ((n : ℝ) - 1 - m + e) - 1 < k)
    (hhi : (k : ℝ) < ((l : ℝ) + 1) * ((n : ℝ) - 1 - m + e) + 1) :
    (4 * (n : ℝ) + 1) * ((m : ℝ) + 1 + rho) ≤ (k : ℝ) + l * ((m : ℝ) + rho) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hlpos : 0 < l := by
    by_contra hz
    have hl0 : l = 0 := by omega
    rw [hl0] at hindex hhi
    norm_num at hindex hhi
    have hkbig := Nat.le_of_dvd (by omega : 0 < k) hindex
    have hkR : 4 * (n : ℝ) ≤ k := by exact_mod_cast hkbig
    linarith
  have hlbound : 8 * n - 12 ≤ l := by
    by_contra hz
    obtain ⟨h, hl⟩ := hl4
    have hhpos : 0 < h := by omega
    have hhsmall : h + 4 ≤ 2 * n := by omega
    obtain ⟨j, hj⟩ := hindex
    have hjR : (k : ℝ) + ((m : ℝ) + 1) * (4 * h) = 4 * (n : ℝ) * j := by
      rw [hl] at hj
      exact_mod_cast hj
    have hJ := scaled_prefix_index n m h k j e hn hhpos (by omega) he0 he1 hjR
      (by simpa only [hl, Nat.cast_mul, Nat.cast_ofNat] using hlo)
      (by simpa only [hl, Nat.cast_mul, Nat.cast_ofNat] using hhi)
    have hjZ : (k : ℤ) + ((m : ℤ) + 1) * (4 * h) = 4 * (n : ℤ) * j := by
      rw [hl] at hj
      exact_mod_cast hj
    rw [hl] at hmod
    push_cast at hmod
    have hgZ : (((2 * n - 1 : ℕ) : ℤ)) = 2 * (n : ℤ) - 1 := by omega
    have hrem : (2 * (n : ℤ) + 1) * ((k : ℤ) + m * (4 * h)) + ((n : ℤ) + 1) * (4 * h) =
        (((2 * n - 1 : ℕ) : ℤ)) * (4 * ((n : ℤ) + 1) * j - 2 * h) + 2 * (2 * (j : ℤ) - h) := by
      rw [hgZ]
      linear_combination (2 * (n : ℤ) + 1) * hjZ
    have hd := int_remainder_dvd (((2 * n - 1 : ℕ) : ℤ)) _ _ _ hmod hrem
    have hcast : (((2 * (2 * j - h) : ℕ) : ℤ)) = 2 * (2 * (j : ℤ) - h) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : h ≤ 2 * j)]
      push_cast <;> ring
    have hdNat : 2 * n - 1 ∣ 2 * (2 * j - h) := by
      have hd' : (((2 * n - 1 : ℕ) : ℤ)) ∣ (((2 * (2 * j - h) : ℕ) : ℤ)) := by rwa [hcast]
      exact_mod_cast hd'
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    have hdNat' : 2 * n - 1 ∣ 2 * j - h := hodd.coprime_two_right.dvd_of_dvd_mul_left hdNat
    have hle := Nat.le_of_dvd (show 0 < 2 * j - h by omega) hdNat'
    omega
  exact scaled_prefix_third_return n m k l e rho hn hm hlbound he0 hr0 hlo

end D7BalancedArithmetic

-- Component: BalancedScaledPrefixData-v56-extra.lean
namespace D7BalancedCF

def scaledNext (n s : ℕ) : ℕ := if s % 4 = 1 then n - 2 else if s % 4 = 3 then 2 else 1

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_next_digit (n s : ℕ) : scaledDigits n (s + 6) = scaledNext n s := by
  have h0 : s + 6 ≠ 0 := by omega
  have h1 : s + 6 ≠ 1 := by omega
  have h2 : s + 6 ≠ 2 := by omega
  have h3 : s + 6 ≠ 3 := by omega
  have h4 : s + 6 ≠ 4 := by omega
  have h5 : s + 6 ≠ 5 := by omega
  have hs : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize heq : s % 4 = t at hs
  interval_cases t <;> norm_num [scaledDigits, scaledNext, h0, h1, h2, h3, h4, h5, Nat.add_sub_cancel, heq]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_B_zero (n : ℕ) : Bdata (scaledDigits n) 0 = 1 := by
  norm_num [Bdata, convQ, convP, convPQ]
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_B_one (n : ℕ) : Bdata (scaledDigits n) 1 = (n : ℤ) := by
  norm_num [Bdata, convQ, convP, convPQ, scaledDigits]
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_B_two (n : ℕ) : Bdata (scaledDigits n) 2 = (n : ℤ) + 1 := by
  norm_num [Bdata, convQ, convP, convPQ, scaledDigits]
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_B_three (n : ℕ) : Bdata (scaledDigits n) 3 = 2 * (n : ℤ) + 1 := by
  norm_num [Bdata, convQ, convP, convPQ, scaledDigits] <;> ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_prefix_modN (n N : ℕ) (hn : 4 ≤ n) (hN0 : 1 ≤ N) (hN1 : N ≤ 4) :
    ((Bdata (scaledDigits n) N : ZMod n), (Bdata (scaledDigits n) (N - 1) : ZMod n)) =
      match N with
      | 1 => (0, 1)
      | 2 => (1, 0)
      | 3 => (1, 1)
      | _ => (0, 1) := by
  have hz : (n : ZMod n) = 0 := ZMod.natCast_self n
  interval_cases N
  · rw [scaled_B_one, scaled_B_zero]
    simpa only [hz, Int.cast_natCast, Int.cast_one]
  · rw [scaled_B_two, scaled_B_one]
    push_cast
    simp [hz]
  · rw [scaled_B_three, scaled_B_two]
    push_cast
    simp [hz]
  · rw [scaled_B_four n hn, scaled_B_three]
    push_cast
    simp [hz]

end D7BalancedCF

-- Component: BalancedScaledLattice-v57-extra.lean
namespace D7BalancedCF

open D7BalancedArithmetic

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_lattice_bound (n : ℕ) (hn : 4 ≤ n) :
    LatticeBound (scaledDigits n) (scaledAlpha n) (4 * n + 1) 4 (4 * n * (2 * n - 1)) := by
  intro N m k l hN hm hpos hA hB hlo hhi
  have haCF := scaled_digits_positive hn
  have hdiv := return_coefficients_divisible (scaledDigits n) N m k l 4 (4 * n * (2 * n - 1))
    ⟨n * (2 * n - 1), by ring⟩ hA hB
  have hQpos := convQ_pos haCF N
  have hQR : (0 : ℝ) < convQ (scaledDigits n) N := by exact_mod_cast hQpos
  have hr0 : 0 ≤ (convQPrev (scaledDigits n) N : ℝ) / convQ (scaledDigits n) N := div_nonneg (by positivity) (le_of_lt hQR)
  have hr1 : (convQPrev (scaledDigits n) N : ℝ) / convQ (scaledDigits n) N ≤ 1 := by
    apply (div_le_iff₀ hQR).mpr
    simpa only [one_mul] using (show (convQPrev (scaledDigits n) N : ℝ) ≤ convQ (scaledDigits n) N from by exact_mod_cast (convQPrev_bounds haCF hN).2)
  have hBgroup : (((4 * n * (2 * n - 1) : ℕ) : ℤ)) ∣
      ((k : ℤ) + m * l) * Bdata (scaledDigits n) N + (l : ℤ) * Bdata (scaledDigits n) (N - 1) := by
    have hp := Bdata_prev (scaledDigits n) hN
    have heq : (k : ℤ) * ((convQ (scaledDigits n) N : ℤ) - convP (scaledDigits n) N) +
        (l : ℤ) * ((m : ℤ) * ((convQ (scaledDigits n) N : ℤ) - convP (scaledDigits n) N) +
          ((convQPrev (scaledDigits n) N : ℤ) - convPPrev (scaledDigits n) N)) =
        ((k : ℤ) + m * l) * Bdata (scaledDigits n) N + (l : ℤ) * Bdata (scaledDigits n) (N - 1) := by
      rw [hp]
      unfold Bdata
      ring
    rwa [heq] at hB
  have hGdiv : (((2 * n - 1 : ℕ) : ℤ)) ∣
      ((k : ℤ) + m * l) * Bdata (scaledDigits n) N + (l : ℤ) * Bdata (scaledDigits n) (N - 1) :=
    dvd_trans (show (((2 * n - 1 : ℕ) : ℤ)) ∣ (((4 * n * (2 * n - 1) : ℕ) : ℤ)) from
      ⟨4 * n, by push_cast <;> ring⟩) hBgroup
  have hCQ := scaled_complete_quotient hn hN
  obtain ⟨ht31, ht32, ht21, ht22, ht10, ht11, ht3eq, ht2eq, ht1eq, hxrel⟩ := scaled_tail_facts hn
  obtain ⟨hp31, hp32, hp20, hp21, hp11, hp12, hp01, hp02, hp3eq, hp2eq, hp1eq, hp0eq⟩ := scaled_prefix_facts hn
  obtain ⟨hx0, hxup, hxpoly⟩ := scaled_x_facts hn
  have hx1 : scaledX n < 1 := by
    have hinv : 0 < 1 / (n : ℝ) := by positivity
    linarith only [hxup, hinv]
  by_cases hNsmall : N ≤ 4
  · have hpair := scaled_prefix_modN n N hn hN hNsmall
    have hcur := congrArg Prod.fst hpair
    have hprev := congrArg Prod.snd hpair
    simp only [Prod.fst, Prod.snd] at hcur hprev
    interval_cases N

    · have hcur' : (Bdata (scaledDigits n) 1 : ZMod n) = (0 : ℤ) := by simpa using hcur
      have hprev' : (Bdata (scaledDigits n) (1 - 1) : ZMod n) = (1 : ℤ) := by simpa using hprev
      have hIdx := residue_lift 4 n (2 * n - 1) m k l
        (Bdata (scaledDigits n) 1) (Bdata (scaledDigits n) (1 - 1)) (0) (1)
        (by norm_num) hdiv.1 hdiv.2 hBgroup hcur' hprev'
      have hm0 : m = 0 := by norm_num [scaledDigits] at hm; omega
      subst m
      norm_num only [Nat.cast_zero, zero_mul, add_zero, mul_zero, mul_one, zero_add] at hIdx hlo hhi hGdiv
      have hCQ' : eta (scaledDigits n) (scaledAlpha n) (1 - 1) / eta (scaledDigits n) (scaledAlpha n) 1 = 1 + scaledP1 n := by
        simpa [scaledDigits, scaledRatio, Nat.cast_sub (by omega : 1 ≤ n)] using hCQ
      rw [hCQ'] at hlo hhi
      have hlN : 4 * n ∣ l := by exact_mod_cast hIdx
      have hret := scaled_prefix_initial_return n k l (1 + scaledP1 n) hn hpos hdiv.1 hdiv.2 hlN
        (by linarith only [hp11]) (by linarith only [hp12]) (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      have hQ : convQ (scaledDigits n) 1 = n + 1 := by norm_num [convQ, convPQ, scaledDigits]
      have hP : convQPrev (scaledDigits n) 1 = 1 := rfl
      rw [hQ, hP]
      simpa using hret
    · have hcur' : (Bdata (scaledDigits n) 2 : ZMod n) = (1 : ℤ) := by simpa using hcur
      have hprev' : (Bdata (scaledDigits n) (2 - 1) : ZMod n) = (0 : ℤ) := by simpa using hprev
      have hIdx := residue_lift 4 n (2 * n - 1) m k l
        (Bdata (scaledDigits n) 2) (Bdata (scaledDigits n) (2 - 1)) (1) (0)
        (by norm_num) hdiv.1 hdiv.2 hBgroup hcur' hprev'
      have hm0 : m = 0 := by norm_num [scaledDigits] at hm; omega
      subst m
      norm_num only [Nat.cast_zero, zero_mul, add_zero, mul_zero, mul_one, zero_add] at hIdx hlo hhi hGdiv
      have hCQ' : eta (scaledDigits n) (scaledAlpha n) (2 - 1) / eta (scaledDigits n) (scaledAlpha n) 2 = 1 + scaledP2 n := by
        simpa [scaledDigits, scaledRatio, Nat.cast_sub (by omega : 1 ≤ n)] using hCQ
      rw [hCQ'] at hlo hhi
      have hkN : 4 * n ∣ k := by exact_mod_cast hIdx
      rw [scaled_B_two, scaled_B_one] at hGdiv
      have hMod : (((2 * n - 1 : ℕ) : ℤ)) ∣ ((n : ℤ) + 1) * k + (n : ℤ) * l := by
        simpa only [mul_comm] using hGdiv
      have hT : ((n : ℝ) - 1) * scaledP2 n < 1 := by
        have hp : 0 < scaledP3 n * scaledP2 n := mul_pos (by linarith only [hp31]) hp20
        nlinarith only [hp2eq, hp]
      have hret := scaled_prefix_first_return n k l (1 + scaledP2 n)
        ((convQPrev (scaledDigits n) 2 : ℝ) / convQ (scaledDigits n) 2) hn hpos hkN hdiv.2
        (by linarith only [hp20]) (by simpa using hT) hr0 hr1 hMod (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      exact factor_bound_of_normalized (4 * n + 1) 0 k l (convQ (scaledDigits n) 2)
        (convQPrev (scaledDigits n) 2) hQpos (by simpa using hret)
    · have hcur' : (Bdata (scaledDigits n) 3 : ZMod n) = (1 : ℤ) := by simpa using hcur
      have hprev' : (Bdata (scaledDigits n) (3 - 1) : ZMod n) = (1 : ℤ) := by simpa using hprev
      have hIdx := residue_lift 4 n (2 * n - 1) m k l
        (Bdata (scaledDigits n) 3) (Bdata (scaledDigits n) (3 - 1)) (1) (1)
        (by norm_num) hdiv.1 hdiv.2 hBgroup hcur' hprev'
      have hCQ' : eta (scaledDigits n) (scaledAlpha n) (3 - 1) / eta (scaledDigits n) (scaledAlpha n) 3 = (n : ℝ) - 1 + scaledP3 n := by
        simpa [scaledDigits, scaledRatio, Nat.cast_sub (by omega : 1 ≤ n)] using hCQ
      rw [hCQ'] at hlo hhi
      have hmN : m + 1 < n := by norm_num [scaledDigits] at hm; omega
      have heq : ((k : ℤ) + m * l) * 1 + (l : ℤ) * 1 = (((k + (m + 1) * l : ℕ) : ℤ)) := by push_cast; ring
      rw [heq] at hIdx
      have hIndex : 4 * n ∣ k + (m + 1) * l := by exact_mod_cast hIdx
      rw [scaled_B_three, scaled_B_two] at hGdiv
      have hMod : (((2 * n - 1 : ℕ) : ℤ)) ∣ (2 * (n : ℤ) + 1) * ((k : ℤ) + m * l) + ((n : ℤ) + 1) * l := by
        simpa only [mul_comm] using hGdiv
      have hret := scaled_prefix_third_full n m k l (scaledP3 n)
        ((convQPrev (scaledDigits n) 3 : ℝ) / convQ (scaledDigits n) 3) hn hmN hpos hdiv.2
        (le_of_lt hp31) (le_of_lt hp32) hr0 hIndex hMod (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      exact factor_bound_of_normalized (4 * n + 1) m k l (convQ (scaledDigits n) 3)
        (convQPrev (scaledDigits n) 3) hQpos (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hret)
    · have hcur' : (Bdata (scaledDigits n) 4 : ZMod n) = (0 : ℤ) := by simpa using hcur
      have hprev' : (Bdata (scaledDigits n) (4 - 1) : ZMod n) = (1 : ℤ) := by simpa using hprev
      have hIdx := residue_lift 4 n (2 * n - 1) m k l
        (Bdata (scaledDigits n) 4) (Bdata (scaledDigits n) (4 - 1)) (0) (1)
        (by norm_num) hdiv.1 hdiv.2 hBgroup hcur' hprev'
      have hm0 : m = 0 := by norm_num [scaledDigits] at hm; omega
      subst m
      norm_num only [Nat.cast_zero, zero_mul, add_zero, mul_zero, mul_one, zero_add] at hIdx hlo hhi hGdiv
      have hCQ' : eta (scaledDigits n) (scaledAlpha n) (4 - 1) / eta (scaledDigits n) (scaledAlpha n) 4 = 1 + scaledX n := by
        simpa [scaledDigits, scaledRatio, Nat.cast_sub (by omega : 1 ≤ n)] using hCQ
      rw [hCQ'] at hlo hhi
      have hlN : 4 * n ∣ l := by exact_mod_cast hIdx
      have hlpos := scaled_l_positive k l (1 + scaledX n) hpos hdiv.1 (by linarith only [hx1]) (by convert hhi using 1 <;> ring)
      have hlbig := Nat.le_of_dvd hlpos hlN
      have hret := scaled_single_large_return n k l (scaledX n)
        ((convQPrev (scaledDigits n) 4 : ℝ) / convQ (scaledDigits n) 4) hn hlbig (le_of_lt hx0) hr0 hr1
        (by convert hlo using 1 <;> ring)
      exact factor_bound_of_normalized (4 * n + 1) 0 k l (convQ (scaledDigits n) 4)
        (convQPrev (scaledDigits n) 4) hQpos (by simpa using hret)
  · have hNlarge : 5 ≤ N := by omega
    obtain ⟨s, hs⟩ : ∃ s : ℕ, N = s + 5 := ⟨N - 5, by omega⟩
    subst N
    have hpIdx : s + 5 - 1 = s + 4 := by omega
    rw [hpIdx] at hBgroup
    have hres := scaled_return_residues n s m k l hn hdiv.1 hdiv.2 hBgroup
    have hnext := scaled_next_digit n s
    have hrat := scaled_ratio_tail n (s + 5) (by omega)
    have hp : (s + 5) % 4 = (s % 4 + 1) % 4 := by omega
    have hslt : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize hphase : s % 4 = t at hp hslt
    interval_cases t
    · norm_num at hp
      simp only [hphase] at hres
      have hNext : scaledDigits n (s + 5 + 1) = 1 := by simpa [scaledNext, hphase] using hnext
      have hRatio : scaledRatio n (s + 5) = scaledT1 n := by simpa [hp] using hrat
      have hm0 : m = 0 := by rw [hNext] at hm; omega
      subst m
      norm_num only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hres hlo hhi
      have hCQ' : eta (scaledDigits n) (scaledAlpha n) (s + 5 - 1) / eta (scaledDigits n) (scaledAlpha n) (s + 5) = 1 + scaledT1 n := by
        simpa only [hNext, hRatio, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ n)] using hCQ
      rw [hCQ'] at hlo hhi
      have hkN : 4 * n ∣ k := by exact_mod_cast hres.1
      have hT : ((n : ℝ) - 2) * scaledT1 n < 1 := by
        have hp : 0 < scaledT2 n * scaledT1 n := mul_pos (by linarith only [ht21]) ht10
        nlinarith only [ht1eq, hp]
      have hret := scaled_tail_first_return n k l (1 + scaledT1 n)
        ((convQPrev (scaledDigits n) (s + 5) : ℝ) / convQ (scaledDigits n) (s + 5)) hn hpos hkN hdiv.2
        (by linarith only [ht10]) (by simpa using hT) hr0 hr1 hres.2 (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      exact factor_bound_of_normalized (4 * n + 1) 0 k l (convQ (scaledDigits n) (s + 5))
        (convQPrev (scaledDigits n) (s + 5)) hQpos (by simpa using hret)
    · norm_num at hp
      simp only [hphase] at hres
      have hNext : scaledDigits n (s + 5 + 1) = n - 2 := by simpa [scaledNext, hphase] using hnext
      have hRatio : scaledRatio n (s + 5) = scaledT2 n := by simpa [hp] using hrat
      have hCQ' : eta (scaledDigits n) (scaledAlpha n) (s + 5 - 1) / eta (scaledDigits n) (scaledAlpha n) (s + 5) = (n : ℝ) - 2 + scaledT2 n := by
        simpa only [hNext, hRatio, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ n)] using hCQ
      rw [hCQ'] at hlo hhi
      have hmN : m + 2 < n := by rw [hNext] at hm; omega
      have heq : ((k : ℤ) + m * l) + l = (((k + (m + 1) * l : ℕ) : ℤ)) := by push_cast; ring
      have hIdx := hres.1
      rw [heq] at hIdx
      have hIndex : 4 * n ∣ k + (m + 1) * l := by exact_mod_cast hIdx
      have hret := scaled_large_phase_return n m k l (scaledT2 n)
        ((convQPrev (scaledDigits n) (s + 5) : ℝ) / convQ (scaledDigits n) (s + 5)) hn hmN hpos hdiv.2
        (le_of_lt ht21) (by linarith only [ht22]) hr0 hIndex hres.2 (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      exact factor_bound_of_normalized (4 * n + 1) m k l (convQ (scaledDigits n) (s + 5))
        (convQPrev (scaledDigits n) (s + 5)) hQpos (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hret)
    · norm_num at hp
      simp only [hphase] at hres
      have hNext : scaledDigits n (s + 5 + 1) = 1 := by simpa [scaledNext, hphase] using hnext
      have hRatio : scaledRatio n (s + 5) = scaledT3 n := by simpa [hp] using hrat
      have hm0 : m = 0 := by rw [hNext] at hm; omega
      subst m
      norm_num only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hres hlo hhi
      have hCQ' : eta (scaledDigits n) (scaledAlpha n) (s + 5 - 1) / eta (scaledDigits n) (scaledAlpha n) (s + 5) = 1 + scaledT3 n := by
        simpa only [hNext, hRatio, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ n)] using hCQ
      rw [hCQ'] at hlo hhi
      have hcurDigit : scaledDigits n (s + 5) = n - 2 := by
        have hidx : s + 5 = s - 1 + 6 := by omega
        rw [hidx, scaled_next_digit]
        have hsmod : (s - 1) % 4 = 1 := by omega
        simp [scaledNext, hsmod]
      have hQbound := convQ_digit_lower (scaledDigits n) (n := s + 5) (by omega)
      rw [hcurDigit] at hQbound
      have hrN : ((n : ℝ) - 2) * ((convQPrev (scaledDigits n) (s + 5) : ℝ) / convQ (scaledDigits n) (s + 5)) ≤ 1 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hQR).mpr
        have hR : (((n - 2 : ℕ) : ℝ)) * convQPrev (scaledDigits n) (s + 5) ≤ convQ (scaledDigits n) (s + 5) := by exact_mod_cast hQbound
        simpa only [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, one_mul] using hR
      have hret := scaled_third_phase_return n k l (1 + scaledT3 n)
        ((convQPrev (scaledDigits n) (s + 5) : ℝ) / convQ (scaledDigits n) (s + 5)) hn hpos hdiv.1 hdiv.2
        (by linarith only [ht31]) (by linarith only [ht32]) hr0 hrN hres.1 hres.2 (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      exact factor_bound_of_normalized (4 * n + 1) 0 k l (convQ (scaledDigits n) (s + 5))
        (convQPrev (scaledDigits n) (s + 5)) hQpos (by simpa using hret)
    · norm_num at hp
      simp only [hphase] at hres
      have hNext : scaledDigits n (s + 5 + 1) = 2 := by simpa [scaledNext, hphase] using hnext
      have hRatio : scaledRatio n (s + 5) = scaledX n := by simpa [hp] using hrat
      have hCQ' : eta (scaledDigits n) (scaledAlpha n) (s + 5 - 1) / eta (scaledDigits n) (scaledAlpha n) (s + 5) = 2 + scaledX n := by
        simpa only [hNext, hRatio, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ n)] using hCQ
      rw [hCQ'] at hlo hhi
      have hmTwo : m < 2 := by simpa only [hNext] using hm
      have hlN : 4 * n ∣ l := by exact_mod_cast hres
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hlpos := scaled_l_positive k l (2 - (m : ℝ) + scaledX n) hpos hdiv.1 (by linarith only [hx1, hm0]) (by convert hhi using 1 <;> ring)
      have hlbig := Nat.le_of_dvd hlpos hlN
      have hret := scaled_zero_phase_return n m k l (scaledX n)
        ((convQPrev (scaledDigits n) (s + 5) : ℝ) / convQ (scaledDigits n) (s + 5)) hn hmTwo hlbig
        (le_of_lt hx0) hr0 hr1 (by convert hlo using 1 <;> ring)
      exact factor_bound_of_normalized (4 * n + 1) m k l (convQ (scaledDigits n) (s + 5))
        (convQPrev (scaledDigits n) (s + 5)) hQpos (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hret)
end D7BalancedCF

-- Component: BalancedOddShort-v42-extra.lean
namespace D7BalancedArithmetic

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem match_error_scale (c p a : ℕ) (alpha S : ℝ) (hS : 0 < S)
    (hrel : S * alpha = c) (herr : |(p : ℝ) * alpha - a| < alpha) :
    |(c : ℝ) * p - (a : ℝ) * S| < c := by
  have hid : S * ((p : ℝ) * alpha - a) = (c : ℝ) * p - (a : ℝ) * S := by
    linear_combination (p : ℝ) * hrel
  have hs := mul_lt_mul_of_pos_left herr hS
  have habs : S * |(p : ℝ) * alpha - a| = |(c : ℝ) * p - (a : ℝ) * S| := by
    calc
      S * |(p : ℝ) * alpha - a| = |S * ((p : ℝ) * alpha - a)| := by
        rw [abs_mul, abs_of_pos hS]
      _ = |(c : ℝ) * p - (a : ℝ) * S| := congrArg abs hid
  rwa [habs, hrel] at hs

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem false_error_scale (c p a R : ℕ) (alpha S : ℝ) (hS : 0 < S)
    (hrel : S * alpha = c) (herr : |(p : ℝ) * alpha - a| < 1 - (R : ℝ) * alpha) :
    |(c : ℝ) * p - (a : ℝ) * S| < S - (c : ℝ) * R := by
  have hid : S * ((p : ℝ) * alpha - a) = (c : ℝ) * p - (a : ℝ) * S := by
    linear_combination (p : ℝ) * hrel
  have hs := mul_lt_mul_of_pos_left herr hS
  have hrhs : S * (1 - (R : ℝ) * alpha) = S - (c : ℝ) * R := by
    linear_combination -(R : ℝ) * hrel
  have habs : S * |(p : ℝ) * alpha - a| = |(c : ℝ) * p - (a : ℝ) * S| := by
    calc
      S * |(p : ℝ) * alpha - a| = |S * ((p : ℝ) * alpha - a)| := by
        rw [abs_mul, abs_of_pos hS]
      _ = |(c : ℝ) * p - (a : ℝ) * S| := congrArg abs hid
  rwa [habs, hrhs] at hs

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_B_run_short (m a R : ℕ) (q : ℝ)
    (hm : 6 ≤ m) (hq0 : 0 < q) (hq1 : (m : ℝ) * q < 1)
    (herr : |((2 * m * (m - 1) : ℕ) : ℝ) - (a : ℝ) * ((m : ℝ) + 1 + q)| <
      (m : ℝ) + 2 + q - R) : R < m := by
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hMcast : ((2 * m * (m - 1) : ℕ) : ℝ) = 2 * (m : ℝ) * (m - 1) := by
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat]
  rw [hMcast] at herr
  by_contra hz
  have hRR : (m : ℝ) ≤ R := by exact_mod_cast (show m ≤ R by omega)
  have he := abs_lt.mp herr
  by_cases ha : a ≤ 2 * m - 4
  · have haR : (a : ℝ) ≤ 2 * m - 4 := by
      have hN : a + 4 ≤ 2 * m := by omega
      have hR : (a : ℝ) + 4 ≤ 2 * m := by exact_mod_cast hN
      linarith
    have hp : 0 ≤ (2 * (m : ℝ) - 4 - a) * (m + 1 + q) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith only [he.2, hp, hq1, hq0, hRR]
  · have haR : 2 * (m : ℝ) - 3 ≤ a := by
      have hN : 2 * m ≤ a + 3 := by omega
      have hR : 2 * (m : ℝ) ≤ a + 3 := by exact_mod_cast hN
      linarith
    have hp : 0 ≤ ((a : ℝ) - 2 * m + 3) * (m + 1 + q) :=
      mul_nonneg (by linarith) (by positivity)
    have hq : 0 ≤ (2 * (m : ℝ) - 4) * q := mul_nonneg (by linarith) (le_of_lt hq0)
    nlinarith only [he.1, hp, hq, hmR, hRR]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_mixed_two_impossible (m a b : ℕ) (q : ℝ)
    (hm : 6 ≤ m) (ha : 2 ≤ a) (hb : 0 < b) (hq : 0 < q)
    (hdiv : 2 * (m - 1) ∣ b ∨ 2 * m ∣ b) (hp : a + b < 2 * (2 * m - 1))
    (herr : |(b : ℝ) - (a : ℝ) * ((m : ℝ) + 1 + q)| < 1) : False := by
  have hbsmall : b ≤ 2 * m := by
    rcases hdiv with hdiv | hdiv
    · by_cases heq : b = 2 * (m - 1)
      · omega
      · have hbig := multiple_two_le (by omega : 0 < 2 * (m - 1)) hb hdiv heq
        omega
    · by_cases heq : b = 2 * m
      · omega
      · have hbig := multiple_two_le (by omega : 0 < 2 * m) hb hdiv heq
        omega
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ 2 * m := by exact_mod_cast hbsmall
  have hp : 0 ≤ ((a : ℝ) - 2) * (m + 1 + q) := mul_nonneg (by linarith) (by positivity)
  have he := (abs_lt.mp herr).1
  nlinarith only [hp, hbR, he, hq]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_mixed_two_impossible (n a b : ℕ) (q : ℝ)
    (hn : 4 ≤ n) (ha : 0 < a) (ha4 : 4 ∣ a) (hb : 0 < b)
    (hq0 : 0 < q) (hq1 : 2 * (n : ℝ) * q < 1)
    (hdiv : (4 * n - 2) ∣ b ∨ 4 * n ∣ b) (hp : a + b < 2 * (4 * n + 1))
    (herr : |2 * (b : ℝ) - (a : ℝ) * (2 * n + 1 + q)| < 2) : False := by
  have haMin : 4 ≤ a := Nat.le_of_dvd ha ha4
  have hbcases : b ≤ 4 * n ∨ b = 8 * n - 4 := by
    rcases hdiv with hdiv | hdiv
    · obtain ⟨j, hj⟩ := hdiv
      have hj0 : 0 < j := by
        by_contra hz
        have hjz : j = 0 := by omega
        simp_all
      by_cases hj1 : j = 1
      · left
        rw [hj1] at hj
        omega
      · by_cases hj2 : j = 2
        · right
          rw [hj2] at hj
          omega
        · have hj3 : 3 ≤ j := by omega
          have hmul := Nat.mul_le_mul_left (4 * n - 2) hj3
          omega
    · by_cases heq : b = 4 * n
      · exact Or.inl (by omega)
      · have hbig := multiple_two_le (by omega : 0 < 4 * n) hb hdiv heq
        omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he := abs_lt.mp herr
  rcases hbcases with hbsmall | hbeq
  · have haR : (4 : ℝ) ≤ a := by exact_mod_cast haMin
    have hbR : (b : ℝ) ≤ 4 * n := by exact_mod_cast hbsmall
    have hprod : 0 ≤ ((a : ℝ) - 4) * (2 * n + 1 + q) := mul_nonneg (by linarith) (by positivity)
    nlinarith only [hprod, he.1, hbR, hq0]
  · have haEq : a = 4 := by
      obtain ⟨j, hj⟩ := ha4
      omega
    have hbR : (b : ℝ) = 8 * n - 4 := by
      have hN : b + 4 = 8 * n := by omega
      have hR : (b : ℝ) + 4 = 8 * n := by exact_mod_cast hN
      linarith
    have hqprod : 0 ≤ (2 * (n : ℝ) - 8) * q := mul_nonneg (by linarith) (le_of_lt hq0)
    rw [haEq] at he
    norm_num at he
    nlinarith only [he.2, hbR, hq1, hqprod, hnR]

end D7BalancedArithmetic

-- Component: TwelveCF
namespace D7BalancedCF

noncomputable def twelvePhi : ℝ := Real.sqrt 2 - 1
noncomputable def twelveQ : ℝ := 1 / (3 + twelvePhi)
noncomputable def twelveAlpha : ℝ := 1 / (2 + twelveQ)
def twelveDigits (n : ℕ) : ℕ := if n = 0 then 0 else if n = 1 then 2 else if n = 2 then 3 else 2
noncomputable def twelveRatio (n : ℕ) : ℝ := if n = 0 then twelveQ else twelvePhi

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_phi_facts :
    2 / 5 < twelvePhi ∧ twelvePhi < 1 / 2 ∧ twelvePhi ^ 2 + 2 * twelvePhi = 1 := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  dsimp [twelvePhi]
  constructor
  · nlinarith
  constructor <;> nlinarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_parameter_facts :
    0 < twelveQ ∧ twelveQ < 1 / 2 ∧ 1 / 3 < twelveAlpha ∧ twelveAlpha < 1 / 2 ∧
      (3 + twelvePhi) * twelveQ = 1 ∧ (2 + twelveQ) * twelveAlpha = 1 := by
  obtain ⟨hp0, hp1, hpoly⟩ := twelve_phi_facts
  have hd : 0 < 3 + twelvePhi := by linarith
  have hq0 : 0 < twelveQ := one_div_pos.mpr hd
  have hqrel : (3 + twelvePhi) * twelveQ = 1 := mul_one_div_cancel (ne_of_gt hd)
  have hq1 : twelveQ < 1 / 2 := by
    have hp : 0 < twelvePhi * twelveQ := mul_pos (by linarith) hq0
    nlinarith [hqrel]
  have hda : 0 < 2 + twelveQ := by linarith
  have ha0 : 0 < twelveAlpha := one_div_pos.mpr hda
  have harel : (2 + twelveQ) * twelveAlpha = 1 := mul_one_div_cancel (ne_of_gt hda)
  have hprod0 : 0 < twelveQ * twelveAlpha := mul_pos hq0 ha0
  have hprod1 : 0 < (1 - twelveQ) * twelveAlpha := mul_pos (by linarith) ha0
  exact ⟨hq0, hq1, by nlinarith, by nlinarith, hqrel, harel⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_irrational : Irrational twelveAlpha := by
  have hi := Nat.Prime.irrational_sqrt (show Nat.Prime 2 by norm_num)
  have hp : Irrational twelvePhi := by simpa [twelvePhi] using hi.sub_natCast 1
  have hq : Irrational twelveQ := by simpa only [twelveQ, one_div, Nat.cast_ofNat] using (hp.natCast_add 3).inv
  simpa only [twelveAlpha, one_div, Nat.cast_ofNat] using (hq.natCast_add 2).inv

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_digits_positive : ∀ n, 1 ≤ n → 1 ≤ twelveDigits n := by
  intro n hn
  simp only [twelveDigits]
  split_ifs <;> omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_ratio_algebra (n : ℕ) (hn : 1 ≤ n) :
    1 - (twelveDigits (n + 1) : ℝ) * twelveRatio (n - 1) =
      twelveRatio (n - 1) * twelveRatio n := by
  obtain ⟨hp0, hp1, hpoly⟩ := twelve_phi_facts
  obtain ⟨hq0, hq1, ha3, ha1, hqrel, harel⟩ := twelve_parameter_facts
  by_cases hn1 : n = 1
  · subst n
    norm_num [twelveDigits, twelveRatio]
    nlinarith [hqrel]
  · have hprev0 : n - 1 ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hnext0 : n + 1 ≠ 0 := by omega
    have hnext1 : n + 1 ≠ 1 := by omega
    have hnext2 : n + 1 ≠ 2 := by omega
    simp only [twelveDigits, twelveRatio, if_neg hprev0, if_neg hn0,
      if_neg hnext0, if_neg hnext1, if_neg hnext2, Nat.cast_ofNat]
    nlinarith [hpoly]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_error_scales : ErrorScales twelveDigits twelveAlpha := by
  obtain ⟨hp0, hp1, hpoly⟩ := twelve_phi_facts
  obtain ⟨hq0, hq1, ha3, ha1, hqrel, harel⟩ := twelve_parameter_facts
  apply scales_of_ratio_algebra twelveDigits twelveAlpha twelveRatio (1 / 2) (by linarith)
  · simpa [twelveDigits, twelveRatio] using harel
  · exact twelve_ratio_algebra
  · intro n
    simp only [twelveRatio]
    split_ifs <;> constructor <;> linarith
  · norm_num

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_eta_step :
    ∀ n, eta twelveDigits twelveAlpha (n + 1) = twelveRatio n * eta twelveDigits twelveAlpha n := by
  apply eta_step_of_algebra
  · obtain ⟨hq0, hq1, ha3, ha1, hqrel, harel⟩ := twelve_parameter_facts
    simpa [twelveDigits, twelveRatio] using harel
  · exact twelve_ratio_algebra

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_complete_quotient {n : ℕ} (hn : 1 ≤ n) :
    eta twelveDigits twelveAlpha (n - 1) / eta twelveDigits twelveAlpha n =
      (twelveDigits (n + 1) : ℝ) + twelveRatio n :=
  complete_quotient_of_step twelve_eta_step hn (twelve_error_scales.positive n)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_Q_ratio {n : ℕ} (hn : 2 ≤ n) :
    (convQPrev twelveDigits n : ℝ) / convQ twelveDigits n ≤ 1 / 2 := by
  have hQpos := convQ_pos twelve_digits_positive n
  have hQ : 2 * convQPrev twelveDigits n ≤ convQ twelveDigits n := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [convQPrev_succ, convQ_succ]
    have hdig : 2 ≤ twelveDigits (t + 1) := by
      have ht1 : t + 1 ≠ 1 := by omega
      have ht0 : t + 1 ≠ 0 := by omega
      simp only [twelveDigits, if_neg ht0, if_neg ht1]
      split_ifs <;> norm_num
    nlinarith [Nat.zero_le (convQPrev twelveDigits t)]
  apply (div_le_iff₀ (show (0 : ℝ) < convQ twelveDigits n by exact_mod_cast hQpos)).mpr
  have hQR : 2 * (convQPrev twelveDigits n : ℝ) ≤ convQ twelveDigits n := by exact_mod_cast hQ
  linarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem twelve_lattice_bound : LatticeBound twelveDigits twelveAlpha 10 6 6 := by
  intro n m k l hn hm hpos hA hB hlo hhi
  have hdiv := return_coefficients_divisible twelveDigits n m k l 6 6 (dvd_refl _) hA hB
  have hCQ := twelve_complete_quotient hn
  obtain ⟨hp0, hp1, hpoly⟩ := twelve_phi_facts
  by_cases hn1 : n = 1
  · subst n
    have hm3 : m < 3 := by simpa [twelveDigits] using hm
    have hCQ' : eta twelveDigits twelveAlpha (1 - 1) / eta twelveDigits twelveAlpha 1 =
        3 + twelvePhi := by simpa [twelveDigits, twelveRatio] using hCQ
    rw [hCQ'] at hlo hhi
    have hret := D7BalancedArithmetic.twelve_prefix_return m k l twelvePhi
      hm3 hpos hdiv.1 hdiv.2 hp0 hp1
      (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
    have hQ : convQ twelveDigits 1 = 2 := by rfl
    have hQP : convQPrev twelveDigits 1 = 1 := by rfl
    rw [hQ, hQP]
    have hlen : (m + 1) * 2 + 1 - 2 = 2 * m + 1 := by omega
    rw [hlen]
    have hret' : ((10 * (2 * m + 1) : ℕ) : ℝ) ≤ ((k * 2 + l * (m * 2 + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith [hret]
    exact_mod_cast hret'
  · have hn2 : 2 ≤ n := by omega
    have hnext : twelveDigits (n + 1) = 2 := by
      have h0 : n + 1 ≠ 0 := by omega
      have h1 : n + 1 ≠ 1 := by omega
      have h2 : n + 1 ≠ 2 := by omega
      simp [twelveDigits, h0, h1, h2]
    have hm2 : m < 2 := by simpa [hnext] using hm
    have hn0 : n ≠ 0 := by omega
    have hCQ' : eta twelveDigits twelveAlpha (n - 1) / eta twelveDigits twelveAlpha n =
        2 + twelvePhi := by simpa [hnext, twelveRatio, hn0] using hCQ
    rw [hCQ'] at hlo hhi
    have hQpos := convQ_pos twelve_digits_positive n
    have hQR : (0 : ℝ) < convQ twelveDigits n := by exact_mod_cast hQpos
    have hr0 : 0 ≤ (convQPrev twelveDigits n : ℝ) / convQ twelveDigits n :=
      div_nonneg (by positivity) (le_of_lt hQR)
    have hr1 := twelve_Q_ratio hn2
    have hret := D7BalancedArithmetic.twelve_tail_return m k l twelvePhi
      ((convQPrev twelveDigits n : ℝ) / convQ twelveDigits n) hm2 hpos hdiv.1 hdiv.2
      hp0 hp1 hr0 hr1 (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
    exact factor_bound_of_normalized 10 m k l (convQ twelveDigits n)
      (convQPrev twelveDigits n) hQpos hret

end D7BalancedCF

-- Component: BalancedEvenLattice-v1-extra.lean
namespace D7BalancedCF

/- Full lattice bound for the published even family delta>=7. This is an
internal component of the whole-root attempt, not a submitted reduction. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_lattice_bound (delta : ℕ) (hd : 7 ≤ delta) :
    LatticeBound (evenDigits (delta / 2)) (evenAlpha (delta / 2)) (2 * delta - 2) delta delta := by
  let h := delta / 2
  have hh : 3 ≤ h := by dsimp [h]; omega
  have hhR : (3 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨hp0, hp1, hpoly⟩ := fibSlope_facts
  have hDcast : ((2 * delta - 2 : ℕ) : ℝ) = 2 * (delta : ℝ) - 2 := by
    norm_num only [Nat.cast_sub (by omega : 2 ≤ 2 * delta), Nat.cast_mul, Nat.cast_ofNat]
  intro n m k l hn hm hpos hA hB hlo hhi
  have hdiv := return_coefficients_divisible (evenDigits h) n m k l delta delta (dvd_refl _) hA hB
  have hcq := even_complete_quotient hh hn
  by_cases hn1 : n = 1
  · subst n
    have hQ : convQ (evenDigits h) 1 = 2 := by rfl
    have hQP : convQPrev (evenDigits h) 1 = 1 := by rfl
    have hCQ : eta (evenDigits h) (evenAlpha h) (1 - 1) / eta (evenDigits h) (evenAlpha h) 1 = (h : ℝ) + fibSlope := by
      simpa [evenDigits, evenRatio] using hcq
    have hmH : m < h := by simpa [evenDigits] using hm
    rw [hCQ] at hlo hhi
    rw [hQ, hQP]
    have hlen : (m + 1) * 2 + 1 - 2 = 2 * m + 1 := by omega
    rw [hlen]
    by_cases hm0 : m = 0
    · subst m
      have hkpos : 0 < k := by
        by_cases hl0 : l = 0
        · omega
        · have hkl := D7BalancedArithmetic.return_k_ge_l (T := (h : ℝ) + fibSlope)
            (by omega : 3 ≤ delta) (by omega : 1 ≤ l) hdiv.1 hdiv.2
            (by linarith only [hhR, hp0]) (by simpa only [Nat.cast_zero, sub_zero] using hlo)
          omega
      have hkbig := Nat.le_of_dvd hkpos hdiv.1
      norm_num
      omega
    · have hmPos : 1 ≤ m := by omega
      have hreal := D7BalancedArithmetic.even_prefix_return delta h m k l fibSlope hd rfl hmPos hmH
        hpos hdiv.1 hdiv.2 (le_of_lt hp0) (le_of_lt hp1)
        (by convert hlo using 1 <;> ring) (by convert hhi using 1 <;> ring)
      have hreal' : (((2 * delta - 2) * (2 * m + 1) : ℕ) : ℝ) ≤
          ((k * 2 + l * (m * 2 + 1) : ℕ) : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hDcast]
        nlinarith only [hreal]
      exact_mod_cast hreal'
  · have hn2 : 2 ≤ n := by omega
    have haNext : evenDigits h (n + 1) = 1 := by
      have h0 : n + 1 ≠ 0 := by omega
      have h1 : n + 1 ≠ 1 := by omega
      have h2 : n + 1 ≠ 2 := by omega
      simp only [evenDigits, if_neg h0, if_neg h1, if_neg h2]
    have hm0 : m = 0 := by rw [haNext] at hm; omega
    subst m
    have hCQ : eta (evenDigits h) (evenAlpha h) (n - 1) / eta (evenDigits h) (evenAlpha h) n = 1 + fibSlope := by
      rw [haNext] at hcq
      have hn0 : n ≠ 0 := by omega
      simpa [evenRatio, hn0] using hcq
    rw [hCQ] at hlo hhi
    have hQpos := convQ_pos (even_digits_positive hh) n
    have hQprev := (convQPrev_bounds (even_digits_positive hh) hn).2
    have hQR : (0 : ℝ) < convQ (evenDigits h) n := by exact_mod_cast hQpos
    have hrho0 : 0 ≤ (convQPrev (evenDigits h) n : ℝ) / convQ (evenDigits h) n := div_nonneg (by positivity) (le_of_lt hQR)
    have hrho1 : (convQPrev (evenDigits h) n : ℝ) / convQ (evenDigits h) n ≤ 1 := by
      apply (div_le_iff₀ hQR).mpr
      simpa only [one_mul] using (show (convQPrev (evenDigits h) n : ℝ) ≤ convQ (evenDigits h) n by exact_mod_cast hQprev)
    have hret := D7BalancedArithmetic.even_tail_return delta k l (1 + fibSlope)
      ((convQPrev (evenDigits h) n : ℝ) / convQ (evenDigits h) n)
      hd hpos hdiv.1 hdiv.2 (by linarith) (by linarith) hrho0 hrho1 (by simpa using hlo) (by simpa using hhi)
    have hret' : ((2 * delta - 2 : ℕ) : ℝ) *
        ((0 : ℕ) + 1 + (convQPrev (evenDigits h) n : ℝ) / convQ (evenDigits h) n) ≤
        (k : ℝ) + l * ((0 : ℕ) + (convQPrev (evenDigits h) n : ℝ) / convQ (evenDigits h) n) := by
      simpa only [hDcast, Nat.cast_zero, zero_add] using hret
    exact factor_bound_of_normalized (2 * delta - 2) 0 k l (convQ (evenDigits h) n)
      (convQPrev (evenDigits h) n) hQpos hret'

end D7BalancedCF

-- Component: BalancedWordLattice-v1-extra.lean
namespace D7BalancedWord

open D7BalancedRotation

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem divisor_of_add_mod_eq (t b g : ℕ) (h : (t + b) % g = t % g) : g ∣ b := by
  have heq : Nat.ModEq g t (t + b) := h.symm
  have hd := (Nat.modEq_iff_dvd' (show t ≤ t + b by omega)).mp heq
  simpa using hd

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycleA_match_divisor (r m : ℕ) (hr : 0 < r) (t a : ℕ)
    (h : cycleA r m hr (t + a) = cycleA r m hr t) : r ∣ a := by
  have hv := congrArg Fin.val h
  exact divisor_of_add_mod_eq t a r hv

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycleB_even_divisor (r m : ℕ) (hm : 2 ≤ m) (t b : ℕ) (ht : t % 2 = 0)
    (h : cycleB r m hm (t + b) = cycleB r m hm t) : 2 * (m - 1) ∣ b := by
  let a := cycleB r m hm t
  have ha0 : r ≤ a.val := cycleB_ge r m hm t
  have ha1 : a.val < r + (m - 1) := by
    have hmod := Nat.mod_lt (t / 2) (by omega : 0 < m - 1)
    simp [a, cycleB, ht]
    omega
  have h0 := (cycleB_even_iff r m hm a ha0 ha1 t).mp rfl
  have h1 := (cycleB_even_iff r m hm a ha0 ha1 (t + b)).mp h
  exact divisor_of_add_mod_eq t b (2 * (m - 1)) (h1.trans h0.symm)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycleB_odd_divisor (r m : ℕ) (hm : 2 ≤ m) (t b : ℕ) (ht : t % 2 ≠ 0)
    (h : cycleB r m hm (t + b) = cycleB r m hm t) : 2 * m ∣ b := by
  let a := cycleB r m hm t
  have ha0 : r + (m - 1) ≤ a.val := by simp [a, cycleB, ht]
  have h0 := (cycleB_odd_iff r m hm a ha0 t).mp rfl
  have h1 := (cycleB_odd_iff r m hm a ha0 (t + b)).mp h
  exact divisor_of_add_mod_eq t b (2 * m) (h1.trans h0.symm)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem false_both_phases {alpha : ℝ} (ha0 : 0 < alpha) (ha3 : alpha < 1 / 3)
    (i R : ℕ) (hR : 3 ≤ R) :
    ∃ ke ko : ℕ, ke < R ∧ ko < R ∧ mechanical alpha (i + ke) ≠ true ∧
      mechanical alpha (i + ko) ≠ true ∧
      prefixB (mechanical alpha) (i + ke) % 2 = 0 ∧
      prefixB (mechanical alpha) (i + ko) % 2 ≠ 0 := by
  let u := mechanical alpha
  have hex : ∃ k l : ℕ, k < R ∧ l < R ∧ u (i + k) ≠ true ∧ u (i + l) ≠ true ∧
      prefixB u (i + l) = prefixB u (i + k) + 1 := by
    by_cases h0 : u i = true
    · have h1 : u (i + 1) ≠ true := by
        intro h
        have := true_gap_at_least_three ha0 ha3 i 1 (by omega) h0 h
        omega
      have h2 : u (i + 2) ≠ true := by
        intro h
        have := true_gap_at_least_three ha0 ha3 i 2 (by omega) h0 h
        omega
      refine ⟨1, 2, by omega, by omega, h1, h2, ?_⟩
      simpa [Nat.add_assoc, h1] using prefixB_succ u (i + 1)
    · by_cases h1 : u (i + 1) = true
      · have h2 : u (i + 2) ≠ true := by
          intro h
          have := true_gap_at_least_three ha0 ha3 (i + 1) 1 (by omega) h1 (by simpa [Nat.add_assoc] using h)
          omega
        refine ⟨0, 2, by omega, by omega, by simpa using h0, h2, ?_⟩
        have hB0 := prefixB_succ u i
        have hB1 := prefixB_succ u (i + 1)
        simp only [if_neg h0, if_pos h1] at hB0 hB1
        have hidx : i + 2 = i + 1 + 1 := by omega
        simp only [Nat.add_zero]
        rw [hidx, hB1, hB0]
      · refine ⟨0, 1, by omega, by omega, by simpa using h0, h1, ?_⟩
        simpa [h0] using prefixB_succ u i
  obtain ⟨k, l, hk, hl, hfk, hfl, hbl⟩ := hex
  by_cases he : prefixB u (i + k) % 2 = 0
  · refine ⟨k, l, hk, hl, hfk, hfl, he, ?_⟩
    change prefixB u (i + l) % 2 ≠ 0
    omega
  · refine ⟨l, k, hl, hk, hfl, hfk, ?_, he⟩
    change prefixB u (i + l) % 2 = 0
    omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_match_counts {alpha : ℝ} (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m)
    (i p R : ℕ) (hmatch : ∀ k < R,
      cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k)) :
    ∃ a b : ℕ, p = a + b ∧ ∀ k, k ≤ R →
      prefixA (mechanical alpha) (i + p + k) = prefixA (mechanical alpha) (i + k) + a ∧
      prefixB (mechanical alpha) (i + p + k) = prefixB (mechanical alpha) (i + k) + b := by
  apply matching_prefix_counts
  intro k hk
  exact binary_match_of_color_match _ _ _ (cycle_disjoint r m hr hm) (hmatch k hk)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_true_shift_divisor {alpha : ℝ} (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m)
    (i p R a : ℕ) (hmatch : ∀ k < R,
      cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k))
    (hshift : ∀ k, k ≤ R → prefixA (mechanical alpha) (i + p + k) =
      prefixA (mechanical alpha) (i + k) + a)
    (hA : ∃ k < R, mechanical alpha (i + k) = true) : r ∣ a := by
  obtain ⟨k, hk, hAk⟩ := hA
  have hb := binary_match_of_color_match _ _ _ (cycle_disjoint r m hr hm) (hmatch k hk)
  have hAr : mechanical alpha (i + p + k) = true := hb.symm.trans hAk
  have hw := hmatch k hk
  change color _ _ _ (i + k) = color _ _ _ (i + p + k) at hw
  simp only [color, if_pos hAk, if_pos hAr] at hw
  rw [hshift k (by omega)] at hw
  exact cycleA_match_divisor r m hr _ a hw.symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_false_shift_divisors {alpha : ℝ} (ha0 : 0 < alpha) (ha3 : alpha < 1 / 3)
    (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) (i p R b : ℕ) (hR : 3 ≤ R)
    (hmatch : ∀ k < R, cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k))
    (hshift : ∀ k, k ≤ R → prefixB (mechanical alpha) (i + p + k) =
      prefixB (mechanical alpha) (i + k) + b) :
    2 * (m - 1) ∣ b ∧ 2 * m ∣ b := by
  obtain ⟨ke, ko, hke, hko, hfe, hfo, he, ho⟩ := false_both_phases ha0 ha3 i R hR
  have hB : ∀ k, k < R → mechanical alpha (i + k) ≠ true →
      cycleB r m hm (prefixB (mechanical alpha) (i + k) + b) =
      cycleB r m hm (prefixB (mechanical alpha) (i + k)) := by
    intro k hk hf
    have hb := binary_match_of_color_match _ _ _ (cycle_disjoint r m hr hm) (hmatch k hk)
    have hfr : mechanical alpha (i + p + k) ≠ true := by rwa [← hb]
    have hw := hmatch k hk
    change color _ _ _ (i + k) = color _ _ _ (i + p + k) at hw
    simp only [color, if_neg hf, if_neg hfr] at hw
    rw [hshift k (by omega)] at hw
    exact hw.symm
  exact ⟨cycleB_even_divisor r m hm _ b he (hB ke hke hfe),
    cycleB_odd_divisor r m hm _ b ho (hB ko hko hfo)⟩

end D7BalancedWord

-- Component: BalancedWordLatticeCompletion-v1-extra.lean
namespace D7BalancedWord

open D7BalancedRotation

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem combine_B_periods (m b : ℕ) (hm : 2 ≤ m)
    (h0 : 2 * (m - 1) ∣ b) (h1 : 2 * m ∣ b) : 2 * m * (m - 1) ∣ b := by
  have htwo : 2 ∣ b := dvd_trans (show 2 ∣ 2 * (m - 1) from ⟨m - 1, rfl⟩) h0
  obtain ⟨B, hB⟩ := htwo
  rw [hB] at h0 h1
  have hdiv0 : m - 1 ∣ B := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) h0
  have hdiv1 : m ∣ B := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) h1
  have hcop : Nat.Coprime m (m - 1) := by
    apply (Nat.coprime_self_sub_right (by omega : 1 ≤ m)).mpr
    simp
  have hp : m * (m - 1) ∣ B := hcop.mul_dvd_of_dvd_of_dvd hdiv1 hdiv0
  obtain ⟨q, hq⟩ := hp
  refine ⟨q, ?_⟩
  rw [hB, hq]
  ring

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_long_lattice {alpha : ℝ} (ha0 : 0 < alpha) (ha3 : alpha < 1 / 3)
    (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) (i p R : ℕ) (hR : 3 ≤ R)
    (hmatch : ∀ k < R, cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k))
    (hA : ∃ k < R, mechanical alpha (i + k) = true) :
    ∃ a b : ℕ, p = a + b ∧ r ∣ a ∧ 2 * m * (m - 1) ∣ b ∧
      ∀ k, k ≤ R →
        prefixA (mechanical alpha) (i + p + k) = prefixA (mechanical alpha) (i + k) + a ∧
        prefixB (mechanical alpha) (i + p + k) = prefixB (mechanical alpha) (i + k) + b := by
  obtain ⟨a, b, hp, hshift⟩ := cycle_match_counts r m hr hm i p R hmatch
  have hAd := cycle_true_shift_divisor r m hr hm i p R a hmatch (fun k hk => (hshift k hk).1) hA
  have hBd := cycle_false_shift_divisors ha0 ha3 r m hr hm i p R b hR hmatch (fun k hk => (hshift k hk).2)
  exact ⟨a, b, hp, hAd, combine_B_periods m b hm hBd.1 hBd.2, hshift⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_run_error {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) (i p R a : ℕ)
    (hmatch : ∀ k < R, cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k))
    (hshift : ∀ k, k ≤ R → prefixA (mechanical alpha) (i + p + k) =
      prefixA (mechanical alpha) (i + k) + a)
    (hA : ∃ k < R, mechanical alpha (i + k) = true) :
    |(p : ℝ) * alpha - a| < alpha := by
  obtain ⟨k, hk, hAk⟩ := hA
  have hb := binary_match_of_color_match _ _ _ (cycle_disjoint r m hr hm) (hmatch k hk)
  have hAr : mechanical alpha (i + k + p) = true := by
    have h : mechanical alpha (i + p + k) = true := hb.symm.trans hAk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hs : prefixA (mechanical alpha) (i + k + p) = prefixA (mechanical alpha) (i + k) + a := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hshift k (by omega)
  exact mechanical_match_error ha0 ha1 (i + k) p a hAk hAr hs

end D7BalancedWord

-- Component: BalancedUniformColors-v1-extra.lean
namespace D7BalancedWord

open D7BalancedRotation

def uniformA (delta : ℕ) (hd : 0 < delta) (t : ℕ) : Fin (2 * delta) :=
  ⟨t % delta, by have := Nat.mod_lt t hd; omega⟩

def uniformB (delta : ℕ) (hd : 0 < delta) (t : ℕ) : Fin (2 * delta) :=
  ⟨delta + t % delta, by have := Nat.mod_lt t hd; omega⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_disjoint (delta : ℕ) (hd : 0 < delta) :
    ∀ a b, uniformA delta hd a ≠ uniformB delta hd b := by
  intro a b heq
  have h := Nat.mod_lt a hd
  have hv := congrArg Fin.val heq
  change a % delta = delta + b % delta at hv
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_partition (delta : ℕ) (hd : 0 < delta) :
    ∀ a : Fin (2 * delta),
      (∃ g : ℕ, ∃ c : ℤ, 0 < g ∧ 0 ≤ c ∧ c < g ∧
        (∀ t, uniformA delta hd t = a ↔ (t : ℤ) % g = c) ∧ (∀ t, uniformB delta hd t ≠ a)) ∨
      (∃ g : ℕ, ∃ c : ℤ, 0 < g ∧ 0 ≤ c ∧ c < g ∧
        (∀ t, uniformB delta hd t = a ↔ (t : ℤ) % g = c) ∧ (∀ t, uniformA delta hd t ≠ a)) := by
  intro a
  by_cases ha : a.val < delta
  · left
    refine ⟨delta, (a.val : ℤ), hd, by positivity, by exact_mod_cast ha, ?_, ?_⟩
    · intro t
      rw [int_mod_nat_iff]
      exact Fin.ext_iff
    · intro t heq
      have hv := congrArg Fin.val heq
      change delta + t % delta = a.val at hv
      omega
  · right
    have ha0 : delta ≤ a.val := by omega
    have ha1 : a.val - delta < delta := by have := a.isLt; omega
    refine ⟨delta, (a.val - delta : ℕ), hd, by positivity, by exact_mod_cast ha1, ?_, ?_⟩
    · intro t
      rw [int_mod_nat_iff]
      rw [Fin.ext_iff]
      change delta + t % delta = a.val ↔ t % delta = a.val - delta
      omega
    · intro t heq
      have hv := congrArg Fin.val heq
      change t % delta = a.val at hv
      have h := Nat.mod_lt t hd
      omega

noncomputable def uniformWord (alpha : ℝ) (delta : ℕ) (hd : 0 < delta) : ℕ → Fin (2 * delta) :=
  color (mechanical alpha) (uniformA delta hd) (uniformB delta hd)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_floorModel {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (delta : ℕ) (hd : 0 < delta) :
    D7BalancedLower.FloorModel (uniformWord alpha delta hd) :=
  color_floorModel ha0 ha1 hi _ _ (uniform_partition delta hd)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem all_false_length {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1) (i R : ℕ)
    (hF : ∀ k < R, mechanical alpha (i + k) ≠ true) : (R : ℝ) * alpha < 1 := by
  have h := all_false_match_error ha0 ha1 i 0 R 0 hF (by simpa using hF) (by simp)
  norm_num at h
  linarith

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem all_true_length {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (i R : ℕ) (hT : ∀ k < R, mechanical alpha (i + k) = true) :
    (R : ℝ) * (1 - alpha) < 1 := by
  apply all_false_length (by linarith) (by linarith) i R
  intro k hk h
  have hnot := (mechanical_complement ha0 ha1 hi (i + k)).mp h
  exact hnot (hT k hk)

end D7BalancedWord

-- Component: BalancedUniformShifts-v1-extra.lean
namespace D7BalancedWord

open D7BalancedRotation

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_match_counts {alpha : ℝ} (delta : ℕ) (hd : 0 < delta)
    (i p R : ℕ) (hmatch : ∀ k < R,
      uniformWord alpha delta hd (i + k) = uniformWord alpha delta hd (i + p + k)) :
    ∃ a b : ℕ, p = a + b ∧ ∀ k, k ≤ R →
      prefixA (mechanical alpha) (i + p + k) = prefixA (mechanical alpha) (i + k) + a ∧
      prefixB (mechanical alpha) (i + p + k) = prefixB (mechanical alpha) (i + k) + b := by
  apply matching_prefix_counts
  intro k hk
  exact binary_match_of_color_match _ _ _ (uniform_disjoint delta hd) (hmatch k hk)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_true_divisor {alpha : ℝ} (delta : ℕ) (hd : 0 < delta)
    (i p R a : ℕ) (hmatch : ∀ k < R,
      uniformWord alpha delta hd (i + k) = uniformWord alpha delta hd (i + p + k))
    (hshift : ∀ k, k ≤ R → prefixA (mechanical alpha) (i + p + k) =
      prefixA (mechanical alpha) (i + k) + a)
    (hA : ∃ k < R, mechanical alpha (i + k) = true) : delta ∣ a := by
  obtain ⟨k, hk, hAk⟩ := hA
  have hb := binary_match_of_color_match _ _ _ (uniform_disjoint delta hd) (hmatch k hk)
  have hAr : mechanical alpha (i + p + k) = true := hb.symm.trans hAk
  have hw := hmatch k hk
  change color _ _ _ (i + k) = color _ _ _ (i + p + k) at hw
  simp only [color, if_pos hAk, if_pos hAr] at hw
  rw [hshift k (by omega)] at hw
  have hmod := congrArg Fin.val hw.symm
  exact divisor_of_add_mod_eq _ a delta hmod

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_false_divisor {alpha : ℝ} (delta : ℕ) (hd : 0 < delta)
    (i p R b : ℕ) (hmatch : ∀ k < R,
      uniformWord alpha delta hd (i + k) = uniformWord alpha delta hd (i + p + k))
    (hshift : ∀ k, k ≤ R → prefixB (mechanical alpha) (i + p + k) =
      prefixB (mechanical alpha) (i + k) + b)
    (hB : ∃ k < R, mechanical alpha (i + k) ≠ true) : delta ∣ b := by
  obtain ⟨k, hk, hBk⟩ := hB
  have hb := binary_match_of_color_match _ _ _ (uniform_disjoint delta hd) (hmatch k hk)
  have hBr : mechanical alpha (i + p + k) ≠ true := by rwa [← hb]
  have hw := hmatch k hk
  change color _ _ _ (i + k) = color _ _ _ (i + p + k) at hw
  simp only [color, if_neg hBk, if_neg hBr] at hw
  rw [hshift k (by omega)] at hw
  have hmod := congrArg Fin.val hw.symm
  change delta + (prefixB (mechanical alpha) (i + k) + b) % delta =
    delta + prefixB (mechanical alpha) (i + k) % delta at hmod
  have heq := Nat.add_left_cancel hmod
  exact divisor_of_add_mod_eq _ b delta heq

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem true_count_positive (u : ℕ → Bool) (i p a : ℕ) (hp : 0 < p) (hi : u i = true)
    (hs : prefixA u (i + p) = prefixA u i + a) : 0 < a := by
  have hm := prefixA_mono u (show i + 1 ≤ i + p by omega)
  rw [prefixA_succ, if_pos hi] at hm
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem false_count_positive (u : ℕ → Bool) (i p b : ℕ) (hp : 0 < p) (hi : u i ≠ true)
    (hs : prefixB u (i + p) = prefixB u i + b) : 0 < b := by
  have hm := prefixB_mono u (show i + 1 ≤ i + p by omega)
  rw [prefixB_succ, if_neg hi] at hm
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem false_endpoint_error {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (i p b : ℕ)
    (hiB : mechanical alpha i ≠ true) (hipB : mechanical alpha (i + p) ≠ true)
    (hs : prefixB (mechanical alpha) (i + p) = prefixB (mechanical alpha) i + b) :
    |(p : ℝ) * (1 - alpha) - b| < 1 - alpha := by
  apply mechanical_match_error (by linarith) (by linarith) i p b
  · exact (mechanical_complement ha0 ha1 hi i).mpr hiB
  · exact (mechanical_complement ha0 ha1 hi (i + p)).mpr hipB
  · simpa only [complement_prefix ha0 ha1 hi] using hs

end D7BalancedWord

-- Component: BalancedUniformRun-v1-extra.lean
namespace D7BalancedWord

open D7BalancedRotation D7BalancedArithmetic

/- Reduction of arbitrary matching runs in uniform colorings to the mixed
case, with all one-letter and monochromatic runs discharged by floor bounds. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_run_of_mixed (delta : ℕ) (hd : 3 ≤ delta) (alpha q : ℝ)
    (ha0 : 0 < alpha) (ha3 : 1 / 3 < alpha) (ha2 : alpha < 1 / 2)
    (hi : Irrational alpha) (hq0 : 0 < q) (hrel : (2 + q) * alpha = 1)
    (hqlo : 1 < ((delta : ℝ) - 2) * q) (hqhi : ((delta : ℝ) - 1) * q < 2)
    (i p R : ℕ) (hp : 0 < p)
    (hmatch : ∀ k < R, uniformWord alpha delta (by omega) (i + k) =
      uniformWord alpha delta (by omega) (i + p + k))
    (hMixed : (∃ k < R, mechanical alpha (i + k) = true) →
      (∃ k < R, mechanical alpha (i + k) ≠ true) → (2 * delta - 2) * R ≤ p) :
    (2 * delta - 2) * R ≤ p := by
  classical
  let D : ℕ := 2 * delta - 2
  have hDcast : (D : ℝ) = 2 * (delta : ℝ) - 2 := by
    simp only [D, Nat.cast_sub (by omega : 2 ≤ 2 * delta), Nat.cast_mul, Nat.cast_ofNat]
  have ha1 : alpha < 1 := by linarith
  have hbeta : 0 < 1 - alpha := by linarith
  have hdens := uniform_densities delta alpha q hd ha0 ha2 hq0 hrel hqhi
  have hdenA : (D : ℝ) * alpha < delta := by simpa only [hDcast] using hdens.1
  have hdenB : (D : ℝ) * (1 - alpha) < delta := by simpa only [hDcast] using hdens.2
  by_cases hR0 : R = 0
  · simp [hR0]
  have hRpos : 1 ≤ R := by omega
  obtain ⟨a, b, hpab, hshift⟩ := uniform_match_counts delta (by omega) i p R hmatch
  have hSA : prefixA (mechanical alpha) (i + p) = prefixA (mechanical alpha) i + a := by
    simpa using (hshift 0 (by omega)).1
  have hSB : prefixB (mechanical alpha) (i + p) = prefixB (mechanical alpha) i + b := by
    simpa using (hshift 0 (by omega)).2
  have hbin : ∀ k < R, mechanical alpha (i + k) = mechanical alpha (i + p + k) := by
    intro k hk
    exact binary_match_of_color_match _ _ _ (uniform_disjoint delta (by omega)) (hmatch k hk)
  have hbin0 : mechanical alpha i = mechanical alpha (i + p) := by simpa using hbin 0 (by omega)
  by_cases hA : ∃ k < R, mechanical alpha (i + k) = true
  · by_cases hB : ∃ k < R, mechanical alpha (i + k) ≠ true
    · exact hMixed hA hB
    · have hall : ∀ k < R, mechanical alpha (i + k) = true := by
        intro k hk
        by_contra h
        exact hB ⟨k, hk, h⟩
      have hlen := all_true_length ha0 ha1 hi i R hall
      have hR1 : R = 1 := by
        by_contra hnot
        have hRN : 2 ≤ R := by omega
        have hRR : (2 : ℝ) ≤ R := by exact_mod_cast hRN
        have hmul := mul_le_mul_of_nonneg_right hRR (le_of_lt hbeta)
        nlinarith
      have hstart : mechanical alpha i = true := by simpa using hall 0 (by omega)
      have hend : mechanical alpha (i + p) = true := hbin0.symm.trans hstart
      have hcount := true_count_positive (mechanical alpha) i p a hp hstart hSA
      have hdiv := uniform_true_divisor delta (by omega) i p R a hmatch
        (fun k hk => (hshift k hk).1) hA
      have hbig := Nat.le_of_dvd hcount hdiv
      have herr := mechanical_match_error ha0 ha1 i p a hstart hend hSA
      have hperiod := period_lower_from_count D delta p a alpha ha0 hbig hdenA herr
      simpa only [hR1, Nat.mul_one] using hperiod
  · have hall : ∀ k < R, mechanical alpha (i + k) ≠ true := by
      intro k hk h
      exact hA ⟨k, hk, h⟩
    have hlen := all_false_length ha0 ha1 i R hall
    have hRle : R ≤ 2 := by
      by_contra hnot
      have hRN : 3 ≤ R := by omega
      have hRR : (3 : ℝ) ≤ R := by exact_mod_cast hRN
      have hmul := mul_le_mul_of_nonneg_right hRR (le_of_lt ha0)
      nlinarith
    have hstart : mechanical alpha i ≠ true := by simpa using hall 0 (by omega)
    have hend : mechanical alpha (i + p) ≠ true := by rwa [← hbin0]
    have hcount := false_count_positive (mechanical alpha) i p b hp hstart hSB
    have hdiv := uniform_false_divisor delta (by omega) i p R b hmatch
      (fun k hk => (hshift k hk).2) ⟨0, by omega, by simpa using hstart⟩
    have hbig := Nat.le_of_dvd hcount hdiv
    have herr := false_endpoint_error ha0 ha1 hi i p b hstart hend hSB
    by_cases hR1 : R = 1
    · have hperiod := period_lower_from_count D delta p b (1 - alpha) hbeta hbig hdenB herr
      simpa only [hR1, Nat.mul_one] using hperiod
    · have hR2 : R = 2 := by omega
      subst R
      have hbNe : b ≠ delta := by
        intro hbEq
        have hright : ∀ k < 2, mechanical alpha (i + p + k) ≠ true := by
          intro k hk h
          exact hall k hk ((hbin k hk).trans h)
        have herr0 := all_false_match_error ha0 ha1 i p 2 a hall hright hSA
        have hp' : p = a + delta := by simpa only [hbEq] using hpab
        have hqerr := BB_error_to_q delta p a alpha q hq0 hrel hp' (by simpa only [Nat.cast_ofNat] using herr0)
        exact no_uniform_BB_half_period delta a q hd hq0 hqlo hqhi hqerr
      have hb2 := multiple_two_le (by omega : 0 < delta) hcount hdiv hbNe
      have hden2 : ((2 * D : ℕ) : ℝ) * (1 - alpha) < ((2 * delta : ℕ) : ℝ) := by
        push_cast
        nlinarith [hdenB]
      have hperiod := period_lower_from_count (2 * D) (2 * delta) p b (1 - alpha) hbeta hb2 hden2 herr
      simpa only [D, Nat.mul_comm] using hperiod

end D7BalancedWord

-- Component: BalancedUniformCF-v1-extra.lean
namespace D7BalancedWord

open D7BalancedRotation D7BalancedCF

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_mixed_bound {aCF : ℕ → ℕ} {alpha : ℝ}
    (haCF : ∀ n, 1 ≤ n → 1 ≤ aCF n) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hi : Irrational alpha) (hsc : ErrorScales aCF alpha) (hGap : GapPrinciple alpha)
    (D delta : ℕ) (hd : 2 ≤ delta) (hLattice : LatticeBound aCF alpha D delta delta)
    (i p R : ℕ) (hp : 0 < p)
    (hmatch : ∀ k < R, uniformWord alpha delta (by omega) (i + k) =
      uniformWord alpha delta (by omega) (i + p + k))
    (hA : ∃ k < R, mechanical alpha (i + k) = true)
    (hB : ∃ k < R, mechanical alpha (i + k) ≠ true) : D * R ≤ p := by
  obtain ⟨a, b, hpab, hshift⟩ := uniform_match_counts delta (by omega) i p R hmatch
  have hAd := uniform_true_divisor delta (by omega) i p R a hmatch (fun k hk => (hshift k hk).1) hA
  have hBd := uniform_false_divisor delta (by omega) i p R b hmatch (fun k hk => (hshift k hk).2) hB
  have hbin : ∀ k < R, mechanical alpha (i + k) = mechanical alpha (i + p + k) := by
    intro k hk
    exact binary_match_of_color_match _ _ _ (uniform_disjoint delta (by omega)) (hmatch k hk)
  obtain ⟨k, hk, hAk⟩ := hA
  have hR : 1 ≤ R := by omega
  have hAr : mechanical alpha (i + k + p) = true := by
    have h : mechanical alpha (i + p + k) = true := (hbin k hk).symm.trans hAk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hSA : prefixA (mechanical alpha) (i + k + p) = prefixA (mechanical alpha) (i + k) + a := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hshift k (by omega)).1
  have herr := mechanical_match_error ha0 ha1 (i + k) p a hAk hAr hSA
  have hnon : (p : ℝ) * alpha - a ≠ 0 := by
    intro hzero
    have hlin : ((p : ℤ) : ℝ) * alpha = ((a : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using sub_eq_zero.mp hzero
    have hz := integer_linear_zero hi (p : ℤ) (a : ℤ) hlin
    have hp0 : p = 0 := by exact_mod_cast hz.1
    omega
  have hAint : (delta : ℤ) ∣ (a : ℤ) := by exact_mod_cast hAd
  have hBint : (delta : ℤ) ∣ (p : ℤ) - (a : ℤ) := by
    have hpZ : (p : ℤ) = (a : ℤ) + b := by exact_mod_cast hpab
    rw [hpZ, add_sub_cancel_left]
    exact_mod_cast hBd
  have hSem := semiconvergentBound_of_lattice haCF hsc hLattice
  exact run_bound_of_semiconvergents haCF hi hsc hGap D delta delta hd (dvd_refl _) hSem p i R a hp hR
    hAint hBint (by simpa only [Int.cast_natCast] using abs_pos.mpr hnon)
    (by simpa only [Int.cast_natCast] using herr)
    (by intro j hj; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbin j hj)

end D7BalancedWord

-- Component: BalancedCycleRun-v32-extra.lean
namespace D7BalancedWord

open D7BalancedCF D7BalancedRotation

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_false_match_at {alpha : ℝ} (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m)
    (i p R b k : ℕ) (hk : k < R)
    (hmatch : ∀ k < R, cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k))
    (hshift : ∀ k, k ≤ R → prefixB (mechanical alpha) (i + p + k) =
      prefixB (mechanical alpha) (i + k) + b)
    (hf : mechanical alpha (i + k) ≠ true) :
    if prefixB (mechanical alpha) (i + k) % 2 = 0 then 2 * (m - 1) ∣ b else 2 * m ∣ b := by
  have hb := binary_match_of_color_match _ _ _ (cycle_disjoint r m hr hm) (hmatch k hk)
  have hfr : mechanical alpha (i + p + k) ≠ true := by rwa [← hb]
  have hw := hmatch k hk
  change color _ _ _ (i + k) = color _ _ _ (i + p + k) at hw
  simp only [color, if_neg hf, if_neg hfr] at hw
  rw [hshift k (by omega)] at hw
  split_ifs with he
  · exact cycleB_even_divisor r m hm _ b he hw.symm
  · exact cycleB_odd_divisor r m hm _ b he hw.symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_all_false_shift_period {alpha : ℝ} (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m)
    (i p R b : ℕ) (hR : 2 ≤ R)
    (hmatch : ∀ k < R, cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k))
    (hshift : ∀ k, k ≤ R → prefixB (mechanical alpha) (i + p + k) =
      prefixB (mechanical alpha) (i + k) + b)
    (hall : ∀ k < R, mechanical alpha (i + k) ≠ true) : 2 * m * (m - 1) ∣ b := by
  have hf0 : mechanical alpha i ≠ true := by simpa using hall 0 (by omega)
  have hf1 : mechanical alpha (i + 1) ≠ true := hall 1 (by omega)
  have hd0 := cycle_false_match_at r m hr hm i p R b 0 (by omega) hmatch hshift
    (by simpa using hf0)
  have hd1 := cycle_false_match_at r m hr hm i p R b 1 (by omega) hmatch hshift hf1
  have hcount : prefixB (mechanical alpha) (i + 1) = prefixB (mechanical alpha) i + 1 := by
    simpa [hf0] using prefixB_succ (mechanical alpha) i
  by_cases he : prefixB (mechanical alpha) i % 2 = 0
  · have ho : prefixB (mechanical alpha) (i + 1) % 2 ≠ 0 := by omega
    simp only [Nat.add_zero, if_pos he] at hd0
    simp only [if_neg ho] at hd1
    exact combine_B_periods m b hm hd0 hd1
  · have he1 : prefixB (mechanical alpha) (i + 1) % 2 = 0 := by omega
    simp only [Nat.add_zero, if_neg he] at hd0
    simp only [if_pos he1] at hd1
    exact combine_B_periods m b hm hd1 hd0

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_long_run_bound {aCF : ℕ → ℕ} {alpha : ℝ}
    (haCF : ∀ n, 1 ≤ n → 1 ≤ aCF n) (ha0 : 0 < alpha) (ha3 : alpha < 1 / 3)
    (hi : Irrational alpha) (hsc : ErrorScales aCF alpha) (hGap : GapPrinciple alpha)
    (D r m : ℕ) (hr : 2 ≤ r) (hm : 2 ≤ m) (hrM : r ∣ 2 * m * (m - 1))
    (hLattice : LatticeBound aCF alpha D r (2 * m * (m - 1)))
    (i p R : ℕ) (hp : 0 < p) (hR : 3 ≤ R)
    (hmatch : ∀ k < R, cycleWord alpha r m (by omega) hm (i + k) =
      cycleWord alpha r m (by omega) hm (i + p + k))
    (hA : ∃ k < R, mechanical alpha (i + k) = true) : D * R ≤ p := by
  have ha1 : alpha < 1 := by linarith
  obtain ⟨a, b, hpab, hAd, hBd, hshift⟩ := cycle_long_lattice ha0 ha3 r m (by omega) hm i p R hR hmatch hA
  have herr := cycle_run_error ha0 ha1 r m (by omega) hm i p R a hmatch
    (fun k hk => (hshift k hk).1) hA
  have hnon : (p : ℝ) * alpha - a ≠ 0 := by
    intro hz
    have hlin : ((p : ℤ) : ℝ) * alpha = ((a : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using sub_eq_zero.mp hz
    have h := integer_linear_zero hi (p : ℤ) (a : ℤ) hlin
    have hp0 : p = 0 := by exact_mod_cast h.1
    omega
  have hAint : (r : ℤ) ∣ (a : ℤ) := by exact_mod_cast hAd
  have hBint : ((2 * m * (m - 1) : ℕ) : ℤ) ∣ (p : ℤ) - (a : ℤ) := by
    have hpZ : (p : ℤ) = a + b := by exact_mod_cast hpab
    rw [hpZ, add_sub_cancel_left]
    exact_mod_cast hBd
  have hSem := semiconvergentBound_of_lattice haCF hsc hLattice
  exact run_bound_of_semiconvergents haCF hi hsc hGap D r (2 * m * (m - 1)) hr hrM hSem
    p i R a hp (by omega) hAint hBint (by simpa only [Int.cast_natCast] using abs_pos.mpr hnon)
    (by simpa only [Int.cast_natCast] using herr) (by
      intro k hk
      have h := binary_match_of_color_match _ _ _ (cycle_disjoint r m (by omega) hm) (hmatch k hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)

end D7BalancedWord

-- Component: BalancedCycleFull-v46-extra.lean
namespace D7BalancedWord
open D7BalancedRotation D7BalancedCF D7BalancedArithmetic

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_run_of_short_bounds {aCF : ℕ → ℕ} {alpha : ℝ}
    (haCF : ∀ n, 1 ≤ n → 1 ≤ aCF n) (ha0 : 0 < alpha) (ha3 : alpha < 1 / 3)
    (hi : Irrational alpha) (hsc : ErrorScales aCF alpha)
    (D r m : ℕ) (hr : 2 ≤ r) (hm : 2 ≤ m) (hrM : r ∣ 2 * m * (m - 1))
    (hLattice : LatticeBound aCF alpha D r (2 * m * (m - 1)))
    (hdenA : (D : ℝ) * alpha < r)
    (hdenB : (D : ℝ) * (1 - alpha) < ((2 * (m - 1) : ℕ) : ℝ))
    (hTwo : ∀ i p : ℕ, 0 < p →
      (∀ k < 2, cycleWord alpha r m (by omega) hm (i + k) = cycleWord alpha r m (by omega) hm (i + p + k)) →
      (∃ k < 2, mechanical alpha (i + k) = true) →
      (∃ k < 2, mechanical alpha (i + k) ≠ true) → 2 * D ≤ p)
    (hAll : ∀ i p R : ℕ, 0 < p → 2 ≤ R →
      (∀ k < R, cycleWord alpha r m (by omega) hm (i + k) = cycleWord alpha r m (by omega) hm (i + p + k)) →
      (∀ k < R, mechanical alpha (i + k) ≠ true) → D * R ≤ p) :
    ∀ i p R : ℕ, 0 < p →
      (∀ k < R, cycleWord alpha r m (by omega) hm (i + k) =
        cycleWord alpha r m (by omega) hm (i + p + k)) → D * R ≤ p := by
  have ha1 : alpha < 1 := by linarith
  have hGap : GapPrinciple alpha := by
    intro p i R a b z pa pb hR hd0 hdA ha hb h1 h2 hmatch
    exact three_gap_run_bound ha0 (by linarith) hR hd0 hdA ha hb h1 h2 hmatch
  intro i p R hp hmatch
  by_cases hR0 : R = 0
  · simp [hR0]
  have hRpos : 1 ≤ R := by omega
  obtain ⟨a, b, hpab, hshift⟩ := cycle_match_counts r m (by omega) hm i p R hmatch
  have hSA : prefixA (mechanical alpha) (i + p) = prefixA (mechanical alpha) i + a := by
    simpa using (hshift 0 (by omega)).1
  have hSB : prefixB (mechanical alpha) (i + p) = prefixB (mechanical alpha) i + b := by
    simpa using (hshift 0 (by omega)).2
  have hbin0 : mechanical alpha i = mechanical alpha (i + p) := by
    have h := binary_match_of_color_match _ _ _ (cycle_disjoint r m (by omega) hm)
      (hmatch 0 (by omega))
    simpa using h
  by_cases hA : ∃ k < R, mechanical alpha (i + k) = true
  · by_cases hR3 : 3 ≤ R
    · exact cycle_long_run_bound haCF ha0 ha3 hi hsc hGap D r m hr hm
        hrM hLattice i p R hp hR3 hmatch hA
    · by_cases hR1 : R = 1
      · subst R
        have hstart : mechanical alpha i = true := by
          obtain ⟨k, hk, hAk⟩ := hA
          have hk0 : k = 0 := by omega
          simpa [hk0] using hAk
        have hend : mechanical alpha (i + p) = true := hbin0.symm.trans hstart
        have hapos := true_count_positive (mechanical alpha) i p a hp hstart hSA
        have hdiv := cycle_true_shift_divisor r m (by omega) hm i p 1 a hmatch
          (fun k hk => (hshift k hk).1) hA
        have hbig := Nat.le_of_dvd hapos hdiv
        have herr := mechanical_match_error ha0 ha1 i p a hstart hend hSA
        have hret := period_lower_from_count D r p a alpha ha0 hbig hdenA herr
        simpa only [Nat.mul_one] using hret
      · have hR2 : R = 2 := by omega
        subst R
        by_cases hB : ∃ k < 2, mechanical alpha (i + k) ≠ true
        · have hret := hTwo i p hp hmatch hA hB
          simpa only [Nat.mul_comm] using hret
        · have hall : ∀ k < 2, mechanical alpha (i + k) = true := by
            intro k hk
            by_contra hz
            exact hB ⟨k, hk, hz⟩
          have hgap := true_gap_at_least_three ha0 ha3 i 1 (by norm_num)
            (by simpa using hall 0 (by norm_num)) (hall 1 (by norm_num))
          omega
  · have hall : ∀ k < R, mechanical alpha (i + k) ≠ true := by
      intro k hk hz
      exact hA ⟨k, hk, hz⟩
    by_cases hR1 : R = 1
    · subst R
      have hstart : mechanical alpha i ≠ true := by simpa using hall 0 (by norm_num)
      have hend : mechanical alpha (i + p) ≠ true := by rwa [← hbin0]
      have hbpos := false_count_positive (mechanical alpha) i p b hp hstart hSB
      have hdiv := cycle_false_match_at r m (by omega) hm i p 1 b 0 (by norm_num) hmatch
        (fun k hk => (hshift k hk).2) (by simpa using hstart)
      have hbig : 2 * (m - 1) ≤ b := by
        split_ifs at hdiv
        · exact Nat.le_of_dvd hbpos hdiv
        · have hbig := Nat.le_of_dvd hbpos hdiv
          omega
      have herr := false_endpoint_error ha0 ha1 hi i p b hstart hend hSB
      have hret := period_lower_from_count D (2 * (m - 1)) p b (1 - alpha)
        (by linarith) hbig hdenB herr
      simpa only [Nat.mul_one] using hret
    · have hR2 : 2 ≤ R := by omega
      exact hAll i p R hp hR2 hmatch hall

end D7BalancedWord

-- Component: BalancedFixedWord-v35-extra.lean
namespace D7BalancedWord

open D7BalancedRotation D7BalancedCF D7BalancedArithmetic D7BalancedCertificate

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_all_false_bound {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (D m Rmax : ℕ) (hm : 2 ≤ m) (lo hi : ℤ)
    (hloA : (lo : ℝ) ≤ (den : ℝ) * alpha) (hhiA : (den : ℝ) * alpha ≤ hi)
    (hmax : 1 ≤ ((Rmax + 1 : ℕ) : ℝ) * alpha)
    (hdouble : D * Rmax ≤ 2 * (2 * m * (m - 1)))
    (hshort : Rmax < 2 * m * (m - 1))
    (hcert : ∀ R a : ℕ, R ≤ Rmax → a < D * Rmax → AllBShortOK D (2 * m * (m - 1)) lo hi R a)
    (i p R : ℕ) (hp : 0 < p) (hR : 2 ≤ R)
    (hmatch : ∀ k < R, cycleWord alpha 2 m (by norm_num) hm (i + k) =
      cycleWord alpha 2 m (by norm_num) hm (i + p + k))
    (hall : ∀ k < R, mechanical alpha (i + k) ≠ true) : D * R ≤ p := by
  by_contra hz
  have hbad : p < D * R := by omega
  obtain ⟨a, b, hpab, hshift⟩ := cycle_match_counts 2 m (by norm_num) hm i p R hmatch
  have hF0 : mechanical alpha i ≠ true := by simpa using hall 0 (by omega)
  have hSB : prefixB (mechanical alpha) (i + p) = prefixB (mechanical alpha) i + b := by
    simpa using (hshift 0 (by omega)).2
  have hbpos := false_count_positive (mechanical alpha) i p b hp hF0 hSB
  have hbdiv := cycle_all_false_shift_period 2 m (by norm_num) hm i p R b hR hmatch
    (fun k hk => (hshift k hk).2) hall
  have hlen := all_false_length ha0 ha1 i R hall
  have hRmax : R ≤ Rmax := by
    by_contra hnot
    have hRN : Rmax + 1 ≤ R := by omega
    have hRR : ((Rmax + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hRN
    have hprod := mul_le_mul_of_nonneg_right hRR (le_of_lt ha0)
    linarith
  have hbEq : b = 2 * m * (m - 1) := by
    by_contra hnot
    have hm1 : 0 < m - 1 := by omega
    have hMpos : 0 < 2 * m * (m - 1) := by positivity
    have hb2 := multiple_two_le hMpos hbpos hbdiv hnot
    have hmon := Nat.mul_le_mul_left D hRmax
    omega
  have hmon := Nat.mul_le_mul_left D hRmax
  have habound : a < D * Rmax := by omega
  have hright : ∀ k < R, mechanical alpha (i + p + k) ≠ true := by
    intro k hk
    have hb := binary_match_of_color_match _ _ _ (cycle_disjoint 2 m (by norm_num) hm) (hmatch k hk)
    exact fun hz => hall k hk (hb.trans hz)
  have hSA : prefixA (mechanical alpha) (i + p) = prefixA (mechanical alpha) i + a := by
    simpa using (hshift 0 (by omega)).1
  have herr := all_false_match_error ha0 ha1 i p R a hall hright hSA
  have hpEq : p = a + 2 * m * (m - 1) := by simpa only [hbEq] using hpab
  rw [hpEq] at herr
  have hRle : R ≤ a + 2 * m * (m - 1) := by omega
  have hret := allB_short_sound D (2 * m * (m - 1)) R a lo hi alpha
    (hcert R a hRmax habound) hRle hloA hhiA herr
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_two_mixed_bound {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (D m : ℕ) (hm : 2 ≤ m) (lo hi : ℤ)
    (hloA : (lo : ℝ) ≤ (den : ℝ) * alpha) (hhiA : (den : ℝ) * alpha ≤ hi)
    (hcert : ∀ a b : ℕ, a < 2 * D → b < 2 * D → MixedShortOK D m lo hi a b)
    (i p : ℕ) (hp : 0 < p)
    (hmatch : ∀ k < 2, cycleWord alpha 2 m (by norm_num) hm (i + k) =
      cycleWord alpha 2 m (by norm_num) hm (i + p + k))
    (hA : ∃ k < 2, mechanical alpha (i + k) = true)
    (hB : ∃ k < 2, mechanical alpha (i + k) ≠ true) : 2 * D ≤ p := by
  by_contra hz
  have hpSmall : p < 2 * D := by omega
  obtain ⟨a, b, hpab, hshift⟩ := cycle_match_counts 2 m (by norm_num) hm i p 2 hmatch
  have hAd := cycle_true_shift_divisor 2 m (by norm_num) hm i p 2 a hmatch
    (fun k hk => (hshift k hk).1) hA
  have hApos : 0 < a := by
    obtain ⟨k, hk, hAk⟩ := hA
    apply true_count_positive (mechanical alpha) (i + k) p a hp hAk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hshift k (by omega)).1
  obtain ⟨k, hk, hBk⟩ := hB
  have hBpos : 0 < b := by
    apply false_count_positive (mechanical alpha) (i + k) p b hp hBk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hshift k (by omega)).2
  have hBd := cycle_false_match_at 2 m (by norm_num) hm i p 2 b k hk hmatch
    (fun k hk => (hshift k hk).2) hBk
  have hBdiv : 2 * (m - 1) ∣ b ∨ 2 * m ∣ b := by
    split_ifs at hBd
    · exact Or.inl hBd
    · exact Or.inr hBd
  have herr := cycle_run_error ha0 ha1 2 m (by norm_num) hm i p 2 a hmatch
    (fun k hk => (hshift k hk).1) hA
  have hret := mixed_short_sound D m a b lo hi alpha (hcert a b (by omega) (by omega))
    hApos hBpos hAd hBdiv hloA hhiA (by simpa only [hpab] using herr)
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fixed_cycle_full_run {aCF : ℕ → ℕ} {alpha : ℝ}
    (haCF : ∀ n, 1 ≤ n → 1 ≤ aCF n) (ha0 : 0 < alpha) (ha3 : alpha < 1 / 3)
    (hi : Irrational alpha) (hsc : ErrorScales aCF alpha)
    (D m Rmax : ℕ) (hm : 2 ≤ m) (lo hiA : ℤ)
    (hLattice : LatticeBound aCF alpha D 2 (2 * m * (m - 1)))
    (hloA : (lo : ℝ) ≤ (den : ℝ) * alpha) (hhiA : (den : ℝ) * alpha ≤ hiA)
    (hdenA : (D : ℝ) * alpha < 2)
    (hdenB : (D : ℝ) * (1 - alpha) < ((2 * (m - 1) : ℕ) : ℝ))
    (hmax : 1 ≤ ((Rmax + 1 : ℕ) : ℝ) * alpha)
    (hdouble : D * Rmax ≤ 2 * (2 * m * (m - 1)))
    (hshort : Rmax < 2 * m * (m - 1))
    (hMixed : ∀ a b : ℕ, a < 2 * D → b < 2 * D → MixedShortOK D m lo hiA a b)
    (hAllB : ∀ R a : ℕ, R ≤ Rmax → a < D * Rmax → AllBShortOK D (2 * m * (m - 1)) lo hiA R a) :
    ∀ i p R : ℕ, 0 < p →
      (∀ k < R, cycleWord alpha 2 m (by norm_num) hm (i + k) =
        cycleWord alpha 2 m (by norm_num) hm (i + p + k)) → D * R ≤ p := by
  have ha1 : alpha < 1 := by linarith
  have hGap : GapPrinciple alpha := by
    intro p i R a b z pa pb hR hd0 hdA ha hb h1 h2 hmatch
    exact three_gap_run_bound ha0 (by linarith) hR hd0 hdA ha hb h1 h2 hmatch
  intro i p R hp hmatch
  by_cases hR0 : R = 0
  · simp [hR0]
  have hRpos : 1 ≤ R := by omega
  obtain ⟨a, b, hpab, hshift⟩ := cycle_match_counts 2 m (by norm_num) hm i p R hmatch
  have hSA : prefixA (mechanical alpha) (i + p) = prefixA (mechanical alpha) i + a := by
    simpa using (hshift 0 (by omega)).1
  have hSB : prefixB (mechanical alpha) (i + p) = prefixB (mechanical alpha) i + b := by
    simpa using (hshift 0 (by omega)).2
  have hbin0 : mechanical alpha i = mechanical alpha (i + p) := by
    have h := binary_match_of_color_match _ _ _ (cycle_disjoint 2 m (by norm_num) hm)
      (hmatch 0 (by omega))
    simpa using h
  by_cases hA : ∃ k < R, mechanical alpha (i + k) = true
  · by_cases hR3 : 3 ≤ R
    · exact cycle_long_run_bound haCF ha0 ha3 hi hsc hGap D 2 m (by norm_num) hm
        ⟨m * (m - 1), by ring⟩ hLattice i p R hp hR3 hmatch hA
    · by_cases hR1 : R = 1
      · subst R
        have hstart : mechanical alpha i = true := by
          obtain ⟨k, hk, hAk⟩ := hA
          have hk0 : k = 0 := by omega
          simpa [hk0] using hAk
        have hend : mechanical alpha (i + p) = true := hbin0.symm.trans hstart
        have hapos := true_count_positive (mechanical alpha) i p a hp hstart hSA
        have hdiv := cycle_true_shift_divisor 2 m (by norm_num) hm i p 1 a hmatch
          (fun k hk => (hshift k hk).1) hA
        have hbig := Nat.le_of_dvd hapos hdiv
        have herr := mechanical_match_error ha0 ha1 i p a hstart hend hSA
        have hret := period_lower_from_count D 2 p a alpha ha0 hbig hdenA herr
        simpa only [Nat.mul_one] using hret
      · have hR2 : R = 2 := by omega
        subst R
        by_cases hB : ∃ k < 2, mechanical alpha (i + k) ≠ true
        · have hret := cycle_two_mixed_bound ha0 ha1 D m hm lo hiA hloA hhiA hMixed i p hp hmatch hA hB
          simpa only [Nat.mul_comm] using hret
        · have hall : ∀ k < 2, mechanical alpha (i + k) = true := by
            intro k hk
            by_contra hz
            exact hB ⟨k, hk, hz⟩
          have hgap := true_gap_at_least_three ha0 ha3 i 1 (by norm_num)
            (by simpa using hall 0 (by norm_num)) (hall 1 (by norm_num))
          omega
  · have hall : ∀ k < R, mechanical alpha (i + k) ≠ true := by
      intro k hk hz
      exact hA ⟨k, hk, hz⟩
    by_cases hR1 : R = 1
    · subst R
      have hstart : mechanical alpha i ≠ true := by simpa using hall 0 (by norm_num)
      have hend : mechanical alpha (i + p) ≠ true := by rwa [← hbin0]
      have hbpos := false_count_positive (mechanical alpha) i p b hp hstart hSB
      have hdiv := cycle_false_match_at 2 m (by norm_num) hm i p 1 b 0 (by norm_num) hmatch
        (fun k hk => (hshift k hk).2) (by simpa using hstart)
      have hbig : 2 * (m - 1) ≤ b := by
        split_ifs at hdiv
        · exact Nat.le_of_dvd hbpos hdiv
        · have hbig := Nat.le_of_dvd hbpos hdiv
          omega
      have herr := false_endpoint_error ha0 ha1 hi i p b hstart hend hSB
      have hret := period_lower_from_count D (2 * (m - 1)) p b (1 - alpha)
        (by linarith) hbig hdenB herr
      simpa only [Nat.mul_one] using hret
    · have hR2 : 2 ≤ R := by omega
      exact cycle_all_false_bound ha0 ha1 D m Rmax hm lo hiA hloA hhiA hmax hdouble hshort hAllB
        i p R hp hR2 hmatch hall

end D7BalancedWord

-- Component: BalancedOddWord-v59-extra.lean
namespace D7BalancedArithmetic

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_all_B_bound (m a b R : ℕ) (alpha q : ℝ)
    (hm : 6 ≤ m) (ha0 : 0 < alpha) (hq0 : 0 < q) (hq1 : (m : ℝ) * q < 1)
    (hrel : ((m : ℝ) + 2 + q) * alpha = 1)
    (hb : 0 < b) (hdiv : 2 * m * (m - 1) ∣ b)
    (hlen : (R : ℝ) * alpha < 1)
    (herr : |((a + b : ℕ) : ℝ) * alpha - a| < 1 - (R : ℝ) * alpha) :
    (2 * m - 1) * R ≤ a + b := by
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hqsmall : q < 1 := by
    have hprod : 0 ≤ ((m : ℝ) - 1) * q := mul_nonneg (by linarith) (le_of_lt hq0)
    nlinarith only [hprod, hq1]
  have hS : 0 < (m : ℝ) + 2 + q := by positivity
  have hscaled := mul_lt_mul_of_pos_left hlen hS
  have hnorm : ((m : ℝ) + 2 + q) * ((R : ℝ) * alpha) = R := by
    linear_combination (R : ℝ) * hrel
  rw [hnorm] at hscaled
  have hRlt : R < m + 3 := by exact_mod_cast (show (R : ℝ) < (m : ℝ) + 3 by linarith)
  have hRmax : R ≤ m + 2 := by omega
  have hdouble : (2 * m - 1) * (m + 2) ≤ 2 * (2 * m * (m - 1)) := by
    have h1 := congrArg (fun x : ℕ => 2 * m * x) (show m - 1 + 1 = m by omega)
    have h2 := congrArg (fun x : ℕ => x * (m + 2)) (show 2 * m - 1 + 1 = 2 * m by omega)
    have h3 := Nat.mul_le_mul_left m hm
    nlinarith only [h1, h2, h3, hm, Nat.zero_le m]
  by_contra hz
  have hbad : a + b < (2 * m - 1) * R := by omega
  have hbeq : b = 2 * m * (m - 1) := by
    by_contra hnot
    have hm1 : 0 < m - 1 := by omega
    have hMpos : 0 < 2 * m * (m - 1) := by positivity
    have hbig := multiple_two_le hMpos hb hdiv hnot
    have hmon := Nat.mul_le_mul_left (2 * m - 1) hRmax
    omega
  have he := false_error_scale 1 (a + b) a R alpha ((m : ℝ) + 2 + q) hS (by simpa only [Nat.cast_one] using hrel) herr
  rw [hbeq] at he
  have he' : |((2 * m * (m - 1) : ℕ) : ℝ) - (a : ℝ) * ((m : ℝ) + 1 + q)| <
      (m : ℝ) + 2 + q - R := by
    convert he using 1 <;> push_cast <;> ring
  have hshort := half_B_run_short m a R q hm hq0 hq1 he'
  have hmon := Nat.mul_le_mul_left (2 * m - 1) (show R ≤ m - 1 by omega)
  have hbase := Nat.mul_le_mul_right (m - 1) (show 2 * m - 1 ≤ 2 * m by omega)
  omega

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_all_B_bound (n a b R : ℕ) (alpha q : ℝ)
    (hn : 4 ≤ n) (hq0 : 0 < q) (hq1 : 2 * (n : ℝ) * q < 1)
    (hrel : (2 * (n : ℝ) + 3 + q) * alpha = 2)
    (hb : 0 < b) (hdiv : 4 * n * (2 * n - 1) ∣ b)
    (hlen : (R : ℝ) * alpha < 1) : (4 * n + 1) * R ≤ a + b := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqsmall : q < 1 := by
    have hprod : 0 ≤ (2 * (n : ℝ) - 1) * q := mul_nonneg (by linarith) (le_of_lt hq0)
    nlinarith only [hprod, hq1]
  have hS : 0 < 2 * (n : ℝ) + 3 + q := by positivity
  have hscaled := mul_lt_mul_of_pos_left hlen hS
  have hnorm : (2 * (n : ℝ) + 3 + q) * ((R : ℝ) * alpha) = 2 * R := by
    linear_combination (R : ℝ) * hrel
  rw [hnorm] at hscaled
  have hRlt : R < n + 2 := by exact_mod_cast (show (R : ℝ) < (n : ℝ) + 2 by linarith)
  have hRmax : R ≤ n + 1 := by omega
  have hbig := Nat.le_of_dvd hb hdiv
  have hmon := Nat.mul_le_mul_left (4 * n + 1) hRmax
  have hbase : (4 * n + 1) * (n + 1) ≤ 4 * n * (2 * n - 1) := by
    have h1 := congrArg (fun x : ℕ => 4 * n * x) (show 2 * n - 1 + 1 = 2 * n by omega)
    have h2 := Nat.mul_le_mul_left n hn
    nlinarith only [h1, h2, hn, Nat.zero_le n]
  omega

end D7BalancedArithmetic

namespace D7BalancedWord
open D7BalancedRotation D7BalancedArithmetic

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_all_false_data {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) (i p R : ℕ) (hp : 0 < p) (hR : 2 ≤ R)
    (hmatch : ∀ k < R, cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k))
    (hall : ∀ k < R, mechanical alpha (i + k) ≠ true) :
    ∃ a b : ℕ, p = a + b ∧ 0 < b ∧ 2 * m * (m - 1) ∣ b ∧
      (R : ℝ) * alpha < 1 ∧ |(p : ℝ) * alpha - a| < 1 - (R : ℝ) * alpha := by
  obtain ⟨a, b, hpab, hshift⟩ := cycle_match_counts r m hr hm i p R hmatch
  have hf0 : mechanical alpha i ≠ true := by simpa using hall 0 (by omega)
  have hSB : prefixB (mechanical alpha) (i + p) = prefixB (mechanical alpha) i + b := by
    simpa using (hshift 0 (by omega)).2
  have hbpos := false_count_positive (mechanical alpha) i p b hp hf0 hSB
  have hbdiv := cycle_all_false_shift_period r m hr hm i p R b hR hmatch
    (fun k hk => (hshift k hk).2) hall
  have hright : ∀ k < R, mechanical alpha (i + p + k) ≠ true := by
    intro k hk
    have hb := binary_match_of_color_match _ _ _ (cycle_disjoint r m hr hm) (hmatch k hk)
    exact fun hz => hall k hk (hb.trans hz)
  have hSA : prefixA (mechanical alpha) (i + p) = prefixA (mechanical alpha) i + a := by
    simpa using (hshift 0 (by omega)).1
  exact ⟨a, b, hpab, hbpos, hbdiv, all_false_length ha0 ha1 i R hall,
    all_false_match_error ha0 ha1 i p R a hall hright hSA⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem cycle_two_mixed_data {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (r m : ℕ) (hr : 0 < r) (hm : 2 ≤ m) (i p : ℕ) (hp : 0 < p)
    (hmatch : ∀ k < 2, cycleWord alpha r m hr hm (i + k) = cycleWord alpha r m hr hm (i + p + k))
    (hA : ∃ k < 2, mechanical alpha (i + k) = true)
    (hB : ∃ k < 2, mechanical alpha (i + k) ≠ true) :
    ∃ a b : ℕ, p = a + b ∧ 0 < a ∧ 0 < b ∧ r ∣ a ∧
      (2 * (m - 1) ∣ b ∨ 2 * m ∣ b) ∧ |(p : ℝ) * alpha - a| < alpha := by
  obtain ⟨a, b, hpab, hshift⟩ := cycle_match_counts r m hr hm i p 2 hmatch
  have hAd := cycle_true_shift_divisor r m hr hm i p 2 a hmatch
    (fun k hk => (hshift k hk).1) hA
  have hApos : 0 < a := by
    obtain ⟨k, hk, hAk⟩ := hA
    apply true_count_positive (mechanical alpha) (i + k) p a hp hAk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hshift k (by omega)).1
  obtain ⟨k, hk, hBk⟩ := hB
  have hBpos : 0 < b := by
    apply false_count_positive (mechanical alpha) (i + k) p b hp hBk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hshift k (by omega)).2
  have hBd := cycle_false_match_at r m hr hm i p 2 b k hk hmatch
    (fun k hk => (hshift k hk).2) hBk
  have hBdiv : 2 * (m - 1) ∣ b ∨ 2 * m ∣ b := by
    split_ifs at hBd
    · exact Or.inl hBd
    · exact Or.inr hBd
  exact ⟨a, b, hpab, hApos, hBpos, hAd, hBdiv,
    cycle_run_error ha0 ha1 r m hr hm i p 2 a hmatch (fun k hk => (hshift k hk).1) hA⟩

end D7BalancedWord

-- Component: BalancedEvenConstruction-v26-extra.lean
namespace D7BalancedWord

open D7BalancedCF D7BalancedRotation D7BalancedLower

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem uniform_full_run {aCF : ℕ → ℕ} {alpha q : ℝ}
    (haCF : ∀ n, 1 ≤ n → 1 ≤ aCF n) (ha0 : 0 < alpha)
    (ha3 : 1 / 3 < alpha) (ha2 : alpha < 1 / 2)
    (hi : Irrational alpha) (hsc : ErrorScales aCF alpha)
    (delta : ℕ) (hd : 3 ≤ delta) (hq0 : 0 < q) (hrel : (2 + q) * alpha = 1)
    (hqlo : 1 < ((delta : ℝ) - 2) * q) (hqhi : ((delta : ℝ) - 1) * q < 2)
    (hLattice : LatticeBound aCF alpha (2 * delta - 2) delta delta) :
    ∀ i p R : ℕ, 0 < p →
      (∀ k < R, uniformWord alpha delta (by omega) (i + k) =
        uniformWord alpha delta (by omega) (i + p + k)) → (2 * delta - 2) * R ≤ p := by
  have hGap : GapPrinciple alpha := by
    intro p i R a b m pa pb hR hd0 hdA ha hb h1 h2 hmatch
    exact three_gap_run_bound ha0 ha2 hR hd0 hdA ha hb h1 h2 hmatch
  intro i p R hp hmatch
  apply uniform_run_of_mixed delta hd alpha q ha0 ha3 ha2 hi hq0 hrel hqlo hqhi i p R hp hmatch
  intro hA hB
  exact uniform_mixed_bound haCF ha0 (by linarith) hi hsc hGap
    (2 * delta - 2) delta (by omega) hLattice i p R hp hmatch hA hB

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_construction_large (delta : ℕ) (hd : 7 ≤ delta) :
    ∃ w : ℕ → Fin (2 * delta), Function.Surjective w ∧ Balanced w ∧
      ∀ i p R : ℕ, 0 < p → (∀ k < R, w (i + k) = w (i + p + k)) →
        (2 * delta - 2) * R ≤ p := by
  let h := delta / 2
  have hh : 3 ≤ h := by dsimp [h]; omega
  obtain ⟨hq0, hq1, ha3, ha2, hqrel, harel⟩ := even_parameter_facts hh
  have ha0 : 0 < evenAlpha h := by linarith
  have hi := even_irrational h
  have hF := uniform_floorModel ha0 (by linarith : evenAlpha h < 1) hi delta (by omega)
  obtain ⟨hqs0, hqs1⟩ := D7BalancedArithmetic.uniform_prefix_short_parameters
    delta h fibSlope (evenQ h) (by omega) rfl (by linarith [fibSlope_facts.1])
    (by linarith [fibSlope_facts.2.1]) hq0 hqrel
  refine ⟨uniformWord (evenAlpha h) delta (by omega), surjective_of_floorModel _ hF,
    balanced_of_floorModel _ hF, ?_⟩
  exact uniform_full_run (even_digits_positive hh) ha0 ha3 ha2 hi (even_error_scales hh)
    delta (by omega) hq0 harel hqs0 hqs1 (even_lattice_bound delta hd)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem even_construction_twelve :
    ∃ w : ℕ → Fin 12, Function.Surjective w ∧ Balanced w ∧
      ∀ i p R : ℕ, 0 < p → (∀ k < R, w (i + k) = w (i + p + k)) → 10 * R ≤ p := by
  obtain ⟨hq0, hq1, ha3, ha2, hqrel, harel⟩ := twelve_parameter_facts
  have ha0 : 0 < twelveAlpha := by linarith
  have hF := uniform_floorModel ha0 (by linarith : twelveAlpha < 1) twelve_irrational 6 (by norm_num)
  obtain ⟨hqs0, hqs1⟩ := D7BalancedArithmetic.uniform_prefix_short_parameters
    6 3 twelvePhi twelveQ (by norm_num) (by norm_num) (by linarith [twelve_phi_facts.1])
    (by linarith [twelve_phi_facts.2.1]) hq0 hqrel
  refine ⟨uniformWord twelveAlpha 6 (by norm_num), surjective_of_floorModel _ hF,
    balanced_of_floorModel _ hF, ?_⟩
  simpa only [show 2 * 6 - 2 = 10 from rfl] using
    uniform_full_run twelve_digits_positive ha0 ha3 ha2 twelve_irrational twelve_error_scales
      6 (by norm_num) hq0 harel hqs0 hqs1 twelve_lattice_bound

end D7BalancedWord

-- Component: BalancedFixedConstruction-v40-extra.lean
namespace D7BalancedWord
open D7BalancedCF D7BalancedLower D7BalancedCertificate
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem eleven_construction :
    ∃ w : ℕ → Fin 11, Function.Surjective w ∧ Balanced w ∧
      ∀ i p R : ℕ, 0 < p → (∀ k < R, w (i + k) = w (i + p + k)) → 9 * R ≤ p := by
  obtain ⟨ha0, ha3, harel⟩ := eleven_parameter_facts
  have hbounds := eleven_alpha_bounds
  have hF := cycleWord_floorModel ha0 (by linarith : elevenAlpha < 1) eleven_irrational 2 5
    (by norm_num) (by norm_num)
  refine ⟨cycleWord elevenAlpha 2 5 (by norm_num) (by norm_num),
    surjective_of_floorModel _ hF, balanced_of_floorModel _ hF, ?_⟩
  apply fixed_cycle_full_run eleven_digits_positive ha0 ha3 eleven_irrational eleven_error_scales
    9 5 6 (by norm_num) 151230 151233
  · exact eleven_lattice_bound
  · simpa only [den, Nat.cast_ofNat, Int.cast_ofNat] using hbounds.1
  · simpa only [den, Nat.cast_ofNat, Int.cast_ofNat] using hbounds.2
  · norm_num <;> linarith only [hbounds.2]
  · norm_num <;> linarith only [hbounds.1]
  · norm_num <;> linarith only [hbounds.1]
  · norm_num
  · norm_num
  · intro a b ha hb
    exact fixed9_mixed_short ⟨a, ha⟩ ⟨b, hb⟩
  · intro R a hR ha
    exact fixed9_allB_short ⟨R, by omega⟩ ⟨a, ha⟩
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem fifteen_construction :
    ∃ w : ℕ → Fin 15, Function.Surjective w ∧ Balanced w ∧
      ∀ i p R : ℕ, 0 < p → (∀ k < R, w (i + k) = w (i + p + k)) → 13 * R ≤ p := by
  obtain ⟨ha0, ha3, harel⟩ := fifteen_parameter_facts
  have hbounds := fifteen_alpha_bounds
  have hF := cycleWord_floorModel ha0 (by linarith : fifteenAlpha < 1) fifteen_irrational 2 7
    (by norm_num) (by norm_num)
  refine ⟨cycleWord fifteenAlpha 2 7 (by norm_num) (by norm_num),
    surjective_of_floorModel _ hF, balanced_of_floorModel _ hF, ?_⟩
  apply fixed_cycle_full_run fifteen_digits_positive ha0 ha3 fifteen_irrational fifteen_error_scales
    13 7 8 (by norm_num) 114519 114522
  · exact fifteen_lattice_bound
  · simpa only [den, Nat.cast_ofNat, Int.cast_ofNat] using hbounds.1
  · simpa only [den, Nat.cast_ofNat, Int.cast_ofNat] using hbounds.2
  · norm_num <;> linarith only [hbounds.2]
  · norm_num <;> linarith only [hbounds.1]
  · norm_num <;> linarith only [hbounds.1]
  · norm_num
  · norm_num
  · intro a b ha hb
    exact fixed13_mixed_short ⟨a, ha⟩ ⟨b, hb⟩
  · intro R a hR ha
    exact fixed13_allB_short ⟨R, by omega⟩ ⟨a, ha⟩
end D7BalancedWord

-- Component: BalancedOddConstruction-v60-extra.lean
namespace D7BalancedWord
open D7BalancedRotation D7BalancedCF D7BalancedArithmetic D7BalancedLower

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_word_parameters {u : ℕ} (hu : 4 ≤ u) :
    0 < slope u ∧ slope u < 1 / 3 ∧ 0 < prefixInv u ∧
      ((u : ℝ) + 2) * prefixInv u < 1 ∧
      ((u : ℝ) + 4 + prefixInv u) * slope u = 1 ∧
      (2 * (u : ℝ) + 3) * slope u < 2 ∧
      (2 * (u : ℝ) + 3) * (1 - slope u) < 2 * ((u : ℝ) + 1) := by
  obtain ⟨ht0, ht1, hq0, hq1, ha0, ha1, ht, he, hq, ha⟩ := parameter_relations hu
  have huR : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have htq := mul_pos ht0 hq0
  have hmq : ((u : ℝ) + 2) * prefixInv u < 1 := by nlinarith only [hq, htq]
  have hpos := mul_pos (show 0 < (u : ℝ) + 1 + prefixInv u by positivity) ha0
  have ha3 : slope u < 1 / 3 := by nlinarith only [ha, hpos]
  have hqa := mul_pos hq0 ha0
  have hDA : (2 * (u : ℝ) + 3) * slope u < 2 := by nlinarith only [ha, hqa, ha0]
  have hdif := mul_pos (show 0 < (u : ℝ) - 1 - prefixInv u by linarith) ha0
  have hDB : (2 * (u : ℝ) + 3) * (1 - slope u) < 2 * ((u : ℝ) + 1) := by
    nlinarith only [ha, hdif]
  exact ⟨ha0, ha3, hq0, hmq, ha, hDA, hDB⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem half_construction (u : ℕ) (hu : 4 ≤ u) (hodd : Odd (u + 1)) :
    ∃ w : ℕ → Fin (2 * u + 5), Function.Surjective w ∧ Balanced w ∧
      ∀ i p R : ℕ, 0 < p → (∀ k < R, w (i + k) = w (i + p + k)) →
        (2 * u + 3) * R ≤ p := by
  obtain ⟨ha0, ha3, hq0, hq1, hrel, hDA, hDB⟩ := half_word_parameters hu
  have ha1 : slope u < 1 := by linarith
  have hi := (parameters_irrational (by omega : 1 ≤ u)).2.2
  have hm : 2 ≤ u + 2 := by omega
  have hF := cycleWord_floorModel ha0 ha1 hi 2 (u + 2) (by norm_num) hm
  have hlat := family_lattice_bound u hu hodd
  have hL : LatticeBound (digits u) (slope u) (2 * u + 3) 2 (2 * (u + 2) * (u + 1)) := by
    simpa only [show u + 2 - 1 = u + 1 by omega] using hlat
  have hTwo : ∀ i p : ℕ, 0 < p →
      (∀ k < 2, cycleWord (slope u) 2 (u + 2) (by norm_num) hm (i + k) =
        cycleWord (slope u) 2 (u + 2) (by norm_num) hm (i + p + k)) →
      (∃ k < 2, mechanical (slope u) (i + k) = true) →
      (∃ k < 2, mechanical (slope u) (i + k) ≠ true) → 2 * (2 * u + 3) ≤ p := by
    intro i p hp hmatch hA hB
    obtain ⟨a,b,hpab,hap,hbp,had,hbd,herr⟩ := cycle_two_mixed_data ha0 ha1 2 (u + 2)
      (by norm_num) hm i p hp hmatch hA hB
    by_contra hz
    have he := match_error_scale 1 p a (slope u) ((u : ℝ) + 4 + prefixInv u)
      (by positivity) (by simpa only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_one] using hrel) herr
    rw [hpab] at he
    have he' : |(b : ℝ) - (a : ℝ) * (((u + 2 : ℕ) : ℝ) + 1 + prefixInv u)| < 1 := by
      convert he using 1 <;> push_cast <;> ring
    exact half_mixed_two_impossible (u + 2) a b (prefixInv u) (by omega)
      (Nat.le_of_dvd hap had) hbp hq0 hbd (by omega) he'
  have hAll : ∀ i p R : ℕ, 0 < p → 2 ≤ R →
      (∀ k < R, cycleWord (slope u) 2 (u + 2) (by norm_num) hm (i + k) =
        cycleWord (slope u) 2 (u + 2) (by norm_num) hm (i + p + k)) →
      (∀ k < R, mechanical (slope u) (i + k) ≠ true) → (2 * u + 3) * R ≤ p := by
    intro i p R hp hR hmatch hall
    obtain ⟨a,b,hpab,hbp,hbd,hlen,herr⟩ := cycle_all_false_data ha0 ha1 2 (u + 2)
      (by norm_num) hm i p R hp hR hmatch hall
    have hret := half_all_B_bound (u + 2) a b R (slope u) (prefixInv u) (by omega) ha0 hq0
      (by simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hq1)
      (by convert hrel using 1 <;> push_cast <;> ring)
      hbp hbd hlen (by simpa only [hpab] using herr)
    simpa only [show 2 * (u + 2) - 1 = 2 * u + 3 by omega, ← hpab] using hret
  have hrun := cycle_run_of_short_bounds (digits_positive hu) ha0 ha3 hi (family_error_scales hu)
    (2 * u + 3) 2 (u + 2) (by norm_num) hm ⟨(u + 2) * (u + 1), by rw [show u + 2 - 1 = u + 1 by omega]; ring⟩
    (by simpa only [show u + 2 - 1 = u + 1 by omega] using hL)
    (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hDA)
    (by simpa only [show u + 2 - 1 = u + 1 by omega, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hDB)
    hTwo hAll
  have hex : ∃ w : ℕ → Fin (alphabetSize 2 (u + 2)), Function.Surjective w ∧ Balanced w ∧
      ∀ i p R : ℕ, 0 < p → (∀ k < R, w (i + k) = w (i + p + k)) → (2 * u + 3) * R ≤ p :=
    ⟨cycleWord (slope u) 2 (u + 2) (by norm_num) hm,
      surjective_of_floorModel _ hF, balanced_of_floorModel _ hF, hrun⟩
  have hsize : alphabetSize 2 (u + 2) = 2 * u + 5 := by unfold alphabetSize; omega
  rw [hsize] at hex
  exact hex

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_word_densities {n : ℕ} (hn : 4 ≤ n) :
    (4 * (n : ℝ) + 1) * scaledAlpha n < 4 ∧
      (4 * (n : ℝ) + 1) * (1 - scaledAlpha n) < 4 * n - 2 := by
  obtain ⟨ha0, ha3, hq0, hq1, hrel⟩ := scaled_alpha_q_facts hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqa := mul_pos hq0 ha0
  have hDA : (4 * (n : ℝ) + 1) * scaledAlpha n < 4 := by nlinarith only [hrel, hqa, ha0]
  have hqsmall : scaledQ n < 1 / 8 := by
    have hprod : 0 ≤ (2 * (n : ℝ) - 8) * scaledQ n := mul_nonneg (by linarith) (le_of_lt hq0)
    nlinarith only [hq1, hprod]
  have hdif := mul_pos (show 0 < 2 * (n : ℝ) - 7 - 3 * scaledQ n by linarith) ha0
  have hDB : (4 * (n : ℝ) + 1) * (1 - scaledAlpha n) < 4 * n - 2 := by
    nlinarith only [hrel, hdif]
  exact ⟨hDA, hDB⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem scaled_construction (n : ℕ) (hn : 4 ≤ n) :
    ∃ w : ℕ → Fin (4 * n + 3), Function.Surjective w ∧ Balanced w ∧
      ∀ i p R : ℕ, 0 < p → (∀ k < R, w (i + k) = w (i + p + k)) →
        (4 * n + 1) * R ≤ p := by
  obtain ⟨ha0, ha3, hq0, hq1, hrel⟩ := scaled_alpha_q_facts hn
  obtain ⟨hDA, hDB⟩ := scaled_word_densities hn
  have ha1 : scaledAlpha n < 1 := by linarith
  have hi := scaled_irrational hn
  have hm : 2 ≤ 2 * n := by omega
  have hM : 2 * (2 * n) * (2 * n - 1) = 4 * n * (2 * n - 1) := by ring
  have hB0 : 2 * (2 * n - 1) = 4 * n - 2 := by omega
  have hF := cycleWord_floorModel ha0 ha1 hi 4 (2 * n) (by norm_num) hm
  have hTwo : ∀ i p : ℕ, 0 < p →
      (∀ k < 2, cycleWord (scaledAlpha n) 4 (2 * n) (by norm_num) hm (i + k) =
        cycleWord (scaledAlpha n) 4 (2 * n) (by norm_num) hm (i + p + k)) →
      (∃ k < 2, mechanical (scaledAlpha n) (i + k) = true) →
      (∃ k < 2, mechanical (scaledAlpha n) (i + k) ≠ true) → 2 * (4 * n + 1) ≤ p := by
    intro i p hp hmatch hA hB
    obtain ⟨a,b,hpab,hap,hbp,had,hbd,herr⟩ := cycle_two_mixed_data ha0 ha1 4 (2 * n)
      (by norm_num) hm i p hp hmatch hA hB
    by_contra hz
    have he := match_error_scale 2 p a (scaledAlpha n) (2 * (n : ℝ) + 3 + scaledQ n)
      (by positivity) (by simpa only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_one] using hrel) herr
    rw [hpab] at he
    have he' : |2 * (b : ℝ) - (a : ℝ) * (2 * n + 1 + scaledQ n)| < 2 := by
      convert he using 1 <;> push_cast <;> ring
    exact scaled_mixed_two_impossible n a b (scaledQ n) hn hap had hbp hq0 hq1
      (by simpa only [hB0, show 2 * (2 * n) = 4 * n by omega] using hbd) (by omega) he'
  have hAll : ∀ i p R : ℕ, 0 < p → 2 ≤ R →
      (∀ k < R, cycleWord (scaledAlpha n) 4 (2 * n) (by norm_num) hm (i + k) =
        cycleWord (scaledAlpha n) 4 (2 * n) (by norm_num) hm (i + p + k)) →
      (∀ k < R, mechanical (scaledAlpha n) (i + k) ≠ true) → (4 * n + 1) * R ≤ p := by
    intro i p R hp hR hmatch hall
    obtain ⟨a,b,hpab,hbp,hbd,hlen,herr⟩ := cycle_all_false_data ha0 ha1 4 (2 * n)
      (by norm_num) hm i p R hp hR hmatch hall
    have hret := scaled_all_B_bound n a b R (scaledAlpha n) (scaledQ n) hn hq0 hq1 hrel
      hbp (by simpa only [hM] using hbd) hlen
    simpa only [← hpab] using hret
  have hrun := cycle_run_of_short_bounds (scaled_digits_positive hn) ha0 ha3 hi (scaled_error_scales hn)
    (4 * n + 1) 4 (2 * n) (by norm_num) hm ⟨n * (2 * n - 1), by rw [hM]; ring⟩
    (by simpa only [hM] using scaled_lattice_bound n hn)
    (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hDA)
    (by simpa only [hB0, Nat.cast_sub (by omega : 2 ≤ 4 * n), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hDB)
    hTwo hAll
  have hex : ∃ w : ℕ → Fin (alphabetSize 4 (2 * n)), Function.Surjective w ∧ Balanced w ∧
      ∀ i p R : ℕ, 0 < p → (∀ k < R, w (i + k) = w (i + p + k)) → (4 * n + 1) * R ≤ p :=
    ⟨cycleWord (scaledAlpha n) 4 (2 * n) (by norm_num) hm,
      surjective_of_floorModel _ hF, balanced_of_floorModel _ hF, hrun⟩
  have hsize : alphabetSize 4 (2 * n) = 4 * n + 3 := by unfold alphabetSize; omega
  rw [hsize] at hex
  exact hex

end D7BalancedWord

-- Component: BalancedCriticalUpper-v1-extra.lean
namespace D7BalancedLower

variable {d : ℕ}

def RunBound (w : ℕ → Fin d) (D : ℕ) : Prop :=
  ∀ i p r : ℕ, 0 < p → (∀ k < r, w (i + k) = w (i + p + k)) → D * r ≤ p

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem ratio_upper_of_nat {D n p : ℕ} (hD : 0 < D) (hp : 0 < p)
    (h : D * n ≤ (D + 1) * p) :
    ((n : ENNReal) / (p : ENNReal)) ≤ (((D + 1 : ℕ) : ENNReal) / (D : ENNReal)) := by
  have hD0 : (D : ENNReal) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hp0 : (p : ENNReal) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  apply (ENNReal.div_le_iff hp0 (by simp)).mpr
  have heq : (((D + 1 : ℕ) : ENNReal) / (D : ENNReal)) * (p : ENNReal) =
      (((D + 1 : ℕ) : ENNReal) * (p : ENNReal)) / (D : ENNReal) := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [heq]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl (by simp))).mpr
  have hn : n * D ≤ (D + 1) * p := by nlinarith
  exact_mod_cast hn

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem critical_upper_bound (w : ℕ → Fin d) {D : ℕ} (hD : 0 < D) (hB : RunBound w D) :
    critical w ≤ (((D + 1 : ℕ) : ENNReal) / (D : ENNReal)) := by
  refine iSup_le fun i => iSup_le fun n => iSup_le fun p => iSup_le fun hper => ?_
  obtain ⟨hp, hper⟩ := hper
  apply ratio_upper_of_nat hD hp
  by_cases hpn : p ≤ n
  · have hr : D * (n - p) ≤ p := hB i p (n - p) hp (by
      intro k hk
      have h := hper k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
    have hn : n = p + (n - p) := by omega
    rw [hn]
    nlinarith
  · have hn : n ≤ p := by omega
    nlinarith

end D7BalancedLower

-- Component: BalancedLeast-v1-extra.lean
namespace D7BalancedLower

/- Assembly interface for the exact least-critical-exponent convention. The
construction hypothesis is not discharged by this generic support lemma. -/
set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem least_of_construction {E : ℕ} (hE : 3 ≤ E)
    (hc : ∃ w : ℕ → Fin (E + 2), Function.Surjective w ∧ Balanced w ∧ RunBound w E) :
    IsLeast {e : ENNReal | ∃ w : ℕ → Fin (E + 2),
      Function.Surjective w ∧ Balanced w ∧ e = critical w}
      (((E + 1 : ℕ) : ENNReal) / (E : ENNReal)) := by
  obtain ⟨w, hsurj, hbal, hrun⟩ := hc
  have heq : critical w = (((E + 1 : ℕ) : ENNReal) / (E : ENNReal)) :=
    le_antisymm (critical_upper_bound w (by omega) hrun) (critical_lower_bound hE w hbal)
  refine ⟨⟨w, hsurj, hbal, heq.symm⟩, ?_⟩
  intro e he
  obtain ⟨v, hvsurj, hvbal, rfl⟩ := he
  exact critical_lower_bound hE v hvbal

end D7BalancedLower

-- Component: BalancedRootAssembly-v65-extra.lean
namespace D7BalancedWord
open D7BalancedLower

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem whole_construction (d : ℕ) (hd : 11 ≤ d) :
    ∃ w : ℕ → Fin d, Function.Surjective w ∧ Balanced w ∧ RunBound w (d - 2) := by
  by_cases h11 : d = 11
  · subst d
    exact eleven_construction
  by_cases h15 : d = 15
  · subst d
    exact fifteen_construction
  by_cases heven : d % 2 = 0
  · let delta := d / 2
    have hdelt : 6 ≤ delta := by dsimp [delta]; omega
    have hsize : 2 * delta = d := by dsimp [delta]; omega
    by_cases h6 : delta = 6
    · have hd12 : d = 12 := by omega
      rw [hd12]
      exact even_construction_twelve
    · have hlarge : 7 ≤ delta := by omega
      have hc := even_construction_large delta hlarge
      rw [hsize] at hc
      exact hc
  · have hodd : d % 2 = 1 := by omega
    by_cases hfour : d % 4 = 1
    · let u := (d - 5) / 2
      have hu : 4 ≤ u := by dsimp [u]; omega
      have hsize : 2 * u + 5 = d := by dsimp [u]; omega
      have hD : 2 * u + 3 = d - 2 := by omega
      have huEven : u % 2 = 0 := by dsimp [u]; omega
      have hOdd : Odd (u + 1) := ⟨u / 2, by omega⟩
      have hc := half_construction u hu hOdd
      rw [hsize, hD] at hc
      exact hc
    · let n := (d - 3) / 4
      have hn : 4 ≤ n := by dsimp [n]; omega
      have hsize : 4 * n + 3 = d := by dsimp [n]; omega
      have hD : 4 * n + 1 = d - 2 := by omega
      have hc := scaled_construction n hn
      rw [hsize, hD] at hc
      exact hc

end D7BalancedWord

namespace D7BalancedLower

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem balanced_root (d : ℕ) (hd : 11 ≤ d) :
    IsLeast {e : ENNReal | ∃ w : ℕ → Fin d, Function.Surjective w ∧ Balanced w ∧ e = critical w}
      (((d - 1 : ℕ) : ENNReal) / ((d - 2 : ℕ) : ENNReal)) := by
  have hsize : d - 2 + 2 = d := by omega
  have hnum : d - 2 + 1 = d - 1 := by omega
  have hc : ∃ w : ℕ → Fin (d - 2 + 2), Function.Surjective w ∧ Balanced w ∧ RunBound w (d - 2) := by
    rw [hsize]
    exact D7BalancedWord.whole_construction d hd
  have hroot := least_of_construction (by omega : 3 ≤ d - 2) hc
  rw [hsize, hnum] at hroot
  exact hroot

end D7BalancedLower

set_option maxHeartbeats 200000 in
theorem OMA.root : type_of% @OMA.S_arxiv_2112_02854.main := by
  intro d hd
  exact D7BalancedLower.balanced_root d hd

/-- Step H1: derived directly from the proved root statement `OMA.root`. -/
theorem OMA.solution : OMA.R_arxiv_2112_02854_R1.H1 :=
  fun d hd => (OMA.root d hd).1
