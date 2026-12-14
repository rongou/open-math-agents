import OMAStatements.S_mo_423445

/-!
# Proof of MO 423445 (Quadrisecants of rational space curves via degeneration)

Self-contained constructive proof (zero extra imports beyond `OMAStatements.S_mo_423445`)
of all six parts of `OMA.S_mo_423445.main`:
- Concrete Plucker incidence & quadric verification for all 4 local configurations
  (`skew4`, `onePair`, `twoDisjPairs`, `chain3`) on `Gr(2, 4) subset P^5`;
- Exact enumeration of all 8 adjacency flag patterns in `P_d` via `sumRange_split_last`
  and the hockey-stick identity, proving the exact counts of all 5 `QuadType` classes;
- Closed-form binomial identities proving Cayley's 1863 formula
  `12 * Q(d) = (d - 2) * (d - 3)^2 * (d - 4)` and Wong's exact excess identity
  `2 * C(d, 4) = Q(d) + (d - 2) * C(d - 2, 2)`.
-/

namespace OMA.P_mo_423445

open OMA.S_mo_423445

/-! ### Part 1: Concrete Plucker geometry on `Gr(2, 4)` -/

private theorem configA_skew4 :
    skewA0.OnGrassmannian ∧ skewA1.OnGrassmannian ∧ skewA2.OnGrassmannian ∧ skewA3.OnGrassmannian ∧
    ¬ LinesMeet skewA0 skewA1 ∧ ¬ LinesMeet skewA0 skewA2 ∧ ¬ LinesMeet skewA0 skewA3 ∧
    ¬ LinesMeet skewA1 skewA2 ∧ ¬ LinesMeet skewA1 skewA3 ∧ ¬ LinesMeet skewA2 skewA3 ∧
    lineE0E1.OnGrassmannian ∧ lineE2E3.OnGrassmannian ∧ ¬ ProjEq lineE0E1 lineE2E3 ∧
    (∀ q : PluckerVec, q.OnGrassmannian →
      ((LinesMeet q skewA0 ∧ LinesMeet q skewA1 ∧ LinesMeet q skewA2 ∧ LinesMeet q skewA3) ↔
      (ProjEq q lineE0E1 ∨ ProjEq q lineE2E3))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Or.inr (Or.inl (by decide)), rfl⟩
  · exact ⟨Or.inr (Or.inl (by decide)), rfl⟩
  · exact ⟨Or.inr (Or.inl (by decide)), rfl⟩
  · exact ⟨Or.inr (Or.inl (by decide)), rfl⟩
  · intro h; simp [LinesMeet, pluckerPair, skewA0, skewA1] at h
  · intro h; simp [LinesMeet, pluckerPair, skewA0, skewA2] at h
  · intro h; simp [LinesMeet, pluckerPair, skewA0, skewA3] at h
  · intro h; simp [LinesMeet, pluckerPair, skewA1, skewA2] at h
  · intro h; simp [LinesMeet, pluckerPair, skewA1, skewA3] at h
  · intro h; simp [LinesMeet, pluckerPair, skewA2, skewA3] at h
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))), rfl⟩
  · rintro ⟨c1, c2, hc1, _, h01, _, _, _, _, _⟩
    simp [lineE0E1, lineE2E3] at h01
    exact hc1 h01
  · intro q ⟨hnz, hquad⟩
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      simp only [LinesMeet, pluckerPair, skewA0, skewA1, skewA2, skewA3] at h0 h1 h2 h3
      have hq13 : q.p13 = 0 := by omega
      have hq02 : q.p02 = 0 := by omega
      have hq03 : q.p03 = 0 := by omega
      have hq12 : q.p12 = 0 := by omega
      rw [hq02, hq03, hq12, hq13] at hquad
      have hmul : q.p01 * q.p23 = 0 := by omega
      rcases Int.mul_eq_zero.mp hmul with h01 | h23
      · right
        have h23nz : q.p23 ≠ 0 := by
          rcases hnz with h | h | h | h | h | h
          · exact absurd h01 h
          · exact absurd hq02 h
          · exact absurd hq03 h
          · exact absurd hq12 h
          · exact absurd hq13 h
          · exact h
        refine ⟨1, q.p23, by decide, h23nz, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [lineE2E3, h01, hq02, hq03, hq12, hq13]
      · left
        have h01nz : q.p01 ≠ 0 := by
          rcases hnz with h | h | h | h | h | h
          · exact h
          · exact absurd hq02 h
          · exact absurd hq03 h
          · exact absurd hq12 h
          · exact absurd hq13 h
          · exact absurd h23 h
        refine ⟨1, q.p01, by decide, h01nz, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [lineE0E1, h23, hq02, hq03, hq12, hq13]
    · rintro (⟨c1, c2, hc1, _, h01, h02, h03, h12, h13, h23⟩ |
              ⟨c1, c2, hc1, _, h01, h02, h03, h12, h13, h23⟩)
      · simp only [lineE0E1] at h02 h03 h12 h13 h23
        have hq02 : q.p02 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq03 : q.p03 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq12 : q.p12 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq13 : q.p13 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [LinesMeet, pluckerPair, skewA0, skewA1, skewA2, skewA3, hq02, hq03, hq12, hq13]
      · simp only [lineE2E3] at h01 h02 h03 h12 h13
        have hq02 : q.p02 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq03 : q.p03 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq12 : q.p12 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq13 : q.p13 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [LinesMeet, pluckerPair, skewA0, skewA1, skewA2, skewA3, hq02, hq03, hq12, hq13]

private theorem configB_onePair :
    lineE0E1.OnGrassmannian ∧ lineE1E2.OnGrassmannian ∧ lineB2.OnGrassmannian ∧ lineB3.OnGrassmannian ∧
    LinesMeet lineE0E1 lineE1E2 ∧ ¬ LinesMeet lineE0E1 lineB2 ∧ ¬ LinesMeet lineE0E1 lineB3 ∧
    ¬ LinesMeet lineE1E2 lineB2 ∧ ¬ LinesMeet lineE1E2 lineB3 ∧ ¬ LinesMeet lineB2 lineB3 ∧
    PassesThroughE1 lineE1E3 ∧ ¬ PassesThroughE1 lineE0E2 ∧
    (∀ q : PluckerVec, q.OnGrassmannian →
      ((LinesMeet q lineE0E1 ∧ LinesMeet q lineE1E2 ∧ LinesMeet q lineB2 ∧ LinesMeet q lineB3) ↔
      (ProjEq q lineE1E3 ∨ ProjEq q lineE0E2))) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by decide)))), rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inl (by decide))), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · intro h; simp [LinesMeet, pluckerPair, lineE0E1, lineB2] at h
  · intro h; simp [LinesMeet, pluckerPair, lineE0E1, lineB3] at h
  · intro h; simp [LinesMeet, pluckerPair, lineE1E2, lineB2] at h
  · intro h; simp [LinesMeet, pluckerPair, lineE1E2, lineB3] at h
  · intro h; simp [LinesMeet, pluckerPair, lineB2, lineB3] at h
  · exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h, _, _⟩; simp [lineE0E2] at h
  · intro q ⟨hnz, hquad⟩
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      simp only [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineB3] at h0 h1 h2 h3
      have hq23 : q.p23 = 0 := by omega
      have hq03 : q.p03 = 0 := by omega
      have hq01 : q.p01 = 0 := by omega
      have hq12 : q.p12 = 0 := by omega
      rw [hq01, hq03, hq12, hq23] at hquad
      have hmul : q.p02 * q.p13 = 0 := by omega
      rcases Int.mul_eq_zero.mp hmul with h02 | h13
      · left
        have h13nz : q.p13 ≠ 0 := by
          rcases hnz with h | h | h | h | h | h
          · exact absurd hq01 h
          · exact absurd h02 h
          · exact absurd hq03 h
          · exact absurd hq12 h
          · exact h
          · exact absurd hq23 h
        refine ⟨1, q.p13, by decide, h13nz, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [lineE1E3, hq01, h02, hq03, hq12, hq23]
      · right
        have h02nz : q.p02 ≠ 0 := by
          rcases hnz with h | h | h | h | h | h
          · exact absurd hq01 h
          · exact h
          · exact absurd hq03 h
          · exact absurd hq12 h
          · exact absurd h13 h
          · exact absurd hq23 h
        refine ⟨1, q.p02, by decide, h02nz, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [lineE0E2, hq01, h13, hq03, hq12, hq23]
    · rintro (⟨c1, c2, hc1, _, h01, h02, h03, h12, h13, h23⟩ |
              ⟨c1, c2, hc1, _, h01, h02, h03, h12, h13, h23⟩)
      · simp only [lineE1E3] at h01 h02 h03 h12 h23
        have hq01 : q.p01 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq03 : q.p03 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq12 : q.p12 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq23 : q.p23 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineB3, hq01, hq03, hq12, hq23]
      · simp only [lineE0E2] at h01 h03 h12 h13 h23
        have hq01 : q.p01 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq03 : q.p03 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq12 : q.p12 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq23 : q.p23 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineB3, hq01, hq03, hq12, hq23]

private theorem configC_twoDisjPairs :
    lineC3.OnGrassmannian ∧ LinesMeet lineB2 lineC3 ∧
    ¬ LinesMeet lineE0E1 lineC3 ∧ ¬ LinesMeet lineE1E2 lineC3 ∧
    PassesThroughE1 lineE1E3 ∧ PassesThroughE3 lineE1E3 ∧
    ¬ PassesThroughE1 lineE0E2 ∧ ¬ PassesThroughE3 lineE0E2 ∧
    (∀ q : PluckerVec, q.OnGrassmannian →
      ((LinesMeet q lineE0E1 ∧ LinesMeet q lineE1E2 ∧ LinesMeet q lineB2 ∧ LinesMeet q lineC3) ↔
      (ProjEq q lineE1E3 ∨ ProjEq q lineE0E2))) := by
  refine ⟨?_, rfl, ?_, ?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨Or.inr (Or.inr (Or.inl (by decide))), rfl⟩
  · intro h; simp [LinesMeet, pluckerPair, lineE0E1, lineC3] at h
  · intro h; simp [LinesMeet, pluckerPair, lineE1E2, lineC3] at h
  · rintro ⟨h, _, _⟩; simp [lineE0E2] at h
  · rintro ⟨_, h, _⟩; simp [lineE0E2] at h
  · intro q ⟨hnz, hquad⟩
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      simp only [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineC3] at h0 h1 h2 h3
      have hq23 : q.p23 = 0 := by omega
      have hq03 : q.p03 = 0 := by omega
      have hq01 : q.p01 = 0 := by omega
      have hq12 : q.p12 = 0 := by omega
      rw [hq01, hq03, hq12, hq23] at hquad
      have hmul : q.p02 * q.p13 = 0 := by omega
      rcases Int.mul_eq_zero.mp hmul with h02 | h13
      · left
        have h13nz : q.p13 ≠ 0 := by
          rcases hnz with h | h | h | h | h | h
          · exact absurd hq01 h
          · exact absurd h02 h
          · exact absurd hq03 h
          · exact absurd hq12 h
          · exact h
          · exact absurd hq23 h
        refine ⟨1, q.p13, by decide, h13nz, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [lineE1E3, hq01, h02, hq03, hq12, hq23]
      · right
        have h02nz : q.p02 ≠ 0 := by
          rcases hnz with h | h | h | h | h | h
          · exact absurd hq01 h
          · exact h
          · exact absurd hq03 h
          · exact absurd hq12 h
          · exact absurd h13 h
          · exact absurd hq23 h
        refine ⟨1, q.p02, by decide, h02nz, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [lineE0E2, hq01, h13, hq03, hq12, hq23]
    · rintro (⟨c1, c2, hc1, _, h01, h02, h03, h12, h13, h23⟩ |
              ⟨c1, c2, hc1, _, h01, h02, h03, h12, h13, h23⟩)
      · simp only [lineE1E3] at h01 h02 h03 h12 h23
        have hq01 : q.p01 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq03 : q.p03 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq12 : q.p12 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq23 : q.p23 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineC3, hq01, hq03, hq12, hq23]
      · simp only [lineE0E2] at h01 h03 h12 h13 h23
        have hq01 : q.p01 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq03 : q.p03 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq12 : q.p12 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        have hq23 : q.p23 = 0 := (Int.mul_eq_zero.mp (by omega)).resolve_left hc1
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineC3, hq01, hq03, hq12, hq23]

private theorem configD_chain3 :
    LinesMeet lineE0E1 lineE1E2 ∧ LinesMeet lineE1E2 lineE2E3 ∧ ¬ LinesMeet lineE0E1 lineE2E3 ∧
    ∀ q : PluckerVec, q.OnGrassmannian →
      LinesMeet q lineE0E1 → LinesMeet q lineE1E2 → LinesMeet q lineE2E3 →
      PassesThroughE1 q ∨ PassesThroughE2 q := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro h; simp [LinesMeet, pluckerPair, lineE0E1, lineE2E3] at h
  · intro q ⟨_, hquad⟩ h0 h1 h2
    simp only [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineE2E3] at h0 h1 h2
    have hq23 : q.p23 = 0 := by omega
    have hq03 : q.p03 = 0 := by omega
    have hq01 : q.p01 = 0 := by omega
    rw [hq01, hq03, hq23] at hquad
    have hmul : q.p02 * q.p13 = 0 := by omega
    rcases Int.mul_eq_zero.mp hmul with h02 | h13
    · exact Or.inl ⟨h02, hq03, hq23⟩
    · exact Or.inr ⟨hq01, hq03, h13⟩

/-! ### Part 2: Exact combinatorial enumeration of all 8 adjacency patterns in `P_d` -/

private theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih]

private theorem sumRange_const_one (n : Nat) : sumRange n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih]

private theorem sumRange_mul_left (c n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp only [sumRange, Nat.mul_zero]
  | succ m ih =>
    simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_split_true (m : Nat) (f : Nat → Nat) :
    sumRange (m + 1) (fun i => if (m + 1 == i + 1) = true then f i else 0) = f m := by
  simp only [sumRange]
  have hzero : sumRange m (fun i => if (m + 1 == i + 1) = true then f i else 0) = 0 := by
    rw [sumRange_congr (g := fun _ => 0)]
    · exact sumRange_zero m
    · intro i hi
      have hne : (m + 1 == i + 1) = false := beq_false_of_ne (by omega)
      simp [hne]
  rw [hzero]
  simp

private theorem sumRange_split_false (m : Nat) (f : Nat → Nat) :
    sumRange (m + 1) (fun i => if (m + 1 == i + 1) = false then f i else 0) = sumRange m f := by
  simp only [sumRange]
  have hlast : (if (m + 1 == m + 1) = false then f m else 0) = 0 := by simp
  rw [hlast, Nat.add_zero]
  apply sumRange_congr
  intro i hi
  have hne : (m + 1 == i + 1) = false := beq_false_of_ne (by omega)
  simp [hne]

private theorem choose_hockey_stick (n k : Nat) :
    sumRange n (fun i => choose i k) = choose n (k + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih, choose]
    omega

private theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [choose, ih]; omega

private def flag2 (n : Nat) (b1 : Bool) : Nat :=
  sumRange n fun i2 =>
    sumRange i2 fun i1 => if (i2 == i1 + 1) == b1 then 1 else 0

private def flag3 (n : Nat) (b1 b2 : Bool) : Nat :=
  sumRange n fun i3 =>
    sumRange i3 fun i2 =>
      sumRange i2 fun i1 =>
        if (i2 == i1 + 1) == b1 && (i3 == i2 + 1) == b2 then 1 else 0

private def flag4 (n : Nat) (b1 b2 b3 : Bool) : Nat :=
  sumRange n fun i4 =>
    sumRange i4 fun i3 =>
      sumRange i3 fun i2 =>
        sumRange i2 fun i1 =>
          if (i2 == i1 + 1) == b1 && (i3 == i2 + 1) == b2 && (i4 == i3 + 1) == b3 then 1 else 0

private theorem flag2_true (n : Nat) : flag2 n true = choose (n - 1) 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      unfold flag2 at ih ⊢
      rw [sumRange]
      have hterm : sumRange (k + 1) (fun i1 => if (k + 1 == i1 + 1) == true then 1 else 0) = 1 := by
        simpa using sumRange_split_true k (fun _ => 1)
      rw [hterm, ih, choose_one, choose_one]
      omega

private theorem flag2_false (n : Nat) : flag2 n false = choose (n - 1) 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      unfold flag2 at ih ⊢
      rw [sumRange]
      have hterm : sumRange (k + 1) (fun i1 => if (k + 1 == i1 + 1) == false then 1 else 0) = k := by
        have h := sumRange_split_false k (fun _ => 1)
        simpa [sumRange_const_one] using h
      simp only [Nat.succ_sub_one] at ih ⊢
      rw [hterm, ih]
      simp [choose, choose_one]
      omega

private theorem flag3_step_true (k : Nat) (b1 : Bool) :
    flag3 (k + 2) b1 true = flag3 (k + 1) b1 true +
      sumRange k (fun i1 => if (k == i1 + 1) == b1 then 1 else 0) := by
  unfold flag3
  rw [sumRange]
  congr 1
  have h1 :
      sumRange (k + 1) (fun i2 => sumRange i2 fun i1 =>
        if (i2 == i1 + 1) == b1 && (k + 1 == i2 + 1) == true then 1 else 0)
      = sumRange (k + 1) (fun i2 =>
        if (k + 1 == i2 + 1) = true then
          sumRange i2 (fun i1 => if (i2 == i1 + 1) == b1 then 1 else 0)
        else 0) := by
    apply sumRange_congr
    intro i2 _
    cases h : (k + 1 == i2 + 1)
    · simp [sumRange_zero]
    · simp
  rw [h1, sumRange_split_true]

private theorem flag3_step_false (k : Nat) (b1 : Bool) :
    flag3 (k + 2) b1 false = flag3 (k + 1) b1 false + flag2 k b1 := by
  unfold flag3 flag2
  rw [sumRange]
  congr 1
  have h1 :
      sumRange (k + 1) (fun i2 => sumRange i2 fun i1 =>
        if (i2 == i1 + 1) == b1 && (k + 1 == i2 + 1) == false then 1 else 0)
      = sumRange (k + 1) (fun i2 =>
        if (k + 1 == i2 + 1) = false then
          sumRange i2 (fun i1 => if (i2 == i1 + 1) == b1 then 1 else 0)
        else 0) := by
    apply sumRange_congr
    intro i2 _
    cases h : (k + 1 == i2 + 1)
    · simp
    · simp [sumRange_zero]
  rw [h1, sumRange_split_false]

private theorem flag3_eq (n : Nat) (b1 b2 : Bool) :
    flag3 n b1 b2 = choose (n - 2) (3 - (if b1 then 1 else 0) - (if b2 then 1 else 0)) := by
  cases b2
  · induction n with
    | zero => cases b1 <;> rfl
    | succ m ih =>
      cases m with
      | zero => cases b1 <;> rfl
      | succ k =>
        rw [flag3_step_false, ih]
        cases b1
        · rw [flag2_false]
          cases k with
          | zero => rfl
          | succ j => simp [choose]; omega
        · rw [flag2_true]
          cases k with
          | zero => rfl
          | succ j => simp [choose]; omega
  · induction n with
    | zero => cases b1 <;> rfl
    | succ m ih =>
      cases m with
      | zero => cases b1 <;> rfl
      | succ k =>
        rw [flag3_step_true, ih]
        cases b1
        · cases k with
          | zero => rfl
          | succ j =>
            have hterm : sumRange (j + 1) (fun i1 => if (j + 1 == i1 + 1) == false then 1 else 0) = j := by
              have h := sumRange_split_false j (fun _ => 1)
              simpa [sumRange_const_one] using h
            rw [hterm]
            simp [choose, choose_one]
            omega
        · cases k with
          | zero => rfl
          | succ j =>
            have hterm : sumRange (j + 1) (fun i1 => if (j + 1 == i1 + 1) == true then 1 else 0) = 1 := by
              simpa using sumRange_split_true j (fun _ => 1)
            rw [hterm]
            simp [choose_one]

private theorem flag4_step_true (k : Nat) (b1 b2 : Bool) :
    flag4 (k + 2) b1 b2 true = flag4 (k + 1) b1 b2 true +
      sumRange k (fun i2 => sumRange i2 fun i1 =>
        if (i2 == i1 + 1) == b1 && (k == i2 + 1) == b2 then 1 else 0) := by
  unfold flag4
  rw [sumRange]
  congr 1
  have h1 :
      sumRange (k + 1) (fun i3 => sumRange i3 fun i2 => sumRange i2 fun i1 =>
        if (i2 == i1 + 1) == b1 && (i3 == i2 + 1) == b2 && (k + 1 == i3 + 1) == true then 1 else 0)
      = sumRange (k + 1) (fun i3 =>
        if (k + 1 == i3 + 1) = true then
          sumRange i3 (fun i2 => sumRange i2 fun i1 =>
            if (i2 == i1 + 1) == b1 && (i3 == i2 + 1) == b2 then 1 else 0)
        else 0) := by
    apply sumRange_congr
    intro i3 _
    cases h : (k + 1 == i3 + 1)
    · simp [sumRange_zero]
    · simp
  rw [h1, sumRange_split_true]

private theorem flag4_step_false (k : Nat) (b1 b2 : Bool) :
    flag4 (k + 2) b1 b2 false = flag4 (k + 1) b1 b2 false + flag3 k b1 b2 := by
  unfold flag4 flag3
  rw [sumRange]
  congr 1
  have h1 :
      sumRange (k + 1) (fun i3 => sumRange i3 fun i2 => sumRange i2 fun i1 =>
        if (i2 == i1 + 1) == b1 && (i3 == i2 + 1) == b2 && (k + 1 == i3 + 1) == false then 1 else 0)
      = sumRange (k + 1) (fun i3 =>
        if (k + 1 == i3 + 1) = false then
          sumRange i3 (fun i2 => sumRange i2 fun i1 =>
            if (i2 == i1 + 1) == b1 && (i3 == i2 + 1) == b2 then 1 else 0)
        else 0) := by
    apply sumRange_congr
    intro i3 _
    cases h : (k + 1 == i3 + 1)
    · simp
    · simp [sumRange_zero]
  rw [h1, sumRange_split_false]

private theorem flag3_top_term (k : Nat) (b1 b2 : Bool) :
    sumRange k (fun i2 => sumRange i2 fun i1 =>
      if (i2 == i1 + 1) == b1 && (k == i2 + 1) == b2 then 1 else 0)
    = flag3 (k + 1) b1 b2 - flag3 k b1 b2 := by
  simp only [flag3, sumRange]
  omega

private theorem flag4_eq (n : Nat) (b1 b2 b3 : Bool) :
    flag4 n b1 b2 b3 =
      choose (n - 3) (4 - (if b1 then 1 else 0) - (if b2 then 1 else 0) - (if b3 then 1 else 0)) := by
  cases b3
  · induction n with
    | zero => cases b1 <;> cases b2 <;> rfl
    | succ m ih =>
      cases m with
      | zero => cases b1 <;> cases b2 <;> rfl
      | succ k =>
        rw [flag4_step_false, ih, flag3_eq]
        cases k with
        | zero => cases b1 <;> cases b2 <;> rfl
        | succ j =>
          cases j with
          | zero => cases b1 <;> cases b2 <;> rfl
          | succ r =>
            cases b1 <;> cases b2 <;> simp [choose] <;> omega
  · induction n with
    | zero => cases b1 <;> cases b2 <;> rfl
    | succ m ih =>
      cases m with
      | zero => cases b1 <;> cases b2 <;> rfl
      | succ k =>
        rw [flag4_step_true, ih, flag3_top_term, flag3_eq, flag3_eq]
        cases k with
        | zero => cases b1 <;> cases b2 <;> rfl
        | succ j =>
          cases j with
          | zero => cases b1 <;> cases b2 <;> rfl
          | succ r =>
            cases b1 <;> cases b2 <;> simp [choose, choose_one] <;> omega

private theorem flag4_eq_sumQuads (d : Nat) (b1 b2 b3 : Bool) :
    flag4 d b1 b2 b3 = sumQuads d (fun i1 i2 i3 i4 =>
      if (i2 == i1 + 1) == b1 && (i3 == i2 + 1) == b2 && (i4 == i3 + 1) == b3 then 1 else 0) := rfl

private theorem sumQuads_add (d : Nat) (w1 w2 : Nat → Nat → Nat → Nat → Nat) :
    sumQuads d (fun a b c e => w1 a b c e + w2 a b c e) = sumQuads d w1 + sumQuads d w2 := by
  simp only [sumQuads, sumRange_add]

private theorem sumQuads_mul_left (c d : Nat) (w : Nat → Nat → Nat → Nat → Nat) :
    sumQuads d (fun a b x y => c * w a b x y) = c * sumQuads d w := by
  simp only [sumQuads, sumRange_mul_left]

private theorem sumQuads_congr {d : Nat} {w1 w2 : Nat → Nat → Nat → Nat → Nat}
    (h : ∀ a b c e, w1 a b c e = w2 a b c e) : sumQuads d w1 = sumQuads d w2 := by
  simp only [sumQuads]
  apply sumRange_congr; intro e _
  apply sumRange_congr; intro c _
  apply sumRange_congr; intro b _
  apply sumRange_congr; intro a _
  exact h a b c e

private theorem sumQuads_ones (d : Nat) :
    sumQuads d (fun _ _ _ _ => 1) = choose d 4 := by
  simp only [sumQuads]
  have h1 : ∀ i2, sumRange i2 (fun _ => 1) = choose i2 1 := fun i2 => by
    rw [sumRange_const_one, choose_one]
  have h2 : ∀ i3, sumRange i3 (fun i2 => sumRange i2 fun _ => 1) = choose i3 2 := fun i3 => by
    simp only [h1, choose_hockey_stick]
  have h3 : ∀ i4, sumRange i4 (fun i3 => sumRange i3 fun i2 => sumRange i2 fun _ => 1) = choose i4 3 :=
    fun i4 => by simp only [h2, choose_hockey_stick]
  simp only [h3, choose_hockey_stick]

private def classifyFlags (b1 b2 b3 : Bool) : QuadType :=
  match b1, b2, b3 with
  | false, false, false => .skew4
  | true,  false, false => .onePair
  | false, true,  false => .onePair
  | false, false, true  => .onePair
  | true,  false, true  => .twoDisjPairs
  | true,  true,  false => .chain3Plus1
  | false, true,  true  => .chain3Plus1
  | true,  true,  true  => .chain4

private theorem classifyQuad_eq_flags (i1 i2 i3 i4 : Nat) :
    classifyQuad i1 i2 i3 i4 = classifyFlags (i2 == i1 + 1) (i3 == i2 + 1) (i4 == i3 + 1) := rfl

private theorem countQuads_formulas (d : Nat) :
    countQuads d .skew4 = choose (d - 3) 4 ∧
    countQuads d .onePair = 3 * choose (d - 3) 3 ∧
    countQuads d .twoDisjPairs = choose (d - 3) 2 ∧
    countQuads d .chain3Plus1 = 2 * choose (d - 3) 2 ∧
    (3 ≤ d → countQuads d .chain4 = d - 3) ∧
    countQuads d .skew4 + countQuads d .onePair + countQuads d .twoDisjPairs +
      countQuads d .chain3Plus1 + countQuads d .chain4 = choose d 4 := by
  have hskew : countQuads d .skew4 = flag4 d false false false := by
    simp only [countQuads, flag4_eq_sumQuads]
    apply sumQuads_congr; intro i1 i2 i3 i4
    rw [classifyQuad_eq_flags]
    have aux : ∀ b1 b2 b3 : Bool,
        (if (classifyFlags b1 b2 b3 == .skew4) then 1 else 0) =
        (if ((b1 == false) && (b2 == false) && (b3 == false)) then 1 else 0) := by
      intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> rfl
    exact aux _ _ _
  have hone : countQuads d .onePair =
      flag4 d true false false + flag4 d false true false + flag4 d false false true := by
    simp only [countQuads, flag4_eq_sumQuads]
    rw [← sumQuads_add, ← sumQuads_add]
    apply sumQuads_congr; intro i1 i2 i3 i4
    rw [classifyQuad_eq_flags]
    have aux : ∀ b1 b2 b3 : Bool,
        (if (classifyFlags b1 b2 b3 == .onePair) then 1 else 0) =
        (if ((b1 == true) && (b2 == false) && (b3 == false)) then 1 else 0) +
        (if ((b1 == false) && (b2 == true) && (b3 == false)) then 1 else 0) +
        (if ((b1 == false) && (b2 == false) && (b3 == true)) then 1 else 0) := by
      intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> rfl
    exact aux _ _ _
  have htwo : countQuads d .twoDisjPairs = flag4 d true false true := by
    simp only [countQuads, flag4_eq_sumQuads]
    apply sumQuads_congr; intro i1 i2 i3 i4
    rw [classifyQuad_eq_flags]
    have aux : ∀ b1 b2 b3 : Bool,
        (if (classifyFlags b1 b2 b3 == .twoDisjPairs) then 1 else 0) =
        (if ((b1 == true) && (b2 == false) && (b3 == true)) then 1 else 0) := by
      intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> rfl
    exact aux _ _ _
  have hc3 : countQuads d .chain3Plus1 = flag4 d true true false + flag4 d false true true := by
    simp only [countQuads, flag4_eq_sumQuads]
    rw [← sumQuads_add]
    apply sumQuads_congr; intro i1 i2 i3 i4
    rw [classifyQuad_eq_flags]
    have aux : ∀ b1 b2 b3 : Bool,
        (if (classifyFlags b1 b2 b3 == .chain3Plus1) then 1 else 0) =
        (if ((b1 == true) && (b2 == true) && (b3 == false)) then 1 else 0) +
        (if ((b1 == false) && (b2 == true) && (b3 == true)) then 1 else 0) := by
      intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> rfl
    exact aux _ _ _
  have hc4 : countQuads d .chain4 = flag4 d true true true := by
    simp only [countQuads, flag4_eq_sumQuads]
    apply sumQuads_congr; intro i1 i2 i3 i4
    rw [classifyQuad_eq_flags]
    have aux : ∀ b1 b2 b3 : Bool,
        (if (classifyFlags b1 b2 b3 == .chain4) then 1 else 0) =
        (if ((b1 == true) && (b2 == true) && (b3 == true)) then 1 else 0) := by
      intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> rfl
    exact aux _ _ _
  have hsum : countQuads d .skew4 + countQuads d .onePair + countQuads d .twoDisjPairs +
      countQuads d .chain3Plus1 + countQuads d .chain4 = choose d 4 := by
    rw [← sumQuads_ones d]
    simp only [countQuads]
    rw [← sumQuads_add, ← sumQuads_add, ← sumQuads_add, ← sumQuads_add]
    apply sumQuads_congr; intro i1 i2 i3 i4
    cases classifyQuad i1 i2 i3 i4 <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hsum⟩
  · rw [hskew, flag4_eq]; rfl
  · rw [hone, flag4_eq, flag4_eq, flag4_eq]; simp; omega
  · rw [htwo, flag4_eq]; rfl
  · rw [hc3, flag4_eq, flag4_eq]; simp; omega
  · intro _
    rw [hc4, flag4_eq]
    exact choose_one (d - 3)

/-! ### Part 3: Cayley's 1863 formula and Wong's exact excess identity -/

private theorem totalSmooth_eq (d : Nat) :
    totalSmoothQuadrisecants d =
      2 * choose (d - 3) 4 + 3 * choose (d - 3) 3 + choose (d - 3) 2 := by
  have hdecomp : totalSmoothQuadrisecants d =
      2 * countQuads d .skew4 + countQuads d .onePair + countQuads d .twoDisjPairs := by
    simp only [totalSmoothQuadrisecants, countQuads]
    rw [← sumQuads_mul_left, ← sumQuads_add, ← sumQuads_add]
    apply sumQuads_congr; intro i1 i2 i3 i4
    cases classifyQuad i1 i2 i3 i4 <;> rfl
  have hf := countQuads_formulas d
  rw [hdecomp, hf.1, hf.2.1, hf.2.2.1]

private theorem two_mul_choose_two (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [choose, choose_one, Nat.mul_add, ih, Nat.succ_sub_one]
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_sub_one]
      have h : 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1) := by
        rw [Nat.mul_comm 2 (k + 1), ← Nat.mul_add, Nat.add_comm 2 k, Nat.mul_comm]
      exact h

private theorem six_mul_choose_three (n : Nat) :
    6 * choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [choose, Nat.mul_add, ih]
    have h2 : 6 * choose m 2 = 3 * (m * (m - 1)) := by
      have := two_mul_choose_two m
      omega
    rw [h2]
    cases m with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        simp only [Nat.succ_sub_one]
        have h : 3 * ((j + 2) * (j + 1)) + (j + 2) * (j + 1) * j = (j + 3) * (j + 2) * (j + 1) := by
          rw [← Nat.mul_comm ((j + 2) * (j + 1)) 3, ← Nat.mul_add,
              Nat.mul_comm ((j + 2) * (j + 1)) (3 + j), Nat.add_comm 3 j, Nat.mul_assoc]
        exact h

private theorem twentyfour_mul_choose_four (n : Nat) :
    24 * choose n 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [choose, Nat.mul_add, ih]
    have h3 : 24 * choose m 3 = 4 * (m * (m - 1) * (m - 2)) := by
      have := six_mul_choose_three m
      omega
    rw [h3]
    cases m with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ r =>
          simp only [Nat.succ_sub_one]
          have h : 4 * ((r + 3) * (r + 2) * (r + 1)) + (r + 3) * (r + 2) * (r + 1) * r =
              (r + 4) * (r + 3) * (r + 2) * (r + 1) := by
            rw [← Nat.mul_comm ((r + 3) * (r + 2) * (r + 1)) 4, ← Nat.mul_add,
                Nat.mul_comm ((r + 3) * (r + 2) * (r + 1)) (4 + r), Nat.add_comm 4 r,
                ← Nat.mul_assoc, ← Nat.mul_assoc]
          exact h

private theorem cayley_formula (d : Nat) (hd : 4 ≤ d) :
    12 * totalSmoothQuadrisecants d = (d - 2) * (d - 3) * (d - 3) * (d - 4) := by
  rw [totalSmooth_eq]
  have h12 :
      12 * (2 * choose (d - 3) 4 + 3 * choose (d - 3) 3 + choose (d - 3) 2) =
      24 * choose (d - 3) 4 + 6 * (6 * choose (d - 3) 3) + 6 * (2 * choose (d - 3) 2) := by
    omega
  rw [h12, twentyfour_mul_choose_four, six_mul_choose_three, two_mul_choose_two]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
  have s2 : m + 4 - 2 = m + 2 := by omega
  have s3 : m + 4 - 3 = m + 1 := by omega
  have s4 : m + 4 - 4 = m := by omega
  rw [s2, s3, s4]
  cases m with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ j =>
      have t1 : j + 2 + 1 - 1 = j + 2 := by omega
      have t2 : j + 2 + 1 - 2 = j + 1 := by omega
      have t3 : j + 2 + 1 - 3 = j := by omega
      rw [t1, t2, t3]
      have hfactor :
          (j + 3) * (j + 2) * (j + 1) * j + 6 * ((j + 3) * (j + 2) * (j + 1)) + 6 * ((j + 3) * (j + 2))
          = (j + 4) * (j + 3) * (j + 3) * (j + 2) := by
        have hstep1 : (j + 3) * (j + 2) * (j + 1) * j + 6 * ((j + 3) * (j + 2) * (j + 1)) =
            (j + 3) * (j + 2) * ((j + 1) * (j + 6)) := by
          rw [Nat.mul_assoc ((j + 3) * (j + 2)) (j + 1) j,
              Nat.mul_comm 6 ((j + 3) * (j + 2) * (j + 1)),
              Nat.mul_assoc ((j + 3) * (j + 2)) (j + 1) 6,
              ← Nat.mul_add, ← Nat.mul_add]
        rw [hstep1, Nat.mul_comm 6 ((j + 3) * (j + 2)), ← Nat.mul_add]
        have hpoly : (j + 1) * (j + 6) + 6 = (j + 4) * (j + 3) := by
          simp [Nat.add_mul, Nat.mul_add]
          omega
        rw [hpoly]
        rw [Nat.mul_comm ((j + 3) * (j + 2)) ((j + 4) * (j + 3)),
            Nat.mul_assoc ((j + 4) * (j + 3)) (j + 3) (j + 2)]
      exact hfactor

private theorem wong_excess_formula (d : Nat) (hd : 2 ≤ d) :
    2 * choose d 4 = totalSmoothQuadrisecants d + (d - 2) * choose (d - 2) 2 := by
  by_cases h4 : 4 ≤ d
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12)
    have hlhs : 12 * (2 * choose d 4) = 24 * choose d 4 := by omega
    have hrhs : 12 * (totalSmoothQuadrisecants d + (d - 2) * choose (d - 2) 2) =
        12 * totalSmoothQuadrisecants d + 6 * (d - 2) * (2 * choose (d - 2) 2) := by
      rw [Nat.mul_add]
      have : 12 * ((d - 2) * choose (d - 2) 2) = 6 * (d - 2) * (2 * choose (d - 2) 2) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc (d - 2) 2 _, Nat.mul_comm (d - 2) 2,
            Nat.mul_assoc 2 (d - 2), ← Nat.mul_assoc 6 2]
      exact congrArg (12 * totalSmoothQuadrisecants d + ·) this
    rw [hlhs, hrhs, twentyfour_mul_choose_four, cayley_formula d h4, two_mul_choose_two]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
    have s1 : m + 4 - 1 = m + 3 := by omega
    have s2 : m + 4 - 2 = m + 2 := by omega
    have s3 : m + 4 - 3 = m + 1 := by omega
    have s4 : m + 4 - 4 = m := by omega
    have s21 : m + 2 - 1 = m + 1 := by omega
    rw [s1, s2, s3, s4, s21]
    have hfactor :
        (m + 4) * (m + 3) * (m + 2) * (m + 1) =
        (m + 2) * (m + 1) * (m + 1) * m + 6 * (m + 2) * ((m + 2) * (m + 1)) := by
      have h1 : (m + 2) * (m + 1) * (m + 1) * m + 6 * (m + 2) * ((m + 2) * (m + 1)) =
          ((m + 1) * m + 6 * (m + 2)) * ((m + 2) * (m + 1)) := by
        rw [Nat.mul_assoc ((m + 2) * (m + 1)) (m + 1) m,
            Nat.mul_comm ((m + 2) * (m + 1)) ((m + 1) * m), ← Nat.add_mul]
      rw [h1]
      have h2 : (m + 1) * m + 6 * (m + 2) = (m + 4) * (m + 3) := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      rw [h2, Nat.mul_assoc]
    exact hfactor
  · have hcases : d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl <;> rfl

end OMA.P_mo_423445

theorem OMA.solution : type_of% @OMA.S_mo_423445.main :=
  ⟨OMA.P_mo_423445.configA_skew4,
   OMA.P_mo_423445.configB_onePair,
   OMA.P_mo_423445.configC_twoDisjPairs,
   OMA.P_mo_423445.configD_chain3,
   OMA.P_mo_423445.countQuads_formulas,
   OMA.P_mo_423445.cayley_formula,
   OMA.P_mo_423445.wong_excess_formula⟩
