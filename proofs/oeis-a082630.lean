import OMAStatements.S_oeis_a082630
import Mathlib.Tactic

namespace OMA.P_oeis_a082630

open OMA.S_oeis_a082630

private def pair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => let (c, s) := pair k; (2 * c + 3 * s, c + 2 * s)

private abbrev C (k : ℕ) := (pair k).1
private abbrev S (k : ℕ) := (pair k).2
private lemma CS (k : ℕ) : C (k + 1) = 2 * C k + 3 * S k ∧ S (k + 1) = C k + 2 * S k := ⟨rfl, rfl⟩

private lemma norm_bounds (k : ℕ) : (C k) ^ 2 = 3 * (S k) ^ 2 + 1 ∧ S k < C k ∧ 5 * S k < 3 * C k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [(CS k).1, (CS k).2]
    exact ⟨by nlinarith only [ih.1], by omega, by omega⟩

private lemma stream_vals (k : ℕ) :
    stream (2 * k) = (C k + 3 * S k, C k + S k) ∧ stream (2 * k + 1) = (2 * C k + 4 * S k, C k + S k) := by
  have hev : ∀ k, stream (2 * k) = (C k + 3 * S k, C k + S k) → stream (2 * k + 1) = (2 * C k + 4 * S k, C k + S k) := fun k h => by
    have g : ¬ 7 * ((C k + 3 * S k) + (C k + S k)) ≤ 11 * (C k + 3 * S k) := by have := (norm_bounds k).2.2; omega
    rw [stream, h]; simp [g]; omega
  suffices h : stream (2 * k) = (C k + 3 * S k, C k + S k) from ⟨h, hev k h⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have g : 7 * ((2 * C k + 4 * S k) + (C k + S k)) ≤ 11 * (2 * C k + 4 * S k) := by omega
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, stream, hev k ih, (CS k).1, (CS k).2]
    simp [g]; omega

private lemma numerators (k : ℕ) :
    lower (2 * k) = 3 * S k ∧ lower (2 * k + 1) = C k + 3 * S k ∧
    lower (2 * k + 2) = 3 * C k + 6 * S k ∧ lower (2 * k + 3) = 5 * C k + 9 * S k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h4 : lower (2 * k + 4) = 4 * lower (2 * k + 2) - lower (2 * k) := rfl
    have h5 : lower (2 * k + 5) = 4 * lower (2 * k + 3) - lower (2 * k + 1) := rfl
    rw [(CS k).1, (CS k).2]; simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma denominators (k : ℕ) :
    denominator (2 * k + 1) = C k ∧ denominator (2 * k + 2) = C k + S k ∧ denominator (2 * k + 3) = 2 * C k + 3 * S k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc : 0 < C k := by have := (norm_bounds k).2.1; omega
    have h4 : denominator (2 * k + 4) = 3 * C k + 5 * S k := by
      change (1 + denominator (2 * k + 2) * denominator (2 * k + 3)) / denominator (2 * k + 1) = _
      rw [ih.2.1, ih.2.2, ih.1, show 1 + (C k + S k) * (2 * C k + 3 * S k) = (3 * C k + 5 * S k) * C k by nlinarith only [(norm_bounds k).1],
        Nat.mul_div_cancel _ hc]
    have h5 : denominator (2 * k + 5) = 7 * C k + 12 * S k := by
      change (1 + denominator (2 * k + 3) * denominator (2 * k + 4)) / denominator (2 * k + 2) = _
      rw [ih.2.2, h4, ih.2.1, show 1 + (2 * C k + 3 * S k) * (3 * C k + 5 * S k) = (7 * C k + 12 * S k) * (C k + S k) by nlinarith only [(norm_bounds k).1],
        Nat.mul_div_cancel _ (by omega)]
    rw [(CS k).1, (CS k).2]; simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma pell_iff {x y : ℕ} : pell x y ↔ 0 < x ∧ (3 * x ^ 2 = y ^ 2 + 2 ∨ 3 * x ^ 2 = y ^ 2 + 3) := by
  have : y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]; have := Nat.mod_lt y (by decide : 0 < 3); interval_cases h : y % 3 <;> decide
  unfold pell; omega

private lemma pell_orbits (x y : ℕ) (hp : pell x y) :
    ∃ k : ℕ, (x = C k ∧ y = 3 * S k) ∨ (x = C k + S k ∧ y = C k + 3 * S k) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    obtain ⟨pos, eq⟩ := pell_iff.mp hp
    by_cases small : x = 1
    · subst x
      have hy : y ≤ 1 := by by_contra! h; rcases eq with he | he <;> nlinarith
      interval_cases y
      · exact ⟨0, Or.inl (by decide)⟩
      · exact ⟨0, Or.inr (by decide)⟩
    · have hx2 : 2 ≤ x := by omega
      have xy : x < y := by by_contra! h; rcases eq with he | he <;> nlinarith
      have yx : y < 2 * x := by by_contra! h; rcases eq with he | he <;> nlinarith
      have half : 3 * x ≤ 2 * y := by by_contra! h; rcases eq with he | he <;> nlinarith
      let u := 2 * x - y; let v := 2 * y - 3 * x
      have hbal : 3 * u ^ 2 + y ^ 2 = v ^ 2 + 3 * x ^ 2 := by
        dsimp only [u, v]; zify [yx.le, half]; ring
      obtain ⟨k, prior | prior⟩ := ih u (by omega) v (pell_iff.mpr ⟨by omega, by omega⟩)
      · exact ⟨k + 1, Or.inl (by rw [(CS k).1, (CS k).2]; omega)⟩
      · exact ⟨k + 1, Or.inr (by rw [(CS k).1, (CS k).2]; omega)⟩

theorem main_proof : type_of% @OMA.S_oeis_a082630.main := by
  have hval : ∀ k, a (2 * k + 1) = C k + 3 * S k ∧ a (2 * k + 2) = 2 * C k + 4 * S k := fun k => by
    simp [a, show 2 * k + 2 - 1 = 2 * k + 1 by omega, (stream_vals k).1, (stream_vals k).2]
  have hluc : ∀ k, lucasU k = S k := fun k => by
    induction k using Nat.twoStepInduction with
    | zero | one => decide
    | more k h h' => rw [lucasU, h', h, (CS (k + 1)).2, (CS k).1, (CS k).2]; omega
  have hprod : ∀ k j, C (k + j) = C k * C j + 3 * S k * S j ∧ S (k + j) = C k * S j + S k * C j := fun k j => by
    induction j with
    | zero => simp [C, S, pair]
    | succ j ih =>
      rw [Nat.add_succ, (CS (k + j)).1, (CS (k + j)).2, (CS j).1, (CS j).2, ih.1, ih.2]
      constructor <;> ring
  refine ⟨fun n hn => ?_, fun x y hp => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
    · rw [Nat.add_sub_cancel, (denominators k).1, (numerators k).1, (hval k).1]
      exact ⟨pell_iff.mpr ⟨by have := (norm_bounds k).2.1; omega, Or.inr (by nlinarith only [(norm_bounds k).1])⟩, by omega⟩
    · rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, (denominators k).2.1, (numerators k).2.1, (hval k).2]
      exact ⟨pell_iff.mpr ⟨by have := (norm_bounds k).2.1; omega, Or.inl (by nlinarith only [(norm_bounds k).1])⟩, by omega⟩
  · obtain ⟨k, h | h⟩ := pell_orbits x y hp
    · exact ⟨2 * k + 1, by omega, by rw [(denominators k).1, h.1], by rw [Nat.add_sub_cancel, (numerators k).1, h.2]⟩
    · exact ⟨2 * k + 2, by omega, by rw [(denominators k).2.1, h.1], by rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, (numerators k).2.1, h.2]⟩
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
    · have hp : 0 < C k + S k := by have := (norm_bounds k).2.1; omega
      have u : S (2 * k + 1) = (C k + 3 * S k) * (C k + S k) := by
        change C (2 * k) + 2 * S (2 * k) = _; rw [show 2 * k = k + k by omega, (hprod k k).1, (hprod k k).2]; ring
      rw [(hval k).1, hluc, u, (denominators k).2.1, Nat.mul_div_cancel _ hp]
    · have hp : 0 < 2 * C k + 3 * S k := by have := (norm_bounds k).2.1; omega
      have u : S (2 * k + 2) = (2 * C k + 4 * S k) * (2 * C k + 3 * S k) := by
        rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, (hprod (k + 1) (k + 1)).2]
        change (2 * C k + 3 * S k) * (C k + 2 * S k) + (C k + 2 * S k) * (2 * C k + 3 * S k) = _; ring
      rw [(hval k).2, hluc, u, (denominators k).2.2, Nat.mul_div_cancel _ hp]

end OMA.P_oeis_a082630

theorem OMA.solution : type_of% @OMA.S_oeis_a082630.main := OMA.P_oeis_a082630.main_proof
