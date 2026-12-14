import OMAStatements.S_oeis_a047881
import Mathlib

/-!
Proof of the conjecture of the statement oeis-a047881 (OEIS A047881), knight distances of A049604.

Method: the distance T(x, y) on the quarter plane equals an explicit closed form F (the classical
formula, with the exceptional squares (1,0), (1,1), (2,2)). The lower bound holds because one
knight's move changes F by at most one; the upper bound because every square other than the
corner has a neighbour where F is one smaller (explicit choice by residue class, finite check
near the corner). On an antidiagonal or a row, F is constant in the middle band and linear plus
a floor term on the outer parts, so shifting n by 12 adds an explicit increment; the second
12-difference of the sums is a constant. The residual of the recurrence then satisfies
r(n+24) = 2 r(n+12) - r(n) and vanishes on 24 consecutive starting values (kernel computation).
-/

namespace OMA.S_oeis_a047881

/-! ## The knight distance in closed form -/

/-- The closed form of the distance at `(x, y)` with `y ≤ x`. -/
def G (x y : ℕ) : ℕ :=
  if x = 1 ∧ y = 0 then 3 else if x = 1 ∧ y = 1 then 4 else if x = 2 ∧ y = 2 then 4 else
  if 2 * y ≤ x then x - y - 2 * ((x - 2 * y) / 4) else x - y + 2 * ((2 * y - x + 2) / 3)

/-- The closed form of the knight distance. -/
def F (x y : ℕ) : ℕ := if y ≤ x then G x y else G y x

/-- The closed form away from the corner, without its three exceptional squares. -/
def H (x y : ℕ) : ℕ :=
  if y ≤ x then
    (if 2 * y ≤ x then x - y - 2 * ((x - 2 * y) / 4) else x - y + 2 * ((2 * y - x + 2) / 3))
  else
    (if 2 * x ≤ y then y - x - 2 * ((y - 2 * x) / 4) else y - x + 2 * ((2 * x - y + 2) / 3))

lemma F_eq_H {x y : ℕ} (h : 3 ≤ x ∨ 3 ≤ y := by omega) : F x y = H x y := by
  unfold F G H; split_ifs <;> omega

/-- A knight's move in arithmetic form. -/
def KM (x y u v : ℕ) : Prop :=
  ((u = x + 1 ∨ x = u + 1) ∧ (v = y + 2 ∨ y = v + 2)) ∨
    ((u = x + 2 ∨ x = u + 2) ∧ (v = y + 1 ∨ y = v + 1))

instance (x y u v : ℕ) : Decidable (KM x y u v) := by unfold KM; infer_instance

lemma km_iff {x y u v : ℕ} : KnightMove (x, y) (u, v) ↔ KM x y u v := by
  unfold KnightMove KM
  simp only
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1), abs_eq (by norm_num : (0 : ℤ) ≤ 2),
    abs_eq (by norm_num : (0 : ℤ) ≤ 2), abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
  omega

lemma F_symm (x y : ℕ) : F x y = F y x := by
  unfold F; split_ifs <;> first | rfl | (congr 1 <;> omega) | omega

lemma F_outer {x y : ℕ} (h1 : 2 * y ≤ x := by omega) (h3 : 3 ≤ x := by omega) :
    F x y = x - y - 2 * ((x - 2 * y) / 4) := by
  unfold F G; split_ifs <;> omega

lemma F_mid {x y : ℕ} (h0 : y ≤ x := by omega) (h1 : x < 2 * y := by omega) (h3 : 3 ≤ x := by omega) :
    F x y = x - y + 2 * ((2 * y - x + 2) / 3) := by
  unfold F G; split_ifs <;> omega

lemma F_lip_small : ∀ x < 5, ∀ y < 5, ∀ u < 7, ∀ v < 7, KM x y u v → F u v ≤ F x y + 1 := by
  decide

/-- One knight's move changes the closed form by at most one. -/
lemma F_lip (x y u v : ℕ) (h : KM x y u v) : F u v ≤ F x y + 1 := by
  by_cases hs : x < 5 ∧ y < 5
  · exact F_lip_small x hs.1 y hs.2 u (by unfold KM at h; omega) v (by unfold KM at h; omega) h
  · unfold KM at h
    rw [F_eq_H, F_eq_H]
    unfold H
    split_ifs <;> omega

lemma F_pred_small : ∀ x < 5, ∀ y < 5, ¬ (x = 0 ∧ y = 0) →
    ∃ u < 7, ∃ v < 7, KM u v x y ∧ F u v + 1 = F x y := by
  decide

/-- Every square other than the corner has a predecessor one step closer. -/
lemma F_pred_aux (x y : ℕ) (hyx : y ≤ x) (h5 : 5 ≤ x := by omega) :
    ∃ u v, KM u v x y ∧ F u v + 1 = F x y := by
  by_cases hA : 2 * y ≤ x
  · have hc : ((x - 2 * y) % 4 = 0 ∧ 1 ≤ y) ∨ ((x - 2 * y) % 4 = 0 ∧ y = 0) ∨
        (x - 2 * y) % 4 = 1 ∨ (x - 2 * y) % 4 = 2 ∨ (x - 2 * y) % 4 = 3 := by omega
    rcases hc with hc | hc | hc | hc | hc
    · refine ⟨x - 2, y - 1, by unfold KM; omega, ?_⟩
      rw [F_eq_H, F_eq_H]; unfold H; split_ifs <;> omega
    · refine ⟨x - 2, 1, by unfold KM; omega, ?_⟩
      rw [F_eq_H, F_eq_H]; unfold H; split_ifs <;> omega
    · refine ⟨x - 2, y + 1, by unfold KM; omega, ?_⟩
      rw [F_eq_H, F_eq_H]; unfold H; split_ifs <;> omega
    · refine ⟨x - 2, y + 1, by unfold KM; omega, ?_⟩
      rw [F_eq_H, F_eq_H]; unfold H; split_ifs <;> omega
    · refine ⟨x - 1, y + 2, by unfold KM; omega, ?_⟩
      rw [F_eq_H, F_eq_H]; unfold H; split_ifs <;> omega
  · have hc : (2 * y - x) % 3 = 1 ∨ (2 * y - x) % 3 = 0 ∨ (2 * y - x) % 3 = 2 := by omega
    rcases hc with hc | hc | hc
    · refine ⟨x - 1, y + 2, by unfold KM; omega, ?_⟩
      rw [F_eq_H, F_eq_H]; unfold H; split_ifs <;> omega
    · refine ⟨x - 1, y - 2, by unfold KM; omega, ?_⟩
      rw [F_eq_H, F_eq_H]; unfold H; split_ifs <;> omega
    · refine ⟨x - 1, y - 2, by unfold KM; omega, ?_⟩
      rw [F_eq_H, F_eq_H]; unfold H; split_ifs <;> omega

lemma F_pred (x y : ℕ) (h0 : ¬ (x = 0 ∧ y = 0)) :
    ∃ u v, KM u v x y ∧ F u v + 1 = F x y := by
  by_cases hs : x < 5 ∧ y < 5
  · obtain ⟨u, -, v, -, h⟩ := F_pred_small x hs.1 y hs.2 h0
    exact ⟨u, v, h⟩
  rcases le_total y x with h | h
  · exact F_pred_aux x y h
  · obtain ⟨u, v, hm, he⟩ := F_pred_aux y x h
    exact ⟨v, u, by unfold KM at hm ⊢; omega, by rw [F_symm v u, F_symm x y]; exact he⟩

lemma F_zero_iff (x y : ℕ) : F x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h; unfold F G at h; split_ifs at h <;> omega
  · rintro ⟨rfl, rfl⟩; decide

lemma F_le_of_reach : ∀ k : ℕ, ∀ p ∈ reach k, F p.1 p.2 ≤ k := by
  intro k
  induction k with
  | zero => intro p hp; simp only [reach, Set.mem_singleton_iff] at hp; subst hp; decide
  | succ k ih =>
    intro q hq
    obtain ⟨p, hp, hm⟩ := hq
    have h1 := F_lip p.1 p.2 q.1 q.2 (km_iff.mp hm)
    have h2 := ih p hp
    omega

lemma reach_of_F : ∀ m : ℕ, ∀ x y : ℕ, F x y = m → (x, y) ∈ reach m := by
  intro m
  induction m with
  | zero =>
    intro x y h
    obtain ⟨rfl, rfl⟩ := (F_zero_iff x y).mp h
    simp [reach]
  | succ m ih =>
    intro x y h
    have h0 : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩; simp [F, G] at h
    obtain ⟨u, v, hm, he⟩ := F_pred x y h0
    exact ⟨(u, v), ih u v (by omega), km_iff.mpr hm⟩

theorem T_eq (i j : ℕ) : T i j = F i j := by
  have hmem : (i, j) ∈ reach (F i j) := reach_of_F _ i j rfl
  unfold T
  exact le_antisymm (Nat.sInf_le hmem)
    (le_csInf ⟨_, hmem⟩ fun k hk => F_le_of_reach k (i, j) hk)

/-- A sequence with `r (n+24) = 2 r (n+12) - r n` that vanishes on 24 consecutive terms. -/
lemma lag_zero (r : ℕ → ℤ) (N : ℕ) (hrec : ∀ n, N ≤ n → r (n + 24) = 2 * r (n + 12) - r n)
    (hbase : ∀ n, N ≤ n → n < N + 24 → r n = 0) : ∀ n, N ≤ n → r n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < N + 24
    · exact hbase n hn h
    · have e := hrec (n - 24) (by omega)
      rw [show n - 24 + 24 = n by omega, show n - 24 + 12 = n - 12 by omega] at e
      rw [e, ih (n - 12) (by omega) (by omega), ih (n - 24) (by omega) (by omega)]
      ring


/-! ## Square sums -/

/-- The square sum with the closed form. -/
def BF (n : ℕ) : ℕ := ∑ h ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), F h k

/-- The row sum below the diagonal. -/
def Rr (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, F m k

/-- The increment of the square sums. -/
def Q (m : ℕ) : ℕ := 2 * Rr m + F m m

lemma BF_succ (n : ℕ) : BF (n + 1) = BF n + Q (n + 1) := by
  have e1 : ∀ h, ∑ k ∈ Finset.range (n + 1 + 1), F h k =
      ∑ k ∈ Finset.range (n + 1), F h k + F h (n + 1) := fun h => Finset.sum_range_succ _ _
  have e2 : ∑ h ∈ Finset.range (n + 1), F h (n + 1) = ∑ k ∈ Finset.range (n + 1), F (n + 1) k :=
    Finset.sum_congr rfl (fun h _ => F_symm h (n + 1))
  unfold BF Q Rr
  rw [Finset.sum_range_succ (fun h => ∑ k ∈ Finset.range (n + 1 + 1), F h k) (n + 1)]
  simp only [e1]
  rw [Finset.sum_add_distrib, e2]
  ring

/-- The boundary terms of a row sum shifted by twelve. -/
def E (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 6, F (m + 12) k + ∑ k ∈ Finset.range 6, F (m + 12) (6 + (m + k))

lemma Rr_shift (m : ℕ) (hm : 3 ≤ m) : Rr (m + 12) = Rr m + 6 * m + E m := by
  unfold Rr E
  rw [show m + 12 = 6 + (m + 6) by omega, Finset.sum_range_add, Finset.sum_range_add]
  rw [show 6 + (m + 6) = m + 12 by omega]
  have : ∑ k ∈ Finset.range m, F (m + 12) (6 + k) = ∑ k ∈ Finset.range m, (F m k + 6) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases h : 2 * k ≤ m
    · rw [F_outer, F_outer]; omega
    · rw [F_mid, F_mid]; omega
  rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

lemma E_shift (m : ℕ) (hm : 3 ≤ m) : E (m + 12) = E m + 84 := by
  unfold E
  have h1 : ∑ k ∈ Finset.range 6, F (m + 12 + 12) k = ∑ k ∈ Finset.range 6, (F (m + 12) k + 6) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [F_outer, F_outer]; omega
  have h2 : ∑ k ∈ Finset.range 6, F (m + 12 + 12) (6 + (m + 12 + k)) =
      ∑ k ∈ Finset.range 6, (F (m + 12) (6 + (m + k)) + 8) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [F_mid, F_mid]; omega
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

lemma F_diag (m : ℕ) (hm : 3 ≤ m) : F (m + 24) (m + 24) + F m m = 2 * F (m + 12) (m + 12) := by
  rw [F_mid, F_mid,
    F_mid]
  omega

lemma Q_lag (m : ℕ) (hm : 3 ≤ m) : (Q (m + 24) : ℤ) = 2 * Q (m + 12) - Q m + 312 := by
  have h1 := Rr_shift m hm
  have h2 := Rr_shift (m + 12) (by omega)
  have h3 := E_shift m hm
  have h4 := F_diag m hm
  rw [show m + 12 + 12 = m + 24 by omega] at h2
  unfold Q
  omega

/-- The residual of Wu's recurrence in terms of the increments, shifted by nine. -/
def rB (m : ℕ) : ℤ :=
  (Q (m + 9) : ℤ) - Q (m + 7) - Q (m + 6) - Q (m + 5) + Q (m + 4) + Q (m + 3) + Q (m + 2) - Q m

lemma rB_rec (m : ℕ) (hm : 3 ≤ m) : rB (m + 24) = 2 * rB (m + 12) - rB m := by
  have k0 := Q_lag m hm
  have k2 := Q_lag (m + 2) (by omega)
  have k3 := Q_lag (m + 3) (by omega)
  have k4 := Q_lag (m + 4) (by omega)
  have k5 := Q_lag (m + 5) (by omega)
  have k6 := Q_lag (m + 6) (by omega)
  have k7 := Q_lag (m + 7) (by omega)
  have k9 := Q_lag (m + 9) (by omega)
  unfold rB
  ring_nf at k0 k2 k3 k4 k5 k6 k7 k9 ⊢
  linarith

lemma Q_vals : ∀ n < 36, Q n = [0, 10, 10, 18, 24, 38, 50, 70, 82, 108, 126, 156, 176, 212, 236,
    278, 304, 350, 382, 434, 466, 524, 562, 624, 664, 732, 776, 850, 896, 974, 1026, 1110, 1162,
    1252, 1310, 1404].getD n 0 := by
  decide +kernel

lemma rB_base : ∀ m, 3 ≤ m → m < 3 + 24 → rB m = 0 := by
  intro m h1 h2
  rw [rB, Q_vals (m + 9) (by omega), Q_vals (m + 7) (by omega), Q_vals (m + 6) (by omega),
    Q_vals (m + 5) (by omega), Q_vals (m + 4) (by omega), Q_vals (m + 3) (by omega),
    Q_vals (m + 2) (by omega), Q_vals m (by omega)]
  interval_cases m <;> decide

lemma rB_zero (m : ℕ) (hm : 3 ≤ m := by omega) : rB m = 0 :=
  lag_zero rB 3 rB_rec rB_base m hm

lemma a_eq (n : ℕ) : a n = BF n := by
  simp only [a, BF, T_eq]

theorem conjecture : ∀ n : ℕ, 11 < n →
    (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 5) + a (n - 8) + a (n - 9) - a (n - 10) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  have h := rB_zero (m + 3)
  unfold rB at h
  have q1 := BF_succ (m + 11)
  have q2 := BF_succ (m + 10)
  have q3 := BF_succ (m + 9)
  have q4 := BF_succ (m + 8)
  have q5 := BF_succ (m + 7)
  have q6 := BF_succ (m + 6)
  have q7 := BF_succ (m + 5)
  have q8 := BF_succ (m + 4)
  have q9 := BF_succ (m + 3)
  have q10 := BF_succ (m + 2)
  simp only [a_eq]
  rw [show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega,
    show m + 12 - 5 = m + 7 by omega, show m + 12 - 8 = m + 4 by omega,
    show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega]
  ring_nf at h q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 ⊢
  push_cast [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10] at h ⊢
  linarith

end OMA.S_oeis_a047881

theorem OMA.solution : type_of% @OMA.S_oeis_a047881.main :=
  OMA.S_oeis_a047881.conjecture
