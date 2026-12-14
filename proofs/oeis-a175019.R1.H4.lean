import OMAReductions.R_oeis_a175019_R1
import Mathlib

/-!
# Least element of positive-index position sets for OEIS A175019 (H4)

We prove `OMA.R_oeis_a175019_R1.H4`: for every `n > 0`, `IsLeast (positions n) ((n - 1) ^ 2 + 2)`.

Using the exact mod-4 closed form `closedHalf` for `half`, we read off the smallest element
of `positions n` directly from the three residue-class characterizations.
-/

open OMA.S_oeis_a175019

namespace A175019Core

def closedHalf (i : ℕ) : ℕ :=
  let k := i / 4
  if i % 4 = 0 then
    if k = 0 then 0
    else
      let m := Nat.sqrt (k + 1)
      if k + 1 = m * m then 2 * m - 2 else 2 * m - 1
  else if i % 4 = 1 then
    if k = 0 then 0
    else
      let m := (Nat.sqrt (4 * (k + 1) + 1) - 1) / 2
      if k + 1 = m * (m + 1) then 2 * m - 1 else 2 * m
  else if i % 4 = 2 then
    2 * Nat.sqrt k + 1
  else
    2 * ((Nat.sqrt (4 * k + 1) + 1) / 2)

lemma sqrt_eq_of_bounds {x m : ℕ} (h1 : m * m ≤ x) (h2 : x < (m + 1) * (m + 1)) :
    Nat.sqrt x = m := by
  have hle : m ≤ Nat.sqrt x := Nat.le_sqrt.2 h1
  have hlt : Nat.sqrt x < m + 1 := Nat.sqrt_lt.2 h2
  omega

lemma closedHalf_4k2 {k m : ℕ} (h1 : m * m ≤ k) (h2 : k < (m + 1) * (m + 1)) :
    closedHalf (4 * k + 2) = 2 * m + 1 := by
  unfold closedHalf
  simp only [show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega,
    show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
  rw [sqrt_eq_of_bounds h1 h2]

lemma closedHalf_4k3 {k m : ℕ} (h1 : (m + 1) * m ≤ k) (h2 : k < (m + 1) * (m + 2)) :
    closedHalf (4 * k + 3) = 2 * m + 2 := by
  unfold closedHalf
  simp only [show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega,
    show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, ↓reduceIte]
  have hlo : (2 * m + 1) * (2 * m + 1) ≤ 4 * k + 1 := by nlinarith
  have hhi : 4 * k + 1 < (2 * m + 3) * (2 * m + 3) := by nlinarith
  have hs1 : 2 * m + 1 ≤ Nat.sqrt (4 * k + 1) := Nat.le_sqrt.2 hlo
  have hs2 : Nat.sqrt (4 * k + 1) < 2 * m + 3 := Nat.sqrt_lt.2 hhi
  omega

lemma closedHalf_4k0_eq (m : ℕ) :
    closedHalf (4 * (m * m + 4 * m + 3)) = 2 * m + 2 := by
  unfold closedHalf
  simp only [show 4 * (m * m + 4 * m + 3) / 4 = m * m + 4 * m + 3 by omega,
    show 4 * (m * m + 4 * m + 3) % 4 = 0 by omega, ↓reduceIte,
    show ¬ (m * m + 4 * m + 3 = 0) by omega]
  rw [show m * m + 4 * m + 3 + 1 = (m + 2) * (m + 2) by ring,
    Nat.sqrt_eq (m + 2), if_pos rfl]
  omega

lemma closedHalf_4k0_mid {k m : ℕ} (h1 : (m + 1) * (m + 1) ≤ k)
    (h2 : k + 1 < (m + 2) * (m + 2)) :
    closedHalf (4 * k) = 2 * m + 1 := by
  unfold closedHalf
  have hpos : 1 ≤ k := by nlinarith
  simp only [show 4 * k / 4 = k by omega, show 4 * k % 4 = 0 by omega, ↓reduceIte,
    show ¬ (k = 0) by omega]
  have hs : Nat.sqrt (k + 1) = m + 1 := sqrt_eq_of_bounds (by omega) h2
  rw [hs, if_neg (by omega)]
  omega

lemma closedHalf_4k1_eq (m : ℕ) :
    closedHalf (4 * (m * m + 3 * m + 1) + 1) = 2 * m + 1 := by
  unfold closedHalf
  simp only [show (4 * (m * m + 3 * m + 1) + 1) / 4 = m * m + 3 * m + 1 by omega,
    show (4 * (m * m + 3 * m + 1) + 1) % 4 = 1 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte,
    show ¬ (m * m + 3 * m + 1 = 0) by omega]
  have hsq : 4 * (m * m + 3 * m + 1 + 1) + 1 = (2 * m + 3) * (2 * m + 3) := by ring
  rw [hsq, Nat.sqrt_eq (2 * m + 3), show (2 * m + 3 - 1) / 2 = m + 1 by omega,
    if_pos (by ring)]
  omega

lemma closedHalf_4k1_mid {k m : ℕ} (h1 : (m + 1) * (m + 2) ≤ k)
    (h2 : k + 1 < (m + 2) * (m + 3)) :
    closedHalf (4 * k + 1) = 2 * m + 2 := by
  unfold closedHalf
  have hpos : 1 ≤ k := by nlinarith
  simp only [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte, show ¬ (k = 0) by omega]
  have hlo : (2 * m + 3) * (2 * m + 3) ≤ 4 * (k + 1) + 1 := by nlinarith
  have hhi : 4 * (k + 1) + 1 < (2 * m + 5) * (2 * m + 5) := by nlinarith
  have hs1 : 2 * m + 3 ≤ Nat.sqrt (4 * (k + 1) + 1) := Nat.le_sqrt.2 hlo
  have hs2 : Nat.sqrt (4 * (k + 1) + 1) < 2 * m + 5 := Nat.sqrt_lt.2 hhi
  have hm_eq : (Nat.sqrt (4 * (k + 1) + 1) - 1) / 2 = m + 1 := by omega
  rw [hm_eq, if_neg (by nlinarith)]
  omega

private lemma step_mod0 (k : ℕ) (hk : 1 ≤ k) :
    closedHalf (4 * k + 2 - (2 * closedHalf (4 * k) + 1)) + 1 = closedHalf (4 * k + 2) ∧
    4 * k + 2 - (2 * closedHalf (4 * k) + 1) < 4 * k + 2 := by
  have hr1 : 1 ≤ Nat.sqrt (k + 1) := Nat.le_sqrt.2 (by omega)
  have hlo : Nat.sqrt (k + 1) * Nat.sqrt (k + 1) ≤ k + 1 := Nat.sqrt_le (k + 1)
  have hhi : k + 1 < (Nat.sqrt (k + 1) + 1) * (Nat.sqrt (k + 1) + 1) := Nat.lt_succ_sqrt (k + 1)
  by_cases heq : k + 1 = Nat.sqrt (k + 1) * Nat.sqrt (k + 1)
  · have hr2 : 2 ≤ Nat.sqrt (k + 1) := by nlinarith
    obtain ⟨m, hrm⟩ : ∃ m, Nat.sqrt (k + 1) = m + 2 := ⟨Nat.sqrt (k + 1) - 2, by omega⟩
    rw [hrm] at heq
    have hk_eq : k = m * m + 4 * m + 3 := by nlinarith
    rw [hk_eq, closedHalf_4k0_eq m]
    have hj : 4 * (m * m + 4 * m + 3) + 2 - (2 * (2 * m + 2) + 1) =
        4 * ((m + 1) * (m + 2)) + 1 := Nat.sub_eq_of_eq_add (by ring)
    rw [hj, closedHalf_4k1_mid (m := m) le_rfl (by nlinarith),
      closedHalf_4k2 (m := m + 1) (by nlinarith) (by nlinarith)]
    constructor <;> omega
  · obtain ⟨m, hrm⟩ : ∃ m, Nat.sqrt (k + 1) = m + 1 := ⟨Nat.sqrt (k + 1) - 1, by omega⟩
    rw [hrm] at hlo hhi heq
    have hge : (m + 1) * (m + 1) ≤ k := by omega
    obtain ⟨d, hd_eq⟩ : ∃ d, k = (m + 1) * (m + 1) + d := ⟨k - (m + 1) * (m + 1), by omega⟩
    have hd : d ≤ 2 * m + 1 := by nlinarith
    rw [hd_eq, closedHalf_4k0_mid (m := m) (by omega) (by nlinarith)]
    have hj : 4 * ((m + 1) * (m + 1) + d) + 2 - (2 * (2 * m + 1) + 1) =
        4 * ((m + 1) * m + d) + 3 := Nat.sub_eq_of_eq_add (by ring)
    rw [hj, closedHalf_4k3 (m := m) (by nlinarith) (by nlinarith),
      closedHalf_4k2 (m := m + 1) (by nlinarith) (by nlinarith)]
    constructor <;> nlinarith

private lemma step_mod1 (k : ℕ) (hk : 1 ≤ k) :
    closedHalf (4 * k + 3 - (2 * closedHalf (4 * k + 1) + 1)) + 1 = closedHalf (4 * k + 3) ∧
    4 * k + 3 - (2 * closedHalf (4 * k + 1) + 1) < 4 * k + 3 := by
  have hs1 := Nat.sqrt_le (4 * (k + 1) + 1)
  have hs2 := Nat.lt_succ_sqrt (4 * (k + 1) + 1)
  have hsq2 : 2 ≤ Nat.sqrt (4 * (k + 1) + 1) := Nat.le_sqrt.2 (by omega)
  let r := (Nat.sqrt (4 * (k + 1) + 1) - 1) / 2
  have hlo : r * (r + 1) ≤ k + 1 := by
    have : 2 * r + 1 ≤ Nat.sqrt (4 * (k + 1) + 1) := by omega
    nlinarith
  have hhi : k + 1 < (r + 1) * (r + 2) := by
    have : Nat.sqrt (4 * (k + 1) + 1) + 1 ≤ 2 * r + 3 := by omega
    nlinarith
  have hr1 : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    rw [hr0] at hhi
    omega
  obtain ⟨m, hrm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [hrm] at hlo hhi
  by_cases heq : k + 1 = (m + 1) * (m + 2)
  · have hk_eq : k = m * m + 3 * m + 1 := by nlinarith
    rw [hk_eq, closedHalf_4k1_eq m]
    have hj : 4 * (m * m + 3 * m + 1) + 3 - (2 * (2 * m + 1) + 1) =
        4 * ((m + 1) * (m + 1)) := Nat.sub_eq_of_eq_add (by ring)
    rw [hj, closedHalf_4k0_mid (m := m) le_rfl (by nlinarith),
      closedHalf_4k3 (m := m) (by nlinarith) (by nlinarith)]
    constructor <;> nlinarith
  · have hlo' : (m + 1) * (m + 2) ≤ k + 1 := by simpa [Nat.add_assoc] using hlo
    have hge : (m + 1) * (m + 2) ≤ k := by omega
    obtain ⟨d, hd_eq⟩ : ∃ d, k = (m + 1) * (m + 2) + d := ⟨k - (m + 1) * (m + 2), by omega⟩
    have hd : d ≤ 2 * m + 2 := by nlinarith
    rw [hd_eq, closedHalf_4k1_mid (m := m) (by omega) (by nlinarith)]
    have hj : 4 * ((m + 1) * (m + 2) + d) + 3 - (2 * (2 * m + 2) + 1) =
        4 * ((m + 1) * (m + 1) + d) + 2 := Nat.sub_eq_of_eq_add (by ring)
    rw [hj, closedHalf_4k2 (m := m + 1) (by nlinarith) (by nlinarith),
      closedHalf_4k3 (m := m + 1) (by nlinarith) (by nlinarith)]
    constructor <;> nlinarith

private lemma step_mod2 (k : ℕ) (hk : 1 ≤ k) :
    closedHalf (4 * k + 4 - (2 * closedHalf (4 * k + 2) + 1)) + 1 = closedHalf (4 * (k + 1)) ∧
    4 * k + 4 - (2 * closedHalf (4 * k + 2) + 1) < 4 * k + 4 := by
  have hr1 : 1 ≤ Nat.sqrt k := Nat.le_sqrt.2 hk
  have hlo : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have hhi : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  obtain ⟨m, hrm⟩ : ∃ m, Nat.sqrt k = m + 1 := ⟨Nat.sqrt k - 1, by omega⟩
  rw [hrm] at hlo hhi
  obtain ⟨d, hd_eq⟩ : ∃ d, k = (m + 1) * (m + 1) + d := ⟨k - (m + 1) * (m + 1), by omega⟩
  have hd : d ≤ 2 * m + 2 := by nlinarith
  rw [hd_eq, closedHalf_4k2 (m := m + 1) (by omega) (by nlinarith)]
  have hj : 4 * ((m + 1) * (m + 1) + d) + 4 - (2 * (2 * (m + 1) + 1) + 1) =
      4 * (m * m + m + d) + 1 := Nat.sub_eq_of_eq_add (by ring)
  rw [hj]
  refine ⟨?_, by nlinarith⟩
  by_cases hd1 : d = 2 * m + 1
  · subst hd1
    have hL : m * m + m + (2 * m + 1) = m * m + 3 * m + 1 := by ring
    have hR : (m + 1) * (m + 1) + (2 * m + 1) + 1 = m * m + 4 * m + 3 := by ring
    rw [hL, hR, closedHalf_4k1_eq m, closedHalf_4k0_eq m]
  · by_cases hd2 : d = 2 * m + 2
    · subst hd2
      have hL : m * m + m + (2 * m + 2) = (m + 1) * (m + 2) := by ring
      have hR : (m + 1) * (m + 1) + (2 * m + 2) + 1 = (m + 2) * (m + 2) := by ring
      rw [hL, hR, closedHalf_4k1_mid (m := m) le_rfl (by nlinarith),
        closedHalf_4k0_mid (m := m + 1) le_rfl (by nlinarith)]
      omega
    · have hd_le : d ≤ 2 * m := by omega
      rw [closedHalf_4k0_mid (m := m) (by nlinarith) (by nlinarith)]
      cases m with
      | zero =>
        have : d = 0 := by omega
        subst this
        decide
      | succ m' =>
        rw [closedHalf_4k1_mid (m := m') (by nlinarith) (by nlinarith)]
        omega

private lemma step_mod3 (k : ℕ) (hk : 1 ≤ k) :
    closedHalf (4 * k + 5 - (2 * closedHalf (4 * k + 3) + 1)) + 1 = closedHalf (4 * (k + 1) + 1) ∧
    4 * k + 5 - (2 * closedHalf (4 * k + 3) + 1) < 4 * k + 5 := by
  have hs1 := Nat.sqrt_le (4 * k + 1)
  have hs2 := Nat.lt_succ_sqrt (4 * k + 1)
  have hsq2 : 2 ≤ Nat.sqrt (4 * k + 1) := Nat.le_sqrt.2 (by omega)
  let r := (Nat.sqrt (4 * k + 1) + 1) / 2
  have hr1 : 1 ≤ r := by omega
  obtain ⟨m, hrm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hlo : (m + 1) * m ≤ k := by
    have : 2 * m + 1 ≤ Nat.sqrt (4 * k + 1) := by omega
    nlinarith
  have hhi : k < (m + 1) * (m + 2) := by
    have : Nat.sqrt (4 * k + 1) + 1 ≤ 2 * m + 3 := by omega
    nlinarith
  obtain ⟨d, hd_eq⟩ : ∃ d, k = (m + 1) * m + d := ⟨k - (m + 1) * m, by omega⟩
  have hd : d ≤ 2 * m + 1 := by nlinarith
  rw [hd_eq, closedHalf_4k3 (m := m) (by omega) (by nlinarith)]
  have hj : 4 * ((m + 1) * m + d) + 5 - (2 * (2 * m + 2) + 1) = 4 * (m * m + d) :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [hj]
  refine ⟨?_, by nlinarith⟩
  by_cases hd1 : d = 2 * m
  · subst hd1
    cases m with
    | zero => omega
    | succ m' =>
      have hL : (m' + 1) * (m' + 1) + 2 * (m' + 1) = m' * m' + 4 * m' + 3 := by ring
      have hR : (m' + 1 + 1) * (m' + 1) + 2 * (m' + 1) + 1 = (m' + 1) * (m' + 1) + 3 * (m' + 1) + 1 := by ring
      rw [hL, hR, closedHalf_4k0_eq m', closedHalf_4k1_eq (m' + 1)]
      omega
  · by_cases hd2 : d = 2 * m + 1
    · subst hd2
      have hL : m * m + (2 * m + 1) = (m + 1) * (m + 1) := by ring
      have hR : (m + 1) * m + (2 * m + 1) + 1 = (m + 1) * (m + 2) := by ring
      rw [hL, hR, closedHalf_4k0_mid (m := m) le_rfl (by nlinarith),
        closedHalf_4k1_mid (m := m) le_rfl (by nlinarith)]
    · cases m with
      | zero => omega
      | succ m' =>
        have hd_le : d ≤ 2 * m' + 1 := by omega
        rw [closedHalf_4k0_mid (m := m') (by nlinarith) (by nlinarith),
          closedHalf_4k1_mid (m := m') (by nlinarith) (by nlinarith)]

private lemma half_small : ∀ n < 6, half n = closedHalf n := by
  have h0 : half 0 = 0 := by rw [half]
  have h1 : half 1 = 0 := by rw [half]
  have h2 : half 2 = 1 := by rw [half]; simp [h0, h1]
  have h3 : half 3 = 2 := by rw [half]; simp [h1, h2]
  have h4 : half 4 = 1 := by rw [half]; simp [h2, h1]
  have h5 : half 5 = 1 := by rw [half]; simp [h3, h0]
  intro n hn
  interval_cases n
  · rw [h0]; simp [closedHalf]
  · rw [h1]; simp [closedHalf]
  · rw [h2]; exact (closedHalf_4k2 (k := 0) (m := 0) le_rfl (by omega)).symm
  · rw [h3]; exact (closedHalf_4k3 (k := 0) (m := 0) le_rfl (by omega)).symm
  · rw [h4]; exact (closedHalf_4k0_mid (k := 1) (m := 0) le_rfl (by omega)).symm
  · rw [h5]; exact (closedHalf_4k1_eq 0).symm

lemma half_eq_closedHalf (n : ℕ) : half n = closedHalf n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 6
    · exact half_small n hsmall
    · obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
      have hi4 : 4 ≤ i := by omega
      have hrec : half (i + 2) = half (i + 2 - (2 * half i + 1)) + 1 := by
        rw [half]
      rw [hrec, ih i (by omega)]
      obtain ⟨k, hk1, hmod⟩ :
          ∃ k, 1 ≤ k ∧ (i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3) :=
        ⟨i / 4, by omega, by omega⟩
      rcases hmod with rfl | rfl | rfl | rfl
      · obtain ⟨heq, hlt⟩ := step_mod0 k hk1
        rw [ih _ hlt, heq]
      · obtain ⟨heq, hlt⟩ := step_mod1 k hk1
        have h1 : 4 * k + 1 + 2 = 4 * k + 3 := by omega
        rw [h1, ih _ (by omega), heq]
      · obtain ⟨heq, hlt⟩ := step_mod2 k hk1
        have h1 : 4 * k + 2 + 2 = 4 * k + 4 := by omega
        have h2 : 4 * k + 4 = 4 * (k + 1) := by omega
        rw [h1, ih _ (by omega), heq, h2]
      · obtain ⟨heq, hlt⟩ := step_mod3 k hk1
        have h1 : 4 * k + 3 + 2 = 4 * k + 5 := by omega
        have h2 : 4 * k + 5 = 4 * (k + 1) + 1 := by omega
        rw [h1, ih _ (by omega), heq, h2]

lemma mem_positions_iff_closedHalf {n i : ℕ} : i ∈ positions n ↔ closedHalf i = n := by
  change a i = 2 * n + 1 ↔ closedHalf i = n
  rw [a, half_eq_closedHalf]
  omega

lemma closedHalf_eq_odd_iff (m i : ℕ) :
    closedHalf i = 2 * m + 1 ↔
      (∃ k, i = 4 * k + 2 ∧ m * m ≤ k ∧ k < (m + 1) * (m + 1)) ∨
      (∃ k, i = 4 * k ∧ (m + 1) * (m + 1) ≤ k ∧ k + 1 < (m + 2) * (m + 2)) ∨
      i = 4 * (m * m + 3 * m + 1) + 1 := by
  constructor
  · intro h
    obtain ⟨k, hmod⟩ : ∃ k, i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 :=
      ⟨i / 4, by omega⟩
    rcases hmod with rfl | rfl | rfl | rfl
    · by_cases hk : k = 0
      · subst hk; simp [closedHalf] at h
      · have hr1 : 1 ≤ Nat.sqrt (k + 1) := Nat.le_sqrt.2 (by omega)
        have hlo : Nat.sqrt (k + 1) * Nat.sqrt (k + 1) ≤ k + 1 := Nat.sqrt_le (k + 1)
        have hhi : k + 1 < (Nat.sqrt (k + 1) + 1) * (Nat.sqrt (k + 1) + 1) := Nat.lt_succ_sqrt (k + 1)
        by_cases heq : k + 1 = Nat.sqrt (k + 1) * Nat.sqrt (k + 1)
        · have hk1 : 1 ≤ k := by omega
          have hr2 : 2 ≤ Nat.sqrt (k + 1) := by nlinarith
          obtain ⟨r, hrm⟩ : ∃ r, Nat.sqrt (k + 1) = r + 2 := ⟨Nat.sqrt (k + 1) - 2, by omega⟩
          rw [hrm] at heq
          have hk_eq : k = r * r + 4 * r + 3 := by nlinarith
          rw [hk_eq, closedHalf_4k0_eq r] at h
          omega
        · obtain ⟨r, hrm⟩ : ∃ r, Nat.sqrt (k + 1) = r + 1 := ⟨Nat.sqrt (k + 1) - 1, by omega⟩
          rw [hrm] at hlo hhi heq
          rw [closedHalf_4k0_mid (m := r) (by omega) hhi] at h
          have hr_eq : r = m := by omega
          subst hr_eq
          exact Or.inr (Or.inl ⟨k, rfl, by omega, hhi⟩)
    · by_cases hk : k = 0
      · subst hk; simp [closedHalf] at h
      · have hs1 := Nat.sqrt_le (4 * (k + 1) + 1)
        have hs2 := Nat.lt_succ_sqrt (4 * (k + 1) + 1)
        have hsq2 : 2 ≤ Nat.sqrt (4 * (k + 1) + 1) := Nat.le_sqrt.2 (by omega)
        let q := (Nat.sqrt (4 * (k + 1) + 1) - 1) / 2
        have hlo : q * (q + 1) ≤ k + 1 := by
          have : 2 * q + 1 ≤ Nat.sqrt (4 * (k + 1) + 1) := by omega
          nlinarith
        have hhi : k + 1 < (q + 1) * (q + 2) := by
          have : Nat.sqrt (4 * (k + 1) + 1) + 1 ≤ 2 * q + 3 := by omega
          nlinarith
        have hq1 : 1 ≤ q := by
          have hk1 : 1 ≤ k := by omega
          by_contra h0
          have hq0 : q = 0 := by omega
          nlinarith
        obtain ⟨r, hrm⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
        rw [hrm] at hlo hhi
        by_cases heq : k + 1 = (r + 1) * (r + 2)
        · have hk_eq : k = r * r + 3 * r + 1 := by nlinarith
          rw [hk_eq, closedHalf_4k1_eq r] at h
          have hr_eq : r = m := by omega
          subst hr_eq
          exact Or.inr (Or.inr (by omega))
        · have hlo' : (r + 1) * (r + 2) ≤ k + 1 := by simpa [Nat.add_assoc] using hlo
          have hhi' : k + 1 < (r + 2) * (r + 3) := by simpa [Nat.add_assoc] using hhi
          rw [closedHalf_4k1_mid (m := r) (by omega) hhi'] at h
          omega
    · have hsq := closedHalf_4k2 (k := k) (m := Nat.sqrt k) (Nat.sqrt_le k) (Nat.lt_succ_sqrt k)
      rw [hsq] at h
      have hm_eq : Nat.sqrt k = m := by omega
      exact Or.inl ⟨k, rfl, by rw [← hm_eq]; exact Nat.sqrt_le k,
        by rw [← hm_eq]; exact Nat.lt_succ_sqrt k⟩
    · have hs1 := Nat.sqrt_le (4 * k + 1)
      have hs2 := Nat.lt_succ_sqrt (4 * k + 1)
      let q := (Nat.sqrt (4 * k + 1) + 1) / 2
      have hq1 : 1 ≤ q := by
        have : 1 ≤ Nat.sqrt (4 * k + 1) := Nat.le_sqrt.2 (by omega)
        omega
      obtain ⟨r, hrm⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have hlo : (r + 1) * r ≤ k := by
        have : 2 * r + 1 ≤ Nat.sqrt (4 * k + 1) := by omega
        nlinarith
      have hhi : k < (r + 1) * (r + 2) := by
        have : Nat.sqrt (4 * k + 1) + 1 ≤ 2 * r + 3 := by omega
        nlinarith
      rw [closedHalf_4k3 hlo hhi] at h
      omega
  · rintro (⟨k, rfl, h1, h2⟩ | ⟨k, rfl, h1, h2⟩ | rfl)
    · exact closedHalf_4k2 h1 h2
    · exact closedHalf_4k0_mid h1 h2
    · exact closedHalf_4k1_eq m

lemma closedHalf_eq_even_iff (m i : ℕ) :
    closedHalf i = 2 * m + 2 ↔
      (∃ k, i = 4 * k + 3 ∧ (m + 1) * m ≤ k ∧ k < (m + 1) * (m + 2)) ∨
      i = 4 * (m * m + 4 * m + 3) ∨
      (∃ k, i = 4 * k + 1 ∧ (m + 1) * (m + 2) ≤ k ∧ k + 1 < (m + 2) * (m + 3)) := by
  constructor
  · intro h
    obtain ⟨k, hmod⟩ : ∃ k, i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 :=
      ⟨i / 4, by omega⟩
    rcases hmod with rfl | rfl | rfl | rfl
    · by_cases hk : k = 0
      · subst hk; simp [closedHalf] at h
      · have hr1 : 1 ≤ Nat.sqrt (k + 1) := Nat.le_sqrt.2 (by omega)
        have hlo : Nat.sqrt (k + 1) * Nat.sqrt (k + 1) ≤ k + 1 := Nat.sqrt_le (k + 1)
        have hhi : k + 1 < (Nat.sqrt (k + 1) + 1) * (Nat.sqrt (k + 1) + 1) := Nat.lt_succ_sqrt (k + 1)
        by_cases heq : k + 1 = Nat.sqrt (k + 1) * Nat.sqrt (k + 1)
        · have hk1 : 1 ≤ k := by omega
          have hr2 : 2 ≤ Nat.sqrt (k + 1) := by nlinarith
          obtain ⟨r, hrm⟩ : ∃ r, Nat.sqrt (k + 1) = r + 2 := ⟨Nat.sqrt (k + 1) - 2, by omega⟩
          rw [hrm] at heq
          have hk_eq : k = r * r + 4 * r + 3 := by nlinarith
          rw [hk_eq, closedHalf_4k0_eq r] at h
          have hr_eq : r = m := by omega
          subst hr_eq
          exact Or.inr (Or.inl (by omega))
        · obtain ⟨r, hrm⟩ : ∃ r, Nat.sqrt (k + 1) = r + 1 := ⟨Nat.sqrt (k + 1) - 1, by omega⟩
          rw [hrm] at hlo hhi heq
          rw [closedHalf_4k0_mid (m := r) (by omega) hhi] at h
          omega
    · by_cases hk : k = 0
      · subst hk; simp [closedHalf] at h
      · have hs1 := Nat.sqrt_le (4 * (k + 1) + 1)
        have hs2 := Nat.lt_succ_sqrt (4 * (k + 1) + 1)
        have hsq2 : 2 ≤ Nat.sqrt (4 * (k + 1) + 1) := Nat.le_sqrt.2 (by omega)
        let q := (Nat.sqrt (4 * (k + 1) + 1) - 1) / 2
        have hlo : q * (q + 1) ≤ k + 1 := by
          have : 2 * q + 1 ≤ Nat.sqrt (4 * (k + 1) + 1) := by omega
          nlinarith
        have hhi : k + 1 < (q + 1) * (q + 2) := by
          have : Nat.sqrt (4 * (k + 1) + 1) + 1 ≤ 2 * q + 3 := by omega
          nlinarith
        have hq1 : 1 ≤ q := by
          have hk1 : 1 ≤ k := by omega
          by_contra h0
          have hq0 : q = 0 := by omega
          nlinarith
        obtain ⟨r, hrm⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
        rw [hrm] at hlo hhi
        by_cases heq : k + 1 = (r + 1) * (r + 2)
        · have hk_eq : k = r * r + 3 * r + 1 := by nlinarith
          rw [hk_eq, closedHalf_4k1_eq r] at h
          omega
        · have hlo' : (r + 1) * (r + 2) ≤ k + 1 := by simpa [Nat.add_assoc] using hlo
          have hhi' : k + 1 < (r + 2) * (r + 3) := by simpa [Nat.add_assoc] using hhi
          rw [closedHalf_4k1_mid (m := r) (by omega) hhi'] at h
          have hr_eq : r = m := by omega
          subst hr_eq
          exact Or.inr (Or.inr ⟨k, rfl, by omega, hhi'⟩)
    · rw [closedHalf_4k2 (m := Nat.sqrt k) (Nat.sqrt_le k) (Nat.lt_succ_sqrt k)] at h
      omega
    · have hs1 := Nat.sqrt_le (4 * k + 1)
      have hs2 := Nat.lt_succ_sqrt (4 * k + 1)
      let q := (Nat.sqrt (4 * k + 1) + 1) / 2
      have hq1 : 1 ≤ q := by
        have : 1 ≤ Nat.sqrt (4 * k + 1) := Nat.le_sqrt.2 (by omega)
        omega
      obtain ⟨r, hrm⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have hlo : (r + 1) * r ≤ k := by
        have : 2 * r + 1 ≤ Nat.sqrt (4 * k + 1) := by omega
        nlinarith
      have hhi : k < (r + 1) * (r + 2) := by
        have : Nat.sqrt (4 * k + 1) + 1 ≤ 2 * r + 3 := by omega
        nlinarith
      rw [closedHalf_4k3 hlo hhi] at h
      have hr_eq : r = m := by omega
      subst hr_eq
      exact Or.inl ⟨k, rfl, hlo, hhi⟩
  · rintro (⟨k, rfl, h1, h2⟩ | rfl | ⟨k, rfl, h1, h2⟩)
    · exact closedHalf_4k3 h1 h2
    · exact closedHalf_4k0_eq m
    · exact closedHalf_4k1_mid h1 h2

end A175019Core

theorem OMA.solution : OMA.R_oeis_a175019_R1.H4 := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · cases m with
    | zero => omega
    | succ m' =>
      have hn_eq : m' + 1 + (m' + 1) = 2 * m' + 2 := by omega
      rw [hn_eq]
      have hval : (2 * m' + 2 - 1) ^ 2 + 2 = 4 * ((m' + 1) * m') + 3 := by
        rw [show 2 * m' + 2 - 1 = 2 * m' + 1 by omega]; ring
      rw [hval]
      constructor
      · rw [A175019Core.mem_positions_iff_closedHalf, A175019Core.closedHalf_eq_even_iff]
        exact Or.inl ⟨(m' + 1) * m', rfl, le_rfl, by nlinarith⟩
      · intro i hi
        rw [A175019Core.mem_positions_iff_closedHalf, A175019Core.closedHalf_eq_even_iff] at hi
        rcases hi with ⟨k, rfl, h1, _⟩ | rfl | ⟨k, rfl, h1, _⟩ <;> nlinarith
  · have hval : (2 * m + 1 - 1) ^ 2 + 2 = 4 * (m * m) + 2 := by
      rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring
    rw [hval]
    constructor
    · rw [A175019Core.mem_positions_iff_closedHalf, A175019Core.closedHalf_eq_odd_iff]
      exact Or.inl ⟨m * m, rfl, le_rfl, by nlinarith⟩
    · intro i hi
      rw [A175019Core.mem_positions_iff_closedHalf, A175019Core.closedHalf_eq_odd_iff] at hi
      rcases hi with ⟨k, rfl, h1, _⟩ | ⟨k, rfl, h1, _⟩ | rfl <;> nlinarith
