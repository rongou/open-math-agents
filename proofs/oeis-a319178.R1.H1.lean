import OMAReductions.R_oeis_a319178_R1

-- Step oeis-a319178.R1.H1: hypothesis H1 of reduction oeis-a319178.R1
-- Credit: @Stewasev
-- H1 := for 8 ≤ n ≤ 3000, a n > 0. A Bool search finds a counted decomposition with smaller
-- prime p < 200 for every such n (kernel check in chunks of 100), and a soundness lemma turns
-- it into a member of the filtered Finset.

namespace OMA.Sol_oeis_a319178_R1_H1
open OMA.S_oeis_a319178

def isP (x : ℕ) : Bool := decide (2 ≤ x) && (Nat.minFac x == x)

def ok (n p : ℕ) : Bool :=
  decide (5 ≤ p) && decide (p ≤ n) && isP p && decide (3 < p) && isP (2 * n - p) &&
    decide (3 < 2 * n - p) && (isP (p - 6) || isP (2 * n - p - 6))

def Q (n : ℕ) : Bool := (List.range 200).any (ok n)

theorem pr (x : ℕ) (hx : isP x = true) : x.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  exact Nat.prime_def_minFac.mpr hx

theorem sound (n : ℕ) (h : Q n = true) : ∃ p, 5 ≤ p ∧ p ≤ n ∧ IsCounted n p := by
  simp only [Q, List.any_eq_true] at h
  obtain ⟨p, -, hp⟩ := h
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hp
  exact ⟨p, h1, h2, pr _ h3, h4, pr _ h5, h6, h7.elim (fun h => Or.inl (pr _ h)) (fun h => Or.inr (pr _ h))⟩

set_option maxRecDepth 100000 in
theorem c0 : ∀ i < 100, 8 ≤ 0 + i → 0 + i ≤ 3000 → Q (0 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : ∀ i < 100, 8 ≤ 100 + i → 100 + i ≤ 3000 → Q (100 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : ∀ i < 100, 8 ≤ 200 + i → 200 + i ≤ 3000 → Q (200 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : ∀ i < 100, 8 ≤ 300 + i → 300 + i ≤ 3000 → Q (300 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : ∀ i < 100, 8 ≤ 400 + i → 400 + i ≤ 3000 → Q (400 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : ∀ i < 100, 8 ≤ 500 + i → 500 + i ≤ 3000 → Q (500 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : ∀ i < 100, 8 ≤ 600 + i → 600 + i ≤ 3000 → Q (600 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : ∀ i < 100, 8 ≤ 700 + i → 700 + i ≤ 3000 → Q (700 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : ∀ i < 100, 8 ≤ 800 + i → 800 + i ≤ 3000 → Q (800 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : ∀ i < 100, 8 ≤ 900 + i → 900 + i ≤ 3000 → Q (900 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : ∀ i < 100, 8 ≤ 1000 + i → 1000 + i ≤ 3000 → Q (1000 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : ∀ i < 100, 8 ≤ 1100 + i → 1100 + i ≤ 3000 → Q (1100 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : ∀ i < 100, 8 ≤ 1200 + i → 1200 + i ≤ 3000 → Q (1200 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : ∀ i < 100, 8 ≤ 1300 + i → 1300 + i ≤ 3000 → Q (1300 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : ∀ i < 100, 8 ≤ 1400 + i → 1400 + i ≤ 3000 → Q (1400 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : ∀ i < 100, 8 ≤ 1500 + i → 1500 + i ≤ 3000 → Q (1500 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : ∀ i < 100, 8 ≤ 1600 + i → 1600 + i ≤ 3000 → Q (1600 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c17 : ∀ i < 100, 8 ≤ 1700 + i → 1700 + i ≤ 3000 → Q (1700 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c18 : ∀ i < 100, 8 ≤ 1800 + i → 1800 + i ≤ 3000 → Q (1800 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c19 : ∀ i < 100, 8 ≤ 1900 + i → 1900 + i ≤ 3000 → Q (1900 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c20 : ∀ i < 100, 8 ≤ 2000 + i → 2000 + i ≤ 3000 → Q (2000 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c21 : ∀ i < 100, 8 ≤ 2100 + i → 2100 + i ≤ 3000 → Q (2100 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : ∀ i < 100, 8 ≤ 2200 + i → 2200 + i ≤ 3000 → Q (2200 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : ∀ i < 100, 8 ≤ 2300 + i → 2300 + i ≤ 3000 → Q (2300 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c24 : ∀ i < 100, 8 ≤ 2400 + i → 2400 + i ≤ 3000 → Q (2400 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c25 : ∀ i < 100, 8 ≤ 2500 + i → 2500 + i ≤ 3000 → Q (2500 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c26 : ∀ i < 100, 8 ≤ 2600 + i → 2600 + i ≤ 3000 → Q (2600 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c27 : ∀ i < 100, 8 ≤ 2700 + i → 2700 + i ≤ 3000 → Q (2700 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c28 : ∀ i < 100, 8 ≤ 2800 + i → 2800 + i ≤ 3000 → Q (2800 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c29 : ∀ i < 100, 8 ≤ 2900 + i → 2900 + i ≤ 3000 → Q (2900 + i) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c30 : ∀ i < 100, 8 ≤ 3000 + i → 3000 + i ≤ 3000 → Q (3000 + i) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem key (n : ℕ) (h1 : 8 ≤ n) (h2 : n ≤ 3000) : Q n = true := by
  obtain ⟨c, i, hi, rfl⟩ : ∃ c i, i < 100 ∧ n = 100 * c + i :=
    ⟨n / 100, n % 100, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 100).symm⟩
  have hc : c ≤ 30 := by omega
  interval_cases c
  · exact c0 i hi (by omega) (by omega)
  · exact c1 i hi (by omega) (by omega)
  · exact c2 i hi (by omega) (by omega)
  · exact c3 i hi (by omega) (by omega)
  · exact c4 i hi (by omega) (by omega)
  · exact c5 i hi (by omega) (by omega)
  · exact c6 i hi (by omega) (by omega)
  · exact c7 i hi (by omega) (by omega)
  · exact c8 i hi (by omega) (by omega)
  · exact c9 i hi (by omega) (by omega)
  · exact c10 i hi (by omega) (by omega)
  · exact c11 i hi (by omega) (by omega)
  · exact c12 i hi (by omega) (by omega)
  · exact c13 i hi (by omega) (by omega)
  · exact c14 i hi (by omega) (by omega)
  · exact c15 i hi (by omega) (by omega)
  · exact c16 i hi (by omega) (by omega)
  · exact c17 i hi (by omega) (by omega)
  · exact c18 i hi (by omega) (by omega)
  · exact c19 i hi (by omega) (by omega)
  · exact c20 i hi (by omega) (by omega)
  · exact c21 i hi (by omega) (by omega)
  · exact c22 i hi (by omega) (by omega)
  · exact c23 i hi (by omega) (by omega)
  · exact c24 i hi (by omega) (by omega)
  · exact c25 i hi (by omega) (by omega)
  · exact c26 i hi (by omega) (by omega)
  · exact c27 i hi (by omega) (by omega)
  · exact c28 i hi (by omega) (by omega)
  · exact c29 i hi (by omega) (by omega)
  · exact c30 i hi (by omega) (by omega)

end OMA.Sol_oeis_a319178_R1_H1

theorem OMA.solution : OMA.R_oeis_a319178_R1.H1 := by
  unfold OMA.R_oeis_a319178_R1.H1
  intro n h1 h2
  obtain ⟨p, h5, hpn, hc⟩ := OMA.Sol_oeis_a319178_R1_H1.sound n (OMA.Sol_oeis_a319178_R1_H1.key n h1 h2)
  classical
  unfold OMA.S_oeis_a319178.a
  apply Finset.card_pos.mpr
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h5, hpn⟩, hc⟩⟩
