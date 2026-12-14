import OMAReductions.R_oeis_a365368_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a365368.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365368.R1.H1.R1.H2.R1
-- Credit: @mjkang-estrella
-- H1 := ∀ n : ℕ, 1 ≤ n → n % 81 = 8 →     n % 6561 ∈ ({89, 170, 251, 332, 413, 575, 737, 818,       899, 980, 1061, 1142, 1304, 1466, 1547, 1628,       1709, 1790, 1952, 2033, 2114, 2276, 2357, 2438,       2519, 2600, 2681, 2762, 2843, 3005, 3086, 3167,       3248, 3491, 3653, 3734, 3815, 3896, 3977, 4058,       4139, 4220, 4301, 4382, 4463, 4544, 4625, 4706,       4787, 4949, 5192, 5273, 5354, 5435, 5597, 5678,       5759, 5840, 5921, 6002, 6083, 6164, 6326, 6407,       6488} : Finset ℕ) →     ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m
-- Route (round step, shift under `3^s * t`, growth) as in the parent docstring; credit @EtienneLefranc.

open OMA.S_oeis_a365368

/-- Integer round step: `round (5c/3) = (5c+1)/3` (integer division). -/
private def stepG (c : ℤ) : ℤ := (5 * c + 1) / 3

private lemma stepG_round (c : ℤ) : round ((5 * (c : ℚ)) / 3) = stepG c := by
  rw [round_eq]
  unfold stepG
  rw [Int.floor_eq_iff]
  have hde : (3 : ℚ) * (((5 * c + 1) / 3 : ℤ) : ℚ) + (((5 * c + 1) % 3 : ℤ) : ℚ)
      = 5 * (c : ℚ) + 1 := by
    have h := Int.mul_ediv_add_emod (5 * c + 1) 3
    exact_mod_cast h
  have hm1 : (0 : ℚ) ≤ (((5 * c + 1) % 3 : ℤ) : ℚ) := by
    exact_mod_cast Int.emod_nonneg (5 * c + 1) (by norm_num : (3 : ℤ) ≠ 0)
  have hm2 : (((5 * c + 1) % 3 : ℤ) : ℚ) ≤ 2 := by
    exact_mod_cast (by omega : (5 * c + 1) % 3 ≤ 2)
  constructor <;> linarith

private lemma stepG_shift (c : ℤ) (s : ℕ) (hs : 1 ≤ s) (t : ℤ) :
    stepG (c + 3 ^ s * t) = stepG c + 5 * 3 ^ (s - 1) * t := by
  unfold stepG
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have e : 5 * (c + 3 ^ (s' + 1) * t) + 1 = (5 * c + 1) + 3 * (5 * 3 ^ s' * t) := by
    rw [pow_succ]; ring
  rw [e, Int.add_mul_ediv_left _ _ (by norm_num : (3 : ℤ) ≠ 0)]
  rw [show s' + 1 - 1 = s' from by omega]

private lemma stepG_iter_shift (j s : ℕ) (c t : ℤ) :
    stepG^[j] (c + 3 ^ (j + s) * t) = stepG^[j] c + 3 ^ s * 5 ^ j * t := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have e1 : j + 1 + s = j + (s + 1) := by ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e1, ih (s + 1)]
    have e2 : (3 : ℤ) ^ (s + 1) * 5 ^ j * t = 3 ^ (s + 1) * (5 ^ j * t) := by ring
    rw [e2, stepG_shift _ _ (by omega) _]
    rw [show s + 1 - 1 = s from by omega, pow_succ]
    ring

private lemma stepG_ge (c : ℤ) (hc : 1 ≤ c) : c ≤ stepG c := by
  unfold stepG; omega

private lemma stepG_iter_ge (j : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ≤ stepG^[j] (n : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h1 : (1 : ℤ) ≤ stepG^[j] (n : ℤ) := le_trans hn1 ih
    exact le_trans ih (stepG_ge _ h1)

private lemma round_orb_eq (n : ℕ) (j : ℕ) :
    round (orb n j) = stepG^[j] (n : ℤ) := by
  induction j with
  | zero =>
    show round ((n : ℚ)) = (n : ℤ)
    exact round_natCast n
  | succ j ih =>
    show round ((5 / 3 : ℚ) * (round (orb n j) : ℚ)) = stepG^[j + 1] (n : ℤ)
    rw [Function.iterate_succ_apply', ih]
    have e : (5 / 3 : ℚ) * ((stepG^[j] (n : ℤ) : ℤ) : ℚ)
        = (5 * ((stepG^[j] (n : ℤ) : ℤ) : ℚ)) / 3 := by ring
    rw [e, stepG_round]

private lemma orb_succ_eq (n : ℕ) (j : ℕ) :
    orb n (j + 1) = (5 / 3 : ℚ) * ((stepG^[j] (n : ℤ) : ℤ) : ℚ) := by
  show (5 / 3 : ℚ) * (round (orb n j) : ℚ) = _
  rw [round_orb_eq]

set_option maxRecDepth 10000 in
private lemma hit_finite : ∀ r ∈ ({89, 170, 251, 332, 413, 575, 737, 818,
      899, 980, 1061, 1142, 1304, 1466, 1547, 1628,
      1709, 1790, 1952, 2033, 2114, 2276, 2357, 2438,
      2519, 2600, 2681, 2762, 2843, 3005, 3086, 3167,
      3248, 3491, 3653, 3734, 3815, 3896, 3977, 4058,
      4139, 4220, 4301, 4382, 4463, 4544, 4625, 4706,
      4787, 4949, 5192, 5273, 5354, 5435, 5597, 5678,
      5759, 5840, 5921, 6002, 6083, 6164, 6326, 6407,
      6488} : Finset ℕ),
    ∃ j ∈ Finset.range 8, (3 : ℤ) ∣ stepG^[j] (r : ℤ) := by decide

theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H2_R1.H1 := by
  intro n hn _ hmem
  obtain ⟨j, hjmem, hjdiv⟩ := hit_finite (n % 6561) hmem
  rw [Finset.mem_range] at hjmem
  set r := n % 6561 with hr
  set t := n / 6561 with ht
  have hn_eq_nat : n = r + 6561 * t := by
    rw [hr, ht]
    have h := Nat.div_add_mod n 6561
    omega
  have hn_eq : (n : ℤ) = (r : ℤ) + 3 ^ 8 * (t : ℤ) := by
    rw [hn_eq_nat]
    push_cast
    ring_nf
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have htr := stepG_iter_shift j (8 - j) (r : ℤ) (t : ℤ)
  have eexp : j + (8 - j) = 8 := by omega
  rw [eexp, ← hn_eq] at htr
  obtain ⟨u, hu⟩ := hjdiv
  have h3n : (3 : ℤ) ∣ stepG^[j] (n : ℤ) := by
    rw [htr, hu]
    obtain ⟨s', hs'⟩ : ∃ s', 8 - j = s' + 1 := ⟨7 - j, by omega⟩
    rw [hs', pow_succ]
    exact ⟨u + 3 ^ s' * 5 ^ j * (t : ℤ), by ring⟩
  obtain ⟨q, hq⟩ := h3n
  have hge : (n : ℤ) ≤ stepG^[j] (n : ℤ) := stepG_iter_ge j n hn
  have hqpos : 1 ≤ q := by omega
  refine ⟨j + 1, by omega, 5 * q, ?_, ?_⟩
  · rw [orb_succ_eq n j, hq]
    push_cast
    ring
  · omega
