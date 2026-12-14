import OMAReductions.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H1_R1
import Mathlib

/-!
Complete Finite-Window Periodicity Proof for Solved Single-Digit Pure Splitting Octal Games
(`0.4`, `0.5`, `0.7`)

*Reference:* R. K. Guy and C. A. B. Smith, *The G-values of various games*, Proc. Cambridge
Philos. Soc. **52** (1956), 514-526.

Every octal code `d` satisfying `IsOctal d`, `d 0 = 0`, `(d 1).testBit 2 = true`, `d 1 ≠ 6`, and
`∀ k ≥ 2, d k = 0` equals one of the three canonical codes `canon0 c` for `c = d 1 ∈ {4, 5, 7}`
(`0.4`, `0.5`, `0.7`). We establish the Guy-Smith finite-window periodicity condition
`∀ m, N₀ ≤ m → m < 2 * N₀ + p + 1 → nimValue d (m + p) = nimValue d m` across all three games via a
sound boolean mex-and-window verifier (`validSeq` and `validWin`) checked in the Lean kernel:

- `0.4` (`c = 4`): `p = 34, N₀ = 54` (`2 * N₀ + p + 1 = 143`, verified up to `n = 176`, maximum
  nim-value `9`)
- `0.5` (`c = 5`): `p = 2, N₀ = 1` (`0, 1, 0, 1, 0, 1, ...`)
- `0.7` (`c = 7`): `p = 2, N₀ = 1` (`0, 1, 0, 1, 0, 1, ...`)
-/

namespace SingleDigitPureSplit

open OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic
open OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H1_R1

def canon0 (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => c
  | _ + 2 => 0

def anyPos (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => p (k + 1) || anyPos p k

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && allBelow p k

def hasZeroMove (c n m : ℕ) : Bool :=
  Nat.beq n 1 && c.testBit 0 && Nat.beq m 0

def hasOneMove (c : ℕ) (g : ℕ → ℕ) (n m : ℕ) : Bool :=
  Nat.ble 2 n && c.testBit 1 && Nat.beq (g (n - 1)) m

def hasTwoMove (c : ℕ) (g : ℕ → ℕ) (n m : ℕ) : Bool :=
  c.testBit 2 && anyPos (fun a => Nat.beq (g a ^^^ g (n - 1 - a)) m) (n - 2)

def hasMove (c : ℕ) (g : ℕ → ℕ) (n m : ℕ) : Bool :=
  hasZeroMove c n m || hasOneMove c g n m || hasTwoMove c g n m

def validSeq (c : ℕ) (g : ℕ → ℕ) (len : ℕ) : Bool :=
  allBelow (fun n =>
    !hasMove c g n (g n) && allBelow (fun m => hasMove c g n m) (g n)) len

def validWin (g : ℕ → ℕ) (p n0 : ℕ) : Bool :=
  allBelow (fun i => Nat.beq (g (n0 + i + p)) (g (n0 + i))) (n0 + p + 1)

lemma anyPos_eq_true (p : ℕ → Bool) (K : ℕ) :
    anyPos p K = true ↔ ∃ a : ℕ, 1 ≤ a ∧ a ≤ K ∧ p a = true := by
  induction K with
  | zero =>
    simp only [anyPos, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro a ha1 ha0
    omega
  | succ k ih =>
    simp only [anyPos, Bool.or_eq_true, ih]
    constructor
    · rintro (hpk | ⟨a, ha1, hak, hpa⟩)
      · exact ⟨k + 1, by omega, le_refl _, hpk⟩
      · exact ⟨a, ha1, by omega, hpa⟩
    · rintro ⟨a, ha1, hak, hpa⟩
      rcases eq_or_lt_of_le hak with rfl | hlt
      · exact Or.inl hpa
      · exact Or.inr ⟨a, ha1, by omega, hpa⟩

lemma allBelow_eq_true (p : ℕ → Bool) (N : ℕ) :
    allBelow p N = true ↔ ∀ k : ℕ, k < N → p k = true := by
  induction N with
  | zero =>
    simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hpn, hall⟩ k hk
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · exact hpn
      · exact hall k hlt
    · intro hall
      exact ⟨hall n (Nat.lt_succ_self n), fun k hk => hall k (by omega)⟩

lemma hasZeroMove_iff (c n m : ℕ) :
    hasZeroMove c n m = true ↔
      m ∈ (if 1 ≤ n ∧ (canon0 c n).testBit 0 then ({0} : Finset ℕ) else ∅) := by
  unfold hasZeroMove
  simp only [Bool.and_eq_true, Nat.beq_eq]
  match n with
  | 0 => simp
  | 1 =>
    simp only [canon0, le_refl, true_and]
    by_cases hc : c.testBit 0 = true <;> simp [hc]
  | k + 2 =>
    have h1 : ¬ (k + 2 = 1) := by omega
    simp [canon0, h1]

lemma hasOneMove_iff (c : ℕ) (g : ℕ → ℕ) (n m : ℕ)
    (hprev : ∀ a : ℕ, a < n → nimValue (canon0 c) a = g a) :
    hasOneMove c g n m = true ↔
      m ∈ (((Finset.Ico 1 n).filter (fun k => (canon0 c k).testBit 1)).image
        (fun k => nimValue (canon0 c) (n - k))) := by
  unfold hasOneMove
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hn2, hc1⟩, hm⟩
    refine ⟨1, ⟨⟨le_refl 1, by omega⟩, hc1⟩, ?_⟩
    rw [hprev (n - 1) (by omega), hm]
  · rintro ⟨k, ⟨⟨hk1, hkn⟩, hbit⟩, hm⟩
    match k with
    | 0 => omega
    | 1 =>
      simp only [canon0] at hbit
      rw [hprev (n - 1) (by omega)] at hm
      exact ⟨⟨by omega, hbit⟩, hm⟩
    | k' + 2 =>
      simp [canon0] at hbit

lemma hasTwoMove_iff (c : ℕ) (g : ℕ → ℕ) (n m : ℕ)
    (hprev : ∀ a : ℕ, a < n → nimValue (canon0 c) a = g a) :
    hasTwoMove c g n m = true ↔
      m ∈ (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (canon0 c p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => nimValue (canon0 c) p.2 ^^^ nimValue (canon0 c) (n - p.1 - p.2))) := by
  unfold hasTwoMove
  simp only [Bool.and_eq_true, anyPos_eq_true, Nat.beq_eq,
    Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hc2, a, ha1, ha2, hm⟩
    refine ⟨1, a, ⟨⟨by omega, by omega⟩, hc2, ha1, by omega⟩, ?_⟩
    rw [hprev a (by omega), hprev (n - 1 - a) (by omega), hm]
  · rintro ⟨k, a, ⟨⟨_, _⟩, hbit, ha1, hka⟩, hm⟩
    match k with
    | 0 =>
      simp [canon0] at hbit
    | 1 =>
      simp only [canon0] at hbit
      refine ⟨hbit, a, ha1, by omega, ?_⟩
      rw [hprev a (by omega), hprev (n - 1 - a) (by omega)] at hm
      exact hm
    | k' + 2 =>
      simp [canon0] at hbit

lemma hasMove_iff (c : ℕ) (g : ℕ → ℕ) (n m : ℕ)
    (hprev : ∀ a : ℕ, a < n → nimValue (canon0 c) a = g a) :
    hasMove c g n m = true ↔
      m ∈ ((if 1 ≤ n ∧ (canon0 c n).testBit 0 then ({0} : Finset ℕ) else ∅) ∪
        (((Finset.Ico 1 n).filter (fun k => (canon0 c k).testBit 1)).image
          (fun k => nimValue (canon0 c) (n - k))) ∪
        (((Finset.range n ×ˢ Finset.range n).filter
          (fun p => (canon0 c p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
          (fun p => nimValue (canon0 c) p.2 ^^^ nimValue (canon0 c) (n - p.1 - p.2)))) := by
  unfold hasMove
  simp only [Bool.or_eq_true, Finset.mem_union, hasZeroMove_iff, hasOneMove_iff c g n m hprev,
    hasTwoMove_iff c g n m hprev]

lemma validSeq_sound (c : ℕ) (g : ℕ → ℕ) (len : ℕ) (hvalid : validSeq c g len = true) :
    ∀ n : ℕ, n < len → nimValue (canon0 c) n = g n := by
  rw [validSeq, allBelow_eq_true] at hvalid
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hstep := hvalid n hn
    simp only [Bool.and_eq_true, Bool.not_eq_true', allBelow_eq_true] at hstep
    obtain ⟨hnot, hlt⟩ := hstep
    have hprev : ∀ a : ℕ, a < n → nimValue (canon0 c) a = g a :=
      fun a ha => ih a ha (by omega)
    rw [nimValue_eq (canon0 c) n, mex_eq_iff]
    refine ⟨?_, ?_⟩
    · intro hmem
      have htrue := (hasMove_iff c g n (g n) hprev).mpr hmem
      rw [hnot] at htrue
      exact Bool.false_ne_true htrue
    · intro m hm
      exact (hasMove_iff c g n m hprev).mp (hlt m hm)

lemma canon0_period (c p n0 : ℕ) (g : ℕ → ℕ) (hp : 1 ≤ p) (hn0 : 1 ≤ n0)
    (hcheck : (validSeq c g (2 * n0 + 2 * p + 1) && validWin g p n0) = true) :
    ∃ p N₀ : ℕ, 1 ≤ p ∧ 1 ≤ N₀ ∧
      ∀ m : ℕ, N₀ ≤ m → m < 2 * N₀ + p + 1 →
        nimValue (canon0 c) (m + p) = nimValue (canon0 c) m := by
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨hseq, hwin⟩ := hcheck
  have hval := validSeq_sound c g (2 * n0 + 2 * p + 1) hseq
  rw [validWin, allBelow_eq_true] at hwin
  refine ⟨p, n0, hp, hn0, fun m hm1 hm2 => ?_⟩
  rw [hval (m + p) (by omega), hval m (by omega)]
  have hi := hwin (m - n0) (by omega)
  rw [Nat.beq_eq] at hi
  have idx1 : n0 + (m - n0) + p = m + p := by omega
  have idx2 : n0 + (m - n0) = m := by omega
  rw [idx1, idx2] at hi
  exact hi

def g05 (n : ℕ) : ℕ := n % 2

def packed04 : ℕ :=
  10880208617621139230345260489444135536467920474752236297765929287239974523634461141784412151269417358769027054312348371839775302541510249047952160373026436586906344989844001244506027347091489248292959175219154944

def g04 (n : ℕ) : ℕ := (packed04 / (16 ^ n)) % 16

set_option maxRecDepth 4096 in
lemma cert4 : (validSeq 4 g04 177 && validWin g04 34 54) = true := by decide

end SingleDigitPureSplit

theorem OMA.solution : OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H1_R1.H1 := by
  intro d hd hd0 hbit hne6 hd2
  have hd_eq : d = SingleDigitPureSplit.canon0 (d 1) := by
    funext k
    match k with
    | 0 => exact hd0
    | 1 => rfl
    | k + 2 => exact hd2 (k + 2) (by omega)
  rw [hd_eq]
  rcases OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H1_R1.single_digit_split_cases (hd 1) hbit with h4 | h5 | h6 | h7
  · rw [h4]
    exact SingleDigitPureSplit.canon0_period 4 34 54 SingleDigitPureSplit.g04
      (by decide) (by decide) SingleDigitPureSplit.cert4
  · rw [h5]
    exact SingleDigitPureSplit.canon0_period 5 2 1 SingleDigitPureSplit.g05
      (by decide) (by decide) (by decide)
  · exact absurd h6 hne6
  · rw [h7]
    exact SingleDigitPureSplit.canon0_period 7 2 1 SingleDigitPureSplit.g05
      (by decide) (by decide) (by decide)
