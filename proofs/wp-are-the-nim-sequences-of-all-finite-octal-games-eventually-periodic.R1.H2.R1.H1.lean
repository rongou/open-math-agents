import OMAReductions.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1
import Mathlib

/-!
Complete Finite-Window Periodicity Proof for Single-Digit Zero-Splitting Octal Games `4.0` to `4.7`

*Reference:* R. K. Guy and C. A. B. Smith, *The G-values of various games*, Proc. Cambridge
Philos. Soc. **52** (1956), 514-526.

Every octal code `d` satisfying `IsOctal d`, `d 0 = 4`, and `∀ k ≥ 2, d k = 0` equals one of the
eight canonical codes `canon c` for `c = d 1 ∈ {0, 1, 2, 3, 4, 5, 6, 7}` (`4.0` through `4.7`).
We establish the Guy-Smith finite-window periodicity condition
`∀ m, N₀ ≤ m → m < 2 * N₀ + p + 1 → nimValue d (m + p) = nimValue d m` across all eight games via a
sound boolean mex-and-window verifier (`validSeq` and `validWin`) checked in the Lean kernel:

- `4.0` and `4.2`: `p = 2, N₀ = 1` (`0, 0, 1, 0, 1, ...`)
- `4.1` and `4.5`: `p = 1, N₀ = 1` (`0, 1, 1, 1, ...`)
- `4.3`: `p = 2, N₀ = 2` (`0, 1, 2, 0, 2, 0, ...`)
- `4.4` and `4.6`: `p = 12, N₀ = 72` (verified up to `n = 168`, maximum nim-value `8`)
- `4.7`: `p = 2, N₀ = 1` (`0, 1, 2, 1, 2, 1, ...`)
-/

namespace SingleDigitZeroSplit

open OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic
open OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1

def canon (c : ℕ) : ℕ → ℕ
  | 0 => 4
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
  anyPos (fun a => Nat.beq (g a ^^^ g (n - a)) m) (n - 1) ||
  (c.testBit 2 && anyPos (fun a => Nat.beq (g a ^^^ g (n - 1 - a)) m) (n - 2))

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
      m ∈ (if 1 ≤ n ∧ (canon c n).testBit 0 then ({0} : Finset ℕ) else ∅) := by
  unfold hasZeroMove
  simp only [Bool.and_eq_true, Nat.beq_eq]
  match n with
  | 0 => simp
  | 1 =>
    simp only [canon, le_refl, true_and]
    by_cases hc : c.testBit 0 = true <;> simp [hc]
  | k + 2 =>
    have h1 : ¬ (k + 2 = 1) := by omega
    simp [canon, h1]

lemma hasOneMove_iff (c : ℕ) (g : ℕ → ℕ) (n m : ℕ)
    (hprev : ∀ a : ℕ, a < n → nimValue (canon c) a = g a) :
    hasOneMove c g n m = true ↔
      m ∈ (((Finset.Ico 1 n).filter (fun k => (canon c k).testBit 1)).image
        (fun k => nimValue (canon c) (n - k))) := by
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
      simp only [canon] at hbit
      rw [hprev (n - 1) (by omega)] at hm
      exact ⟨⟨by omega, hbit⟩, hm⟩
    | k' + 2 =>
      simp [canon] at hbit

lemma hasTwoMove_iff (c : ℕ) (g : ℕ → ℕ) (n m : ℕ)
    (hprev : ∀ a : ℕ, a < n → nimValue (canon c) a = g a) :
    hasTwoMove c g n m = true ↔
      m ∈ (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (canon c p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => nimValue (canon c) p.2 ^^^ nimValue (canon c) (n - p.1 - p.2))) := by
  unfold hasTwoMove
  simp only [Bool.or_eq_true, Bool.and_eq_true, anyPos_eq_true, Nat.beq_eq,
    Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro (⟨a, ha1, ha2, hm⟩ | ⟨hc2, a, ha1, ha2, hm⟩)
    · refine ⟨0, a, ⟨⟨by omega, by omega⟩, show (4 : ℕ).testBit 2 = true by decide, ha1,
        by omega⟩, ?_⟩
      have hsub : n - 0 - a = n - a := by omega
      rw [hsub, hprev a (by omega), hprev (n - a) (by omega), hm]
    · refine ⟨1, a, ⟨⟨by omega, by omega⟩, hc2, ha1, by omega⟩, ?_⟩
      rw [hprev a (by omega), hprev (n - 1 - a) (by omega), hm]
  · rintro ⟨k, a, ⟨⟨_, _⟩, hbit, ha1, hka⟩, hm⟩
    match k with
    | 0 =>
      left
      refine ⟨a, ha1, by omega, ?_⟩
      have hsub : n - 0 - a = n - a := by omega
      rw [hsub, hprev a (by omega), hprev (n - a) (by omega)] at hm
      exact hm
    | 1 =>
      right
      simp only [canon] at hbit
      refine ⟨hbit, a, ha1, by omega, ?_⟩
      rw [hprev a (by omega), hprev (n - 1 - a) (by omega)] at hm
      exact hm
    | k' + 2 =>
      simp [canon] at hbit

lemma hasMove_iff (c : ℕ) (g : ℕ → ℕ) (n m : ℕ)
    (hprev : ∀ a : ℕ, a < n → nimValue (canon c) a = g a) :
    hasMove c g n m = true ↔
      m ∈ ((if 1 ≤ n ∧ (canon c n).testBit 0 then ({0} : Finset ℕ) else ∅) ∪
        (((Finset.Ico 1 n).filter (fun k => (canon c k).testBit 1)).image
          (fun k => nimValue (canon c) (n - k))) ∪
        (((Finset.range n ×ˢ Finset.range n).filter
          (fun p => (canon c p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
          (fun p => nimValue (canon c) p.2 ^^^ nimValue (canon c) (n - p.1 - p.2)))) := by
  unfold hasMove
  simp only [Bool.or_eq_true, Finset.mem_union, hasZeroMove_iff, hasOneMove_iff c g n m hprev,
    hasTwoMove_iff c g n m hprev]

lemma validSeq_sound (c : ℕ) (g : ℕ → ℕ) (len : ℕ) (hvalid : validSeq c g len = true) :
    ∀ n : ℕ, n < len → nimValue (canon c) n = g n := by
  rw [validSeq, allBelow_eq_true] at hvalid
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hstep := hvalid n hn
    simp only [Bool.and_eq_true, Bool.not_eq_true', allBelow_eq_true] at hstep
    obtain ⟨hnot, hlt⟩ := hstep
    have hprev : ∀ a : ℕ, a < n → nimValue (canon c) a = g a :=
      fun a ha => ih a ha (by omega)
    rw [nimValue_eq (canon c) n, mex_eq_iff]
    refine ⟨?_, ?_⟩
    · intro hmem
      have htrue := (hasMove_iff c g n (g n) hprev).mpr hmem
      rw [hnot] at htrue
      exact Bool.false_ne_true htrue
    · intro m hm
      exact (hasMove_iff c g n m hprev).mp (hlt m hm)

lemma canon_period (c p n0 : ℕ) (g : ℕ → ℕ) (hp : 1 ≤ p) (hn0 : 1 ≤ n0)
    (hcheck : (validSeq c g (2 * n0 + 2 * p + 1) && validWin g p n0) = true) :
    ∃ p N₀ : ℕ, 1 ≤ p ∧ 1 ≤ N₀ ∧
      ∀ m : ℕ, N₀ ≤ m → m < 2 * N₀ + p + 1 →
        nimValue (canon c) (m + p) = nimValue (canon c) m := by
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

def g0 (n : ℕ) : ℕ := if Nat.beq n 0 then 0 else (n + 1) % 2

def g1 (n : ℕ) : ℕ := if Nat.beq n 0 then 0 else 1

def g3 (n : ℕ) : ℕ :=
  if Nat.beq n 0 then 0 else if Nat.beq n 1 then 1 else if Nat.beq (n % 2) 0 then 2 else 0

def g7 (n : ℕ) : ℕ := if Nat.beq n 0 then 0 else 2 - (n % 2)

def packed44 : ℕ :=
  140236052437844360614442160067960639777015814148060325774803632262718601474262315551750398534045815315146305159633163356656424324868139838213991793603493005227051982875133476423689957766567725336192295168

def g44 (n : ℕ) : ℕ := (packed44 / (16 ^ n)) % 16

set_option maxRecDepth 4096 in
lemma cert4 : (validSeq 4 g44 169 && validWin g44 12 72) = true := by decide

set_option maxRecDepth 4096 in
lemma cert6 : (validSeq 6 g44 169 && validWin g44 12 72) = true := by decide

end SingleDigitZeroSplit

theorem OMA.solution : OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1.H1 := by
  intro d hd hd0 hd2
  have hd_eq : d = SingleDigitZeroSplit.canon (d 1) := by
    funext k
    match k with
    | 0 => exact hd0
    | 1 => rfl
    | k + 2 => exact hd2 (k + 2) (by omega)
  rw [hd_eq]
  have hc : d 1 < 8 := hd 1
  interval_cases d 1
  · exact SingleDigitZeroSplit.canon_period 0 2 1 SingleDigitZeroSplit.g0
      (by decide) (by decide) (by decide)
  · exact SingleDigitZeroSplit.canon_period 1 1 1 SingleDigitZeroSplit.g1
      (by decide) (by decide) (by decide)
  · exact SingleDigitZeroSplit.canon_period 2 2 1 SingleDigitZeroSplit.g0
      (by decide) (by decide) (by decide)
  · exact SingleDigitZeroSplit.canon_period 3 2 2 SingleDigitZeroSplit.g3
      (by decide) (by decide) (by decide)
  · exact SingleDigitZeroSplit.canon_period 4 12 72 SingleDigitZeroSplit.g44
      (by decide) (by decide) SingleDigitZeroSplit.cert4
  · exact SingleDigitZeroSplit.canon_period 5 1 1 SingleDigitZeroSplit.g1
      (by decide) (by decide) (by decide)
  · exact SingleDigitZeroSplit.canon_period 6 12 72 SingleDigitZeroSplit.g44
      (by decide) (by decide) SingleDigitZeroSplit.cert6
  · exact SingleDigitZeroSplit.canon_period 7 2 1 SingleDigitZeroSplit.g7
      (by decide) (by decide) (by decide)
