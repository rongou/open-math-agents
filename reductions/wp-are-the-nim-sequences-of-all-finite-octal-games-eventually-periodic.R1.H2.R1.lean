import OMAReductions.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1

-- Reduction wp-are-the-nim-sequences-of-all-finite-octal-games-eventually-periodic.R1.H2.R1 of wp-are-the-nim-sequences-of-all-finite-octal-games-eventually-periodic.R1.H2

/-!
The Guy-Smith Periodicity Theorem (1956) and Finite-Window Reduction for Zero-Splitting Octal Games

*Reference:* R. K. Guy and C. A. B. Smith, *The G-values of various games*, Proc. Cambridge
Philos. Soc. **52** (1956), 514-526.

This reduction proves the unconditional **Guy-Smith finite-window periodicity theorem**
(`guy_smith_periodicity`) for arbitrary octal digit codes with finite nonzero horizon `L`:
whenever `1 ≤ p`, `1 ≤ N₀`, `∀ k > L, d k = 0`, and `nimValue d (m + p) = nimValue d m` holds across
the finite window `N₀ ≤ m < 2 * N₀ + p + L`, strong induction propagates periodicity to all `n ≥ N₀`
across zero-heap, one-heap, and two-heap Sprague-Grundy XOR transitions.

Applying `guy_smith_periodicity` reduces infinite eventual periodicity of zero-splitting finite
octal games (`4.d₁d₂...`, i.e. `d 0 = 4`) to finite-window verification in two regimes according to
the last nonzero octal digit `L`:

1. `H1`: single-digit zero-splitting octal games `4.0` through `4.7` (`d 0 = 4` and `∀ k ≥ 2, d k = 0`,
   with Guy-Smith window `N₀ ≤ m < 2 * N₀ + p + 1`).
2. `H2`: multi-digit zero-splitting octal games `4.d₁...d_L` (`2 ≤ L`, `d 0 = 4`, `d L ≠ 0`, and
   `∀ k > L, d k = 0`, with Guy-Smith window `N₀ ≤ m < 2 * N₀ + p + L`).
-/

namespace OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1

open OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic

lemma mex_notMem (s : Finset ℕ) : mex s ∉ s := by
  unfold mex
  exact Nat.find_spec (p := fun m => m ∉ s) _

lemma mem_of_lt_mex {s : Finset ℕ} {m : ℕ} (hm : m < mex s) : m ∈ s := by
  by_contra hnot
  unfold mex at hm
  exact Nat.find_min _ hm hnot

lemma mex_eq_iff {s : Finset ℕ} {v : ℕ} :
    mex s = v ↔ v ∉ s ∧ ∀ m : ℕ, m < v → m ∈ s := by
  constructor
  · rintro rfl
    exact ⟨mex_notMem s, fun m hm => mem_of_lt_mex hm⟩
  · rintro ⟨hv_not, hv_lt⟩
    rcases lt_trichotomy (mex s) v with hlt | heq | hgt
    · exact absurd (hv_lt (mex s) hlt) (mex_notMem s)
    · exact heq
    · exact absurd (mem_of_lt_mex hgt) hv_not

lemma nimValue_eq (d : ℕ → ℕ) (n : ℕ) :
    nimValue d n = mex (
      (if 1 ≤ n ∧ (d n).testBit 0 then ({0} : Finset ℕ) else ∅) ∪
      (((Finset.Ico 1 n).filter (fun k => (d k).testBit 1)).image
        (fun k => nimValue d (n - k))) ∪
      (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (d p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => nimValue d p.2 ^^^ nimValue d (n - p.1 - p.2)))) := by
  rw [nimValue]
  dsimp only
  have hO :
      (((Finset.Ico 1 n).filter (fun k => (d k).testBit 1)).image
        (fun k => if n - k < n then nimValue d (n - k) else 0)) =
      (((Finset.Ico 1 n).filter (fun k => (d k).testBit 1)).image
        (fun k => nimValue d (n - k))) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    have hlt : n - k < n := by omega
    simp only [hlt, ↓reduceIte]
  have hT :
      (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (d p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => (if p.2 < n then nimValue d p.2 else 0) ^^^
          (if n - p.1 - p.2 < n then nimValue d (n - p.1 - p.2) else 0))) =
      (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => (d p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < n)).image
        (fun p => nimValue d p.2 ^^^ nimValue d (n - p.1 - p.2))) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    have hlt1 : p.2 < n := hp.1.2
    have hlt2 : n - p.1 - p.2 < n := by omega
    simp only [hlt1, hlt2, ↓reduceIte]
  rw [hO, hT]

/-- **Guy-Smith Periodicity Theorem (1956).** For any octal code `d` vanishing strictly above `L`,
if `nimValue d (m + p) = nimValue d m` holds for `N₀ ≤ m < 2 * N₀ + p + L` (with `1 ≤ p`, `1 ≤ N₀`),
then `nimValue d (n + p) = nimValue d n` holds for all `n ≥ N₀`. -/
private theorem guy_smith_periodicity (d : ℕ → ℕ) (L p N₀ : ℕ)
    (hp : 1 ≤ p) (hN₀ : 1 ≤ N₀)
    (hdL : ∀ k : ℕ, L < k → d k = 0)
    (hwin : ∀ m : ℕ, N₀ ≤ m → m < 2 * N₀ + p + L → nimValue d (m + p) = nimValue d m) :
    ∀ n : ℕ, N₀ ≤ n → nimValue d (n + p) = nimValue d n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < 2 * N₀ + p + L
    · exact hwin n hn hlt
    · rw [nimValue_eq d (n + p), nimValue_eq d n]
      have hZ1 : (if 1 ≤ n + p ∧ (d (n + p)).testBit 0 then ({0} : Finset ℕ) else ∅) = ∅ := by
        rw [hdL (n + p) (by omega)]
        simp
      have hZ2 : (if 1 ≤ n ∧ (d n).testBit 0 then ({0} : Finset ℕ) else ∅) = ∅ := by
        rw [hdL n (by omega)]
        simp
      have hO :
          (((Finset.Ico 1 (n + p)).filter (fun k => (d k).testBit 1)).image
            (fun k => nimValue d (n + p - k))) =
          (((Finset.Ico 1 n).filter (fun k => (d k).testBit 1)).image
            (fun k => nimValue d (n - k))) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
        refine exists_congr fun k => ?_
        constructor
        · rintro ⟨⟨⟨hk1, _⟩, hbit⟩, rfl⟩
          have hkL : k ≤ L := by
            by_contra hgt
            rw [hdL k (by omega)] at hbit
            simp at hbit
          have hsub : n + p - k = n - k + p := by omega
          refine ⟨⟨⟨hk1, by omega⟩, hbit⟩, ?_⟩
          rw [hsub, ih (n - k) (by omega) (by omega)]
        · rintro ⟨⟨⟨hk1, _⟩, hbit⟩, rfl⟩
          have hkL : k ≤ L := by
            by_contra hgt
            rw [hdL k (by omega)] at hbit
            simp at hbit
          have hsub : n + p - k = n - k + p := by omega
          refine ⟨⟨⟨hk1, by omega⟩, hbit⟩, ?_⟩
          rw [hsub, ih (n - k) (by omega) (by omega)]
      have hT :
          (((Finset.range (n + p) ×ˢ Finset.range (n + p)).filter
            (fun q => (d q.1).testBit 2 ∧ 1 ≤ q.2 ∧ q.1 + q.2 < n + p)).image
            (fun q => nimValue d q.2 ^^^ nimValue d (n + p - q.1 - q.2))) =
          (((Finset.range n ×ˢ Finset.range n).filter
            (fun q => (d q.1).testBit 2 ∧ 1 ≤ q.2 ∧ q.1 + q.2 < n)).image
            (fun q => nimValue d q.2 ^^^ nimValue d (n - q.1 - q.2))) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Prod.exists]
        constructor
        · rintro ⟨k, a, ⟨⟨_, _⟩, hbit, ha1, hka⟩, rfl⟩
          have hkL : k ≤ L := by
            by_contra hgt
            rw [hdL k (by omega)] at hbit
            simp at hbit
          by_cases ha : N₀ + p ≤ a
          · refine ⟨k, a - p, ⟨⟨by omega, by omega⟩, hbit, by omega, by omega⟩, ?_⟩
            have ha_eq : a = a - p + p := by omega
            have hb_eq : n + p - k - a = n - k - (a - p) := by omega
            rw [hb_eq, ← ih (a - p) (by omega) (by omega), ← ha_eq]
          · refine ⟨k, a, ⟨⟨by omega, by omega⟩, hbit, ha1, by omega⟩, ?_⟩
            have hb_eq : n + p - k - a = n - k - a + p := by omega
            rw [hb_eq, ih (n - k - a) (by omega) (by omega)]
        · rintro ⟨k, a, ⟨⟨_, _⟩, hbit, ha1, hka⟩, rfl⟩
          have hkL : k ≤ L := by
            by_contra hgt
            rw [hdL k (by omega)] at hbit
            simp at hbit
          by_cases ha : N₀ ≤ a
          · refine ⟨k, a + p, ⟨⟨by omega, by omega⟩, hbit, by omega, by omega⟩, ?_⟩
            have hb_eq : n + p - k - (a + p) = n - k - a := by omega
            rw [hb_eq, ih a (by omega) ha]
          · refine ⟨k, a, ⟨⟨by omega, by omega⟩, hbit, ha1, by omega⟩, ?_⟩
            have hb_eq : n + p - k - a = n - k - a + p := by omega
            rw [hb_eq, ih (n - k - a) (by omega) (by omega)]
      rw [hZ1, hZ2, hO, hT]

/-- Finite Guy-Smith periodicity window for single-digit zero-splitting octal games `4.0` through
`4.7` (`d 0 = 4` and `∀ k ≥ 2, d k = 0`). -/
def H1 : Prop :=
  ∀ d : ℕ → ℕ, IsOctal d → d 0 = 4 → (∀ k : ℕ, 2 ≤ k → d k = 0) →
    ∃ p N₀ : ℕ, 1 ≤ p ∧ 1 ≤ N₀ ∧
      ∀ m : ℕ, N₀ ≤ m → m < 2 * N₀ + p + 1 → nimValue d (m + p) = nimValue d m

/-- Finite Guy-Smith periodicity window for multi-digit zero-splitting octal games `4.d₁...d_L`
with last nonzero digit at `L ≥ 2`. -/
def H2 : Prop :=
  ∀ (L : ℕ) (d : ℕ → ℕ), 2 ≤ L → IsOctal d → d 0 = 4 → d L ≠ 0 → (∀ k : ℕ, L < k → d k = 0) →
    ∃ p N₀ : ℕ, 1 ≤ p ∧ 1 ≤ N₀ ∧
      ∀ m : ℕ, N₀ ≤ m → m < 2 * N₀ + p + L → nimValue d (m + p) = nimValue d m

theorem main : H1 → H2 → OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1.H2 := by
  intro h1 h2 d hd hd0
  let S : Finset ℕ := hd.2.toFinset
  have h0_mem : 0 ∈ S := hd.2.mem_toFinset.mpr (by simp [hd0])
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  let L : ℕ := S.max' hS_ne
  have hd_above : ∀ k : ℕ, L < k → d k = 0 := by
    intro k hk
    by_contra hne
    have hle : k ≤ L := Finset.le_max' S k (hd.2.mem_toFinset.mpr hne)
    omega
  by_cases hL : L ≤ 1
  · have hd2 : ∀ k : ℕ, 2 ≤ k → d k = 0 := fun k hk => hd_above k (by omega)
    obtain ⟨p, N₀, hp, hN₀, hwin⟩ := h1 d hd.1 hd0 hd2
    refine ⟨p, by omega, N₀, ?_⟩
    exact guy_smith_periodicity d 1 p N₀ hp hN₀ (fun k hk => hd2 k (by omega)) hwin
  · have hL2 : 2 ≤ L := by omega
    have hdL_ne : d L ≠ 0 := hd.2.mem_toFinset.mp (Finset.max'_mem S hS_ne)
    obtain ⟨p, N₀, hp, hN₀, hwin⟩ := h2 L d hL2 hd.1 hd0 hdL_ne hd_above
    refine ⟨p, by omega, N₀, ?_⟩
    exact guy_smith_periodicity d L p N₀ hp hN₀ hd_above hwin

end OMA.R_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic_R1_H2_R1
