import OMAStatements.S_oeis_a400868
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic

-- Original formal disproof credit @simondev-yt-bot.
-- A ranked deal projects to a 20-round cycle after a finite lead-in.

namespace OA400868

open OMA.S_oeis_a400868

def cmap (c : ℕ → ℕ) (s : Position) : Position :=
  (s.1.map c, s.2.map c)

private def strict : Position → Bool
  | (a :: _, b :: _) => decide (a ≠ b)
  | _ => false

/-- Check that each of the first `length` rounds has two distinct front categories. -/
def traceOK : ℕ → Position → Bool
  | 0, _ => true
  | length + 1, s => strict s && traceOK length (move s)

private theorem category_step {c : ℕ → ℕ} (hc : Monotone c) {s : Position}
    (hs : strict (cmap c s) = true) :
    live s = true ∧ cmap c (move s) = move (cmap c s) := by
  obtain ⟨xs, ys⟩ := s
  cases xs with
  | nil => simp [cmap, strict] at hs
  | cons a as =>
    cases ys with
    | nil => simp [cmap, strict] at hs
    | cons b bs =>
      have hne : c a ≠ c b := by simpa [cmap, strict] using hs
      have hcompare : c b < c a ↔ b < a :=
        ⟨fun h => lt_of_not_ge (fun hba => (not_lt_of_ge (hc hba)) h),
          fun h => lt_of_le_of_ne (hc h.le) hne.symm⟩
      by_cases h : b < a <;> simp [live, cmap, move, hcompare, h]

private theorem after_add (k t : ℕ) (s : Position) :
    after (k + t) s = after t (after k s) := by
  induction k generalizing s with
  | zero => simp [after]
  | succ k ih =>
    simpa only [Nat.succ_add, after] using ih (move s)

private theorem trace_transport {c : ℕ → ℕ} (hc : Monotone c)
    (k : ℕ) (s : Position) (hs : traceOK k (cmap c s) = true) :
    cmap c (after k s) = after k (cmap c s) ∧
    ∀ t < k, live (after t s) = true := by
  induction k generalizing s with
  | zero => simp [after]
  | succ k ih =>
    have hparts : strict (cmap c s) = true ∧
        traceOK k (move (cmap c s)) = true := by simpa [traceOK] using hs
    obtain ⟨hcurrent, hmove⟩ := category_step hc hparts.1
    have hnext : traceOK k (cmap c (move s)) = true := hmove.symm ▸ hparts.2
    obtain ⟨hlast, hlive⟩ := ih (move s) hnext
    refine ⟨?_, ?_⟩
    · simpa only [after, hmove] using hlast
    · intro t ht
      cases t with
      | zero => exact hcurrent
      | succ t => exact hlive t (Nat.lt_of_succ_lt_succ ht)

/-- A finite strict category prefix leading to a strict category cycle
certifies that the original ranked deal is endless. -/
theorem endless_of_category_certificate {c : ℕ → ℕ} (hc : Monotone c) {s : Position}
    {start period : ℕ} (hperiod : 0 < period)
    (hstart : traceOK start (cmap c s) = true)
    (hcycle : traceOK period (after start (cmap c s)) = true)
    (hreturn : after period (after start (cmap c s)) = after start (cmap c s)) :
    endless s := by
  have loop : ∀ t (p : Position), cmap c p = after start (cmap c s) →
      live (after t p) = true := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro p hp
      have hcert : traceOK period (cmap c p) = true := by rwa [hp]
      obtain ⟨hmap, hlive⟩ := trace_transport hc period p hcert
      by_cases ht : t < period
      · exact hlive t ht
      · rw [show t = period + (t - period) by omega, after_add]
        apply ih (t - period) (by omega)
        rw [hmap, hp, hreturn]
  obtain ⟨hmap, hlive⟩ := trace_transport hc start s hstart
  intro t
  by_cases ht : t < start
  · exact hlive t ht
  · rw [show t = start + (t - start) by omega, after_add]
    exact loop (t - start) (after start s) hmap

private def category (r : ℕ) : ℕ :=
  (({6, 19, 50, 86, 99, 120, 126} : Finset ℕ).filter (· < r)).card

private theorem category_mono : Monotone category := by
  intro a b hab
  apply Finset.card_le_card
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.trans_le hab⟩

private def deal : Position :=
  ([24, 54, 25, 89, 56, 105, 2, 10, 27, 11, 29, 60, 30, 91, 62, 108, 3, 12, 32, 13, 34, 66, 35, 93,
    68, 111, 4, 14, 37, 15, 39, 72, 40, 95, 74, 114, 5, 16, 42, 17, 44, 78, 45, 97, 80, 117, 6, 18,
    47, 19, 49, 84, 50, 99, 86, 120, 7, 100, 20, 127, 87, 101, 102, 128],
   [53, 88, 55, 103, 104, 121, 26, 57, 58, 28, 59, 90, 61, 106, 107, 122, 31, 63, 64, 33, 65, 92, 67,
    109, 110, 123, 36, 69, 70, 38, 71, 94, 73, 112, 113, 124, 41, 75, 76, 43, 77, 96, 79, 115, 116,
    125, 46, 81, 82, 48, 83, 98, 85, 118, 119, 126, 1, 21, 8, 51, 22, 52, 9, 23])

private theorem deal_ordinary : ordinary 128 deal := by
  unfold ordinary
  decide +kernel

private theorem start_trace : traceOK 56 (cmap category deal) = true := by decide +kernel
private theorem period_trace : traceOK 20 (after 56 (cmap category deal)) = true := by decide +kernel

private theorem period_returns :
    after 20 (after 56 (cmap category deal)) = after 56 (cmap category deal) := by
  decide +kernel

private theorem counterexample : ¬ (type_of% @OMA.S_oeis_a400868.main) := by
  intro h
  have hEnds := (h 128 (by decide)).2 ⟨7, by decide⟩
  exact hEnds ⟨deal, deal_ordinary,
    endless_of_category_certificate category_mono (start := 56) (period := 20) (by decide)
      start_trace period_trace period_returns⟩

end OA400868

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a400868.main) := OA400868.counterexample
