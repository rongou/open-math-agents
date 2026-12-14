import OMAReductions.R_oeis_a084030_R1_H1_R1_H1_R1

/-!
Witnesses are digit lists, least significant digit first: a 6-digit tail `y` (digit sum `s`, `y` running
through the progression that makes the number divisible by `n`), then zeros, `k` ones and a leading digit `d`.
The kernel builds them and checks every condition; `Nat.digits_ofDigits` turns the lists back into numbers.
-/

open Nat

def E : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, y => y % 10 :: E f (y / 10)

def A (n s w : ℕ) (T : List ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | f + 1, y, c + 1 =>
    if (E w y).sum = s then (E w y ++ T) :: A n s w T f (y + n) c else A n s w T f (y + n) (c + 1)
  | _, _, _ => []

def G (n w : ℕ) : List ℕ → ℕ → List (List ℕ)
  | [], _ => []
  | d :: D, c =>
    let k := if 7 < n then n - (d + 27) else 0
    let T := .replicate (n - (w + 1) - k) 0 ++ .replicate k 1 ++ [d]
    let l := A n (n - (d + k)) w T (10 ^ w / n + 1) ((n - ofDigits 10 T * 10 ^ w % n) % n) c
    l ++ G n w D (c - l.length)

def W (n : ℕ) := G n (min (n - 1) 6) (.range' 1 9) n

def ok (n : ℕ) (l : List (List ℕ)) : Bool :=
  n ≤ l.length && l.all (fun L => L.all (· < 10) && L.getLast? != some 0 && L.length == n && L.sum == n &&
    ofDigits 10 L % n == 0) && decide ((l.map (ofDigits 10)).IsChain (· < ·))

theorem c : ∀ n < 131, 116 ≤ n → ok n (W n) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a084030_R1_H1_R1_H1_R1.H4 := by
  intro n h3 h
  have := c n (by omega) h3
  generalize W n = l at this
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, bne_iff_ne] at this
  refine ⟨(l.map (ofDigits 10)).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (List.isChain_iff_pairwise.mp this.2).nodup, List.length_map]; exact this.1.1
  · simp only [List.mem_toFinset, List.mem_map]
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this.1.2 L hL
    rw [digits_ofDigits 10 (by omega) L h1 fun h => by simpa [List.getLast?_eq_some_getLast h] using h2]
    exact ⟨dvd_of_mod_eq_zero h5, h3, h4⟩
