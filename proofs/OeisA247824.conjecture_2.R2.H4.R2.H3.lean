import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2

/-!
# Relative prime counts in four short intervals

The interval certificates and their assembly are due to @xor2k (PR 29941).
This proof uses Mathlib's factorial coprimality criterion for their sieve.
-/
-- Credit: @gearashi

namespace OMA_A247824_PrimeWindows

def productTree : ℕ → ℕ → ℕ → ℕ
  | 0, first, len => first.ascFactorial len
  | fuel+1, first, len => if len = 0 then 1 else if len = 1 then first else
      productTree fuel first (len/2) * productTree fuel (first+len/2) (len-len/2)

theorem productTree_eq (fuel first len : ℕ) :
    productTree fuel first len = first.ascFactorial len := by
  induction fuel generalizing first len with
  | zero => rfl
  | succ f ih =>
    simp only [productTree]
    split_ifs with h₀ h₁
    · simp [h₀]
    · simp [h₁, Nat.ascFactorial_succ]
    · rw [ih, ih, Nat.ascFactorial_mul_ascFactorial]
      congr 1
      omega

def code (F s k : ℕ) : ℕ := if 2 ≤ s ∧ s < k ∧ k < (s+1)*(s+1) then
  (if Nat.gcd k F = 1 then 1 else 0) else 2

theorem code_one (f s k : ℕ) (h : code (productTree f 1 s) s k = 1) : k.Prime := by
  rw [productTree_eq, Nat.one_ascFactorial] at h
  unfold code at h
  split_ifs at h with hr hg <;> try omega
  have hk := (Nat.coprime_factorial_iff (m := k) (by omega)).mp hg
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (by omega) hn
  nlinarith [Nat.mul_self_le_mul_self (Nat.succ_le_of_lt hk)]

theorem code_zero (f s k : ℕ) (h : code (productTree f 1 s) s k = 0) : ¬ k.Prime := by
  rw [productTree_eq, Nat.one_ascFactorial] at h
  unfold code at h
  split_ifs at h with hr hg
  exact fun hp => hg (hp.coprime_factorial_of_lt hr.2.1)

def cntO (F s a : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | l+1 => (cntO F s a l).bind fun c =>
      if code F s (a+l) = 1 then some (c+1) else if code F s (a+l) = 0 then some c else none

theorem cntO_spec (f s a : ℕ) : ∀ l c, cntO (productTree f 1 s) s a l = some c →
    Nat.count (fun i => (a+i).Prime) l = c := by
  intro l
  induction l with
  | zero => intro c h; simp [cntO] at h; subst h; simp
  | succ l ih =>
    intro c h
    simp only [cntO] at h
    cases hc : cntO (productTree f 1 s) s a l with
    | none => rw [hc] at h; simp at h
    | some c0 =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      rw [Nat.count_succ, ih c0 hc]
      split_ifs at h with h1 h2
      · simp at h; rw [if_pos (code_one f s _ h1)]; omega
      · simp at h; rw [if_neg (code_zero f s _ h2)]; omega

def chain (F s a base : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (b,d)::rest => decide (a ≤ b) && decide (base ≤ d) &&
      decide (cntO F s (a+1) (b-a) = some (d-base)) && chain F s b d rest

theorem chain_spec (f s a0 : ℕ) : ∀ L a base, chain (productTree f 1 s) s a base L = true →
    Nat.primeCounting a = Nat.primeCounting a0 + base →
    ∀ t ∈ L, Nat.primeCounting t.1 = Nat.primeCounting a0 + t.2 := by
  intro L
  induction L with
  | nil => intro a base _ _ t ht; simp at ht
  | cons hd rest ih =>
    obtain ⟨b, d⟩ := hd
    intro a base h ha
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hab, hbd⟩, hc⟩, hr⟩ := h
    have hb : Nat.primeCounting b = Nat.primeCounting a0 + d := by
      have := cntO_spec f s (a+1) (b-a) _ hc
      rw [Nat.primeCounting, Nat.primeCounting', show b + 1 = (a+1) + (b-a) by omega,
        Nat.count_add, this]
      rw [Nat.primeCounting, Nat.primeCounting'] at ha
      omega
    intro t ht
    rcases List.mem_cons.mp ht with e | e
    · subst e; exact hb
    · exact ih b d hr hb t e

end OMA_A247824_PrimeWindows

open OMA_A247824_PrimeWindows

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R2.H3 := by
  unfold OMA.R_OeisA247824_conjecture_2_R2_H4_R2.H3
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact chain_spec 20 9710 94085731 _ 94085731 0 (by decide +kernel) (Nat.add_zero _).symm
  · exact chain_spec 20 24300 590237761 _ 590237761 0 (by decide +kernel) (Nat.add_zero _).symm
  · exact chain_spec 20 102110 10425579253 _ 10425579253 0 (by decide +kernel) (Nat.add_zero _).symm
  · exact chain_spec 20 2 28006150079 _ 28006150079 0 (by decide +kernel) (Nat.add_zero _).symm
