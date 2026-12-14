import OMAReductions.R_oeis_a195378_R1

open OMA.S_oeis_a195378

namespace OMA.PandigitalWindow

def allDigits (n : ℕ) : Bool :=
  (List.range 10).all (fun d => (Nat.digits 10 n).contains d)

def window : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, a, b => allDigits a && window k b (a + b)

lemma window_sound (k n : ℕ)
    (h : window k (Nat.fib n) (Nat.fib (n + 1)) = true) :
    ∀ i < k, IsPandigital (Nat.fib (n + i)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa [allDigits, IsPandigital] using first
    | succ i =>
      have next := ih (n + 1) (by simpa only [Nat.fib_add_two] using rest) i (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using next

end OMA.PandigitalWindow

open OMA.PandigitalWindow in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a195378_R1.H2 := by
  intro n hn hmax
  have check : window 4715 (Nat.fib 286) (Nat.fib 287) = true := by decide
  obtain ⟨i, rfl⟩ : ∃ i, n = 286 + i := ⟨n - 286, by omega⟩
  exact window_sound 4715 286 check i (by omega)
