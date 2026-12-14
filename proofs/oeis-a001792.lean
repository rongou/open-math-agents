import OMAStatements.S_oeis_a001792

-- Creighton Dement and Paul Barry, OEIS A001792/A098156; statement @connoranderson.
-- First proof credit @ivillar (incumbent 44b69f59f6ba045dca4653494c9e3d1839a92202).
-- Pascal transform (as in our A001700) and a two-step difference, not alternating moments.
open Finset OMA.S_oeis_a001792

private def B (n : ℕ) (f : ℕ → ℕ) := ∑ k ∈ range (n+1), n.choose k*f k

private theorem pascal (n : ℕ) (f : ℕ → ℕ) :
    B (n+1) f=B n f+B n (fun k=>f (k+1)) := by
  simpa [B, Nat.add_assoc] using Finset.sum_choose_succ_mul (fun k _ => f k) n

private theorem ba (n : ℕ) (f g : ℕ → ℕ) :
    B n (fun k=>f k+g k)=B n f+B n g := by simp [B,mul_add,sum_add_distrib]

private def d (k : ℕ) := if k%2=0 then 1 else 2

private theorem ws (k : ℕ) : interleaved (k+2)=interleaved k+d k := by
  unfold interleaved d
  rw [show (k+2)%2=k%2 by omega]
  split <;> omega

private theorem ds (k : ℕ) : d k+d (k+1)=3 := by
  unfold d
  split_ifs <;> omega

private theorem bd (n : ℕ) : B (n+1) d=3*2^n := by
  rw [pascal,← ba]
  simp [B,ds,← sum_mul,Nat.sum_range_choose,mul_comm]

private theorem recB (n : ℕ) : B (n+2) interleaved =
    2*B (n+1) interleaved+B n d := by
  rw [pascal (n+1),pascal n (fun k=>interleaved (k+1)),pascal n interleaved]
  simp_rw [show ∀ k : ℕ, interleaved (k+1+1)=interleaved k+d k from ws,ba]
  ring

private theorem closed (n : ℕ) : B (n+3) interleaved=(3*n+13)*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [recB (n+2),ih,bd (n+1),pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a001792.main := by
  intro n
  rcases n with _|_|k
  · decide
  · decide
  · change preceding (k+2)+B (k+3) interleaved=2*a (k+2)
    rw [closed]
    simp [preceding,a,pow_succ]
    ring
