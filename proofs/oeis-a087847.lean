import OMAStatements.S_oeis_a087847
import Mathlib

namespace OMA.S_oeis_a087847.Aux
open OMA.S_oeis_a087847

def T : List ℕ := [1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16]
def g (n : ℕ) : ℕ := T.getD n 0

def F (n : ℕ) : ℕ :=
    (if _hx : Int.natAbs ((n : ℤ) - (g (n - 1) : ℤ)) < n then
        g (Int.natAbs ((n : ℤ) - (g (n - 1) : ℤ))) else 0) +
    (if _hy : Int.natAbs ((n : ℤ) - (g (n - 4) : ℤ)) < n then
      (if _hy2 : g (Int.natAbs ((n : ℤ) - (g (n - 4) : ℤ))) < n then
        (if _hy3 : g (g (Int.natAbs ((n : ℤ) - (g (n - 4) : ℤ)))) < n then
          g (g (g (Int.natAbs ((n : ℤ) - (g (n - 4) : ℤ))))) else 0)
       else 0)
     else 0)

lemma chk : ∀ n < 110, 5 ≤ n → g n = F n := by decide

lemma step (n : ℕ) (h5 : ¬ n < 5) (IH : ∀ m < n, a m = g m) : a n = F n := by
  rw [a, dif_neg h5]
  rw [IH (n-1) (by omega), IH (n-4) (by omega)]
  unfold F
  congr 1
  · split_ifs with h
    · exact IH _ h
    · rfl
  · generalize hy : Int.natAbs ((n : ℤ) - (g (n - 4) : ℤ)) = y
    by_cases h1 : y < n
    · have e1 := IH y h1
      simp only [dif_pos h1, e1]
      by_cases h2 : g y < n
      · have e2 := IH _ h2
        simp only [dif_pos h2, e2]
        by_cases h3 : g (g y) < n
        · simp only [dif_pos h3, IH _ h3]
        · simp only [dif_neg h3]
      · simp only [dif_neg h2]
    · simp only [dif_neg h1]


lemma all (n : ℕ) (hn : n < 110) : a n = g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h5 : n < 5
    · rw [a, dif_pos h5]
      interval_cases n <;> rfl
    · rw [step n h5 (fun m hm => ih m hm (by omega))]
      exact (chk n hn (by omega)).symm

theorem sol : IsLeast {n : ℕ | 3 < n ∧ a n ≠ A002024 (n - 3)} 109 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [all 109 (by norm_num)]
    decide +kernel
  · rintro n ⟨h3, hn⟩
    by_contra hlt
    simp only [not_le] at hlt
    apply hn
    rw [all n (by omega)]
    revert h3
    have : n < 109 := hlt
    clear hn hlt
    interval_cases n <;> intro h3x <;> first | omega | decide +kernel

end OMA.S_oeis_a087847.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a087847.main := OMA.S_oeis_a087847.Aux.sol
