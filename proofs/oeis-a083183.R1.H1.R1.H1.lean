import OMAReductions.R_oeis_a083183_R1_H1_R1
import Mathlib

/-! Modular certificate for the three innermost blocks of A083183.
The outer digits give one translation modulo 1001. Their length determines a
power of ten, of period six modulo 1001. The eight possible cores cover every
translation in all six phases. The center contributes the same term in all eight. -/

namespace A083183Sieve

private def digits (bits : List Bool) : List ℕ :=
  bits.flatMap (fun b => if b then [2,3] else [3,2])

private def tailBits (i : Fin 8) : List Bool :=
  [i.val.testBit 2, i.val.testBit 1, i.val.testBit 0]

private def core (i : Fin 8) : ℕ :=
  let inner := digits (tailBits i)
  Nat.ofDigits 10 (inner ++ [0] ++ inner.reverse)

private theorem digits_len (i : Fin 8) : (digits (tailBits i)).length = 6 := by
  fin_cases i <;> decide

private theorem table (j : Fin 6) (r : Fin 1001) :
    ∃ i : Fin 8, (r.val + 10^j.val * (core i % 1001)).Coprime 1001 := by
  revert r
  fin_cases j <;> decide +kernel

private theorem pow_period (n : ℕ) : 10^n ≡ 10^(n%6) [MOD 1001] := by
  conv_lhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul]
  have h : 10^6 ≡ 1 [MOD 1001] := by decide
  simpa using (Nat.ModEq.refl (10^(n%6))).mul (h.pow (n/6))

private theorem sandwich (outer : List ℕ) (c : ℕ) (i : Fin 8) :
    let inner := digits (tailBits i)
    Nat.ofDigits 10 ((outer ++ inner) ++ [c] ++ (outer ++ inner).reverse) =
    (Nat.ofDigits 10 outer + 10^outer.length * (10^6*c + 10^13*Nat.ofDigits 10 outer.reverse)) +
    10^outer.length * core i := by
  dsimp only
  simp only [core, Nat.ofDigits_append, List.reverse_append, List.length_append,
    List.length_singleton, List.length_reverse, digits_len, Nat.ofDigits_singleton]
  ring

theorem completion (frontBits : List Bool) (d c : ℕ) :
    ∃ w : List Bool, w.length = 3 ∧
      let half := d :: digits (frontBits ++ w)
      (Nat.ofDigits 10 (half ++ [c] ++ half.reverse)).Coprime 1001 := by
  let outer := d :: digits frontBits
  let offset := Nat.ofDigits 10 outer + 10^outer.length * (10^6*c + 10^13*Nat.ofDigits 10 outer.reverse)
  obtain ⟨i, good⟩ := table ⟨outer.length%6, Nat.mod_lt _ (by decide)⟩
    ⟨offset%1001, Nat.mod_lt _ (by decide)⟩
  refine ⟨tailBits i, rfl, ?_⟩
  change (Nat.ofDigits 10 ((d :: digits (frontBits ++ tailBits i)) ++ [c] ++ _)).Coprime 1001
  have app : d :: digits (frontBits ++ tailBits i) = outer ++ digits (tailBits i) := by
    simp [outer,digits]
  rw [app, sandwich]
  change (offset + 10^outer.length * core i).Coprime 1001
  have congr : offset + 10^outer.length * core i ≡
      offset%1001 + 10^(outer.length%6) * (core i%1001) [MOD 1001] :=
    (Nat.mod_modEq _ _).symm.add ((pow_period _).mul (Nat.mod_modEq _ _).symm)
  exact congr.gcd_eq.trans good

end A083183Sieve

theorem OMA.solution : OMA.R_oeis_a083183_R1_H1_R1.H1 := A083183Sieve.completion
