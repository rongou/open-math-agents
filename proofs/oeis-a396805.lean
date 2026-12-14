import OMAStatements.S_oeis_a396805
import Mathlib.Algebra.BigOperators.ModEq

/-! Volkopat's disproof in #23582 identifies degree 23. Under the conjecture the
truncated input has coefficients 0,1,…,22 modulo 5. For the resulting series g(x) = x exp(x), the normalized
coefficients of its k-th divided power are choose(n,k) k^(n-k). We check this
formula, five iterations of composition, and their exponential through degree 22
using the defining recurrences in the prime field. -/
namespace A396805
open OMA.S_oeis_a396805

private def divided (k n : ℕ) : ZMod 5 :=
  (Nat.fast_choose n k : ZMod 5) * (k : ZMod 5) ^ (n - k)

/-- Each row lists the coefficients of a compositional iterate from degree
zero to degree 22. All six rows have a leading zero, omitted in decimal. -/
private def iterated (k n : ℕ) : ZMod 5 :=
  let rows : Array ℕ := #[
    1000000000000000000000, 1234012340123401234012,
    1432020410413403002014, 1103034040403102203014,
    1341044310121104121011, 1000000000000000000003]
  ((rows[k]! / 10 ^ (22 - n)) % 10 : ℕ)

private def exponential (n : ℕ) : ZMod 5 := if n = 22 then 4 else 1

private theorem divided_base : ∀ n : Fin 23,
    divided 0 n = if n.val = 0 then 1 else 0 := by decide +kernel

private theorem divided_zero : ∀ k : Fin 22, divided (k.val + 1) 0 = 0 := by decide +kernel

private theorem divided_step : ∀ k n : Fin 22, divided (k.val + 1) (n.val + 1) =
    ∑ j ∈ Finset.range (n.val + 1), (Nat.fast_choose n.val j : ZMod 5) * (j + 1) * divided k (n.val - j) := by
  decide +kernel

private theorem iteration_base : ∀ n : Fin 23,
    iterated 0 n = if n.val = 1 then 1 else 0 := by decide +kernel

private theorem iteration_step : ∀ k : Fin 5, ∀ n : Fin 23,
    iterated (k.val + 1) n = ∑ j ∈ Finset.range (n.val + 1), iterated k j * divided j n := by
  decide +kernel

private theorem exponential_step : ∀ n : Fin 22, exponential (n.val + 1) =
    ∑ j : Fin (n.val + 1), (Nat.fast_choose n.val j.val : ZMod 5) *
      iterated 5 (j.val + 1) * exponential (n.val - j.val) := by decide +kernel

private theorem evaluate (G : ℕ → ℤ) (hG : ∀ n < 23, (G n : ZMod 5) = n) :
    (egfExp (egfIter G 5) 22 : ZMod 5) = 4 := by
  have hd (k : ℕ) (hk : k < 23) (n : ℕ) (hn : n < 23) :
      (egfDivPow G k n : ZMod 5) = divided k n := by
    induction k generalizing n with
    | zero =>
      rw [egfDivPow, divided_base ⟨n, hn⟩]
      split <;> simp_all
    | succ k ih =>
      cases n with
      | zero => simpa [egfDivPow] using (divided_zero ⟨k, by omega⟩).symm
      | succ n =>
        rw [egfDivPow, divided_step ⟨k, by omega⟩ ⟨n, by omega⟩]
        push_cast
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [hG (j + 1) (by omega), ih (by omega) (n - j) (by omega), Nat.choose_eq_fast_choose]
        simp
  have hi (k : ℕ) (hk : k ≤ 5) (n : ℕ) (hn : n < 23) :
      (egfIter G k n : ZMod 5) = iterated k n := by
    induction k generalizing n with
    | zero =>
      rw [egfIter, iteration_base ⟨n, hn⟩]
      split <;> simp_all
    | succ k ih =>
      rw [egfIter, egfComp, iteration_step ⟨k, by omega⟩ ⟨n, hn⟩]
      push_cast
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      rw [ih (by omega) j (by omega), hd j (by omega) n hn]
  have he (n : ℕ) (hn : n < 23) :
      (egfExp (egfIter G 5) n : ZMod 5) = exponential n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [egfExp]; decide
      | succ n =>
        rw [egfExp, exponential_step ⟨n, by omega⟩]
        push_cast
        apply Finset.sum_congr rfl
        intro j _
        rw [hi 5 (by omega) (j.val + 1) (by omega), ih (n - j.val) (by omega) (by omega),
          Nat.choose_eq_fast_choose]
  exact (he 22 (by decide)).trans (by decide)

end A396805

open A396805 OMA.S_oeis_a396805

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396805.main) := by
  intro h
  have residue (n : ℕ) : (a n : ZMod 5) = (n : ZMod 5) := by
    cases n with
    | zero => rw [a]; decide
    | succ n => exact (ZMod.intCast_eq_intCast_iff ..).mpr (h _ (by omega))
  have bad := residue 23
  rw [a] at bad
  push_cast at bad
  rw [evaluate _ (fun n hn => by simpa [hn] using residue n)] at bad
  exact absurd bad (by decide)
