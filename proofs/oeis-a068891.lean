import OMAStatements.S_oeis_a068891
import Mathlib

namespace OMA.A068891Sol
open OMA.S_oeis_a068891

lemma mod_fact : ∀ c < 1000,
    ¬ ((c ^ 10 % 1000) / 100 % 10 % 2 ≠ (c ^ 10 % 1000) / 10 % 10 % 2 ∧
      (c ^ 10 % 1000) / 10 % 10 % 2 ≠ (c ^ 10 % 1000) % 10 % 2) := by
  decide +kernel

lemma no_alt (L : List ℕ) (b : ℕ) (hb : 1 < b) :
    ¬ alternatingParity (L ++ decimalDigits (b ^ 10)) := by
  intro h
  unfold alternatingParity at h
  have h2 := h.right_of_append
  set v := b ^ 10 with hv
  have hv1 : 1000 ≤ v := by
    have : 2 ^ 10 ≤ b ^ 10 := Nat.pow_le_pow_left hb 10
    omega
  unfold decimalDigits at h2
  rw [(Nat.digits_def' (by norm_num) (by omega)), (Nat.digits_def' (by norm_num) (by omega)), (Nat.digits_def' (by norm_num) (by omega))] at h2
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h2
  have h3 := h2.right_of_append
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at h3
  have key := mod_fact (b % 1000) (Nat.mod_lt _ (by norm_num))
  rw [← Nat.pow_mod] at key
  apply key
  rw [← hv]
  have a1 : v % 1000 / 100 % 10 = v / 10 / 10 % 10 := by omega
  have a2 : v % 1000 / 10 % 10 = v / 10 % 10 := by omega
  have a3 : v % 1000 % 10 = v % 10 := by omega
  rw [a1, a2, a3]
  exact h3

lemma next_none (previous : List ℕ) : nextTerm 10 previous = none := by
  unfold nextTerm
  rw [dif_neg]
  rintro ⟨b, hb1, hb2⟩
  exact no_alt _ b hb1 hb2

lemma init_none : ∀ n, initialTerms (n + 10) = none := by
  intro n
  induction n with
  | zero =>
    show (initialTerms 9).bind _ = none
    cases initialTerms 9 with
    | none => rfl
    | some l => simp [next_none]
  | succ k ih =>
    show (initialTerms (k + 10)).bind _ = none
    rw [ih]; rfl

end OMA.A068891Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a068891.main := by
  apply (Set.finite_lt_nat 10).subset
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  by_contra hc
  push_neg at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  unfold OMA.S_oeis_a068891.a at hn
  rw [OMA.A068891Sol.init_none] at hn
  simp at hn
