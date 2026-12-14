import OMAStatements.S_oeis_a088614
import Mathlib

namespace OddDecimalNonmembers
open OMA.S_oeis_a088614

private def admissible (l : List ℕ) (k : ℕ) : Prop :=
  k ∉ l ∧ (if l.length % 2 = 0 then k.Prime else (1 < k ∧ ¬ k.Prime)) ∧
    (conc (l ++ [k])).Prime

/-- Appending a multiple of five greater than five cannot produce a prime. -/
lemma next_ne (l : List ℕ) {m : ℕ} (hm : 5 < m) (hdiv : 5 ∣ m) : next l ≠ m := by
  intro heq
  by_cases hs : {k | admissible l k}.Nonempty
  · have h : admissible l m := heq ▸ Nat.sInf_mem hs
    have hp := h.2.2
    simp [conc, List.foldl_append] at hp
    have hlen : 0 < (Nat.digits 10 m).length :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega : m ≠ 0))
    have hpow := (by decide : 5 ∣ 10).trans (dvd_pow_self 10 hlen.ne')
    rcases (Nat.dvd_prime hp).mp (dvd_add (dvd_mul_of_dvd_right hpow (conc l)) hdiv) with h | h <;> omega
  · have hzero : next l = 0 := by
      change sInf {k | admissible l k} = 0
      simp [Set.not_nonempty_iff_eq_empty.mp hs]
    omega

lemma not_in_list {m : ℕ} (hm : 5 < m) (hdiv : 5 ∣ m) (n : ℕ) : m ∉ seqList n := by
  induction n with
  | zero => simp [seqList]
  | succ n ih => simpa [seqList,ih] using (next_ne (seqList n) hm hdiv).symm

lemma term_ne {m : ℕ} (hm : 5 < m) (hdiv : 5 ∣ m) (n : ℕ) : a n ≠ m := by
  unfold a List.getD
  cases h : (seqList n)[n-1]? with
  | none => simp; omega
  | some v =>
    simp only [Option.getD_some]
    intro he
    exact not_in_list hm hdiv n (he ▸ List.mem_of_getElem? h)

end OddDecimalNonmembers

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088614.main) := by
  intro h
  have hf := (h 15 ⟨7, rfl⟩).mp (by
    rintro ⟨n,hn,he⟩
    exact OddDecimalNonmembers.term_ne (by decide) ⟨3, rfl⟩ n he)
  omega
