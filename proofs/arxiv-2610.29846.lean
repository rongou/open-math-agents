import OMAStatements.S_arxiv_2610_29846
import Mathlib

/-!
# The prescribed interleaved pattern need not maximize the packing count

For `K = 8`, `m = 4`, `j = 2` the competitor `13472568` is admissible and is `(4, 2)`-packed by
more permutations of length 12 than the prescribed pattern `13572468`, the only pattern with
prefix `1357` and suffix `2468`; both counts are exact finite certificates checked by the
kernel.

Source of the Lean proof: the-omega-institute/trureturing, file
D5/S3/Combinatorics/Permutation/PackingMaximumRefutation.lean at commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: metadata header removed, and a final bridge to the statement (its packing count and
interleaved-ends predicate are identified with the source definitions).
-/

namespace OMA.P_arxiv_2610_29846

/-- Zero-based one-line entries, with an irrelevant default outside the word. -/
def q1 {n : ℕ} (w : Fin n → Fin n) (i : ℕ) : ℕ :=
  (List.ofFn fun k => (w k).val).getD i 0

/-- Each prescribed window position lies in the exact source permutation length. -/
def q2 (K m j : ℕ) (t : Fin j) (a : Fin K) :
    Fin (K + (j - 1) * (K - m)) :=
  ⟨t.val * (K - m) + a.val, by
    have ht : t.val ≤ j - 1 := by omega
    have hm := Nat.mul_le_mul_right (K - m) ht
    omega⟩

/-- All strict comparisons in all regularly prescribed windows; extras are allowed. -/
def q3 {K : ℕ} (p : Fin K → Fin K) (m j : ℕ)
    (w : Fin (K + (j - 1) * (K - m)) → Fin (K + (j - 1) * (K - m))) : Prop :=
  ∀ t : Fin j, ∀ a b : Fin K,
    (w (q2 K m j t a) < w (q2 K m j t b) ↔ p a < p b)

/-- Actual permutations, without a quotient or an occurrence-avoidance condition. -/
def q4 {K : ℕ} (p : Fin K → Fin K) (m j : ℕ) :=
  {w : Equiv.Perm (Fin (K + (j - 1) * (K - m))) // q3 p m j w}

/-- The original packing cardinality. -/
noncomputable def q5 {K : ℕ} (p : Fin K → Fin K) (m j : ℕ) : ℕ :=
  Nat.card (q4 p m j)

/-- The prescribed odd prefix and even suffix; the middle is unrestricted. -/
def q6 {K : ℕ} (p : Fin K → Fin K) (m : ℕ) : Prop :=
  (∀ a : Fin m, q1 p a.val = 2 * a.val) ∧
  (∀ a : Fin m, q1 p (K - m + a.val) = 2 * a.val + 1)

/-- The competitor 13472568, with values shifted down by one. -/
def q7 : Fin 8 → Fin 8 := ![0, 2, 3, 6, 1, 4, 5, 7]

/-- The prescribed pattern 13572468, with values shifted down by one. -/
def q8 : Fin 8 → Fin 8 := ![0, 2, 4, 6, 1, 3, 5, 7]

private def q9 : Finset (Fin 12 → Fin 12) :=
  {![0, 2, 3, 7, 1, 5, 6, 10, 4, 8, 9, 11],
   ![0, 2, 3, 8, 1, 5, 6, 10, 4, 7, 9, 11],
   ![0, 2, 3, 9, 1, 5, 6, 10, 4, 7, 8, 11],
   ![0, 2, 4, 7, 1, 5, 6, 10, 3, 8, 9, 11],
   ![0, 2, 4, 8, 1, 5, 6, 10, 3, 7, 9, 11],
   ![0, 2, 4, 9, 1, 5, 6, 10, 3, 7, 8, 11],
   ![0, 3, 4, 7, 1, 5, 6, 10, 2, 8, 9, 11],
   ![0, 3, 4, 8, 1, 5, 6, 10, 2, 7, 9, 11],
   ![0, 3, 4, 9, 1, 5, 6, 10, 2, 7, 8, 11]}

private lemma q10 (w : Fin 12 → Fin 12)
    (hi : Function.Injective w)
    (h0 : w 0 < w 4)
    (h1 : w 4 < w 1)
    (h2 : w 1 < w 2)
    (h3 : w 2 < w 5)
    (h4 : w 5 < w 6)
    (h5 : w 6 < w 3)
    (h6 : w 3 < w 7)
    (h7 : w 4 < w 8)
    (h8 : w 8 < w 5)
    (h9 : w 5 < w 6)
    (h10 : w 6 < w 9)
    (h11 : w 9 < w 10)
    (h12 : w 10 < w 7)
    (h13 : w 7 < w 11)
    : w ∈ q9 := by
  have ne1_8 : (w 1).val ≠ (w 8).val := by
    intro he; exact absurd (hi (Fin.ext he)) (by decide)
  have ne2_8 : (w 2).val ≠ (w 8).val := by
    intro he; exact absurd (hi (Fin.ext he)) (by decide)
  have ne3_9 : (w 3).val ≠ (w 9).val := by
    intro he; exact absurd (hi (Fin.ext he)) (by decide)
  have ne3_10 : (w 3).val ≠ (w 10).val := by
    intro he; exact absurd (hi (Fin.ext he)) (by decide)
  have fixed : (w 0).val = 0 ∧ (w 4).val = 1 ∧ (w 5).val = 5 ∧ (w 6).val = 6 ∧ (w 7).val = 10 ∧ (w 11).val = 11 := by omega
  have a : ((w 1).val = 2 ∧ (w 2).val = 3 ∧ (w 8).val = 4) ∨ ((w 1).val = 2 ∧ (w 2).val = 4 ∧ (w 8).val = 3) ∨ ((w 1).val = 3 ∧ (w 2).val = 4 ∧ (w 8).val = 2) := by omega
  have b : ((w 3).val = 7 ∧ (w 9).val = 8 ∧ (w 10).val = 9) ∨ ((w 3).val = 8 ∧ (w 9).val = 7 ∧ (w 10).val = 9) ∨ ((w 3).val = 9 ∧ (w 9).val = 7 ∧ (w 10).val = 8) := by omega
  rcases a with a | a | a <;> rcases b with b | b | b
  · have hw : w = ![0, 2, 3, 7, 1, 5, 6, 10, 4, 8, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 2, 3, 8, 1, 5, 6, 10, 4, 7, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 2, 3, 9, 1, 5, 6, 10, 4, 7, 8, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 2, 4, 7, 1, 5, 6, 10, 3, 8, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 2, 4, 8, 1, 5, 6, 10, 3, 7, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 2, 4, 9, 1, 5, 6, 10, 3, 7, 8, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 3, 4, 7, 1, 5, 6, 10, 2, 8, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 3, 4, 8, 1, 5, 6, 10, 2, 7, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 3, 4, 9, 1, 5, 6, 10, 2, 7, 8, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel

private def q11 : Finset (Fin 12 → Fin 12) :=
  {![0, 2, 5, 8, 1, 4, 7, 10, 3, 6, 9, 11],
   ![0, 2, 5, 9, 1, 4, 7, 10, 3, 6, 8, 11],
   ![0, 2, 6, 8, 1, 4, 7, 10, 3, 5, 9, 11],
   ![0, 2, 6, 9, 1, 4, 7, 10, 3, 5, 8, 11],
   ![0, 3, 5, 8, 1, 4, 7, 10, 2, 6, 9, 11],
   ![0, 3, 5, 9, 1, 4, 7, 10, 2, 6, 8, 11],
   ![0, 3, 6, 8, 1, 4, 7, 10, 2, 5, 9, 11],
   ![0, 3, 6, 9, 1, 4, 7, 10, 2, 5, 8, 11]}

private lemma q12 (w : Fin 12 → Fin 12)
    (hi : Function.Injective w)
    (h0 : w 0 < w 4)
    (h1 : w 4 < w 1)
    (h2 : w 1 < w 5)
    (h3 : w 5 < w 2)
    (h4 : w 2 < w 6)
    (h5 : w 6 < w 3)
    (h6 : w 3 < w 7)
    (h7 : w 4 < w 8)
    (h8 : w 8 < w 5)
    (h9 : w 5 < w 9)
    (h10 : w 9 < w 6)
    (h11 : w 6 < w 10)
    (h12 : w 10 < w 7)
    (h13 : w 7 < w 11)
    : w ∈ q11 := by
  have ne1_8 : (w 1).val ≠ (w 8).val := by
    intro he; exact absurd (hi (Fin.ext he)) (by decide)
  have ne2_9 : (w 2).val ≠ (w 9).val := by
    intro he; exact absurd (hi (Fin.ext he)) (by decide)
  have ne3_10 : (w 3).val ≠ (w 10).val := by
    intro he; exact absurd (hi (Fin.ext he)) (by decide)
  have fixed : (w 0).val = 0 ∧ (w 4).val = 1 ∧ (w 5).val = 4 ∧ (w 6).val = 7 ∧ (w 7).val = 10 ∧ (w 11).val = 11 := by omega
  have a : ((w 1).val = 2 ∧ (w 8).val = 3) ∨ ((w 1).val = 3 ∧ (w 8).val = 2) := by omega
  have b : ((w 2).val = 5 ∧ (w 9).val = 6) ∨ ((w 2).val = 6 ∧ (w 9).val = 5) := by omega
  have c : ((w 3).val = 8 ∧ (w 10).val = 9) ∨ ((w 3).val = 9 ∧ (w 10).val = 8) := by omega
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · have hw : w = ![0, 2, 5, 8, 1, 4, 7, 10, 3, 6, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 2, 5, 9, 1, 4, 7, 10, 3, 6, 8, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 2, 6, 8, 1, 4, 7, 10, 3, 5, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 2, 6, 9, 1, 4, 7, 10, 3, 5, 8, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 3, 5, 8, 1, 4, 7, 10, 2, 6, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 3, 5, 9, 1, 4, 7, 10, 2, 6, 8, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 3, 6, 8, 1, 4, 7, 10, 2, 5, 9, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel
  · have hw : w = ![0, 3, 6, 9, 1, 4, 7, 10, 2, 5, 8, 11] := by
      funext i
      apply Fin.ext
      fin_cases i <;> dsimp <;> omega
    rw [hw]
    decide +kernel

/-- Rank assignments and actual source permutations correspond in both directions. -/
noncomputable def q13 {K : ℕ} (p : Fin K → Fin K) (m j : ℕ) :
    q4 p m j ≃
      {w : Fin (K + (j - 1) * (K - m)) → Fin (K + (j - 1) * (K - m)) //
        Function.Injective w ∧ q3 p m j w} where
  toFun w := ⟨w.val, w.val.injective, w.property⟩
  invFun w := ⟨Equiv.ofBijective w.val (Finite.injective_iff_bijective.mp w.property.1),
    w.property.2⟩
  left_inv w := by apply Subtype.ext; apply Equiv.ext; intro i; rfl
  right_inv w := by apply Subtype.ext; rfl

/-- No labeling factor is introduced by the rank-assignment representation. -/
theorem q14 {K : ℕ} (m j : ℕ) (p : Fin K → Fin K) :
    q5 p m j = Nat.card
      {w : Fin (K + (j - 1) * (K - m)) → Fin (K + (j - 1) * (K - m)) //
        Function.Injective w ∧ q3 p m j w} :=
  Nat.card_congr (q13 p m j)

private lemma q15 (w : Fin 12 → Fin 12) :
    w ∈ q9 ↔ Function.Injective w ∧ q3 q7 4 2 w := by
  constructor
  · intro hw
    simp only [q9, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold q3 Function.Injective <;> decide +kernel
  · rintro ⟨hi, h⟩
    have h0 := (h 0 0 4).2 (by decide)
    change w 0 < w 4 at h0
    have h1 := (h 0 4 1).2 (by decide)
    change w 4 < w 1 at h1
    have h2 := (h 0 1 2).2 (by decide)
    change w 1 < w 2 at h2
    have h3 := (h 0 2 5).2 (by decide)
    change w 2 < w 5 at h3
    have h4 := (h 0 5 6).2 (by decide)
    change w 5 < w 6 at h4
    have h5 := (h 0 6 3).2 (by decide)
    change w 6 < w 3 at h5
    have h6 := (h 0 3 7).2 (by decide)
    change w 3 < w 7 at h6
    have h7 := (h 1 0 4).2 (by decide)
    change w 4 < w 8 at h7
    have h8 := (h 1 4 1).2 (by decide)
    change w 8 < w 5 at h8
    have h9 := (h 1 1 2).2 (by decide)
    change w 5 < w 6 at h9
    have h10 := (h 1 2 5).2 (by decide)
    change w 6 < w 9 at h10
    have h11 := (h 1 5 6).2 (by decide)
    change w 9 < w 10 at h11
    have h12 := (h 1 6 3).2 (by decide)
    change w 10 < w 7 at h12
    have h13 := (h 1 3 7).2 (by decide)
    change w 7 < w 11 at h13
    exact q10 w hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13

/-- The exact original packing count for 13472568. -/
theorem q16 : q5 q7 4 2 = 9 := by
  classical
  rw [q14, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype q9 q15]
  decide +kernel

private lemma q17 (w : Fin 12 → Fin 12) :
    w ∈ q11 ↔ Function.Injective w ∧ q3 q8 4 2 w := by
  constructor
  · intro hw
    simp only [q11, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold q3 Function.Injective <;> decide +kernel
  · rintro ⟨hi, h⟩
    have h0 := (h 0 0 4).2 (by decide)
    change w 0 < w 4 at h0
    have h1 := (h 0 4 1).2 (by decide)
    change w 4 < w 1 at h1
    have h2 := (h 0 1 5).2 (by decide)
    change w 1 < w 5 at h2
    have h3 := (h 0 5 2).2 (by decide)
    change w 5 < w 2 at h3
    have h4 := (h 0 2 6).2 (by decide)
    change w 2 < w 6 at h4
    have h5 := (h 0 6 3).2 (by decide)
    change w 6 < w 3 at h5
    have h6 := (h 0 3 7).2 (by decide)
    change w 3 < w 7 at h6
    have h7 := (h 1 0 4).2 (by decide)
    change w 4 < w 8 at h7
    have h8 := (h 1 4 1).2 (by decide)
    change w 8 < w 5 at h8
    have h9 := (h 1 1 5).2 (by decide)
    change w 5 < w 9 at h9
    have h10 := (h 1 5 2).2 (by decide)
    change w 9 < w 6 at h10
    have h11 := (h 1 2 6).2 (by decide)
    change w 6 < w 10 at h11
    have h12 := (h 1 6 3).2 (by decide)
    change w 10 < w 7 at h12
    have h13 := (h 1 3 7).2 (by decide)
    change w 7 < w 11 at h13
    exact q12 w hi h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13

/-- The exact original packing count for 13572468. -/
theorem q18 : q5 q8 4 2 = 8 := by
  classical
  rw [q14, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype q11 q17]
  decide +kernel

open OMA.S_arxiv_2610_29846 in
theorem q19 (p : Equiv.Perm (Fin 8)) : packingCount p 4 2 = q5 (⇑p) 4 2 := by
  classical
  unfold packingCount q5 q4
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun w => Iff.rfl))

end OMA.P_arxiv_2610_29846

open OMA.P_arxiv_2610_29846 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_29846.main) := by
  intro h
  obtain ⟨opt, hopt, hmax⟩ := h 8 4 2 (by norm_num) (by norm_num) (by norm_num)
  have hopt_eq : (⇑opt : Fin 8 → Fin 8) = q8 := by
    funext i
    apply Fin.ext
    fin_cases i
    · exact hopt.1 0 (by decide)
    · exact hopt.1 1 (by decide)
    · exact hopt.1 2 (by decide)
    · exact hopt.1 3 (by decide)
    · exact hopt.2 4 (by decide)
    · exact hopt.2 5 (by decide)
    · exact hopt.2 6 (by decide)
    · exact hopt.2 7 (by decide)
  let comp : Equiv.Perm (Fin 8) := Equiv.ofBijective q7 (by decide)
  have hc := hmax comp
  rw [q19, q19, hopt_eq] at hc
  have hcomp : (⇑comp : Fin 8 → Fin 8) = q7 := rfl
  rw [hcomp, q16, q18] at hc
  omega
