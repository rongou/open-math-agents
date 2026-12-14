import OMAStatements.S_oeis_a078008
import Mathlib.Data.Nat.ModEq

-- OEIS A078008, conjectured by Gary W. Adamson. Statement by KoaOkano (#11470).
-- Shorter proof by science-prince. The determinant and parity argument is from
-- Genbox (#17810), scipher888 (receipt 11444) and KoaOkano (#17819). Apache-2.0.
open OMA.S_oeis_a078008 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078008.main := by
  let ok (g : Gap) := g.2.1 * g.1.2 = g.1.1 * g.2.2 + 1
  let E (g : Gap) := evenDen (mediant g)
  have pair (g : Gap) (h : ok g) : ok (g.1, mediant g) ∧ ok (mediant g, g.2) := by
    dsimp [ok, mediant] at h ⊢
    simp only [Nat.add_mul, Nat.mul_add]
    constructor <;> omega
  -- The left child's determinant gives an inverse modulo the new denominator.
  have test (g : Gap) (h : ok g) : (if E g then 1 else 0) = 1 - (mediant g).2 % 2 := by
    have hm : (mediant g).1 * g.1.2 = g.1.1 * (mediant g).2 + 1 := (pair g h).1
    have hc : (mediant g).1.Coprime (mediant g).2 :=
      Nat.coprime_of_mul_modEq_one g.1.2 (by rw [hm]; exact Nat.mul_add_mod_self_right _ _ _)
    simp only [E, evenDen, hc.gcd_eq_one, Nat.div_one, beq_iff_eq]
    split <;> omega
  have step (l : List Gap) (h : ∀ g ∈ l, ok g) :
      (∀ g ∈ l.flatMap children, ok g) ∧
      (l.flatMap children).countP E + l.countP E = l.length ∧
      (l.flatMap children).length = 2 * l.length := by
    induction l with
    | nil => simp
    | cons g l ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨hi, hc, hs⟩ := ih h.2
      obtain ⟨hl, hr⟩ := pair g h.1
      have hn : ¬ (2 ∣ g.1.2 ∧ 2 ∣ g.2.2) := by
        rintro ⟨u, v⟩
        have hd := h.1
        unfold ok at hd
        have := dvd_mul_of_dvd_right u g.2.1
        have := dvd_mul_of_dvd_right v g.1.1
        omega
      rw [List.flatMap_cons]
      refine ⟨List.forall_mem_cons.mpr ⟨hl, List.forall_mem_cons.mpr ⟨hr, hi⟩⟩, ?_, ?_⟩
      · simp only [children, List.cons_append, List.nil_append, List.countP_cons, List.length_cons,
          test _ hl, test _ hr, test _ h.1]
        simp only [mediant]
        omega
      · simp only [children, List.cons_append, List.nil_append, List.length_cons]
        omega
  -- Carry the next coefficient in the length invariant, avoiding powers of two.
  have row (n : ℕ) : (∀ g ∈ gaps n, ok g) ∧ (gaps n).countP E = a n ∧
      (gaps n).length = a n + a (n + 1) := by
    induction n with
    | zero => exact ⟨by simp [gaps, ok], rfl, rfl⟩
    | succ n ih =>
      obtain ⟨good, count, size⟩ := step _ ih.1
      rw [gaps, a]
      exact ⟨good, by omega, by omega⟩
  exact fun n => (row n).2.1.symm
