import OMAStatements.S_oeis_a237666

open OMA.S_oeis_a237666 Finset

namespace Pc

private def transpose {n : ℕ} (p : Code n) : Code n :=
  ⟨p.1, fun i => (p.2 i.rev).swap⟩

private lemma twice {n : ℕ} (p : Code n) : transpose (transpose p) = p := by
  cases p
  simp [transpose]

private lemma rev_sum {k : ℕ} (f : Fin k → ℕ) :
    ∑ i : Fin k, f i.rev = ∑ i : Fin k, f i :=
  Equiv.sum_comp Fin.revPerm f

private lemma weight_transpose {n : ℕ} (p : Code n) : weight (transpose p) = weight p := by
  rcases p with ⟨k, u⟩
  let f (i j : Fin k.val) :=
    if i ≤ j then ((u i).1.val + 1) * ((u j).2.val + 1) else 0
  calc
    weight (transpose ⟨k, u⟩) = ∑ i : Fin k.val, ∑ j : Fin k.val, f j.rev i.rev := by
      change (∑ i : Fin k.val, ∑ j : Fin k.val,
        if i ≤ j then ((u i.rev).2.val + 1) * ((u j.rev).1.val + 1) else 0) = _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp [f, mul_comm]
    _ = ∑ j : Fin k.val, ∑ i : Fin k.val, f j.rev i.rev := sum_comm
    _ = ∑ j : Fin k.val, ∑ i : Fin k.val, f j i := by
      simp_rw [rev_sum]
      exact rev_sum (fun j => ∑ i, f j i)
    _ = weight ⟨k, u⟩ := rfl

private lemma repeats_transpose {n : ℕ} (p : Code n) :
    repeats (transpose p) ↔ ¬ hasConsecutive p := by
  rcases p with ⟨k,u⟩
  change (∀ i : Fin k.val, i.val+1 < k.val → 0 < (u i.rev).1.val) ↔
    ¬ ∃ i : Fin k.val, 0 < i.val ∧ (u i).1.val = 0
  constructor
  · intro h
    rintro ⟨i, hi, hz⟩
    simpa [hz] using h i.rev (by simp; omega)
  · intro h i hi
    by_contra! hz
    exact h ⟨i.rev, by simp; omega, by omega⟩

end Pc

open Pc

theorem OMA.solution : type_of% @OMA.S_oeis_a237666.main := by
  classical
  intro n _
  have :
      ((partitions n).filter fun p => ¬ hasConsecutive p).card =
      ((partitions n).filter repeats).card := by
    apply card_bij (fun p _ => transpose p)
    · intro p h
      obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(by simpa [partitions, weight_transpose] using h1), (repeats_transpose p).2 h2⟩
    · intro p _ q _ h
      simpa only [twice] using congrArg transpose h
    · intro q h
      obtain ⟨h1, h2⟩ := mem_filter.mp h
      refine ⟨transpose q, mem_filter.mpr ⟨(by simpa [partitions, weight_transpose] using h1), ?_⟩, twice q⟩
      apply (repeats_transpose (transpose q)).1
      simpa only [twice] using h2
  have := card_filter_add_card_filter_not (s := partitions n) hasConsecutive
  unfold countWith
  omega
