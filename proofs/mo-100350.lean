import OMAStatements.S_mo_100350

open OMA.S_mo_100350 Finset

private lemma updateDot {K : Type*} [Field K] {n : ℕ}
    (a x : Fin n → K) (j : Fin n) (v : K) :
    dot a (Function.update x j v) = dot a x + a j * (v - x j) := by
  rw [add_comm (dot a x), ← sub_eq_iff_eq_add, dot, dot, ← sum_sub_distrib, sum_eq_single j]
  · simp [mul_sub]
  · intros
    simp_all
  · simp

private lemma lowerDot {K : Type*} [Field K] {m n : ℕ}
    (A : Fin (m + 1) → Fin n → K) (j : Fin n) (i : Fin m) (x : Fin n → K) :
    dot (lowerRows A j i) x = dot (A i.succ) x - A i.succ j / A 0 j * dot (A 0) x := by
  simp [dot, lowerRows, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_100350.main := by
  intro K _ _ m n
  induction m with
  | zero => exact fun _ _ i => i.elim0
  | succ m ih =>
    intro A b
    cases h : (List.finRange n).find? (fun j => decide (A 0 j ≠ 0)) with
    | none =>
      have hz (j : Fin n) : A 0 j = 0 := by
        simpa using List.find?_eq_none.mp h j (List.mem_finRange j)
      have hd (x : Fin n → K) : dot (A 0) x = 0 := by simp [dot, hz]
      rw [solve, h]
      by_cases hb : b 0 = 0
      · rw [if_pos hb]
        have hs := ih (fun i => A i.succ) (fun i => b i.succ)
        cases e : solve n m (fun i => A i.succ) (fun i => b i.succ) <;> simp only [e] at hs ⊢
        · rintro ⟨x, hx⟩
          exact hs ⟨x, fun i => hx i.succ⟩
        · exact Fin.cases ((hd _).trans hb.symm) hs
      · rw [if_neg hb]
        rintro ⟨x, hx⟩
        exact hb ((hx 0).symm.trans (hd x))
    | some j =>
      have hp : A 0 j ≠ 0 := by simpa using List.find?_some h
      rw [solve, h]
      have hv {k} (f : Fin k → K) := funext (Vector.get_ofFn f)
      simp only [hv, Vector.get_ofFn]
      have hs := ih (lowerRows A j) (lowerRhs A b j)
      cases e : solve n m (lowerRows A j) (lowerRhs A b j) <;>
        simp only [e, Option.map_none, Option.map_some] at hs ⊢
      case none =>
        rintro ⟨x, hx⟩
        exact hs ⟨x, fun i => by simp [lowerDot, lowerRhs, hx]⟩
      case some x =>
        let y := Function.update x j (x j + (b 0 - dot (A 0) x) / A 0 j)
        have h₀ : dot (A 0) y = b 0 := by
          simp [y, updateDot, mul_div_cancel₀ _ hp]
        change ∀ i, dot (A i) y = b i
        refine Fin.cases h₀ fun i => ?_
        have he : dot (lowerRows A j i) y = lowerRhs A b j i := by
          simpa [y, updateDot, show lowerRows A j i j = 0 by simp [lowerRows, hp]] using hs i
        simpa only [lowerDot,h₀,lowerRhs,sub_left_inj] using he

