import OMAStatements.S_mo_478459

open scoped BigOperators
open OMA.S_mo_478459

private def Walk (K N T : ℕ) (x : Position N) :=
  {f : Fin (T + 1) → Position N // f 0 = x ∧
    ∀ i j : Fin (T + 1), |(f j : ℤ) - (f i : ℤ)| ≤
      (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)|}

private def prepend {K N T : ℕ} {x y : Position N}
    (hxy : close K x y) (w : Walk K N T y) : Walk K N (T + 1) x := by
  refine ⟨Fin.cons x w.val, Fin.cons_zero _ _, ?_⟩
  have from_zero (j : Fin (T + 1)) :
      |(w.val j : ℤ) - (x : ℤ)| ≤ (K : ℤ) * ((j.val : ℤ) + 1) := by
    have htail := w.property.2 0 j
    rw [w.property.1] at htail
    simp at htail
    unfold close at hxy
    calc
      |(w.val j : ℤ) - (x : ℤ)| ≤ |(w.val j : ℤ) - (y : ℤ)| +
          |(y : ℤ) - (x : ℤ)| := abs_sub_le _ _ _
      _ ≤ (K : ℤ) * (j.val : ℤ) + (K : ℤ) := add_le_add htail hxy
      _ = (K : ℤ) * ((j.val : ℤ) + 1) := by rw [mul_add, mul_one]
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · simpa [abs_of_nonneg (show (0 : ℤ) ≤ (j'.val : ℤ) + 1 by positivity)] using
        from_zero j'
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simpa only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
        Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_sub, abs_neg,
        abs_sub_comm (x : ℤ) (w.val i' : ℤ),
        abs_of_nonneg (show (0 : ℤ) ≤ (i'.val : ℤ) + 1 by positivity)] using
        from_zero i'
    · simpa using w.property.2 i' j'

private def stepEquiv (K N T : ℕ) (x : Position N) :
    Walk K N (T + 1) x ≃ (Σ y : {y : Position N // close K x y}, Walk K N T y.val) where
  toFun w :=
    ⟨⟨w.val (Fin.succ 0), by
        have h := w.property.2 0 (Fin.succ 0)
        rw [w.property.1] at h
        simpa [close] using h⟩,
      ⟨fun i => w.val i.succ, rfl, fun i j => by
        simpa using w.property.2 i.succ j.succ⟩⟩
  invFun v := prepend v.1.property v.2
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact w.property.1.symm
    · simp [prepend]
  right_inv v := by
    rcases v with ⟨⟨y, hy⟩, ⟨f, hf, hLip⟩⟩
    change f 0 = y at hf
    subst y
    rfl

private theorem card_walk (K N T : ℕ) (x : Position N) :
    Nat.card (Walk K N T x) = count K N T x := by
  classical
  induction T generalizing x with
  | zero =>
      let : Unique (Walk K N 0 x) :=
        { default := ⟨fun _ => x, rfl, by simp⟩
          uniq := fun w => Subtype.ext (funext fun i => by
            have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
            rw [hi]
            exact w.property.1) }
      rw [count, Nat.card_eq_fintype_card, Fintype.card_unique]
  | succ T ih =>
      let (y : {y : Position N // close K x y}) : Finite (Walk K N T y.val) :=
        Finite.of_injective Subtype.val Subtype.val_injective
      rw [Nat.card_congr (stepEquiv K N T x), Nat.card_sigma]
      simp_rw [ih]
      rw [count, ← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) _).symm

theorem OMA.solution : type_of% @OMA.S_mo_478459.main := by
  intro T K N
  exact card_walk K N T (zeroPosition N)
