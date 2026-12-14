import OMAStatements.S_oeis_a183625

namespace A183625Proof

open OMA.S_oeis_a183625

private abbrev q0 := Fin 3 → Fin 3

private def q1 (r s : q0) : Prop :=
  ∀ j : Fin 2, (r j.castSucc : ℕ) + r j.succ + s j.castSucc + s j.succ = 4

private instance (r s : q0) : Decidable (q1 r s) := by
  unfold q1
  infer_instance

private def q2 (r : q0) : ℕ := (Finset.univ.filter (q1 r)).card

/-- Complementing every entry exchanges the two successive classes of rows.
In particular the number of choices for the next row stays constant. -/
private theorem q3 : ∀ r s : q0, q1 r s → q2 r = q2 s := by
  decide +kernel

private def q4 {n : ℕ} (l : List q0) (h : l.length = n) : Fin n → q0 :=
  fun i => l.get (i.cast h.symm)

private theorem q5 {n : ℕ} (l : List q0) (h : l.length = n) :
    List.ofFn (q4 l h) = l := by
  subst n
  exact List.ofFn_get l

private def q6 (n : ℕ) :
    {l : List q0 // l.length = n ∧ IsSolution l} ≃ {x : Fin n → q0 // IsSolution (List.ofFn x)} where
  toFun l := ⟨q4 l.val l.prop.1, by rw [q5]; exact l.prop.2⟩
  invFun x := ⟨List.ofFn x.val, List.length_ofFn, x.prop⟩
  left_inv l := Subtype.ext (q5 l.val l.prop.1)
  right_inv x := Subtype.ext (List.ofFn_injective (q5 (List.ofFn x.val) List.length_ofFn))

private theorem q7 {n : ℕ} (f : (Fin (n+1) → q0) → ℕ) :
    (∑ x, f x) = ∑ r : q0, ∑ x : Fin n → q0, f (Fin.cons r x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => q0)).sum_comp f, Fintype.sum_prod_type]
  rfl

private noncomputable def q8 (n : ℕ) (r : q0) : ℕ := by
  classical
  exact ∑ x : Fin n → q0, if IsSolution (r :: List.ofFn x) then 1 else 0

private theorem q9 (r s : q0) (l : List q0) :
    IsSolution (r :: s :: l) ↔ q1 r s ∧ IsSolution (s :: l) := List.isChain_cons_cons

private theorem q10 (n : ℕ) (r : q0) : q8 n r = (q2 r)^n := by
  classical
  induction n generalizing r with
  | zero => simp [q8, IsSolution]
  | succ n ih =>
    unfold q8
    rw [q7]
    simp only [List.ofFn_cons, q9, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    change (∑ s : q0, if q1 r s then q8 n s else 0) = _
    simp only [ih]
    calc
      _ = ∑ s : q0, if q1 r s then (q2 r)^n else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : q1 r s <;> simp [h, q3 r s]
      _ = (q2 r)^(n+1) := by
        rw [← Finset.sum_filter]
        simp [q2, pow_succ, Nat.mul_comm]

private theorem q11 : ∀ r : q0, q2 r = 1 ∨ q2 r = 2 ∨ q2 r = 3 := by
  decide +kernel

private theorem q12 :
    (∑ r : q0, if q2 r = 1 then 1 else 0) = 12 ∧
    (∑ r : q0, if q2 r = 2 then 1 else 0) = 12 ∧
    (∑ r : q0, if q2 r = 3 then 1 else 0) = 3 := by decide +kernel

theorem q13 (n : ℕ) : a n = 12 + 12 * 2^n + 3 * 3^n := by
  classical
  rw [a, Nat.card_congr (q6 (n+1)), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, q7]
  simp only [List.ofFn_cons]
  change (∑ r : q0, q8 n r) = _
  simp only [q10]
  calc
    _ = ∑ r : q0, ((if q2 r = 1 then 1 else 0) +
          (if q2 r = 2 then 1 else 0) * 2^n + (if q2 r = 3 then 1 else 0) * 3^n) := by
      apply Finset.sum_congr rfl
      intro r _
      rcases q11 r with h | h | h <;> simp [h]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        q12.1, q12.2.1, q12.2.2]

end A183625Proof

open OMA.S_oeis_a183625 PowerSeries A183625Proof in
theorem OMA.solution :
    type_of% @OMA.S_oeis_a183625.main := by
  have recZ (k : ℕ) : (a (k+3) : ℤ) = 6*a (k+2) - 11*a (k+1) + 6*a k := by
    simp only [q13, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    exact recZ k
  · let A : ℚ⟦X⟧ := mk fun n => (a (n+1) : ℚ)
    change A * _ = _
    rw [show A*((1-X)*(1-2*X)*(1-3*X)) =
          A - C 6 * (A*X^1) + C 11 * (A*X^2) - C 6 * (A*X^3) by
          simp only [map_ofNat]; ring,
        show (3*(15-61*X+54*X^2) : ℚ⟦X⟧) =
          C 45*X^0 - C 183*X^1 + C 162*X^2 by
          simp only [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul_X_pow, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk]
    by_cases h : n ≤ 2
    · interval_cases n <;> norm_num [q13]
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
      simp (disch := omega) only [coeff_C, if_pos, if_neg]
      have hr : (a (k+1+3) : ℚ) = 6*a (k+1+2) - 11*a (k+1+1) + 6*a (k+1) := by
        exact_mod_cast recZ (k+1)
      change (a (k+4) : ℚ) - 6*a (k+3) + 11*a (k+2) - 6*a (k+1) = 0-0+0
      change (a (k+4) : ℚ) = 6*a (k+3) - 11*a (k+2) + 6*a (k+1) at hr
      linarith
  · intro n _
    simp only [q13, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
