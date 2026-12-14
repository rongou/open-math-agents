import OMAStatements.S_mo_125606

open OMA.S_mo_125606

private lemma V_ne_zero {n : ℕ} {a : Fin n → ℕ} (ha : StrictMono a) : V a ≠ 0 := by
  classical
  rw [V, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i _
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hlt : (a i : ℚ) < (a j : ℚ) := by
    exact_mod_cast ha hij
  exact sub_ne_zero.mpr hlt.ne'

private lemma cast_descFactorial (n k : ℕ) :
    (n.descFactorial k : ℚ) = (n.choose k : ℚ) * (k.factorial : ℚ) := by
  simp [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private lemma factorial_prod_ne_zero {n : ℕ} (b : Fin n → ℕ) :
    (∏ j, ((b j).factorial : ℚ)) ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j _
  exact_mod_cast Nat.factorial_ne_zero (b j)

private lemma det_descFactorial {n : ℕ} (a b : Fin n → ℕ) :
    (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ)).det =
      (B a b).det * ∏ j, ((b j).factorial : ℚ) := by
  classical
  have hmat :
      (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ)) =
        B a b * Matrix.diagonal (fun j => ((b j).factorial : ℚ)) := by
    ext i j
    simp [B, Matrix.mul_apply, Matrix.diagonal, cast_descFactorial]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

private lemma binomSchur_eq_shifted {n : ℕ} {a b : Fin n → ℕ}
    (ha : StrictMono a) :
    binomSchur a b = shifted a b * (∏ j, ((b j).factorial : ℚ))⁻¹ := by
  classical
  rw [binomSchur, shifted, det_descFactorial]
  field_simp [V_ne_zero ha, factorial_prod_ne_zero b]

private lemma det_B_eq_zero {n : ℕ} {a b : Fin n → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (i : Fin n) (hi : a i < b i) :
    (B a b).det = 0 := by
  classical
  have hex (σ : Equiv.Perm (Fin n)) :
      ∃ r : Fin n, r ≤ i ∧ i ≤ σ r := by
    by_contra! h
    let r : Fin (i.val + 1) → Fin n := fun k =>
      ⟨k.val, lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) i.isLt⟩
    have hr (k : Fin (i.val + 1)) : r k ≤ i := by
      change k.val ≤ i.val
      exact Nat.le_of_lt_succ k.isLt
    have hσ (k : Fin (i.val + 1)) : (σ (r k)).val < i.val :=
      h (r k) (hr k)
    let f : Fin (i.val + 1) → Fin i.val := fun k =>
      ⟨(σ (r k)).val, hσ k⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have hs : σ (r x) = σ (r y) := by
        apply Fin.ext
        exact congrArg (fun z : Fin i.val => z.val) hxy
      have hr' : r x = r y := σ.injective hs
      apply Fin.ext
      exact congrArg (fun z : Fin n => z.val) hr'
    have hc : i.val + 1 ≤ i.val := by
      simpa using Fintype.card_le_of_injective f hf
    omega
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨r, hri, hir⟩ := hex σ
  have hlt : a r < b (σ r) :=
    lt_of_le_of_lt (ha.monotone hri) (lt_of_lt_of_le hi (hb.monotone hir))
  have hz : B a b r (σ r) = 0 := by
    simp [B, Nat.choose_eq_zero_of_lt hlt]
  have hp : (∏ k, B a b k (σ k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r) hz
  simpa [hp]

theorem OMA.solution : type_of% @OMA.S_mo_125606.main := by
  classical
  constructor
  · intro n a b ha hb
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h
      rw [binomSchur, det_B_eq_zero ha hb i hi, zero_div]
    · exact binomSchur_eq_shifted ha
  · intro n a b ha _hb
    have ha' : StrictMono (a ∘ Fin.succ) := by
      intro i j hij
      apply ha
      simpa using hij
    have hminor (j : Fin (n + 1)) :
        (B a b).submatrix Fin.succ j.succAbove =
          B (a ∘ Fin.succ) (b ∘ j.succAbove) := by
      rfl
    unfold binomSchur
    rw [Matrix.det_succ_row_zero (B a b), Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hminor]
    simp only [B, Matrix.of_apply]
    field_simp [V_ne_zero ha, V_ne_zero ha']
