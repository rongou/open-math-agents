import OMAStatements.S_mo_299017

open OMA.S_mo_299017

private lemma trace_eq_sum_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hBA : B * A = 1) :
    (n : ℝ) = ∑ i : Fin n, ∑ j : Fin m, B i j * A j i := by
  have h1 : ∑ i : Fin n, (B * A) i i = (n : ℝ) := by
    simp [hBA]
  simpa [Matrix.mul_apply] using h1.symm

private lemma lower_bound (m n : ℕ) (hm : 0 < m) (_hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : rowNormLeOne A) (hBA : B * A = 1) :
    ((n : ℝ) ^ 2 / (m : ℝ)) ≤ frobSq B := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm_pos]
  have htr : (n : ℝ) = ∑ p : Fin n × Fin m, B p.1 p.2 * A p.2 p.1 := by
    rw [trace_eq_sum_mul A B hBA, Fintype.sum_prod_type]
  have hcs :
      (∑ p : Fin n × Fin m, B p.1 p.2 * A p.2 p.1) ^ 2 ≤
        (∑ p : Fin n × Fin m, (B p.1 p.2) ^ 2) *
        (∑ p : Fin n × Fin m, (A p.2 p.1) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin m))
      (fun p => B p.1 p.2) (fun p => A p.2 p.1)
  have hBsum : (∑ p : Fin n × Fin m, (B p.1 p.2) ^ 2) = frobSq B := by
    rw [frobSq, Fintype.sum_prod_type]
  have hAsum : (∑ p : Fin n × Fin m, (A p.2 p.1) ^ 2) ≤ (m : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      ∑ j : Fin m, ∑ i : Fin n, (A j i) ^ 2
          ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hA j)
      _ = (m : ℝ) := by simp
  have hBnonneg : 0 ≤ frobSq B := by
    unfold frobSq
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  calc
    (n : ℝ) ^ 2 = (∑ p : Fin n × Fin m, B p.1 p.2 * A p.2 p.1) ^ 2 := by rw [htr]
    _ ≤ frobSq B * (∑ p : Fin n × Fin m, (A p.2 p.1) ^ 2) := by rwa [hBsum] at hcs
    _ ≤ frobSq B * (m : ℝ) := mul_le_mul_of_nonneg_left hAsum hBnonneg

private lemma achievability (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hdvd : n ∣ m) :
    ∃ (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      rowNormLeOne A ∧ B * A = 1 ∧ frobSq B = (n : ℝ) ^ 2 / (m : ℝ) := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 0 < k := by
    by_contra hk0
    have : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst this
    simp at hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A : Matrix (Fin (n * k)) (Fin n) ℝ :=
    Matrix.of fun j i => if j.1 % n = i.1 then 1 else 0
  let B : Matrix (Fin n) (Fin (n * k)) ℝ :=
    Matrix.of fun i j => if j.1 % n = i.1 then (1 : ℝ) / (k : ℝ) else 0
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro j
    have hlt : j.1 % n < n := Nat.mod_lt j.1 hn
    let i0 : Fin n := ⟨j.1 % n, hlt⟩
    have hsum : ∑ i : Fin n, (A j i) ^ 2 = (1 : ℝ) := by
      rw [Finset.sum_eq_single i0]
      · simp [A, i0]
      · intro i _ hi
        have hne : j.1 % n ≠ i.1 := by
          intro heq
          apply hi
          exact Fin.ext heq.symm
        simp [A, hne]
      · intro hmem
        exact absurd (Finset.mem_univ i0) hmem
    linarith
  · ext i1 i2
    rw [Matrix.mul_apply]
    by_cases h12 : i1 = i2
    · subst h12
      simp only [Matrix.one_apply_eq]
      have hcard : (Finset.univ.filter (fun j : Fin (n * k) => j.1 % n = i1.1)).card = k := by
        let f : Fin k → Fin (n * k) := fun t =>
          ⟨i1.1 + n * t.1, by
            have h1 : i1.1 < n := i1.2
            have h2 : t.1 + 1 ≤ k := t.2
            nlinarith⟩
        have hbij : Finset.univ.filter (fun j : Fin (n * k) => j.1 % n = i1.1) =
            Finset.univ.image f := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hmod
            refine ⟨⟨j.1 / n, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩, ?_⟩
            apply Fin.ext
            simp only [f]
            have hdm := Nat.mod_add_div j.1 n
            omega
          · rintro ⟨t, rfl⟩
            simp only [f]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i1.2]
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro t1 t2 ht
          have hval : i1.1 + n * t1.1 = i1.1 + n * t2.1 := congrArg Fin.val ht
          have hmul : n * t1.1 = n * t2.1 := Nat.add_left_cancel hval
          exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn hmul)
      have hterm : ∑ j : Fin (n * k), B i1 j * A j i1 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n * k) => j.1 % n = i1.1),
            ((1 : ℝ) / (k : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : j.1 % n = i1.1 <;> simp [A, B, h]
      rw [hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [ne_of_gt hk_pos]
    · simp only [Matrix.one_apply_ne h12]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases h1 : j.1 % n = i1.1
      · have h12' : i1.1 ≠ i2.1 := fun h => h12 (Fin.ext h)
        simp [A, B, h1, h12']
      · simp [A, B, h1]
  · unfold frobSq
    have hrow : ∀ i : Fin n, ∑ j : Fin (n * k), (B i j) ^ 2 = (1 : ℝ) / (k : ℝ) := by
      intro i
      have hcard : (Finset.univ.filter (fun j : Fin (n * k) => j.1 % n = i.1)).card = k := by
        let f : Fin k → Fin (n * k) := fun t =>
          ⟨i.1 + n * t.1, by
            have h1 : i.1 < n := i.2
            have h2 : t.1 + 1 ≤ k := t.2
            nlinarith⟩
        have hbij : Finset.univ.filter (fun j : Fin (n * k) => j.1 % n = i.1) =
            Finset.univ.image f := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hmod
            refine ⟨⟨j.1 / n, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩, ?_⟩
            apply Fin.ext
            simp only [f]
            have hdm := Nat.mod_add_div j.1 n
            omega
          · rintro ⟨t, rfl⟩
            simp only [f]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro t1 t2 ht
          have hval : i.1 + n * t1.1 = i.1 + n * t2.1 := congrArg Fin.val ht
          have hmul : n * t1.1 = n * t2.1 := Nat.add_left_cancel hval
          exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn hmul)
      have hterm : ∑ j : Fin (n * k), (B i j) ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n * k) => j.1 % n = i.1),
            ((1 : ℝ) / (k : ℝ)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : j.1 % n = i.1 <;> simp [B, h]
      rw [hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [ne_of_gt hk_pos]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]

theorem OMA.solution : type_of% @OMA.S_mo_299017.main := by
  exact ⟨lower_bound, achievability⟩
