import OMAStatements.S_mo_227246

open OMA.S_mo_227246

/-- Place one of the first three rows before a common suffix of rows. -/
private def rowsWithFirst {m r : ℕ} (a : Fin m) (ha : a.val < 3)
    (hm : r + 2 ≤ m) : Fin r ↪o Fin m := by
  let f (i : Fin r) : Fin m :=
    ⟨if i.val = 0 then a.val else i.val + 2, by
      have := a.isLt
      have := i.isLt
      split <;> omega⟩
  refine OrderEmbedding.ofStrictMono f ?_
  intro i j hij
  have hij' : i.val < j.val := hij
  have hj : j.val ≠ 0 := by omega
  change (if i.val = 0 then a.val else i.val + 2) <
    (if j.val = 0 then a.val else j.val + 2)
  by_cases hi : i.val = 0 <;> simp only [hi, hj, if_true, if_false] <;> omega

/-- If two of the first three rows agree on `r` columns, either row can be prepended
to the same `r - 1` later rows to produce the same square submatrix. -/
private lemma card_agreeing_lt {m r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hd : DistinctFrom A r) (hr : 0 < r) (hm : r + 2 ≤ m)
    {a b : Fin m} (ha : a.val < 3) (hb : b.val < 3) (hab : a ≠ b) :
    (Finset.univ.filter fun j => A a j = A b j).card < r := by
  classical
  by_contra! h
  let cols := (Finset.univ.filter fun j => A a j = A b j).orderEmbOfCardLe h
  have hagree (j : Fin r) : A a (cols j) = A b (cols j) :=
    (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ h j)).2
  have hsub : A.submatrix (rowsWithFirst a ha hm) cols =
      A.submatrix (rowsWithFirst b hb hm) cols := by
    ext i j
    change A ⟨if i.val = 0 then a.val else i.val + 2, _⟩ (cols j) =
      A ⟨if i.val = 0 then b.val else i.val + 2, _⟩ (cols j)
    by_cases hi : i.val = 0
    · simpa only [hi, if_true] using hagree j
    · simp only [hi, if_false]
  have hrows := (hd r le_rfl _ _ _ _ hsub).1
  apply hab
  have hfirst := congrArg (fun e : Fin r ↪o Fin m => e ⟨0, hr⟩) hrows
  exact hfirst

private lemma side_bound (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hr : 0 < r) (hBinary : Binary A) (hd : DistinctFrom A r) : m ≤ 3 * r + 3 := by
  classical
  by_contra! hm
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  let agree (u v : Fin m) := Finset.univ.filter fun j => A u j = A v j
  -- In each column at least two of the three entries agree.
  have hcover : agree a b ∪ agree a c ∪ agree b c = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    simp only [agree, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hBinary a j with ha | ha <;> rcases hBinary b j with hb | hb <;>
      rcases hBinary c j with hc | hc <;> simp [ha, hb, hc]
  have hsize : r + 2 ≤ m := by omega
  have hab : (agree a b).card < r :=
    card_agreeing_lt hd hr hsize (by simp [a]) (by simp [b]) (by simp [a, b, Fin.ext_iff])
  have hac : (agree a c).card < r :=
    card_agreeing_lt hd hr hsize (by simp [a]) (by simp [c]) (by simp [a, c, Fin.ext_iff])
  have hbc : (agree b c).card < r :=
    card_agreeing_lt hd hr hsize (by simp [b]) (by simp [c]) (by simp [b, c, Fin.ext_iff])
  have hsum : m ≤ (agree a b).card + (agree a c).card + (agree b c).card := calc
    m = (agree a b ∪ agree a c ∪ agree b c).card := by simp [hcover]
    _ ≤ (agree a b ∪ agree a c).card + (agree b c).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_227246.main := by
  refine ⟨side_bound, ?_⟩
  intro γ hγ hγ₁
  -- The ratio of the rank to the unrounded size threshold tends to infinity.
  have hgrowth : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - γ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hγ₁)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hgrowth.eventually_ge_atTop (9 : ℝ)]
    with n hn hpow
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hγpow : 1 ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn₁ hγ.le
  have hfactor : (n : ℝ) ^ (1 - γ) * (n : ℝ) ^ γ = n := by
    rw [← Real.rpow_add hn₀, sub_add_cancel, Real.rpow_one]
  have hlarge : 9 * (n : ℝ) ^ γ ≤ n := by
    simpa only [hfactor] using mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (n : ℝ) ^ γ)
  intro ⟨m, A, hrank, hBinary, hd⟩
  have hceilpos : 0 < ⌈(n : ℝ) ^ γ⌉₊ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn₀ _)
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hn₀.le γ)
  have hnm : n ≤ m := hrank ▸ A.rank_le_width
  have hbound : n ≤ 3 * ⌈(n : ℝ) ^ γ⌉₊ + 3 :=
    hnm.trans (side_bound _ _ A hceilpos hBinary hd)
  have hbound' : (n : ℝ) ≤ 3 * (⌈(n : ℝ) ^ γ⌉₊ : ℝ) + 3 := by exact_mod_cast hbound
  linarith
