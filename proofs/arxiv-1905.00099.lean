import OMAStatements.S_arxiv_1905_00099


open OMA.S_arxiv_1905_00099

def q1 (p : ℕ) : SimpleGraph (Fin p × Bool) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

lemma q2 {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 2 * (p : ℝ) ≤ t) :
    HasThreshold (q1 p) t := by
  let s : ℝ := 1 + 1 / (p : ℝ)
  have hs : 1 < s := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    dsimp [s]
    linarith [one_div_pos.mpr this]
  have hb (i : Fin p) : s * (i.val : ℝ) < (i.val : ℝ) + 1 := by
    have z17 : (0 : ℝ) < p := by exact_mod_cast hp
    have hi : (i.val : ℝ) < p := by exact_mod_cast i.isLt
    dsimp [s]
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    linarith [(div_lt_one z17).2 hi]
  let z0 : Fin p × Bool → ℝ := fun v =>
    if v.2 then s * (v.1.val : ℝ) else -(s * (v.1.val : ℝ))
  refine ⟨z0, ?_⟩
  rintro ⟨i, b⟩ ⟨j, c⟩ z28
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp_all [q1, z0]
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    have hi : (i.val : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) + 1 ≤ p := by exact_mod_cast j.isLt
    have z14 : (0 : ℝ) ≤ i.val := by positivity
    have z15 : (0 : ℝ) ≤ j.val := by positivity
    have z6 : 1 ≤ i.val + j.val := by omega
    have z5 : (1 : ℝ) ≤ (i.val : ℝ) + j.val := by exact_mod_cast z6
    have z19 : 1 < s * (i.val : ℝ) + s * (j.val : ℝ) := by
      rw [← mul_add]
      nlinarith [mul_le_mul_of_nonneg_left z5 (show 0 ≤ s by linarith)]
    have z2 : s * (i.val : ℝ) + s ≤ s * (j.val : ℝ) ∨
        s * (j.val : ℝ) + s ≤ s * (i.val : ℝ) := by
      rcases lt_or_gt_of_ne h' with z16 | z13
      · left
        have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast z16
        linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ s by linarith)]
      · right
        have hc : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast z13
        linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ s by linarith)]
    have z23 : 0 ≤ s * (i.val : ℝ) := mul_nonneg (by linarith) z14
    have z25 : 0 ≤ s * (j.val : ℝ) := mul_nonneg (by linarith) z15
    have z20 := hb i
    have z21 := hb j
    cases b <;> cases c <;> simp only [q1, z0, h, false_and, false_iff,
      Bool.false_eq_true, if_false, if_true, not_or, not_le] <;>
      rcases z2 with z2 | z2 <;> constructor
    all_goals first | (rintro ⟨z1, z22⟩; linarith) | linarith

lemma q3 {p : ℕ} (hp : 8 ≤ p) :
    ¬ HasThreshold (q1 p) (p : ℝ) := by
  rintro ⟨z0, hr⟩
  let a (i : Fin p) := min (z0 (i, false)) (z0 (i, true))
  let b (i : Fin p) := max (z0 (i, false)) (z0 (i, true))
  have z7 (i) : a i ≤ b i := min_le_max
  have z10 (i : Fin p) :
      (-1 ≤ a i + b i ∧ a i + b i < 1) ∨ (p : ℝ) ≤ a i + b i := by
    have e := (hr (i, false) (i, true) (by simp)).mp
      (show (q1 p).Adj (i, false) (i, true) from ⟨rfl, by simp⟩)
    simpa only [a, b, min_add_max] using e
  have z3 {i j : Fin p} (hij : i ≠ j) (x y : Bool) :
      ¬ ((-1 ≤ z0 (i, x) + z0 (j, y) ∧ z0 (i, x) + z0 (j, y) < 1) ∨
        (p : ℝ) ≤ z0 (i, x) + z0 (j, y)) := by
    intro h
    exact hij ((hr (i, x) (j, y) (fun e => hij (congrArg Prod.fst e))).mpr h).1
  have ha (i) : ∃ x : Bool, a i = z0 (i, x) := by
    rcases min_choice (z0 (i, false)) (z0 (i, true)) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hb (i) : ∃ x : Bool, b i = z0 (i, x) := by
    rcases max_choice (z0 (i, false)) (z0 (i, true)) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have z12 {i j : Fin p} (hij : i ≠ j) : b i + b j < (p : ℝ) := by
    obtain ⟨x, hx⟩ := hb i
    obtain ⟨y, hy⟩ := hb j
    exact lt_of_not_ge (fun h => z3 hij x y (Or.inr (hx ▸ hy ▸ h)))
  have z11 {i j : Fin p} (hij : i ≠ j) :
      ¬ (-1 ≤ a i + b j ∧ a i + b j < 1) := by
    obtain ⟨x, hx⟩ := ha i
    obtain ⟨y, hy⟩ := hb j
    rw [hx, hy]
    exact fun h => z3 hij x y (Or.inl h)
  have z4 (i : Fin p) (hi : b i < (p : ℝ) / 2) :
      -1 ≤ a i + b i ∧ a i + b i < 1 := by
    exact (z10 i).resolve_right (by linarith [z7 i])
  have z9 {i j : Fin p} (hij : i ≠ j)
      (hi : b i < (p : ℝ) / 2) (hj : b j < (p : ℝ) / 2) (horder : b i ≤ b j) :
      b i - a i + 2 ≤ b j - a j := by
    have z24 := z4 i hi
    have z26 := z4 j hj
    have hu : a j + b i < -1 := by
      by_contra! hf
      exact z11 hij.symm ⟨hf, by linarith⟩
    have hl : 1 ≤ a i + b j := by
      by_contra! hf
      exact z11 hij ⟨by linarith, hf⟩
    linarith
  have z8 (i : Fin p) (hi : b i < (p : ℝ) / 2) :
      (b i - a i) / 2 < ((p - 2 : ℕ) : ℝ) := by
    have z18 : 2 ≤ p := by omega
    rw [Nat.cast_sub z18]
    push_cast
    have z27 : (8 : ℝ) ≤ p := by exact_mod_cast hp
    linarith [(z4 i hi).1]
  classical
  -- At most one edge has maximum endpoint rank at least p / 2.
  -- For all other edges, the floored half-widths lie in a range of p - 2 integers.
  let f (i : Fin p) : Option (Fin (p - 2)) :=
    if hi : b i < (p : ℝ) / 2 then
      some ⟨⌊(b i - a i) / 2⌋₊, (Nat.floor_lt (by linarith [z7 i])).2 (z8 i hi)⟩
    else none
  have hf : Function.Injective f := by
    intro i j e
    by_contra hij
    change i ≠ j at hij
    by_cases hi : b i < (p : ℝ) / 2 <;> by_cases hj : b j < (p : ℝ) / 2
    · have eq : ⌊(b i - a i) / 2⌋₊ = ⌊(b j - a j) / 2⌋₊ := by
        simpa [f, hi, hj, Fin.ext_iff] using e
      have hu (k : Fin p) := Nat.lt_floor_add_one ((b k - a k) / 2)
      have hl (k : Fin p) := Nat.floor_le (show 0 ≤ (b k - a k) / 2 by linarith [z7 k])
      rcases le_total (b i) (b j) with h | h
      · have z1 := hl i
        rw [eq] at z1
        linarith [z1, hu j, z9 hij hi hj h]
      · have z1 := hl j
        rw [← eq] at z1
        linarith [z1, hu i, z9 hij.symm hj hi h]
    · simp [f, hi, hj] at e
    · simp [f, hi, hj] at e
    · have hc := z12 hij
      linarith [le_of_not_gt hi, le_of_not_gt hj]
  have hc := Fintype.card_le_of_injective f hf
  simp at hc
  omega


theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00099.main := by
  intro k l hk z1
  let p := 2 ^ k
  have hp : 8 ≤ p := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hk
  have z0 : 0 < p := by omega
  have he : (p : ℝ) = (2 : ℝ)^k := by simp [p]
  have ht : 2 * (p : ℝ) ≤ (2 : ℝ)^l := by
    rw [he, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega : k + 1 ≤ l)
  refine ⟨Fin p × Bool, inferInstance, q1 p, ?_, ?_⟩
  · exact q2 z0 ht
  · simpa only [he] using q3 hp
