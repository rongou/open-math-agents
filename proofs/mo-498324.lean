import OMAStatements.S_mo_498324

namespace OMA_mo_498324_Proof

private lemma rat_sub_zero (a : ℚ) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private lemma rat_zero_sub (a : ℚ) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private lemma rat_sq_nonneg (a : ℚ) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -a := by
      have h1 : a + -a ≤ 0 + -a := Rat.add_le_add_right.mpr (Rat.le_of_lt (Rat.not_le.mp h))
      simpa only [Rat.add_neg_cancel, Rat.zero_add] using h1
    have hmul : 0 ≤ (-a) * (-a) := Rat.mul_nonneg hneg hneg
    simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hmul

private lemma rat_sq_eq_zero {a : ℚ} (h : a * a = 0) : a = 0 := by
  rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact h1

private lemma rat_add_nonneg_eq_zero {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hxle : x ≤ 0 := by
    have h1 : x + 0 ≤ x + y := Rat.add_le_add_left.mpr hy
    rw [Rat.add_zero, h] at h1
    exact h1
  have hx0 : x = 0 := Rat.le_antisymm hxle hx
  rw [hx0, Rat.zero_add] at h
  exact ⟨hx0, h⟩

private lemma rat_sum4_sq_eq_zero {a b c d : ℚ}
    (h : a * a + b * b + c * c + d * d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha := rat_sq_nonneg a
  have hb := rat_sq_nonneg b
  have hc := rat_sq_nonneg c
  have hd := rat_sq_nonneg d
  have hab : 0 ≤ a * a + b * b := Rat.add_nonneg ha hb
  have habc : 0 ≤ a * a + b * b + c * c := Rat.add_nonneg hab hc
  obtain ⟨h1, hd0⟩ := rat_add_nonneg_eq_zero habc hd h
  obtain ⟨h2, hc0⟩ := rat_add_nonneg_eq_zero hab hc h1
  obtain ⟨ha0, hb0⟩ := rat_add_nonneg_eq_zero ha hb h2
  exact ⟨rat_sq_eq_zero ha0, rat_sq_eq_zero hb0, rat_sq_eq_zero hc0, rat_sq_eq_zero hd0⟩

private lemma rat_half_sub_half (x y : ℚ) (h : 1 / 2 * x + -(1 / 2) * y = x) : y = -x := by
  have h1 : (1 / 2 : ℚ) * x + (1 / 2 : ℚ) * (-y) = x := by
    simpa [Rat.neg_mul, Rat.mul_neg] using h
  have h2 : (1 / 2 : ℚ) * (x + -y) = x := by
    rw [Rat.mul_add]
    exact h1
  have h3 : (2 : ℚ) * ((1 / 2 : ℚ) * (x + -y)) = (2 : ℚ) * x := congrArg (fun z => (2 : ℚ) * z) h2
  have h2half : (2 : ℚ) * (1 / 2 : ℚ) = 1 := by decide +kernel
  rw [← Rat.mul_assoc, h2half, Rat.one_mul] at h3
  have h2x : (2 : ℚ) * x = x + x := by
    have h11 : (2 : ℚ) = 1 + 1 := by decide +kernel
    rw [h11, Rat.add_mul, Rat.one_mul]
  rw [h2x] at h3
  have h4 : -y = x := by
    have hadd := congrArg (fun z => -x + z) h3
    simp only [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at hadd
    exact hadd
  have h5 := congrArg Neg.neg h4
  simpa [Rat.neg_neg] using h5

private lemma rat_half_quad (a b c d : ℚ) (hN : a * a + b * b + c * c + d * d ≠ 0) :
    let q := (4 * (a * a + b * b + c * c + d * d))⁻¹
    a * (a * q) + -a * -(a * q) + (b * (b * q) + -b * -(b * q)) +
    (c * (c * q) + -c * -(c * q) + (d * (d * q) + -d * -(d * q))) = 1 / 2 := by
  intro q
  simp only [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg, ← Rat.mul_assoc]
  have h2 : ∀ u : ℚ, u * q + u * q = 2 * u * q := by
    intro u
    have h11 : (2 : ℚ) = 1 + 1 := by decide +kernel
    rw [h11, Rat.add_mul, Rat.one_mul, Rat.add_mul]
  rw [h2 (a * a), h2 (b * b), h2 (c * c), h2 (d * d)]
  have hfac : 2 * (a * a) * q + 2 * (b * b) * q + (2 * (c * c) * q + 2 * (d * d) * q) =
      2 * (a * a + b * b + c * c + d * d) * q := by
    simp only [← Rat.add_mul, ← Rat.mul_add, Rat.add_assoc]
  rw [hfac]
  have h4 : (4 : ℚ) = 2 * 2 := by decide +kernel
  have h4N : (4 : ℚ) * (a * a + b * b + c * c + d * d) ≠ 0 := by
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with h40 | hN0
    · exact absurd h40 (by decide +kernel)
    · exact hN hN0
  have hmul := Rat.mul_inv_cancel (4 * (a * a + b * b + c * c + d * d)) h4N
  have h2mul : (2 : ℚ) * (2 * (a * a + b * b + c * c + d * d) * q) = 1 := by
    calc (2 : ℚ) * (2 * (a * a + b * b + c * c + d * d) * q)
        = (2 * 2) * (a * a + b * b + c * c + d * d) * q := by simp only [Rat.mul_assoc]
      _ = 4 * (a * a + b * b + c * c + d * d) * q := by rw [← h4]
      _ = 1 := hmul
  have hhalf : (1 / 2 : ℚ) * 2 = 1 := by decide +kernel
  calc 2 * (a * a + b * b + c * c + d * d) * q
      = 1 * (2 * (a * a + b * b + c * c + d * d) * q) := (Rat.one_mul _).symm
    _ = ((1 / 2 : ℚ) * 2) * (2 * (a * a + b * b + c * c + d * d) * q) := by rw [hhalf]
    _ = (1 / 2 : ℚ) * (2 * (2 * (a * a + b * b + c * c + d * d) * q)) := Rat.mul_assoc _ _ _
    _ = (1 / 2 : ℚ) * 1 := by rw [h2mul]
    _ = 1 / 2 := Rat.mul_one _

private lemma rat_neg_half_quad (a b c d : ℚ) (hN : a * a + b * b + c * c + d * d ≠ 0) :
    let q := (4 * (a * a + b * b + c * c + d * d))⁻¹
    a * -(a * q) + -a * (a * q) + (b * -(b * q) + -b * (b * q)) +
    (c * -(c * q) + -c * (c * q) + (d * -(d * q) + -d * (d * q))) = -(1 / 2) := by
  intro q
  have h := rat_half_quad a b c d hN
  have hneg := congrArg Neg.neg h
  simpa only [Rat.neg_add, Rat.mul_neg, Rat.neg_mul, Rat.neg_neg] using hneg

private lemma rat_pair_neg_pos (x y q : ℚ) :
    x * -(y * q) + -x * (y * q) + (y * (x * q) + -y * -(x * q)) = 0 := by
  simp only [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg, ← Rat.mul_assoc]
  rw [Rat.mul_comm y x, ← Rat.neg_add, Rat.neg_add_cancel]

private lemma rat_pair_pos_neg (x y q : ℚ) :
    x * (y * q) + -x * -(y * q) + (y * -(x * q) + -y * (x * q)) = 0 := by
  simp only [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg, ← Rat.mul_assoc]
  rw [Rat.mul_comm y x, ← Rat.neg_add, Rat.add_neg_cancel]

private lemma rat_zero_g2 (a b c d q : ℚ) :
    a * -(b * q) + -a * (b * q) + (b * (a * q) + -b * -(a * q)) +
    (c * -(d * q) + -c * (d * q) + (d * (c * q) + -d * -(c * q))) = 0 := by
  rw [rat_pair_neg_pos a b q, rat_pair_neg_pos c d q, Rat.add_zero]

private lemma rat_zero_g3 (a b c d q : ℚ) :
    a * (b * q) + -a * -(b * q) + (b * -(a * q) + -b * (a * q)) +
    (c * (d * q) + -c * -(d * q) + (d * -(c * q) + -d * (c * q))) = 0 := by
  rw [rat_pair_pos_neg a b q, rat_pair_pos_neg c d q, Rat.add_zero]

private lemma rat_zero_g4 (a b c d q : ℚ) :
    a * -(c * q) + -a * (c * q) + (b * (d * q) + -b * -(d * q)) +
    (c * (a * q) + -c * -(a * q) + (d * -(b * q) + -d * (b * q))) = 0 := by
  calc a * -(c * q) + -a * (c * q) + (b * (d * q) + -b * -(d * q)) +
        (c * (a * q) + -c * -(a * q) + (d * -(b * q) + -d * (b * q)))
      = (a * -(c * q) + -a * (c * q) + (c * (a * q) + -c * -(a * q))) +
        (b * (d * q) + -b * -(d * q) + (d * -(b * q) + -d * (b * q))) := by
        rw [Rat.add_assoc (a * -(c * q) + -a * (c * q)),
            ← Rat.add_assoc (b * (d * q) + -b * -(d * q)),
            Rat.add_comm (b * (d * q) + -b * -(d * q)) (c * (a * q) + -c * -(a * q)),
            Rat.add_assoc (c * (a * q) + -c * -(a * q)),
            ← Rat.add_assoc (a * -(c * q) + -a * (c * q))]
    _ = 0 + 0 := by rw [rat_pair_neg_pos a c q, rat_pair_pos_neg b d q]
    _ = 0 := Rat.add_zero 0

private lemma rat_zero_g5 (a b c d q : ℚ) :
    a * (c * q) + -a * -(c * q) + (b * -(d * q) + -b * (d * q)) +
    (c * -(a * q) + -c * (a * q) + (d * (b * q) + -d * -(b * q))) = 0 := by
  have h := rat_zero_g4 a b c d q
  have hneg := congrArg Neg.neg h
  simpa only [Rat.neg_add, Rat.mul_neg, Rat.neg_mul, Rat.neg_neg, Rat.neg_zero] using hneg

private lemma rat_zero_g6 (a b c d q : ℚ) :
    a * -(d * q) + -a * (d * q) + (b * -(c * q) + -b * (c * q)) +
    (c * (b * q) + -c * -(b * q) + (d * (a * q) + -d * -(a * q))) = 0 := by
  calc a * -(d * q) + -a * (d * q) + (b * -(c * q) + -b * (c * q)) +
        (c * (b * q) + -c * -(b * q) + (d * (a * q) + -d * -(a * q)))
      = (a * -(d * q) + -a * (d * q) + (d * (a * q) + -d * -(a * q))) +
        (b * -(c * q) + -b * (c * q) + (c * (b * q) + -c * -(b * q))) := by
        rw [Rat.add_comm (c * (b * q) + -c * -(b * q)) (d * (a * q) + -d * -(a * q)),
            Rat.add_assoc (a * -(d * q) + -a * (d * q)),
            ← Rat.add_assoc (b * -(c * q) + -b * (c * q)),
            Rat.add_comm (b * -(c * q) + -b * (c * q)) (d * (a * q) + -d * -(a * q)),
            Rat.add_assoc (d * (a * q) + -d * -(a * q)),
            ← Rat.add_assoc (a * -(d * q) + -a * (d * q))]
    _ = 0 + 0 := by rw [rat_pair_neg_pos a d q, rat_pair_neg_pos b c q]
    _ = 0 := Rat.add_zero 0

private lemma rat_zero_g7 (a b c d q : ℚ) :
    a * (d * q) + -a * -(d * q) + (b * (c * q) + -b * -(c * q)) +
    (c * -(b * q) + -c * (b * q) + (d * -(a * q) + -d * (a * q))) = 0 := by
  have h := rat_zero_g6 a b c d q
  have hneg := congrArg Neg.neg h
  simpa only [Rat.neg_add, Rat.mul_neg, Rat.neg_mul, Rat.neg_neg, Rat.neg_zero] using hneg

private lemma rat_q4_neg1 (u0 u1 v2 v3 : ℚ) :
    1 / 4 * u1 + -(1 / 4) * u0 + (-(-(1 / 4) * v2) + -(1 / 4 * v3)) =
    -(1 / 4 * u0 + -(1 / 4) * u1 + (-(-(1 / 4) * v3) + -(1 / 4 * v2))) := by
  simp only [Rat.neg_add, Rat.neg_mul, Rat.neg_neg]
  rw [Rat.add_comm (1 / 4 * u1) (-(1 / 4 * u0)), Rat.add_comm (1 / 4 * v2) (-(1 / 4 * v3))]

private lemma rat_q4_neg2 (v0 v1 u2 u3 : ℚ) :
    1 / 4 * v1 + -(1 / 4) * v0 + (-(1 / 4) * u2 + 1 / 4 * u3) =
    -(1 / 4 * v0 + -(1 / 4) * v1 + (-(1 / 4) * u3 + 1 / 4 * u2)) := by
  simp only [Rat.neg_add, Rat.neg_mul, Rat.neg_neg]
  rw [Rat.add_comm (1 / 4 * v1) (-(1 / 4 * v0)), Rat.add_comm (-(1 / 4 * u2)) (1 / 4 * u3)]

private lemma rat_q4_swap1 (v0 v1 u2 u3 : ℚ) :
    1 / 4 * u2 + -(1 / 4) * u3 + (-(-(1 / 4) * v0) + -(1 / 4 * v1)) =
    1 / 4 * v0 + -(1 / 4) * v1 + (-(1 / 4) * u3 + 1 / 4 * u2) := by
  simp only [Rat.neg_mul, Rat.neg_neg]
  rw [Rat.add_comm (1 / 4 * u2 + -(1 / 4 * u3)), Rat.add_comm (1 / 4 * u2) (-(1 / 4 * u3))]

private lemma rat_q4_swap2 (u0 u1 v2 v3 : ℚ) :
    1 / 4 * v2 + -(1 / 4) * v3 + (-(1 / 4) * u0 + 1 / 4 * u1) =
    -(1 / 4 * u0 + -(1 / 4) * u1 + (-(-(1 / 4) * v3) + -(1 / 4 * v2))) := by
  simp only [Rat.neg_add, Rat.neg_mul, Rat.neg_neg]
  rw [Rat.add_comm (1 / 4 * v2 + -(1 / 4 * v3)), Rat.add_comm (1 / 4 * v2) (-(1 / 4 * v3))]

private lemma rat_q4_swap3 (v0 v1 u2 u3 : ℚ) :
    1 / 4 * u3 + -(1 / 4) * u2 + (-(-(1 / 4) * v1) + -(1 / 4 * v0)) =
    -(1 / 4 * v0 + -(1 / 4) * v1 + (-(1 / 4) * u3 + 1 / 4 * u2)) := by
  simp only [Rat.neg_add, Rat.neg_mul, Rat.neg_neg]
  rw [Rat.add_comm (1 / 4 * u3 + -(1 / 4 * u2)),
      Rat.add_comm (1 / 4 * v1) (-(1 / 4 * v0)),
      Rat.add_comm (1 / 4 * u3) (-(1 / 4 * u2))]

private lemma rat_q4_swap4 (u0 u1 v2 v3 : ℚ) :
    1 / 4 * v3 + -(1 / 4) * v2 + (-(1 / 4) * u1 + 1 / 4 * u0) =
    1 / 4 * u0 + -(1 / 4) * u1 + (-(-(1 / 4) * v3) + -(1 / 4 * v2)) := by
  simp only [Rat.neg_mul, Rat.neg_neg]
  rw [Rat.add_comm (1 / 4 * v3 + -(1 / 4 * v2)), Rat.add_comm (-(1 / 4 * u1)) (1 / 4 * u0)]

private lemma rat_four_quarters (u : ℚ) :
    u * (1 / 4) + u * (1 / 4) + (u * (1 / 4) + u * (1 / 4)) = u := by
  rw [← Rat.mul_add, ← Rat.mul_add]
  have h1 : (1 / 4 : ℚ) + 1 / 4 + (1 / 4 + 1 / 4) = 1 := by decide +kernel
  rw [h1, Rat.mul_one]

private lemma rat_neg_four_quarters (u : ℚ) :
    -(u * (1 / 4)) + -(u * (1 / 4)) + (-(u * (1 / 4)) + -(u * (1 / 4))) = -u := by
  rw [← Rat.neg_add, ← Rat.neg_add, rat_four_quarters]

private lemma rat_four_mul_quarter (u : ℚ) : 4 * u * (1 / 4) = u := by
  rw [Rat.mul_comm 4 u, Rat.mul_assoc]
  have h1 : (4 : ℚ) * (1 / 4) = 1 := by decide +kernel
  rw [h1, Rat.mul_one]

private lemma rat_cancel4 (u : ℚ) :
    u * (1 / 4) + u * (1 / 4) + (-(u * (1 / 4)) + -(u * (1 / 4))) = 0 := by
  rw [← Rat.neg_add, Rat.add_neg_cancel]

private lemma rat_cancel4' (u : ℚ) :
    -(u * (1 / 4)) + -(u * (1 / 4)) + (u * (1 / 4) + u * (1 / 4)) = 0 := by
  rw [← Rat.neg_add, Rat.neg_add_cancel]

private lemma foldl_add_shift {R : Type} (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    {α : Type} (l : List α) (f : α → R) (init1 init2 : R) :
    l.foldl (fun acc x => add acc (f x)) (add init1 init2) =
      add init1 (l.foldl (fun acc x => add acc (f x)) init2) := by
  induction l generalizing init2 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [hassoc, ih]

private lemma foldl_hom {R : Type} (zero : R) (add : R → R → R)
    (h : R → R) (h0 : h zero = zero) (hadd : ∀ a b, h (add a b) = add (h a) (h b))
    {α : Type} (l : List α) (f : α → R) :
    h (l.foldl (fun acc x => add acc (f x)) zero) =
      l.foldl (fun acc x => add acc (h (f x))) zero := by
  suffices ∀ init, h (l.foldl (fun acc x => add acc (f x)) init) =
      l.foldl (fun acc x => add acc (h (f x))) (h init) by
    simpa [h0] using this zero
  induction l with
  | nil => intro init; rfl
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih, hadd]

private lemma foldl_perm_eq {R : Type} (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    {α : Type} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (f : α → R) (init : R) :
    l₁.foldl (fun acc x => add acc (f x)) init =
      l₂.foldl (fun acc x => add acc (f x)) init := by
  induction hp generalizing init with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    exact ih _
  | swap x y l =>
    simp only [List.foldl_cons]
    have hsw : add (add init (f y)) (f x) = add (add init (f x)) (f y) := by
      rw [hassoc, hcomm (f y) (f x), ← hassoc]
    rw [hsw]
  | trans _ _ ih1 ih2 =>
    exact (ih1 init).trans (ih2 init)

private lemma foldl_eq_single {R : Type} (zero : R) (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzero : ∀ a, add zero a = a)
    {α : Type} (l : List α) (hnd : l.Nodup) (i : α) (hi : i ∈ l) (f : α → R)
    (h0 : ∀ j, j ≠ i → f j = zero) :
    l.foldl (fun acc x => add acc (f x)) zero = f i := by
  have hzero_r : ∀ a, add a zero = a := fun a => by rw [hcomm, hzero]
  have hfold_zero : ∀ (m : List α), (∀ j ∈ m, f j = zero) →
      m.foldl (fun acc x => add acc (f x)) zero = zero := by
    intro m hm
    induction m with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      rw [hm a (List.mem_cons_self ..), hzero]
      exact ih (fun j hj => hm j (List.mem_cons_of_mem a hj))
  induction l with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hit
    · rw [hzero]
      have hshift := foldl_add_shift add hassoc t f (f i) zero
      rw [hzero_r] at hshift
      rw [hshift, hfold_zero t (fun j hj => h0 j (fun h => hnd.1 (h ▸ hj))), hzero_r]
    · have hne : a ≠ i := fun h => hnd.1 (h ▸ hit)
      rw [h0 a hne, hzero]
      exact ih hnd.2 hit

private lemma finRange_perm_map {m : Nat} (perm inv : Fin m → Fin m)
    (h1 : ∀ i, inv (perm i) = i) (h2 : ∀ i, perm (inv i) = i) :
    ((List.finRange m).map perm).Perm (List.finRange m) := by
  have hinj : ∀ a b, perm a = perm b → a = b := fun a b h => by
    have := congrArg inv h
    rwa [h1, h1] at this
  have hnd1 : ((List.finRange m).map perm).Nodup :=
    List.Pairwise.map perm (fun _ _ hne heq => hne (hinj _ _ heq)) (List.nodup_finRange m)
  have hnd2 : (List.finRange m).Nodup := List.nodup_finRange m
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
  intro x
  constructor
  · intro _; exact List.mem_finRange x
  · intro _
    exact List.mem_map.mpr ⟨inv x, List.mem_finRange (inv x), h2 x⟩

private lemma nsmul_add {R : Type} (zero : R) (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hzero_r : ∀ a, add a zero = a)
    (x : R) (a b : Nat) :
    let nsmul : Nat → R → R := fun n y => Nat.rec zero (fun _ acc => add acc y) n
    nsmul (a + b) x = add (nsmul a x) (nsmul b x) := by
  intro nsmul
  induction b with
  | zero =>
    change nsmul a x = add (nsmul a x) zero
    exact (hzero_r _).symm
  | succ k ih =>
    change add (nsmul (a + k) x) x = add (nsmul a x) (add (nsmul k x) x)
    rw [ih, hassoc]

private lemma mul_nsmul_left {R : Type} (zero : R) (add mul : R → R → R)
    (hmul0l : ∀ a, mul zero a = zero)
    (hdistl : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c))
    (n : Nat) (x y : R) :
    let nsmul : Nat → R → R := fun k z => Nat.rec zero (fun _ acc => add acc z) k
    mul (nsmul n x) y = nsmul n (mul x y) := by
  intro nsmul
  induction n with
  | zero => exact hmul0l y
  | succ k ih =>
    change mul (add (nsmul k x) x) y = add (nsmul k (mul x y)) (mul x y)
    rw [hdistl, ih]

private lemma mul_nsmul_right {R : Type} (zero : R) (add mul : R → R → R)
    (hmul0r : ∀ a, mul a zero = zero)
    (hdistr : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (n : Nat) (x y : R) :
    let nsmul : Nat → R → R := fun k z => Nat.rec zero (fun _ acc => add acc z) k
    mul x (nsmul n y) = nsmul n (mul x y) := by
  intro nsmul
  induction n with
  | zero => exact hmul0r x
  | succ k ih =>
    change mul x (add (nsmul k y) y) = add (nsmul k (mul x y)) (mul x y)
    rw [hdistr, ih]

private lemma nsmul_mul {R : Type} (zero : R) (add : R → R → R)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hzero_r : ∀ a, add a zero = a)
    (m n : Nat) (x : R) :
    let nsmul : Nat → R → R := fun k z => Nat.rec zero (fun _ acc => add acc z) k
    nsmul m (nsmul n x) = nsmul (m * n) x := by
  intro nsmul
  induction m with
  | zero => simp [nsmul]
  | succ k ih =>
    rw [Nat.succ_mul]
    change add (nsmul k (nsmul n x)) (nsmul n x) = nsmul (k * n + n) x
    rw [ih]; exact (nsmul_add zero add hassoc hzero_r x (k * n) n).symm

-- Shared Q₈ group algebra helpers to keep per-lemma heartbeats tiny
private def q8Mul (a b : Fin 8) : Fin 8 :=
  let sa : Nat := a.1 % 2
  let sb : Nat := b.1 % 2
  let ua : Nat := a.1 / 2
  let ub : Nat := b.1 / 2
  let res : Nat × Nat :=
    match ua, ub with
    | 0, 0 => (0, 0) | 0, 1 => (0, 1) | 0, 2 => (0, 2) | 0, _ => (0, 3)
    | 1, 0 => (0, 1) | 1, 1 => (1, 0) | 1, 2 => (0, 3) | 1, _ => (1, 2)
    | 2, 0 => (0, 2) | 2, 1 => (1, 3) | 2, 2 => (1, 0) | 2, _ => (0, 1)
    | _, 0 => (0, 3) | _, 1 => (0, 2) | _, 2 => (1, 1) | _, _ => (1, 0)
  ⟨2 * (res.2 % 4) + (sa + sb + res.1) % 2, by omega⟩

private def q8Inv (a : Fin 8) : Fin 8 :=
  match a.1 with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩
  | 2 => ⟨3, by omega⟩ | 3 => ⟨2, by omega⟩
  | 4 => ⟨5, by omega⟩ | 5 => ⟨4, by omega⟩
  | 6 => ⟨7, by omega⟩ | _ => ⟨6, by omega⟩

private def qiAdd (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 + y.1, x.2 + y.2)
private def qiMul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def gaZero : Fin 8 → ℚ × ℚ := fun _ => (0, 0)
private def gaSmul (c : ℚ × ℚ) (x : Fin 8 → ℚ × ℚ) : Fin 8 → ℚ × ℚ := fun g => qiMul c (x g)
private def gaMul (x y : Fin 8 → ℚ × ℚ) : Fin 8 → ℚ × ℚ := fun g =>
  qiAdd (qiAdd (qiAdd (qiMul (x ⟨0, by omega⟩) (y (q8Mul (q8Inv ⟨0, by omega⟩) g)))
                      (qiMul (x ⟨1, by omega⟩) (y (q8Mul (q8Inv ⟨1, by omega⟩) g))))
               (qiAdd (qiMul (x ⟨2, by omega⟩) (y (q8Mul (q8Inv ⟨2, by omega⟩) g)))
                      (qiMul (x ⟨3, by omega⟩) (y (q8Mul (q8Inv ⟨3, by omega⟩) g)))))
        (qiAdd (qiAdd (qiMul (x ⟨4, by omega⟩) (y (q8Mul (q8Inv ⟨4, by omega⟩) g)))
                      (qiMul (x ⟨5, by omega⟩) (y (q8Mul (q8Inv ⟨5, by omega⟩) g))))
               (qiAdd (qiMul (x ⟨6, by omega⟩) (y (q8Mul (q8Inv ⟨6, by omega⟩) g)))
                      (qiMul (x ⟨7, by omega⟩) (y (q8Mul (q8Inv ⟨7, by omega⟩) g)))))

private def q8E : Fin 8 → ℚ × ℚ := fun g =>
  match g.1 with | 0 => (1 / 2, 0) | 1 => (-(1 / 2), 0) | _ => (0, 0)

private def gaAdd (x y : Fin 8 → ℚ × ℚ) : Fin 8 → ℚ × ℚ := fun g => qiAdd (x g) (y g)

private def q8P : Fin 8 → ℚ × ℚ := fun g =>
  match g.1 with | 0 => (1 / 4, 0) | 1 => (-(1 / 4), 0) | 2 => (0, -(1 / 4)) | 3 => (0, 1 / 4) | _ => (0, 0)

private def q8Pbar : Fin 8 → ℚ × ℚ := fun g => ((q8P g).1, -(q8P g).2)
private def q8F : Fin 8 → ℚ × ℚ := gaSmul (2, 0) q8P

private lemma part1b_central (x : Fin 8 → ℚ × ℚ) : gaMul q8E x = gaMul x q8E := by
  funext g
  match g with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
    apply Prod.ext <;>
    · simp only [gaMul, qiAdd, qiMul, q8E, q8Mul, q8Inv,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, Rat.mul_zero, rat_sub_zero, Rat.add_zero, Rat.zero_add]
      rw [Rat.mul_comm (1 / 2 : ℚ), Rat.mul_comm (-(1 / 2 : ℚ))]
      try exact Rat.add_comm _ _

private lemma part1b_div_alg (x : Fin 8 → ℚ × ℚ)
    (hxR : ∀ g : Fin 8, (x g).2 = 0) (hxe : gaMul q8E x = x) (hne : x ≠ gaZero) :
    ∃ y : Fin 8 → ℚ × ℚ, (∀ g : Fin 8, (y g).2 = 0) ∧ gaMul q8E y = y ∧ gaMul x y = q8E := by
  have hx_eq : ∀ g : Fin 8, gaMul q8E x g = x g := fun g => congrFun hxe g
  have h10 : (x ⟨1, by omega⟩).1 = -(x ⟨0, by omega⟩).1 := by
    have h := congrArg Prod.fst (hx_eq ⟨0, by omega⟩)
    simp only [gaMul, qiAdd, qiMul, q8E, q8Mul, q8Inv, hxR,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      Rat.zero_mul, Rat.mul_zero, rat_sub_zero, Rat.add_zero] at h
    exact rat_half_sub_half _ _ h
  have h32 : (x ⟨3, by omega⟩).1 = -(x ⟨2, by omega⟩).1 := by
    have h := congrArg Prod.fst (hx_eq ⟨2, by omega⟩)
    simp only [gaMul, qiAdd, qiMul, q8E, q8Mul, q8Inv, hxR,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      Rat.zero_mul, Rat.mul_zero, rat_sub_zero, Rat.add_zero] at h
    exact rat_half_sub_half _ _ h
  have h54 : (x ⟨5, by omega⟩).1 = -(x ⟨4, by omega⟩).1 := by
    have h := congrArg Prod.fst (hx_eq ⟨4, by omega⟩)
    simp only [gaMul, qiAdd, qiMul, q8E, q8Mul, q8Inv, hxR,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      Rat.zero_mul, Rat.mul_zero, rat_sub_zero, Rat.add_zero] at h
    exact rat_half_sub_half _ _ h
  have h76 : (x ⟨7, by omega⟩).1 = -(x ⟨6, by omega⟩).1 := by
    have h := congrArg Prod.fst (hx_eq ⟨6, by omega⟩)
    simp only [gaMul, qiAdd, qiMul, q8E, q8Mul, q8Inv, hxR,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      Rat.zero_mul, Rat.mul_zero, rat_sub_zero, Rat.add_zero] at h
    exact rat_half_sub_half _ _ h
  set a := (x ⟨0, by omega⟩).1
  set b := (x ⟨2, by omega⟩).1
  set c := (x ⟨4, by omega⟩).1
  set d := (x ⟨6, by omega⟩).1
  have hN : a * a + b * b + c * c + d * d ≠ 0 := by
    intro h0
    obtain ⟨ha, hb, hc, hd⟩ := rat_sum4_sq_eq_zero h0
    apply hne
    funext g
    apply Prod.ext
    · match g with
      | ⟨0, _⟩ => exact ha
      | ⟨1, _⟩ => rw [h10, ha]; rfl
      | ⟨2, _⟩ => exact hb
      | ⟨3, _⟩ => rw [h32, hb]; rfl
      | ⟨4, _⟩ => exact hc
      | ⟨5, _⟩ => rw [h54, hc]; rfl
      | ⟨6, _⟩ => exact hd
      | ⟨7, _⟩ => rw [h76, hd]; rfl
    · exact hxR g
  let q : ℚ := (4 * (a * a + b * b + c * c + d * d))⁻¹
  let y : Fin 8 → ℚ × ℚ := fun g =>
    match g.1 with
    | 0 => (a * q, 0) | 1 => (-(a * q), 0)
    | 2 => (-(b * q), 0) | 3 => (b * q, 0)
    | 4 => (-(c * q), 0) | 5 => (c * q, 0)
    | 6 => (-(d * q), 0) | _ => (d * q, 0)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro g
    match g with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  · funext g
    have hhalf2 : ∀ u : ℚ, (1 / 2 : ℚ) * u + -(1 / 2) * -u = u := by
      intro u
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, ← Rat.add_mul]
      have h1 : (1 / 2 : ℚ) + 1 / 2 = 1 := by decide +kernel
      rw [h1, Rat.one_mul]
    have hhalf2_neg : ∀ u : ℚ, (1 / 2 : ℚ) * (-u) + -(1 / 2) * u = -u := by
      intro u
      have h := hhalf2 (-u)
      rwa [Rat.neg_neg] at h
    match g with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, q8E, y, q8Mul, q8Inv,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, rat_sub_zero, Rat.add_zero]
        first | exact hhalf2 _ | exact hhalf2_neg _
      · simp only [gaMul, qiAdd, qiMul, q8E, y, q8Mul, q8Inv,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  · funext g
    match g with
    | ⟨0, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR, h10, h32, h54, h76,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Rat.mul_zero, rat_sub_zero]
        exact rat_half_quad a b c d hN
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    | ⟨1, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR, h10, h32, h54, h76,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Rat.mul_zero, rat_sub_zero]
        exact rat_neg_half_quad a b c d hN
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    | ⟨2, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR, h10, h32, h54, h76,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Rat.mul_zero, rat_sub_zero]
        exact rat_zero_g2 a b c d q
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    | ⟨3, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR, h10, h32, h54, h76,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Rat.mul_zero, rat_sub_zero]
        exact rat_zero_g3 a b c d q
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    | ⟨4, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR, h10, h32, h54, h76,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Rat.mul_zero, rat_sub_zero]
        exact rat_zero_g4 a b c d q
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    | ⟨5, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR, h10, h32, h54, h76,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Rat.mul_zero, rat_sub_zero]
        exact rat_zero_g5 a b c d q
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    | ⟨6, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR, h10, h32, h54, h76,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Rat.mul_zero, rat_sub_zero]
        exact rat_zero_g6 a b c d q
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    | ⟨7, _⟩ =>
      apply Prod.ext
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR, h10, h32, h54, h76,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Rat.mul_zero, rat_sub_zero]
        exact rat_zero_g7 a b c d q
      · simp only [gaMul, qiAdd, qiMul, y, q8E, q8Mul, q8Inv, hxR,
          Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]

private lemma part1c_prim (x : Fin 8 → ℚ × ℚ) :
    ∃ c : ℚ × ℚ, gaMul (gaMul q8P x) q8P = gaSmul c q8P := by
  let A : ℚ := 1 / 4 * (x ⟨0, by omega⟩).1 + -(1 / 4) * (x ⟨1, by omega⟩).1 +
    (-(-(1 / 4) * (x ⟨3, by omega⟩).2) + -(1 / 4 * (x ⟨2, by omega⟩).2))
  let B : ℚ := 1 / 4 * (x ⟨0, by omega⟩).2 + -(1 / 4) * (x ⟨1, by omega⟩).2 +
    (-(1 / 4) * (x ⟨3, by omega⟩).1 + 1 / 4 * (x ⟨2, by omega⟩).1)
  let C : ℚ := 1 / 4 * (x ⟨4, by omega⟩).1 + -(1 / 4) * (x ⟨5, by omega⟩).1 +
    (-(-(1 / 4) * (x ⟨7, by omega⟩).2) + -(1 / 4 * (x ⟨6, by omega⟩).2))
  let D : ℚ := 1 / 4 * (x ⟨4, by omega⟩).2 + -(1 / 4) * (x ⟨5, by omega⟩).2 +
    (-(1 / 4) * (x ⟨7, by omega⟩).1 + 1 / 4 * (x ⟨6, by omega⟩).1)
  have hy0 : gaMul q8P x ⟨0, by omega⟩ = (A, B) := by
    apply Prod.ext <;>
      simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, A, B,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
  have hy1 : gaMul q8P x ⟨1, by omega⟩ = (-A, -B) := by
    apply Prod.ext
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, A,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_neg1 _ _ _ _
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, B,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_neg2 _ _ _ _
  have hy2 : gaMul q8P x ⟨2, by omega⟩ = (B, -A) := by
    apply Prod.ext
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, B,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_swap1 _ _ _ _
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, A,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_swap2 _ _ _ _
  have hy3 : gaMul q8P x ⟨3, by omega⟩ = (-B, A) := by
    apply Prod.ext
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, B,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_swap3 _ _ _ _
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, A,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_swap4 _ _ _ _
  have hy4 : gaMul q8P x ⟨4, by omega⟩ = (C, D) := by
    apply Prod.ext <;>
      simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, C, D,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
  have hy5 : gaMul q8P x ⟨5, by omega⟩ = (-C, -D) := by
    apply Prod.ext
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, C,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_neg1 _ _ _ _
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, D,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_neg2 _ _ _ _
  have hy6 : gaMul q8P x ⟨6, by omega⟩ = (D, -C) := by
    apply Prod.ext
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, D,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_swap1 _ _ _ _
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, C,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_swap2 _ _ _ _
  have hy7 : gaMul q8P x ⟨7, by omega⟩ = (-D, C) := by
    apply Prod.ext
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, D,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_swap3 _ _ _ _
    · simp only [gaMul, qiAdd, qiMul, q8P, q8Mul, q8Inv, C,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.zero_mul, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add]
      exact rat_q4_swap4 _ _ _ _
  let y : Fin 8 → ℚ × ℚ := fun g =>
    match g.1 with
    | 0 => (A, B) | 1 => (-A, -B) | 2 => (B, -A) | 3 => (-B, A)
    | 4 => (C, D) | 5 => (-C, -D) | 6 => (D, -C) | _ => (-D, C)
  have hy : gaMul q8P x = y := by
    funext g
    match g with
    | ⟨0, _⟩ => exact hy0
    | ⟨1, _⟩ => exact hy1
    | ⟨2, _⟩ => exact hy2
    | ⟨3, _⟩ => exact hy3
    | ⟨4, _⟩ => exact hy4
    | ⟨5, _⟩ => exact hy5
    | ⟨6, _⟩ => exact hy6
    | ⟨7, _⟩ => exact hy7
  refine ⟨(4 * A, 4 * B), ?_⟩
  rw [hy]
  funext g
  match g with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    apply Prod.ext <;>
    · simp only [gaMul, gaSmul, qiAdd, qiMul, q8P, y, q8Mul, q8Inv,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.mul_zero, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add,
        Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      first
      | (rw [rat_four_quarters, rat_four_mul_quarter])
      | (rw [rat_neg_four_quarters, rat_four_mul_quarter])
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
    apply Prod.ext <;>
    · simp only [gaMul, gaSmul, qiAdd, qiMul, q8P, y, q8Mul, q8Inv,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
        Rat.mul_zero, rat_sub_zero, rat_zero_sub, Rat.add_zero, Rat.zero_add,
        Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      first | exact rat_cancel4 _ | exact rat_cancel4' _

private lemma part1c_ep : gaMul q8E q8P = q8P := by funext g; revert g; decide +kernel
private lemma part1c_pp : gaMul q8P q8P = q8P := by funext g; revert g; decide +kernel
private lemma part1c_pne : q8P ≠ gaZero := fun h => absurd (congrFun h ⟨0, by omega⟩) (by decide +kernel)
private lemma part1c_f_noidem : gaMul q8F q8F ≠ q8F := fun h => absurd (congrFun h ⟨0, by omega⟩) (by decide +kernel)
private lemma part1c_f_notinQ : ¬ (∀ g : Fin 8, (q8F g).2 = 0) := fun h => absurd (h ⟨2, by omega⟩) (by decide +kernel)
private lemma part1c_epbar : gaMul q8E q8Pbar = q8Pbar := by funext g; revert g; decide +kernel
private lemma part1c_pbar2 : gaMul q8Pbar q8Pbar = q8Pbar := by funext g; revert g; decide +kernel
private lemma part1c_ppbar : gaMul q8P q8Pbar = gaZero := by funext g; revert g; decide +kernel
private lemma part1c_pbarp : gaMul q8Pbar q8P = gaZero := by funext g; revert g; decide +kernel
private lemma part1c_sum : gaAdd q8P q8Pbar = q8E := by funext g; revert g; decide +kernel

end OMA_mo_498324_Proof

open OMA_mo_498324_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_498324.main := by
  intro mulQ8 invQ8 addQi mulQi zeroGA addGA smulGA mulGA eQ8 pQ8 pbarQ8 fQ8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Q₈ group axioms
    exact ⟨by decide, by decide⟩
  · -- (1b) Central idempotent e ∈ ℚ[Q₈] and division-algebra structure of B = e·ℚ[Q₈] ≅ ℍ_ℚ
    refine ⟨by decide, ?_, ?_, ?_⟩
    · funext g; revert g; decide +kernel
    · exact part1b_central
    · exact part1b_div_alg
  · -- (1c) p is primitive in A, f = 2p fails doubly, and p + pbar = e
    refine ⟨part1c_ep, part1c_pp, part1c_pne, ?_, part1c_f_noidem,
      part1c_f_notinQ, part1c_epbar, part1c_pbar2, part1c_ppbar, part1c_pbarp, part1c_sum⟩
    have hmul : mulGA = gaMul := rfl
    have hsmul : smulGA = gaSmul := rfl
    have hp : pQ8 = q8P := rfl
    rw [hmul, hsmul, hp]
    exact part1c_prim
  · -- (2) General characteristic-0 obstruction for any Schur index s ≥ 2
    intro R zero add mul nsmul hassoc hzero_r hcancel hmul0l hmul0r hdistl hdistr htors
      p s hpp hpne hs heq
    have hss : mul (nsmul s p) (nsmul s p) = nsmul (s * s) p := by
      rw [mul_nsmul_left zero add mul hmul0l hdistl,
          mul_nsmul_right zero add mul hmul0r hdistr,
          hpp, nsmul_mul zero add hassoc hzero_r]
    rw [hss] at heq
    have hsplit : s * s = s + (s * s - s) := by
      have : s ≤ s * s := Nat.le_mul_self s
      omega
    have hadd_eq : nsmul (s + (s * s - s)) p = add (nsmul s p) (nsmul (s * s - s) p) :=
      nsmul_add zero add hassoc hzero_r p s (s * s - s)
    rw [hsplit, hadd_eq] at heq
    have h0 : nsmul (s * s - s) p = zero := by
      apply hcancel (nsmul s p)
      rw [heq, hzero_r]
    have hne0 : s * s - s ≠ 0 := by
      have : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs
      omega
    exact hpne (htors (s * s - s) p hne0 h0)
  · -- (3) Failure even when s_K(χ) = 1 if p ∉ K(χ)[G]: M₂(ℚ) ⊂ M₂(ℚ(√2))
    intro mulQ2 addQ2 mulM2 smulM2 pM2
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
    intro X
    refine ⟨addQ2 X.1 (mulQ2 (0, 1) X.2.2.1), ?_⟩
    simp only [mulM2, smulM2, addQ2, mulQ2, pM2,
      Rat.zero_mul, Rat.mul_zero, Rat.one_mul, Rat.mul_one, Rat.add_zero, Rat.zero_add,
      Rat.mul_add, Rat.mul_assoc]
  · -- (4a) Positive criterion when s_K(χ) = 1 and p ∈ K(χ)[G]
    intro R zero add mul m act sumFin hassoc hcomm hzero hmul0l hmul0r hdistl hdistr
      hact0 hact_add hact_mul hperm p hpp horth f
    constructor
    · intro τ
      rcases hperm τ with ⟨perm, inv, h1, h2, hact_eq⟩
      change act τ ((List.finRange m).foldl (fun acc i => add acc (act i p)) zero) =
        (List.finRange m).foldl (fun acc i => add acc (act i p)) zero
      rw [foldl_hom zero add (act τ) (hact0 τ) (hact_add τ)]
      have heq1 : (List.finRange m).foldl (fun acc i => add acc (act τ (act i p))) zero =
          (List.finRange m).foldl (fun acc i => add acc (act (perm i) p)) zero := by
        congr 1
        funext acc i
        rw [hact_eq i p]
      have hmap : ((List.finRange m).map perm).foldl (fun acc i => add acc (act i p)) zero =
          (List.finRange m).foldl (fun acc i => add acc (act (perm i) p)) zero :=
        List.foldl_map
      rw [heq1, ← hmap]
      exact foldl_perm_eq add hassoc hcomm (finRange_perm_map perm inv h1 h2) (fun i => act i p) zero
    · change mul ((List.finRange m).foldl (fun acc i => add acc (act i p)) zero) f =
        (List.finRange m).foldl (fun acc i => add acc (act i p)) zero
      rw [foldl_hom zero add (fun z => mul z f) (hmul0l f) (fun a b => hdistl a b f)]
      have hterm : ∀ i : Fin m, mul (act i p) f = act i p := by
        intro i
        change mul (act i p) ((List.finRange m).foldl (fun acc j => add acc (act j p)) zero) = act i p
        rw [foldl_hom zero add (fun z => mul (act i p) z) (hmul0r (act i p))
            (fun a b => hdistr (act i p) a b)]
        rw [foldl_eq_single zero add hassoc hcomm hzero (List.finRange m) (List.nodup_finRange m)
            i (List.mem_finRange i) (fun j => mul (act i p) (act j p))
            (fun j hji => horth i j hji.symm)]
        rw [← hact_mul i p p, hpp]
      congr 1
      funext acc i
      rw [hterm i]
  · -- (4b) Explicit positive verification in ℚ[C₃] ⊂ ℚ(ζ₃)[C₃]
    intro addZ3 mulZ3 mulC3 pC3 pC3Conj fC3
    refine ⟨?_, ?_, ?_, ?_, by decide +kernel, ?_, ?_⟩
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · funext g; revert g; decide +kernel
    · intro h
      have h0 := congrFun h ⟨0, by omega⟩
      exact absurd h0 (by decide +kernel)
