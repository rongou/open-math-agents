import OMAStatements.S_mo_368995

private theorem rat_nat_cast_eq_int (n : ℕ) : (n : ℚ) = Int.cast (n : ℤ) :=
  Rat.ext rfl rfl

private theorem rat_int_cast_ne_zero {n : ℤ} (hn : n ≠ 0) : (Int.cast n : ℚ) ≠ 0 := by
  intro h
  exact hn (congrArg Rat.num h)

private theorem rat_nat_sub (a b : ℕ) :
    (b : ℚ) - (a : ℚ) = (Int.cast ((b : ℤ) - (a : ℤ)) : ℚ) := by
  rw [rat_nat_cast_eq_int b, rat_nat_cast_eq_int a, ← Rat.intCast_sub]

private theorem rat_eq_zero_of_int_mul_eq_zero {n : ℤ} (hn : n ≠ 0) {x : ℚ}
    (h : (Int.cast n : ℚ) * x = 0) : x = 0 := by
  have hne : (Int.cast n : ℚ) ≠ 0 := rat_int_cast_ne_zero hn
  calc x = 1 * x := (Rat.one_mul x).symm
    _ = ((Int.cast n : ℚ)⁻¹ * (Int.cast n : ℚ)) * x := by rw [Rat.inv_mul_cancel _ hne]
    _ = (Int.cast n : ℚ)⁻¹ * ((Int.cast n : ℚ) * x) := Rat.mul_assoc _ _ _
    _ = (Int.cast n : ℚ)⁻¹ * 0 := by rw [h]
    _ = 0 := Rat.mul_zero _

private theorem rat_eq_zero_of_eq_neg {x : ℚ} (h : x = -x) : x = 0 := by
  have h2eq : (Int.cast (2 : ℤ) : ℚ) = (1 : ℚ) + (1 : ℚ) := by
    change (Int.cast ((1 : ℤ) + (1 : ℤ)) : ℚ) = (Int.cast (1 : ℤ) : ℚ) + (Int.cast (1 : ℤ) : ℚ)
    exact Rat.intCast_add 1 1
  have h2 : (Int.cast (2 : ℤ) : ℚ) * x = 0 := by
    calc (Int.cast (2 : ℤ) : ℚ) * x = ((1 : ℚ) + 1) * x := by rw [h2eq]
      _ = 1 * x + 1 * x := Rat.add_mul 1 1 x
      _ = x + x := by rw [Rat.one_mul]
      _ = x + -x := congrArg (x + ·) h
      _ = 0 := Rat.add_neg_cancel x
  exact rat_eq_zero_of_int_mul_eq_zero (by decide) h2

private theorem rat_sub_self (x : ℚ) : x - x = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem int_jacobi_w1 (a b c : ℕ) :
    ((b : ℤ) - (a : ℤ)) * ((c : ℤ) - ((a + b - 1 : ℕ) : ℤ)) +
    ((c : ℤ) - (b : ℤ)) * ((a : ℤ) - ((b + c - 1 : ℕ) : ℤ)) +
    ((a : ℤ) - (c : ℤ)) * ((b : ℤ) - ((c + a - 1 : ℕ) : ℤ)) = 0 := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp only [Nat.cast_zero, sub_self, zero_mul, zero_add, Nat.add_zero]
    have h1 : ((c : ℤ) - 0) * (0 - ((c - 1 : ℕ) : ℤ)) + (0 - (c : ℤ)) * (0 - ((c - 1 : ℕ) : ℤ)) =
        (((c : ℤ) - 0) + (0 - (c : ℤ))) * (0 - ((c - 1 : ℕ) : ℤ)) := (Int.add_mul _ _ _).symm
    rw [h1]
    have h2 : ((c : ℤ) - 0) + (0 - (c : ℤ)) = 0 := by omega
    rw [h2, Int.zero_mul]
  · by_cases hbc : b = 0 ∧ c = 0
    · rcases hbc with ⟨rfl, rfl⟩
      simp only [Nat.cast_zero, sub_self, zero_mul, add_zero, Nat.zero_add]
      have h1 : (0 - (a : ℤ)) * (0 - ((a - 1 : ℕ) : ℤ)) + ((a : ℤ) - 0) * (0 - ((a - 1 : ℕ) : ℤ)) =
          ((0 - (a : ℤ)) + ((a : ℤ) - 0)) * (0 - ((a - 1 : ℕ) : ℤ)) := (Int.add_mul _ _ _).symm
      rw [h1]
      have h2 : (0 - (a : ℤ)) + ((a : ℤ) - 0) = 0 := by omega
      rw [h2, Int.zero_mul]
    · by_cases hca : c = 0 ∧ a = 0
      · rcases hca with ⟨rfl, rfl⟩
        simp only [Nat.cast_zero, sub_self, zero_mul, add_zero, Nat.zero_add]
        have h1 : ((b : ℤ) - 0) * (0 - ((b - 1 : ℕ) : ℤ)) + (0 - (b : ℤ)) * (0 - ((b - 1 : ℕ) : ℤ)) =
            (((b : ℤ) - 0) + (0 - (b : ℤ))) * (0 - ((b - 1 : ℕ) : ℤ)) := (Int.add_mul _ _ _).symm
        rw [h1]
        have h2 : ((b : ℤ) - 0) + (0 - (b : ℤ)) = 0 := by omega
        rw [h2, Int.zero_mul]
      · have h1 : ((a + b - 1 : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - 1 := by omega
        have h2 : ((b + c - 1 : ℕ) : ℤ) = (b : ℤ) + (c : ℤ) - 1 := by omega
        have h3 : ((c + a - 1 : ℕ) : ℤ) = (c : ℤ) + (a : ℤ) - 1 := by omega
        rw [h1, h2, h3]
        set x : ℤ := (a : ℤ)
        set y : ℤ := (b : ℤ)
        set z : ℤ := (c : ℤ)
        have e1 : (y - x) * (z - (x + y - 1)) = y * z - x * z - (y * y - x * x) + (y - x) := by
          have hsub : z - (x + y - 1) = (z - (x + y)) + 1 := by omega
          rw [hsub, Int.mul_add, Int.mul_one, Int.mul_sub, Int.sub_mul, Int.sub_mul,
            Int.mul_add, Int.mul_add, Int.mul_comm y x]
          omega
        have e2 : (z - y) * (x - (y + z - 1)) = z * x - y * x - (z * z - y * y) + (z - y) := by
          have hsub : x - (y + z - 1) = (x - (y + z)) + 1 := by omega
          rw [hsub, Int.mul_add, Int.mul_one, Int.mul_sub, Int.sub_mul, Int.sub_mul,
            Int.mul_add, Int.mul_add, Int.mul_comm z y]
          omega
        have e3 : (x - z) * (y - (z + x - 1)) = x * y - z * y - (x * x - z * z) + (x - z) := by
          have hsub : y - (z + x - 1) = (y - (z + x)) + 1 := by omega
          rw [hsub, Int.mul_add, Int.mul_one, Int.mul_sub, Int.sub_mul, Int.sub_mul,
            Int.mul_add, Int.mul_add, Int.mul_comm x z]
          omega
        rw [e1, e2, e3, Int.mul_comm z x, Int.mul_comm y x, Int.mul_comm z y]
        omega

private theorem rat_jacobi_w1 (a b c : ℕ) :
    ((b : ℚ) - (a : ℚ)) * ((c : ℚ) - ((a + b - 1 : ℕ) : ℚ)) +
    ((c : ℚ) - (b : ℚ)) * ((a : ℚ) - ((b + c - 1 : ℕ) : ℚ)) +
    ((a : ℚ) - (c : ℚ)) * ((b : ℚ) - ((c + a - 1 : ℕ) : ℚ)) = 0 := by
  rw [rat_nat_sub a b, rat_nat_sub (a + b - 1) c,
    rat_nat_sub b c, rat_nat_sub (b + c - 1) a,
    rat_nat_sub c a, rat_nat_sub (c + a - 1) b,
    ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul,
    ← Rat.intCast_add, ← Rat.intCast_add, int_jacobi_w1]
  rfl

private theorem w1_coboundary_cocycle (α : ℕ → ℚ) (i j k : ℕ) :
    ((j : ℚ) - (i : ℚ)) * (((k : ℚ) - ((i + j - 1 : ℕ) : ℚ)) * α (i + j - 1 + k - 1)) +
    ((k : ℚ) - (j : ℚ)) * (((i : ℚ) - ((j + k - 1 : ℕ) : ℚ)) * α (j + k - 1 + i - 1)) +
    ((i : ℚ) - (k : ℚ)) * (((j : ℚ) - ((k + i - 1 : ℕ) : ℚ)) * α (k + i - 1 + j - 1)) = 0 := by
  by_cases hsum : i + j + k ≤ 1
  · have h1 : ((j : ℚ) - (i : ℚ)) * (((k : ℚ) - ((i + j - 1 : ℕ) : ℚ)) * α (i + j - 1 + k - 1)) = 0 := by
      rw [rat_nat_sub i j, rat_nat_sub (i + j - 1) k]
      have : (j : ℤ) - (i : ℤ) = 0 ∨ (k : ℤ) - ((i + j - 1 : ℕ) : ℤ) = 0 := by omega
      rcases this with h | h <;> rw [h]
      · exact Rat.zero_mul _
      · change _ * ((0 : ℚ) * _) = 0
        rw [Rat.zero_mul, Rat.mul_zero]
    have h2 : ((k : ℚ) - (j : ℚ)) * (((i : ℚ) - ((j + k - 1 : ℕ) : ℚ)) * α (j + k - 1 + i - 1)) = 0 := by
      rw [rat_nat_sub j k, rat_nat_sub (j + k - 1) i]
      have : (k : ℤ) - (j : ℤ) = 0 ∨ (i : ℤ) - ((j + k - 1 : ℕ) : ℤ) = 0 := by omega
      rcases this with h | h <;> rw [h]
      · exact Rat.zero_mul _
      · change _ * ((0 : ℚ) * _) = 0
        rw [Rat.zero_mul, Rat.mul_zero]
    have h3 : ((i : ℚ) - (k : ℚ)) * (((j : ℚ) - ((k + i - 1 : ℕ) : ℚ)) * α (k + i - 1 + j - 1)) = 0 := by
      rw [rat_nat_sub k i, rat_nat_sub (k + i - 1) j]
      have : (i : ℤ) - (k : ℤ) = 0 ∨ (j : ℤ) - ((k + i - 1 : ℕ) : ℤ) = 0 := by omega
      rcases this with h | h <;> rw [h]
      · exact Rat.zero_mul _
      · change _ * ((0 : ℚ) * _) = 0
        rw [Rat.zero_mul, Rat.mul_zero]
    rw [h1, h2, h3, Rat.add_zero, Rat.add_zero]
  · have ht1 : ((j : ℚ) - (i : ℚ)) * (((k : ℚ) - ((i + j - 1 : ℕ) : ℚ)) * α (i + j - 1 + k - 1)) =
        (((j : ℚ) - (i : ℚ)) * ((k : ℚ) - ((i + j - 1 : ℕ) : ℚ))) * α (i + j + k - 2) := by
      rw [← Rat.mul_assoc]
      by_cases hij : i = 0 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩
        rw [rat_sub_self, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
      · have hidx : i + j - 1 + k - 1 = i + j + k - 2 := by omega
        rw [hidx]
    have ht2 : ((k : ℚ) - (j : ℚ)) * (((i : ℚ) - ((j + k - 1 : ℕ) : ℚ)) * α (j + k - 1 + i - 1)) =
        (((k : ℚ) - (j : ℚ)) * ((i : ℚ) - ((j + k - 1 : ℕ) : ℚ))) * α (i + j + k - 2) := by
      rw [← Rat.mul_assoc]
      by_cases hjk : j = 0 ∧ k = 0
      · rcases hjk with ⟨rfl, rfl⟩
        rw [rat_sub_self, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
      · have hidx : j + k - 1 + i - 1 = i + j + k - 2 := by omega
        rw [hidx]
    have ht3 : ((i : ℚ) - (k : ℚ)) * (((j : ℚ) - ((k + i - 1 : ℕ) : ℚ)) * α (k + i - 1 + j - 1)) =
        (((i : ℚ) - (k : ℚ)) * ((j : ℚ) - ((k + i - 1 : ℕ) : ℚ))) * α (i + j + k - 2) := by
      rw [← Rat.mul_assoc]
      by_cases hki : k = 0 ∧ i = 0
      · rcases hki with ⟨rfl, rfl⟩
        rw [rat_sub_self, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
      · have hidx : k + i - 1 + j - 1 = i + j + k - 2 := by omega
        rw [hidx]
    rw [ht1, ht2, ht3, ← Rat.add_mul, ← Rat.add_mul, rat_jacobi_w1, Rat.zero_mul]

private theorem rat_sub_add_cancel (a b : ℚ) : a - b = 0 → a = b := by
  intro h
  calc a = (a - b) + b := by rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    _ = 0 + b := by rw [h]
    _ = b := Rat.zero_add b

private theorem rat_add_sub_comm (a b c d : ℚ) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  calc (a + -b) + (c + -d) = a + (-b + (c + -d)) := Rat.add_assoc _ _ _
    _ = a + ((-b + c) + -d) := by rw [Rat.add_assoc (-b) c (-d)]
    _ = a + ((c + -b) + -d) := by rw [Rat.add_comm (-b) c]
    _ = a + (c + (-b + -d)) := by rw [Rat.add_assoc c (-b) (-d)]
    _ = (a + c) + (-b + -d) := (Rat.add_assoc a c _).symm

private theorem rat_sub_neg (a b : ℚ) : b - a = -(a - b) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]

private theorem fin_sum_ge (q : ℕ) (w : Fin q → ℤ) (hge : ∀ j : Fin q, (-1 : ℤ) ≤ w j) :
    (-(q : ℤ)) ≤ ∑ j : Fin q, w j := by
  induction q with
  | zero =>
    rw [Fin.sum_univ_zero]
    omega
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (-1 : ℤ) ≤ w 0 := hge 0
    have hrest : (-(q : ℤ)) ≤ ∑ j : Fin q, w j.succ :=
      ih (fun j => w j.succ) (fun j => hge j.succ)
    omega

private theorem fin_sum_ge_with_i (q : ℕ) (w : Fin q → ℤ) (hge : ∀ j : Fin q, (-1 : ℤ) ≤ w j)
    (i : Fin q) : w i - ((q : ℤ) - 1) ≤ ∑ j : Fin q, w j := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ i
    · have hrest : (-(q : ℤ)) ≤ ∑ j : Fin q, w j.succ :=
        fin_sum_ge q (fun j => w j.succ) (fun j => hge j.succ)
      omega
    · intro k
      have h0 : (-1 : ℤ) ≤ w 0 := hge 0
      have hrest : w k.succ - ((q : ℤ) - 1) ≤ ∑ j : Fin q, w j.succ :=
        ih (fun j => w j.succ) (fun j => hge j.succ) k
      omega

theorem OMA.solution : type_of% @OMA.S_mo_368995.main := by
  refine ⟨⟨rat_jacobi_w1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Part 1b: H¹(W₁; ℚ) = 0
    intro ω hω n
    by_cases hn : n = 1
    · subst hn
      have h := hω 0 2
      rw [rat_nat_sub 0 2] at h
      exact rat_eq_zero_of_int_mul_eq_zero (n := (2 : ℤ) - (0 : ℤ)) (by decide) h
    · have h := hω 1 n
      have hidx : 1 + n - 1 = n := by omega
      rw [hidx, rat_nat_sub 1 n] at h
      exact rat_eq_zero_of_int_mul_eq_zero (n := (n : ℤ) - (1 : ℤ)) (by omega) h
  · -- Part 1c: H¹(W₂; ℚ) = 0
    intro ωX ωY hXX hYY hXY a b
    constructor
    · by_cases ha : a = 1
      · subst ha
        by_cases hb : b = 0
        · subst hb
          have h := hXX 0 0 2 0
          rw [rat_nat_sub 0 2] at h
          exact rat_eq_zero_of_int_mul_eq_zero (n := (2 : ℤ) - (0 : ℤ)) (by decide) h
        · have h := hXY 1 b 0 1
          simp only [↓reduceIte, hb] at h
          have hidx : b + 1 - 1 = b := by omega
          rw [hidx, Nat.add_zero] at h
          have hneg : -((b : ℚ) * ωX 1 b) = 0 := by
            rw [Rat.sub_eq_add_neg, Rat.zero_add] at h
            exact h
          have hpos : (Int.cast (b : ℤ) : ℚ) * ωX 1 b = 0 := by
            calc (Int.cast (b : ℤ) : ℚ) * ωX 1 b = (b : ℚ) * ωX 1 b := by rw [rat_nat_cast_eq_int b]
              _ = -(-((b : ℚ) * ωX 1 b)) := (Rat.neg_neg _).symm
              _ = -(0 : ℚ) := by rw [hneg]
              _ = 0 := rfl
          exact rat_eq_zero_of_int_mul_eq_zero (n := (b : ℤ)) (by omega) hpos
      · have h := hXX 1 0 a b
        have hidx1 : 1 + a - 1 = a := by omega
        have hidx2 : 0 + b = b := Nat.zero_add b
        rw [hidx1, hidx2, rat_nat_sub 1 a] at h
        exact rat_eq_zero_of_int_mul_eq_zero (n := (a : ℤ) - (1 : ℤ)) (by omega) h
    · by_cases hb : b = 1
      · subst hb
        by_cases ha : a = 0
        · subst ha
          have h := hYY 0 0 0 2
          rw [rat_nat_sub 0 2] at h
          exact rat_eq_zero_of_int_mul_eq_zero (n := (2 : ℤ) - (0 : ℤ)) (by decide) h
        · have h := hXY 1 0 a 1
          simp only [↓reduceIte, ha] at h
          have hidx : 1 + a - 1 = a := by omega
          rw [hidx, Nat.zero_add, Rat.sub_eq_add_neg, rat_nat_cast_eq_int a] at h
          change (Int.cast (a : ℤ) : ℚ) * ωY a 1 + 0 = 0 at h
          rw [Rat.add_zero] at h
          exact rat_eq_zero_of_int_mul_eq_zero (n := (a : ℤ)) (by omega) h
      · have h := hYY 0 1 a b
        have hidx1 : 0 + a = a := Nat.zero_add a
        have hidx2 : 1 + b - 1 = b := by omega
        rw [hidx1, hidx2, rat_nat_sub 1 b] at h
        exact rat_eq_zero_of_int_mul_eq_zero (n := (b : ℤ) - (1 : ℤ)) (by omega) h
  · -- Part 2: H²(W₁; ℚ) = 0
    intro ω hskew hcocyc
    let α : ℕ → ℚ := fun n =>
      if n = 1 then ((Int.cast (2 : ℤ) : ℚ)⁻¹ * ω 0 2)
      else ((((n : ℕ) : ℚ) - ((1 : ℕ) : ℚ))⁻¹ * ω 1 n)
    refine ⟨α, fun m n => ?_⟩
    let ω' : ℕ → ℕ → ℚ := fun a b => ω a b - ((b : ℚ) - (a : ℚ)) * α (a + b - 1)
    have hω'_skew : ∀ a b : ℕ, ω' a b = -ω' b a := by
      intro a b
      dsimp only [ω']
      have hsub : ((b : ℚ) - (a : ℚ)) = -((a : ℚ) - (b : ℚ)) := rat_sub_neg (a : ℚ) (b : ℚ)
      rw [hskew a b, hsub, Nat.add_comm a b, Rat.neg_mul,
        Rat.sub_eq_add_neg (-ω b a), Rat.sub_eq_add_neg (ω b a),
        Rat.neg_add, Rat.neg_neg]
    have hω'_1 : ∀ k : ℕ, ω' 1 k = 0 := by
      intro k
      dsimp only [ω', α]
      by_cases hk : k = 1
      · subst hk
        have h11 : ω 1 1 = 0 := rat_eq_zero_of_eq_neg (hskew 1 1)
        rw [h11, rat_sub_self, Rat.zero_mul, rat_sub_self]
      · have hidx : 1 + k - 1 = k := by omega
        rw [hidx, if_neg hk]
        have hne : ((k : ℚ) - ((1 : ℕ) : ℚ)) ≠ 0 := by
          rw [rat_nat_sub 1 k]
          exact rat_int_cast_ne_zero (by omega)
        rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.one_mul, rat_sub_self]
    have hω'_02 : ω' 0 2 = 0 := by
      dsimp only [ω', α]
      have hne : (Int.cast (2 : ℤ) : ℚ) ≠ 0 := rat_int_cast_ne_zero (by decide)
      have h20 : ((2 : ℕ) : ℚ) - ((0 : ℕ) : ℚ) = (Int.cast (2 : ℤ) : ℚ) := by
        rw [rat_nat_sub 0 2]; rfl
      rw [h20]
      change ω 0 2 - (Int.cast (2 : ℤ) : ℚ) * ((Int.cast (2 : ℤ) : ℚ)⁻¹ * ω 0 2) = 0
      rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.one_mul, rat_sub_self]
    have hω'_cocyc : ∀ i j k : ℕ,
        ((j : ℚ) - (i : ℚ)) * ω' (i + j - 1) k +
        ((k : ℚ) - (j : ℚ)) * ω' (j + k - 1) i +
        ((i : ℚ) - (k : ℚ)) * ω' (k + i - 1) j = 0 := by
      intro i j k
      dsimp only [ω']
      have hms : ∀ (c x y : ℚ), c * (x - y) = c * x - c * y := fun c x y => by
        rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
      rw [hms, hms, hms, rat_add_sub_comm, rat_add_sub_comm, hcocyc i j k,
        w1_coboundary_cocycle α i j k, rat_sub_self]
    have hω'_zero : ω' m n = 0 := by
      by_cases hmn : m + n = 2
      · have hcases : (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 0) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hω'_02
        · exact hω'_1 1
        · rw [hω'_skew 2 0, hω'_02]; rfl
      · have hc := hω'_cocyc 1 m n
        have h1m : 1 + m - 1 = m := by omega
        have hn1 : n + 1 - 1 = n := by omega
        rw [h1m, hn1, hω'_skew (m + n - 1) 1, hω'_1 (m + n - 1), hω'_skew n m] at hc
        have hzero : ((n : ℚ) - (m : ℚ)) * (-(0 : ℚ)) = 0 := Rat.mul_zero _
        rw [hzero, Rat.add_zero, Rat.mul_neg, ← Rat.neg_mul, ← Rat.add_mul] at hc
        have hcoeff : ((m : ℚ) - ((1 : ℕ) : ℚ)) + -(((1 : ℕ) : ℚ) - (n : ℚ)) =
            (Int.cast ((m : ℤ) + (n : ℤ) - 2) : ℚ) := by
          rw [rat_nat_sub 1 m, rat_nat_sub n 1, ← Rat.sub_eq_add_neg, ← Rat.intCast_sub]
          congr 1
          omega
        rw [hcoeff] at hc
        exact rat_eq_zero_of_int_mul_eq_zero (n := (m : ℤ) + (n : ℤ) - 2) (by omega) hc
    exact rat_sub_add_cancel _ _ hω'_zero
  · -- Part 3: Non-triviality of the Godbillon-Vey class in H³(W₁; ℚ) ≠ 0
    intro gv
    have hgv_alt : ∀ i j k : ℕ, gv j i k = -gv i j k ∧ gv i k j = -gv i j k := by
      intro i j k
      rcases i with _ | _ | _ | i <;>
        rcases j with _ | _ | _ | j <;>
        rcases k with _ | _ | _ | k <;>
        exact ⟨rfl, rfl⟩
    have hgv_sum : ∀ i j k : ℕ, i + j + k ≠ 3 → gv i j k = 0 := by
      intro i j k hne
      rcases i with _ | _ | _ | i <;>
        rcases j with _ | _ | _ | j <;>
        rcases k with _ | _ | _ | k <;>
        first | rfl | omega
    have hgv_term_sum : ∀ a b x y : ℕ, a + b + x + y ≠ 4 →
        ((b : ℚ) - (a : ℚ)) * gv (a + b - 1) x y = 0 := by
      intro a b x y hne
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩
        rw [rat_sub_self, Rat.zero_mul]
      · rw [hgv_sum (a + b - 1) x y (by omega), Rat.mul_zero]
    have hcancel : ∀ (x y : ℚ), -x + x + (y - y) = 0 := fun x y => by
      rw [Rat.neg_add_cancel, rat_sub_self, Rat.add_zero]
    refine ⟨hgv_alt, ?_, ?_⟩
    · -- 3b. d_CE gv = 0 on all (i, j, k, l) ∈ ℕ⁴
      intro i j k l
      by_cases hij : i = j
      · subst hij
        have h0 : ((i : ℚ) - (i : ℚ)) * gv (i + i - 1) k l = 0 := by
          rw [rat_sub_self, Rat.zero_mul]
        rw [h0]
        set A := ((k : ℚ) - (i : ℚ)) * gv (i + k - 1) i l
        set B := ((l : ℚ) - (i : ℚ)) * gv (i + l - 1) i k
        have hC : ((l : ℚ) - (k : ℚ)) * gv (k + l - 1) i i = 0 := by
          have hdiag : gv (k + l - 1) i i = 0 := rat_eq_zero_of_eq_neg (hgv_alt (k + l - 1) i i).2
          rw [hdiag, Rat.mul_zero]
        rw [hC]
        calc -(0 : ℚ) + A - B - A + B - 0
            = A - B - A + B := by
              change (0 : ℚ) + A - B - A + B - 0 = A - B - A + B
              rw [Rat.zero_add, Rat.sub_eq_add_neg _ (0 : ℚ)]
              exact Rat.add_zero _
          _ = (A + -A) + (-B + B) := by
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc A (-B) (-A),
                Rat.add_comm (-B) (-A), ← Rat.add_assoc A (-A) (-B), Rat.add_assoc]
          _ = 0 := by rw [Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero]
      · by_cases hik : i = k
        · subst hik
          have h0 : ((i : ℚ) - (i : ℚ)) * gv (i + i - 1) j l = 0 := by
            rw [rat_sub_self, Rat.zero_mul]
          rw [h0]
          have h1 : ((j : ℚ) - (i : ℚ)) * gv (i + j - 1) i l =
              -(((i : ℚ) - (j : ℚ)) * gv (j + i - 1) i l) := by
            rw [rat_sub_neg (i : ℚ) (j : ℚ), Nat.add_comm i j, Rat.neg_mul]
          have h2 : ((l : ℚ) - (i : ℚ)) * gv (i + l - 1) j i =
              -(((l : ℚ) - (i : ℚ)) * gv (i + l - 1) i j) := by
            rw [(hgv_alt (i + l - 1) i j).2, Rat.mul_neg]
          have h3 : ((l : ℚ) - (j : ℚ)) * gv (j + l - 1) i i = 0 := by
            have hdiag : gv (j + l - 1) i i = 0 := rat_eq_zero_of_eq_neg (hgv_alt (j + l - 1) i i).2
            rw [hdiag, Rat.mul_zero]
          rw [h1, h2, h3]
          set A := ((i : ℚ) - (j : ℚ)) * gv (j + i - 1) i l
          set B := ((l : ℚ) - (i : ℚ)) * gv (i + l - 1) i j
          rw [Rat.neg_neg, Rat.add_zero, Rat.add_zero, Rat.sub_eq_add_neg A (-B), Rat.neg_neg,
            Rat.sub_eq_add_neg (A + B) A, Rat.sub_eq_add_neg _ B]
          calc ((A + B) + -A) + -B = (A + (B + -A)) + -B := by rw [Rat.add_assoc A B (-A)]
            _ = (A + (-A + B)) + -B := by rw [Rat.add_comm B (-A)]
            _ = ((A + -A) + B) + -B := by rw [Rat.add_assoc A (-A) B]
            _ = (0 + B) + -B := by rw [Rat.add_neg_cancel]
            _ = B + -B := by rw [Rat.zero_add]
            _ = 0 := Rat.add_neg_cancel B
        · by_cases hil : i = l
          · subst hil
            have h0 : ((i : ℚ) - (i : ℚ)) * gv (i + i - 1) j k = 0 := by
              rw [rat_sub_self, Rat.zero_mul]
            rw [h0]
            have h1 : ((j : ℚ) - (i : ℚ)) * gv (i + j - 1) k i =
                ((i : ℚ) - (j : ℚ)) * gv (j + i - 1) i k := by
              rw [rat_sub_neg (i : ℚ) (j : ℚ), Nat.add_comm i j, (hgv_alt (j + i - 1) i k).2,
                Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
            have h2 : ((k : ℚ) - (i : ℚ)) * gv (i + k - 1) j i =
                ((i : ℚ) - (k : ℚ)) * gv (k + i - 1) i j := by
              rw [rat_sub_neg (i : ℚ) (k : ℚ), Nat.add_comm i k, (hgv_alt (k + i - 1) i j).2,
                Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
            have h3 : ((k : ℚ) - (j : ℚ)) * gv (j + k - 1) i i = 0 := by
              have hdiag : gv (j + k - 1) i i = 0 := rat_eq_zero_of_eq_neg (hgv_alt (j + k - 1) i i).2
              rw [hdiag, Rat.mul_zero]
            rw [h1, h2, h3]
            set A := ((i : ℚ) - (j : ℚ)) * gv (j + i - 1) i k
            set B := ((i : ℚ) - (k : ℚ)) * gv (k + i - 1) i j
            have hzero1 : -A + B - (0 : ℚ) - (0 : ℚ) = -A + B := by
              rw [Rat.sub_eq_add_neg _ (0 : ℚ), Rat.sub_eq_add_neg _ (0 : ℚ)]
              change (-A + B) + 0 + 0 = -A + B
              rw [Rat.add_zero, Rat.add_zero]
            rw [hzero1, Rat.sub_eq_add_neg]
            calc ((-A + B) + A) + -B = (-A + (B + A)) + -B := by rw [Rat.add_assoc (-A) B A]
              _ = (-A + (A + B)) + -B := by rw [Rat.add_comm B A]
              _ = ((-A + A) + B) + -B := by rw [Rat.add_assoc (-A) A B]
              _ = (0 + B) + -B := by rw [Rat.neg_add_cancel]
              _ = B + -B := by rw [Rat.zero_add]
              _ = 0 := Rat.add_neg_cancel B
          · by_cases hjk : j = k
            · subst hjk
              have h0 : ((j : ℚ) - (j : ℚ)) * gv (j + j - 1) i l = 0 := by
                rw [rat_sub_self, Rat.zero_mul]
              rw [h0]
              have h1 : ((l : ℚ) - (i : ℚ)) * gv (i + l - 1) j j = 0 := by
                have hdiag : gv (i + l - 1) j j = 0 := rat_eq_zero_of_eq_neg (hgv_alt (i + l - 1) j j).2
                rw [hdiag, Rat.mul_zero]
              rw [h1]
              set A := ((j : ℚ) - (i : ℚ)) * gv (i + j - 1) j l
              set B := ((l : ℚ) - (j : ℚ)) * gv (j + l - 1) i j
              have hz : -A + A - (0 : ℚ) - (0 : ℚ) + B - B = -A + A + (B - B) := by
                rw [Rat.sub_eq_add_neg (-A + A) (0 : ℚ), Rat.sub_eq_add_neg _ (0 : ℚ)]
                change ((-A + A) + 0 + 0) + B - B = -A + A + (B - B)
                rw [Rat.add_zero, Rat.add_zero, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
              rw [hz]
              exact hcancel A B
            · by_cases hjl : j = l
              · subst hjl
                have h0 : ((j : ℚ) - (j : ℚ)) * gv (j + j - 1) i k = 0 := by
                  rw [rat_sub_self, Rat.zero_mul]
                rw [h0]
                have h1 : ((k : ℚ) - (i : ℚ)) * gv (i + k - 1) j j = 0 := by
                  have hdiag : gv (i + k - 1) j j = 0 := rat_eq_zero_of_eq_neg (hgv_alt (i + k - 1) j j).2
                  rw [hdiag, Rat.mul_zero]
                have h2 : ((j : ℚ) - (i : ℚ)) * gv (i + j - 1) k j =
                    -(((j : ℚ) - (i : ℚ)) * gv (i + j - 1) j k) := by
                  rw [(hgv_alt (i + j - 1) j k).2, Rat.mul_neg]
                have h3 : ((k : ℚ) - (j : ℚ)) * gv (j + k - 1) i j =
                    -(((j : ℚ) - (k : ℚ)) * gv (k + j - 1) i j) := by
                  rw [rat_sub_neg (j : ℚ) (k : ℚ), Nat.add_comm j k, Rat.neg_mul]
                rw [h1, h2, h3]
                set A := ((j : ℚ) - (i : ℚ)) * gv (i + j - 1) j k
                set B := ((j : ℚ) - (k : ℚ)) * gv (k + j - 1) i j
                rw [Rat.neg_neg, Rat.add_zero, Rat.add_zero, rat_sub_self,
                  Rat.sub_eq_add_neg (0 : ℚ) (-B), Rat.neg_neg, Rat.zero_add, rat_sub_self]
              · by_cases hkl : k = l
                · subst hkl
                  have h0 : ((k : ℚ) - (k : ℚ)) * gv (k + k - 1) i j = 0 := by
                    rw [rat_sub_self, Rat.zero_mul]
                  rw [h0]
                  have h1 : ((j : ℚ) - (i : ℚ)) * gv (i + j - 1) k k = 0 := by
                    have hdiag : gv (i + j - 1) k k = 0 := rat_eq_zero_of_eq_neg (hgv_alt (i + j - 1) k k).2
                    rw [hdiag, Rat.mul_zero]
                  rw [h1]
                  set A := ((k : ℚ) - (i : ℚ)) * gv (i + k - 1) j k
                  set B := ((k : ℚ) - (j : ℚ)) * gv (j + k - 1) i k
                  change (0 : ℚ) + A - A - B + B - 0 = 0
                  rw [Rat.zero_add, rat_sub_self, Rat.sub_eq_add_neg (0 : ℚ) B,
                    Rat.zero_add, Rat.neg_add_cancel, rat_sub_self]
                · -- All 4 indices pairwise distinct: i + j + k + l ≥ 0 + 1 + 2 + 3 = 6 ≠ 4
                  have hsum_ne : i + j + k + l ≠ 4 := by omega
                  rw [hgv_term_sum i j k l (by omega), hgv_term_sum i k j l (by omega),
                    hgv_term_sum i l j k (by omega), hgv_term_sum j k i l (by omega),
                    hgv_term_sum j l i k (by omega), hgv_term_sum k l i j (by omega)]
                  change (0 : ℚ) + 0 - 0 - 0 + 0 - 0 = 0
                  rw [Rat.add_zero, Rat.add_zero, rat_sub_self, rat_sub_self, rat_sub_self]
    · -- 3c. gv is not a 3-coboundary
      intro β hβ hEq
      have h11 : β 1 1 = 0 := rat_eq_zero_of_eq_neg (hβ 1 1)
      have h20 : β 2 0 = -β 0 2 := hβ 2 0
      have h10 : (1 : ℚ) - (0 : ℚ) = 1 := by
        rw [Rat.sub_eq_add_neg]; exact Rat.add_zero 1
      have h21 : (2 : ℚ) - (1 : ℚ) = 1 := by
        change (Int.cast (2 : ℤ) : ℚ) - (Int.cast (1 : ℤ) : ℚ) = (Int.cast (1 : ℤ) : ℚ)
        rw [← Rat.intCast_sub]; rfl
      have hgv012 : gv 0 1 2 = 1 := rfl
      rw [h10, h21, hgv012] at hEq
      change -(1 * β 0 2) + ((2 : ℚ) - 0) * β 1 1 - 1 * β 2 0 = 1 at hEq
      rw [h11, h20, Rat.one_mul, Rat.one_mul, Rat.mul_zero, Rat.add_zero,
        Rat.sub_eq_add_neg, Rat.neg_neg, Rat.neg_add_cancel] at hEq
      exact Rat.zero_ne_one hEq
  · -- Part 4: Weight-zero finiteness bound for W_d
    intro q w hge hsum i
    have h := fin_sum_ge_with_i q w hge i
    omega
